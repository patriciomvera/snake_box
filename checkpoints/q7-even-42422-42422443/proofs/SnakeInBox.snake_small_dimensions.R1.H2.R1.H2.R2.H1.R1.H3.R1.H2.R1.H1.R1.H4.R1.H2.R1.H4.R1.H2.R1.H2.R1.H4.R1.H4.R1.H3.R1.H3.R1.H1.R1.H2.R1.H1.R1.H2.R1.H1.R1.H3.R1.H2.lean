import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522863) (lf 990873291411587086) (lf 90117)) (node (lf 1026913085091496068) (lf 131950321729590) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1035953269224816740) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 9150611983537613340730) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3539291) (lf 7305658332095684329492) (lf 1384601)) (node (lf 11142328842871013457958) (lf 123151745449991) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5302214727) (lf 139652338729004) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 9298194958719975735382) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 102265185673274) (lf 7969840201240773361690) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 139653412872294) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544182333624451366932) (lf 98961684086836) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389599349) (lf 1130512368188047382) (lf 8389599349) (lf 8389599349))) (node (node (lf 86871821664394) (lf 95661135872005) (lf 7674692308155511570480) (lf 86871821664394)) (node (lf 1532079) (lf 136350046027830) (lf 1532079) (lf 1532079)) (node (lf 6510288977) (lf 139650459451446) (lf 6510288977) (lf 6510288977)) (node (lf 139104127525053) (lf 78074720927756) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204359) (lf 3227961) (lf 96766553096206) (lf 1204359)) (node (lf 1035920284480454790) (lf 1008908580038639674) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 918829986595848236) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1026932871938129996) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3178857) (lf 7305793440084505690132) (lf 11476885643)) (node (lf 62125695688749) (lf 117653784674309) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 8264952088618760306734) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 139654889177178) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704458261) (lf 136350046027781) (lf 91270202834976) (lf 5704458261)) (node (lf 1515577) (lf 112160789856300) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 918833286070501428) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1022420480512458788) (lf 2023543) (lf 2023543))) (node (node (lf 1279055281267048460) (lf 1035923580733145134) (lf 990895284463042616) (lf 1279055281267048460)) (node (lf 1450145) (lf 112160789921868) (lf 1450145) (lf 1450145)) (node (lf 843875) (lf 139652338729014) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 6493947545257412608012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3342661) (lf 990910674807488526) (lf 1351813)) (node (lf 12416524455) (lf 139650460082234) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 139650056749100) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 1144052857508429900) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 84672461881366) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 136347495645189) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353743) (lf 8264979110216524578862) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 1144052859253260390) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 711652314142883974) (lf 8925921324) (lf 108862389141536) (lf 711652314142883974)) (node (lf 16711622825) (lf 95668115505198) (lf 16711622825) (lf 16711622825)) (node (lf 66526426865689) (lf 1080962874132299828) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 1022420481854636088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829785) (lf 927840488210939956) (lf 114361826410556) (lf 10805829785)) (node (lf 55531042054213) (lf 1135020366399242318) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 8265060181606887161914) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211543) (lf 6936714439023520940044) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335889) (lf 3391829) (lf 6789122476433113088020) (lf 335889)) (node (lf 837765199679471754) (lf 963883579015348302) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301325) (lf 139650459451436) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 1035953265466703956) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 3473789) (lf 14765178902) (lf 2214731789)) (node (lf 33538930286629) (lf 1117018059967332357) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 139649654358062) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1130512367651176462) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 125353251864620) (lf 1044956070835716132) (lf 10805780631)) (node (lf 1548349) (lf 1008905283181477940) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 1144037462734798900) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121530463204868280) (lf 13959454800) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 1116991671687872517) (lf 8560226107782356140102) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117010365936238678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 139650459664442) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 990895281510252556) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 82472901722126) (lf 155655)) (node (lf 1368103) (lf 17046741046) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1117019162029260902) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 9298239979323086733370) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1138699) (lf 3514795) (lf 990888684977258516) (lf 1138699)) (node (lf 97318524510351) (lf 126450682986501) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 139653009899564) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 1144050659156230230) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422773267) (lf 113260301967438) (lf 990899680496353306) (lf 3422773267)) (node (lf 134702322458773) (lf 1135043454465704056) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486509076) (lf 139650056765492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 846761398985261082) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813717) (lf 837765197128482862) (lf 7969876242132420296752) (lf 2214813717)) (node (lf 2089135) (lf 927843788423544890) (lf 2089135) (lf 2089135)) (node (lf 1585320401054597152) (lf 139651667558454) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548160517701820) (lf 6789068428839538032652) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3391803) (lf 7305757407988951777294) (lf 1335435)) (node (lf 2751782949) (lf 1026922978682372154) (lf 2751782949) (lf 2751782949)) (node (lf 5302214667) (lf 139649654046764) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 8412724216084984234060) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167521805) (lf 3457387) (lf 107762072190996) (lf 5167521805)) (node (lf 11216124826914795094032) (lf 1117010364258517078) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 927837185984872494) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1144050659827318880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 138549069406332) (lf 7969822190140798730272) (lf 83572884127876)) (node (lf 66524279136297) (lf 10603937836) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068102) (lf 1144026467618357300) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 1022420480646676518) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829787) (lf 1135002772535476270) (lf 118759604551736) (lf 10805829787)) (node (lf 12416589985) (lf 1035940075085283404) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1035953265466703926) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 990876589812301836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3260743) (lf 5903633724897170210836) (lf 319495)) (node (lf 15637749925) (lf 112156226453509) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 6040240172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941675) (lf 1144037464479629390) (lf 1941675) (lf 1941675))) (node (node (lf 113810124955787) (lf 3375481) (lf 87970996813846) (lf 113810124955787)) (node (lf 3959840803) (lf 17046388743) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579145) (lf 1144016571610906670) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 1022399588180606988) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 102263641554988) (lf 127554087092256) (lf 1253401)) (node (lf 32439015923739) (lf 1035923582410866734) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584074776) (lf 8855401024664405458996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543862660726840) (lf 16845832248) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813471) (lf 963869282075574277) (lf 14765490236) (lf 15100813471)) (node (lf 97926681115941660810297348) (lf 123155906297940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1144026468021010490) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 990883186882166796) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1106053) (lf 3539285) (lf 7969714097152671875092) (lf 1106053)) (node (lf 33538393350157) (lf 1117005966212005966) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629901) (lf 1008918473160097836) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 139653412601940) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 9060057093) (lf 7969714100451206758426) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1135032459483644004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 139649654407214) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 1022407285298987028) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 131948911886341) (lf 101166210285606) (lf 12416393365)) (node (lf 4094124077) (lf 1135006072748081204) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218701) (lf 1144039661758087220) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007675) (lf 15235481688) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 139650056749061) (lf 127556637229126) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 125354929586266) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 9298122885732774887482) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 990899679556829196) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 7674566188674247294990) (lf 548875)) (node (lf 56628540203047) (lf 918836587491065914) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 1135039058096914544) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 8412643151291691417676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885902347) (lf 3457381) (lf 7969822183543728963604) (lf 2885902347)) (node (lf 131403519221903) (lf 131950321729620) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656582) (lf 139653412601900) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114734831) (lf 139653009899610) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 10604306522) (lf 990906277566218266) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 139654620831864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401623) (lf 837768492777685044) (lf 5973401623) (lf 5973401623)) (node (lf 7852564533) (lf 1022413883174158368) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093861909) (lf 95666437783598) (lf 7674737344151785357360) (lf 4093861909)) (node (lf 17114292383) (lf 1008908581716361274) (lf 17114292383) (lf 17114292383)) (node (lf 123709622460577) (lf 139651801792566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 7969660049559096819724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3522875) (lf 7305793436785970806798) (lf 1597603)) (node (lf 3288670245) (lf 1116994970222804997) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 927840484519739436) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 8486529206778466173004) (lf 893027) (lf 893027))) (node (node (lf 79174300680324) (lf 3375473) (lf 8560262109091584475156) (lf 79174300680324)) (node (lf 11879702673) (lf 139652339130454) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 1080959575597170734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 9298240002412830916708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 17046945927) (lf 7969840204539308245024) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 136350046027820) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108004270018969750) (lf 8486430114392524308532) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130791) (lf 11140882470) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421577519247) (lf 98964972421172) (lf 8560172059089269456956) (lf 87421577519247)) (node (lf 13356277955) (lf 139651668230220) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1135033558256894006) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 6789122472035066576908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3457357) (lf 82473304375316) (lf 1368199)) (node (lf 1400875) (lf 1080976068271767557) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 102260219002924) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 1144050658619359310) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7305757412386998288406) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 1117015860944044039) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 9150503890549486485550) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 972854491970469900) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 5637505029) (lf 96768029491236) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 139649654964270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 1026919677798596660) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 12617277500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 1008905279020367877) (lf 108864805060676) (lf 1335331)) (node (lf 8412634141899923931268) (lf 136350046027860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 8855364999165921312826) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522845) (lf 8560081960708442816524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646727) (lf 3227993) (lf 6936714443421567451156) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 139651802259534) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 113255335444524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 1026938369496268886) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 95668115906606) (lf 90170288537626) (lf 11879456911)) (node (lf 93091568025198314593222676) (lf 139653278654564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134467) (lf 9298194936729743179822) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1022420479438716948) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 136348502523948) (lf 103365233573926) (lf 14564139161)) (node (lf 68723570810925) (lf 113260301500470) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 9298239976024551850036) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 2056412) (lf 2072701) (lf 2072701))) (node (node (lf 55528357437477) (lf 102263507337270) (lf 1044956074325377112) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 138549069316186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1116994970223067194) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 108861046964236) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 90169483231246) (lf 1204357)) (node (lf 127005338443943) (lf 963872580610506757) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 139654889455740) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 112156226519116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3408231) (lf 7674692292762348781588) (lf 13624254603)) (node (lf 11745419407) (lf 17046339589) (lf 11745419407) (lf 11745419407)) (node (lf 1071971074416623758) (lf 810743594062610478) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 139653278367834) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 126454441230341) (lf 127553684439066) (lf 12013756563)) (node (lf 31339772796951) (lf 95668115193900) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511405016791359471638) (lf 9297996781644673400884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 16845635616) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093911053) (lf 963865986829303854) (lf 118759067680816) (lf 4093911053)) (node (lf 1548465) (lf 1116994972773449786) (lf 1548465) (lf 1548465)) (node (lf 123709823778976) (lf 17046339638) (lf 123709823778976) (lf 123709823778976)) (node (lf 3514795) (lf 5903633720499123699724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3195205) (lf 990900779202691086) (lf 303109)) (node (lf 7046832169) (lf 1135009369739460666) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 1035926877187244076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811083) (lf 9298194953222417596492) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3482023) (lf 127553281785876) (lf 1171471)) (node (lf 16174686353) (lf 126450683035653) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 7600896323561772761134) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 1144052859119042660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238889312262) (lf 98959536521221) (lf 7305793446681575456800) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 95668115259438) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 963869282075836468) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 1130512369932877872) (lf 16577781975) (lf 16577781975))) (node (node (lf 720663361889681550) (lf 837768495797583924) (lf 990900782289698876) (lf 720663361889681550)) (node (lf 14161600707) (lf 1008919576832639054) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 139654620708918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 7969714092754625363980) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335879) (lf 3244369) (lf 7969687075554907602964) (lf 335879)) (node (lf 11745452195) (lf 139651667558405) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 1026922976333217836) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 125351037190228) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 3375485) (lf 103364159832086) (lf 1140973581)) (node (lf 837768498751226002) (lf 1035953267547095140) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 9150512897748741242926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 1022407284896333838) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 6040158213) (lf 7969840206738331500580) (lf 3825475609)) (node (lf 103916399648923) (lf 927840489888661556) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930329) (lf 1135006070466101300) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933496) (lf 13154345028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2886000675) (lf 1026919677798285319) (lf 8560262135479863541828) (lf 2886000675)) (node (lf 1630279) (lf 1008923974879150166) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1008908577555513402) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522851) (lf 990893082486964236) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1646725) (lf 3391835) (lf 990882087907393556) (lf 1646725)) (node (lf 1433647) (lf 6040485893) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 126450682986540) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 1135024762163773526) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 10603642885) (lf 96767358402586) (lf 14026940557)) (node (lf 103915996995749) (lf 1135033558256893957) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1144052855495163950) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1022408384944848918) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 17046011911) (lf 118758396592166) (lf 6107389979)) (node (lf 16980091067) (lf 123155906297910) (lf 16980091067) (lf 16980091067)) (node (lf 6510305359) (lf 918836583665713206) (lf 6510305359) (lf 6510305359)) (node (lf 1711436586065690684) (lf 6493893502061884063756) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274378863047984037892) (lf 5637586949) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 1080987066475348064) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 8855446063959214129210) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 1044956069225103372) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 81373390077966) (lf 155653)) (node (lf 8412526037914533249156) (lf 136348368306230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1117018062517633124) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 9298185936127558189114) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1646745) (lf 3318163) (lf 990883187419037716) (lf 1646745)) (node (lf 11142328842320922066958) (lf 125351037140997) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 43435743043599) (lf 136347495645228) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 1144040763551432790) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 102265185689658) (lf 990895282449776666) (lf 1204243)) (node (lf 134702591025317) (lf 139654083772421) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623764) (lf 98962086740020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 10067140630) (lf 8121131109) (lf 8121131109))) (node (node (lf 102265185853586) (lf 95666437537838) (lf 990895283926171696) (lf 102265185853586)) (node (lf 1532063) (lf 138549069316150) (lf 1532063) (lf 1532063)) (node (lf 6510288929) (lf 927853678659469366) (lf 6510288929) (lf 6510288929)) (node (lf 1139548161054703836) (lf 5682263784414951669772) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335431) (lf 3277113) (lf 7305739393590442262542) (lf 1335431)) (node (lf 1035923583082487942) (lf 1008908577555300359) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 95663149137964) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 1080976068271882316) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3228009) (lf 7969876226739257507860) (lf 13624369291)) (node (lf 62125695688745) (lf 117656670388310) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 8412526041208705155118) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1144039664710877280) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 136350046150776) (lf 7674638256163890004000) (lf 5704687637)) (node (lf 31339772813353) (lf 113260301500460) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 8265060178308352278580) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 1130506871569350692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279055281669701644) (lf 1080959577006932014) (lf 103366441533496) (lf 1279055281669701644)) (node (lf 12685090993) (lf 963882481047224396) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 125351037190198) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 6789095450437302304780) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3162439) (lf 118756785979406) (lf 1613957)) (node (lf 15637749927) (lf 112155823800325) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 102258474139692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941731) (lf 139651801841742) (lf 1941731) (lf 1941731))) (node (node (lf 96217938927759) (lf 3473779) (lf 6789122477532624715798) (lf 96217938927759)) (node (lf 3959873587) (lf 136348368306266) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573265) (lf 8412553062806469427246) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 1144050660901060720) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7895918115861830975622) (lf 9060139052) (lf 114359947362336) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 963865988372807726) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 139650057011252) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 1130512370469748792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123705863954585) (lf 98961684070405) (lf 990910677894496316) (lf 123705863954585)) (node (lf 55531042086981) (lf 139651802447950) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 8412634134196832010298) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 90169349013516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598033) (lf 3424597) (lf 6936696429023057936404) (lf 598033)) (node (lf 26941055131685) (lf 1026933973664432206) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 927853678659469356) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 1080989262411497556) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 3506557) (lf 127553416003606) (lf 3288473613)) (node (lf 33538930286613) (lf 1117018060839911524) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 9298122879135705120814) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 15234875406) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 126450682658821) (lf 14765293604) (lf 12416393367)) (node (lf 33539064504365) (lf 1026919681690992692) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 8486529193584326639668) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056315) (lf 15235416144) (lf 2056315) (lf 2056315))) (node (node (lf 11476983971) (lf 1116991672560844852) (lf 114362497499206) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1135024764445753430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 963872580879171642) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326245) (lf 8560136003903971360780) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548871) (lf 3162419) (lf 990876589946519566) (lf 548871)) (node (lf 56628003282983) (lf 17046093831) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 1135033560538775654) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 1144046259230605370) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1006739467) (lf 3375461) (lf 8560081965106489327636) (lf 1006739467)) (node (lf 11879702695) (lf 126452763508820) (lf 11879702695) (lf 11879702695)) (node (lf 131405666967751) (lf 1035953265466703916) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 1144052858179518550) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 117658348077061) (lf 107762474844186) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 139654620708869) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 7527109350565335220276) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1022420479841370138) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214813709) (lf 918829990421299246) (lf 990899681972748336) (lf 2214813709)) (node (lf 2089119) (lf 102265185271866) (lf 2089119) (lf 2089119)) (node (lf 123709890961617) (lf 113255335444534) (lf 123709890961617) (lf 123709890961617)) (node (lf 9335178535360133824700) (lf 6936642381429482881036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7674692289463813898254) (lf 1597579)) (node (lf 3288670247) (lf 1035930177802911802) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 98959670804524) (lf 6107521091) (lf 6107521091)) (node (lf 9150634525732254580904) (lf 8486511192379956658252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167751181) (lf 3506539) (lf 7674737328758622568468) (lf 5167751181)) (node (lf 11216124826914660876304) (lf 1117010363385823239) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 95663551856686) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1144052858850607200) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 17046945797) (lf 990893083829141536) (lf 810731505810817156)) (node (lf 66524279136281) (lf 123155906297900) (lf 66524279136281) (lf 66524279136281)) (node (lf 972895731106496662) (lf 927840484922605620) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 1022425978204897318) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521357582479) (lf 139649654046725) (lf 1044956072177893432) (lf 88521357582479)) (node (lf 103366442483872) (lf 1080976071359070284) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 1080989262411497526) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 8559982881516640485388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3342663) (lf 6789077440436839301140) (lf 581639)) (node (lf 12416589993) (lf 112159112249420) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 17046093868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958115) (lf 1144039663502917710) (lf 1958115) (lf 1958115))) (node (node (lf 113811198828687) (lf 3408249) (lf 6936714444521079078934) (lf 113811198828687)) (node (lf 3959840787) (lf 17046757466) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353741) (lf 7600977388355065577518) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 1022405085738827788) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 112155286667269) (lf 6936723459416915230756) (lf 1677910037)) (node (lf 11585104750433446281258) (lf 1080959578684653614) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 103972048137830297449857048) (lf 9298122882434240004148) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496542763149099064) (lf 1022425979681292348) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813465) (lf 963869285229969460) (lf 127555966140476) (lf 15100813465)) (node (lf 97926681115943860034904068) (lf 125354929586260) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 927843783457488954) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 91268860657676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187975) (lf 3424599) (lf 990879888884105236) (lf 1187975)) (node (lf 33538124849165) (lf 139651801792517) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1035940071326973996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 139654083772500) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 8926167047) (lf 990879889286758426) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 139653278367749) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1144037462332145710) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1022408384810631188) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 131950321729580) (lf 7231970444888118886438) (lf 14563877013)) (node (lf 68723570860077) (lf 139650057617460) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 8855473082258443518004) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 16846094424) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 139650057412660) (lf 118761215164496) (lf 1351717)) (node (lf 127008023044291) (lf 126454441230426) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 1144031965579231290) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 8560172032700990390284) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 7969714093854136991758) (lf 286739)) (node (lf 88858040197222780681601030) (lf 927843783054671877) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 139654084149360) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 8486430127586663841868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3506533) (lf 990893083023835156) (lf 9597722763)) (node (lf 11745452199) (lf 136347495596037) (lf 11745452199) (lf 11745452199)) (node (lf 936862535504150670) (lf 139654083772460) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 1035953265466703962) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 125354929586181) (lf 114359544709146) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 139654889177093) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8264979113515059462196) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1022418281220735008) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093861901) (lf 95666572001326) (lf 108863462883376) (lf 4093861901)) (node (lf 17114194079) (lf 1026922980225876026) (lf 17114194079) (lf 17114194079)) (node (lf 123709823844560) (lf 6040485942) (lf 123709823844560) (lf 123709823844560)) (node (lf 3416479) (lf 990873291277369356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7674728318260832927758) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1116994971095728186) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 98961684070444) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 9150611993433217990732) (lf 893003) (lf 893003))) (node (node (lf 918813498284261508) (lf 3408241) (lf 118757188632596) (lf 918813498284261508)) (node (lf 16174686383) (lf 123151745499141) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 1135002771930923054) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 1144046262049177700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632912558071889926) (lf 95660598984709) (lf 990895282852429856) (lf 10256632912558071889926)) (node (lf 11511308765289750265880) (lf 138549069316140) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108003719927611542) (lf 8855364995867386429492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130775) (lf 15235072038) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671579287) (lf 98965106638900) (lf 107764756545596) (lf 10671579287)) (node (lf 13624713411) (lf 113260301549646) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 139653412601910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 6936696424625011425292) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3490125) (lf 5903651739295679725588) (lf 1630343)) (node (lf 3154485291) (lf 1080976069681348684) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 963872580610506796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1144052857642647630) (lf 1859787) (lf 1859787))) (node (node (lf 7600842271574581174406) (lf 3539321) (lf 7674692293861860409366) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 139653010202720) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 1144026467215704110) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 138003474382860) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 8926167084) (lf 6936804524210208047140) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 98966650142772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762043081) (lf 1035926877187555380) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 15235252284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2617548835) (lf 1008905281503756340) (lf 990906280384790596) (lf 2617548835)) (node (lf 1026930679425286276) (lf 138549069316180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1144027567532654650) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 96766418878476) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3277145) (lf 7231862348601457147924) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 117653516222469) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 139651801792556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1035945568885227606) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 95668115922990) (lf 6789149501329412243482) (lf 14026940559)) (node (lf 103916265447603) (lf 1080990363332509798) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1144040760867078190) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 15234924564) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 138547391594540) (lf 8560172046994641551398) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 10603888694) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 1144046258827952180) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065756268) (lf 15571116136) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528894308389) (lf 102263641554998) (lf 14765719640) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 17046945882) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 1135009369000984634) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 114358605185036) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7305658328797149446158) (lf 1335429)) (node (lf 127005338427555) (lf 963872580610506759) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 810743593928343596) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 139651667624012) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 3424615) (lf 990895282047123476) (lf 10403045515)) (node (lf 16040452263) (lf 17046741076) (lf 16040452263) (lf 16040452263)) (node (lf 1071970524325265550) (lf 6862999539014284247086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 139653412601946) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 126454441500774) (lf 6936714450018637217824) (lf 14161240211)) (node (lf 31339772698647) (lf 98966650126380) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1144016572013559860) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 1022408385884373028) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093812749) (lf 95666437832750) (lf 1044956071641022512) (lf 4093812749)) (node (lf 1548449) (lf 1135009371282964538) (lf 1548449) (lf 1548449)) (node (lf 123709555343520) (lf 117653784674358) (lf 123709555343520) (lf 123709555343520)) (node (lf 3547567) (lf 990874390789013516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3227973) (lf 108861181181966) (lf 565253)) (node (lf 7046897705) (lf 139650459451397) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1080962874132037676) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 1144040762880344140) (lf 811051) (lf 811051))) (node (node (lf 43433863553039) (lf 3539313) (lf 5903651740395191353366) (lf 43433863553039)) (node (lf 1080961229026295952) (lf 126452897726554) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595533) (lf 837765193840148526) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 9298240003512342544486) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118207768879251) (lf 98964972404780) (lf 7674728328156437577760) (lf 118207768879251)) (node (lf 16711622837) (lf 837765198806204462) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 98962086985780) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 15235153968) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 918833285130780677) (lf 108864268189756) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1035941174596911182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 139654889177142) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 990879888347234316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598023) (lf 3260753) (lf 990876590349172756) (lf 598023)) (node (lf 12550791339) (lf 139651668025420) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 1080966172666970156) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 136347495645268) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 3391869) (lf 7674737329858134196246) (lf 2214731791)) (node (lf 1482805) (lf 1080989262411497477) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 1144027566727348270) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 1022408384407977998) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 8926216236) (lf 990895283120865316) (lf 5972959257)) (node (lf 103916399583387) (lf 98966650388532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454570696) (lf 139650057060404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521802424) (lf 16845930564) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87650737709102135901454371) (lf 1035926877187244037) (lf 14765555780) (lf 87650737709102135901454371)) (node (lf 56630151028807) (lf 1026938373388664918) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1026922976333430842) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 101164465455116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253521) (lf 3440987) (lf 90169885884436) (lf 1253521)) (node (lf 26941189349415) (lf 8926216276) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 136347495596076) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 139652338761814) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 10604290102) (lf 6936804518712649908250) (lf 11879587985)) (node (lf 99517816152213) (lf 1135033558861054054) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 837768490630168628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 1130494776001740822) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 17046757420) (lf 14765309990) (lf 102815008776339)) (node (lf 139100906021045) (lf 125354929586230) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510272591) (lf 102260219002934) (lf 6510272591) (lf 6510272591)) (node (lf 14020088513050675347516) (lf 7674485122781442850828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 9060433974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1117015863494377568) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 9298167921729048674362) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408175) (lf 14765096972) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 6124994650483552600078) (lf 548869)) (node (lf 1026919682161262724) (lf 138547391594550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1135032461027147876) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1144039662160740410) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646761) (lf 3440993) (lf 91269397528596) (lf 1646761)) (node (lf 97318524510375) (lf 125353251864660) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302181903) (lf 17046388780) (lf 5302181903) (lf 5302181903)) (node (lf 7584211023) (lf 9298239994716249522262) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 112160790323276) (lf 8560136011600552755226) (lf 1543675923)) (node (lf 134702591025301) (lf 139654083944560) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 1008905279020384308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 16845553686) (lf 8121131093) (lf 8121131093))) (node (node (lf 102265185853578) (lf 95666571755566) (lf 8560136023695180660784) (lf 102265185853578)) (node (lf 2089147) (lf 17046945846) (lf 2089147) (lf 2089147)) (node (lf 6510223393) (lf 112156226453558) (lf 6510223393) (lf 6510223393)) (node (lf 1139548161054703804) (lf 5903624713299868942348) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597575) (lf 3309881) (lf 7674674275065304383502) (lf 1597575)) (node (lf 1035923583015338118) (lf 1026922976333217797) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 95663551791148) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 1117004865827717196) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3359083) (lf 990899680093700116) (lf 1155085)) (node (lf 62125695688721) (lf 1026938369496236039) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412305) (lf 8486313017503677579310) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 1144040764222521440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840614172431630340) (lf 138549069316101) (lf 990888685782564896) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 10603888684) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 8486421107193269551156) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 15235055652) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521357615255) (lf 1116988374025961518) (lf 7674737348549831868472) (lf 88521357615255)) (node (lf 12685090977) (lf 112160789971020) (lf 12685090977) (lf 12685090977)) (node (lf 811043) (lf 17046388790) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 6936669403027247153164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3211591) (lf 14765113358) (lf 122887)) (node (lf 11879653541) (lf 112159112200268) (lf 11879653541) (lf 11879653541)) (node (lf 12248998395249496195084) (lf 112155286749228) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056429) (lf 1144031966921408590) (lf 2056429) (lf 2056429))) (node (node (lf 113810124972175) (lf 3506547) (lf 7674566193072293806102) (lf 113810124972175)) (node (lf 3691405347) (lf 17046388741) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595473) (lf 8855274920576303972398) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 1144052859924349040) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 102258474057733) (lf 118757993938976) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 95668115554350) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103971162662587912732344344) (lf 8412679166894570913844) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466033208) (lf 12348842040) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805829777) (lf 98964972666932) (lf 118759872987196) (lf 10805829777)) (node (lf 97926090784102505085681668) (lf 117658348077140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 8855355991966666555450) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 6494001588452941152268) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3473749) (lf 7231844334202947633172) (lf 598057)) (node (lf 33538393350181) (lf 1035941172919189582) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 112155823800364) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1135032458745249876) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 3539325) (lf 6789122479731647971354) (lf 5435957261)) (node (lf 31339638464533) (lf 1117018059967332359) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 1144031964773924910) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 16845488142) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 126452763508780) (lf 96768163708966) (lf 14563877015)) (node (lf 4094124085) (lf 1080962877219536948) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454455960) (lf 8855464075059188760628) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1024123) (lf 16846028880) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 1116991671687872519) (lf 118760544075846) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 139652339318870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 8412679170193105797178) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 103363488743436) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 84671925010446) (lf 155659)) (node (lf 56628540153895) (lf 17046757430) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 139653413060710) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 1144050657277182010) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812045835) (lf 3391845) (lf 96766955749396) (lf 1812045835)) (node (lf 131403519221927) (lf 126452897726548) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1135032458745249836) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1026943867054456922) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 117658348077063) (lf 7674737332057157451802) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 139654620815480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 7600896326860307644468) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 10335576090) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093911067) (lf 927837189810274350) (lf 8560172052492199690288) (lf 4093911067)) (node (lf 12550791327) (lf 963872585442574394) (lf 12550791327) (lf 12550791327)) (node (lf 123709890961569) (lf 1026933971449659446) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204511772910) (lf 7231790286609372577804) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335443) (lf 3473723) (lf 990895281644470286) (lf 1335443)) (node (lf 3825541159) (lf 1080966172666970117) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 837768490630152236) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579047833768) (lf 8855446073854818779212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 108861583835156) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 139652338728965) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192721) (lf 1008901980485500974) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992432) (lf 9298194966416557129828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 17046945925) (lf 101165807632416) (lf 98966046916740)) (node (lf 66524279119913) (lf 125354929586220) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068054) (lf 8265069185507607035956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829783) (lf 139649654759470) (lf 14765457464) (lf 10805829783)) (node (lf 1597507) (lf 1117004868378099788) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1135032458745249846) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 84671790792716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3375437) (lf 7305586274501646270484) (lf 1171591)) (node (lf 15637815465) (lf 1008918473160097797) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531337228) (lf 918836583665713196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056431) (lf 1144040763014561870) (lf 2056431) (lf 2056431))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 96767089967126) (lf 6420178585566483398790)) (node (lf 92484965266054652776169490) (lf 1026943867054456837) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085556881) (lf 918829987535618094) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 1022407284762116108) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 112159112134700) (lf 91270471270436) (lf 2214797335)) (node (lf 11585104750433446281242) (lf 1116988375703683118) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709622509769) (lf 1144031965176578100) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456473) (lf 138003474776124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 98962086723589) (lf 7674737355146901635140) (lf 15100813457)) (node (lf 125907840344261) (lf 126454441230420) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 7896134307331279798330) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 7231916387398939181068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1253511) (lf 3178841) (lf 8560009907512451268628) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 139651802243150) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 1117004865827602476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 139654620708948) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 17046757381) (lf 87971265249306) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 139653278638180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586627) (lf 9298185929530488422446) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1022418280415428628) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 136347495268357) (lf 7674692302657953431590) (lf 12416458905)) (node (lf 8389107771) (lf 102265185058870) (lf 8389107771) (lf 8389107771)) (node (lf 15034196172) (lf 9298194940028278063156) (lf 15034196172) (lf 15034196172)) (node (lf 2089211) (lf 1802339) (lf 2089211) (lf 2089211))) (node (node (lf 55528894275619) (lf 139650056749063) (lf 14765654096) (lf 55528894275619)) (node (lf 127008023109831) (lf 131951999451226) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 1026922976333479994) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375405) (lf 107761535320076) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 990879888481452046) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 102260219002885) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 1135043456143425656) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 8855365009061525962828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3539301) (lf 101165002326036) (lf 10403029131)) (node (lf 96218744414351) (lf 136348368306260) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 139654620708908) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 1080989262411497562) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 125354929856612) (lf 118757591285786) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 139654889250940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 8412553066105004310580) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 1022420480244023328) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214764557) (lf 963865983540641797) (lf 990906279042613296) (lf 2214764557)) (node (lf 139650460401822) (lf 1035930179480633402) (lf 139650460401822) (lf 139650460401822)) (node (lf 1013430876934635680) (lf 123151745450038) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3449251) (lf 8559955859918876213260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3547567) (lf 8560172033800502018062) (lf 106501)) (node (lf 7046766629) (lf 1116994971229945914) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 98962086723628) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 1144039663368699980) (lf 892971) (lf 892971))) (node (node (lf 112159649513604) (lf 3441009) (lf 1044956069761974292) (lf 112159649513604)) (node (lf 132503030849681) (lf 125351037190149) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461164236816) (lf 139649654112302) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 9298276031209849946212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 95666437472300) (lf 8560136014899087638560) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 17046945836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 9150512901047276126260) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 16845684774) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579279) (lf 837768490630152197) (lf 7674737350748855124028) (lf 10671579279)) (node (lf 14161584323) (lf 963883580558852174) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 1135039055815114806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 7231844329804901122060) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3178833) (lf 6789095454835348815892) (lf 139271)) (node (lf 3959791659) (lf 1117004865827602437) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 102260621656108) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 1080981565829988436) (lf 1859755) (lf 1859755))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7969840199041750106134) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 139653010219104) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 927837186387722286) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 16845471756) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 9060384812) (lf 990893084097576996) (lf 3825410069)) (node (lf 12685107379) (lf 837768497341087796) (lf 12685107379) (lf 12685107379)) (node (lf 136903762043033) (lf 1080962874132348980) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 16845865020) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2885984291) (lf 1026919677798285317) (lf 8560226106682844512324) (lf 2885984291)) (node (lf 1026932878448541828) (lf 17046945876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 963872580610719802) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 6936804511016068513804) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253509) (lf 3342681) (lf 7305649324896429572116) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 117656670355540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 117653516222508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 1080981565830021206) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 98966650126341) (lf 990883187821690906) (lf 10805715085)) (node (lf 101716973740197) (lf 1117019160351539302) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661905731730) (lf 1144046258425298990) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056371) (lf 16845537300) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 17046011909) (lf 108862791794726) (lf 1269787)) (node (lf 8389107757) (lf 117658348077110) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295948) (lf 1144050656874528820) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 16846225512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894341157) (lf 112159112134710) (lf 127557845188696) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 1026943870946803808) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 139650459713594) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506477) (lf 990910674673270796) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 91268994875406) (lf 1597573)) (node (lf 783718705347707014) (lf 102260621656069) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 95661135872044) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 1144031966787190860) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3457383) (lf 8560136008302017871892) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 17046339591) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 7600869301964008489006) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 139654083772506) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 131951999451141) (lf 6789149504627947126816) (lf 1220629)) (node (lf 11437512781245968695334) (lf 10603642924) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 119311441748119) (lf 7600977391653600460852) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 1022413883442593828) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279055281669750804) (lf 95666572050478) (lf 14765391920) (lf 1279055281669750804)) (node (lf 1515697) (lf 139650460270650) (lf 1515697) (lf 1515697)) (node (lf 1013430876934635680) (lf 1080981565829988406) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 82472767504396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3260741) (lf 990906276760911886) (lf 1155205)) (node (lf 11342766245) (lf 139650460065850) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 1116991671687872556) (lf 44535388921869) (lf 44535388921869)) (node (lf 614443) (lf 1144046260438564940) (lf 614443) (lf 614443))) (node (node (lf 9961448974183116652550) (lf 3359091) (lf 7305604289999667413014) (lf 9961448974183116652550)) (node (lf 1466419) (lf 131948912263173) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 7896044228741662457902) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587536) (lf 1144046262183395430) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171548823) (lf 98965106622508) (lf 107762877497376) (lf 118208171548823)) (node (lf 136901614280873) (lf 918829992099020846) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 1026919677798547508) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440164409) (lf 16845766704) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6509830161) (lf 918833288956182580) (lf 7969930291925018607676) (lf 6509830161)) (node (lf 1613893) (lf 1080977170870698062) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 918836584202731578) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 8560009903114404757516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3342673) (lf 8559982885914686996500) (lf 139269)) (node (lf 12550758563) (lf 113255335444485) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1116994970222805036) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 17046388820) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 3416479) (lf 990900779739562006) (lf 3288473615)) (node (lf 31339638579237) (lf 1080989263820882020) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 1026916379263664174) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 1130494775464869902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 123151745122309) (lf 103365099356196) (lf 5973155865)) (node (lf 12550758555) (lf 963869286907691060) (lf 12550758555) (lf 12550758555)) (node (lf 1008925627905540248) (lf 8412724202890844700724) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9187586568371679461560) (lf 15235334214) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 1035926879268028468) (lf 127556503011396) (lf 11208532131)) (node (lf 56630687948871) (lf 1035945572643422294) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1080966172667183162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 7231970430594467725324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384593) (lf 3473755) (lf 6789149498030877360148) (lf 1384593)) (node (lf 26941189316623) (lf 123151745449989) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 17046339628) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 1144037465016500310) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 10603642887) (lf 990893083426488346) (lf 14027071633)) (node (lf 103916265447589) (lf 139653412855910) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 918833285130797108) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 1130500273559961622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776331) (lf 810743593928343557) (lf 990893084902883376) (lf 102815008776331)) (node (lf 16980091061) (lf 126454441230390) (lf 16980091061) (lf 16980091061)) (node (lf 6107619407) (lf 102260621656118) (lf 6107619407) (lf 6107619407)) (node (lf 1711436585663037500) (lf 7969633027961332547596) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 125906229469349) (lf 125353251864630) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1135030262003892320) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 1144037463137452090) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440943) (lf 127552744914956) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3260721) (lf 7305586271203111387150) (lf 90119)) (node (lf 1026919682362613892) (lf 17046093829) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 139653278842980) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 1144040761672384570) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 6936768486617095995412) (lf 7379454317793767374980)) (node (lf 11879702699) (lf 125351037140999) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 1135030259721961516) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 1144046261109653590) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 113260301500421) (lf 103364428267546) (lf 1812127763)) (node (lf 103915996881045) (lf 139654083960944) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 1035926877187260468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 1022407285701640218) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 837765192095219717) (lf 103365904662576) (lf 102264984453258)) (node (lf 1433759) (lf 918836589168787514) (lf 1433759) (lf 1433759)) (node (lf 53332287299617) (lf 1008918473160097846) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054572732) (lf 6051198665889813790732) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204363) (lf 3359035) (lf 101164599672846) (lf 1204363)) (node (lf 1384489) (lf 1026922978548154426) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1116988373152940076) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063144) (lf 139651667673164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 3391851) (lf 8560172037099036901396) (lf 5167489035)) (node (lf 11215841098488869093392) (lf 1080981567239487574) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 1144013273075974190) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 1144046261780742240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 138549069389948) (lf 96767761055776) (lf 810731505810817156)) (node (lf 66524279136309) (lf 117658348077100) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 9150503893848021368884) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 16845668388) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521357615247) (lf 1116988374160179246) (lf 114361557975096) (lf 88521357615247)) (node (lf 12685025441) (lf 1008918477321011276) (lf 12685025441) (lf 12685025441)) (node (lf 1876195) (lf 139653009899574) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3227975) (lf 127552879132686) (lf 188423)) (node (lf 12416524453) (lf 963882479369502796) (lf 12416524453) (lf 12416524453)) (node (lf 100344827885064449117683724) (lf 5637586988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 139651801890894) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 3252619) (lf 990879889018322966) (lf 113811198713999)) (node (lf 3691405331) (lf 17046741082) (lf 3691405331) (lf 3691405331)) (node (lf 123709085556937) (lf 9297996778346138517550) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085497268139327664) (lf 1144052860461219960) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963857191877664902) (lf 102263507337260) (lf 14765260832) (lf 963857191877664902)) (node (lf 1531963) (lf 1008901984646594606) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 8486466143189543338036) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643491687329514818043960) (lf 15235219512) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954577) (lf 98961684070407) (lf 1044956072446328892) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 10603937876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 9150503897146556252218) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293463) (lf 6936723446222775697420) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 7674566191972782178324) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1080977169327194190) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 112156226453548) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 139653278367828) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 3383707) (lf 6936696432321592819738) (lf 3288604689)) (node (lf 33538661720085) (lf 1135032459349426276) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933443) (lf 1026916379263713326) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 1022401787740766228) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 126452897726508) (lf 6936804525309719674918) (lf 10805780629)) (node (lf 68723570860085) (lf 1116991674238566452) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 9298185932829023305780) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007707) (lf 14496325720) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 1135006071070359604) (lf 14765572166) (lf 12013887651)) (node (lf 127008023060679) (lf 123155906297946) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 8855401027962940342330) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 7674728317161321299980) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 6493974567954688507918) (lf 286731)) (node (lf 56628540137507) (lf 918836583665713157) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 1117024659587399792) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 1144052856300470330) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3424613) (lf 6936804515414115024916) (lf 1812062219)) (node (lf 11879702671) (lf 131948912214021) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967695) (lf 139653278367788) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 1080987063388209242) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 117658348478550) (lf 990900780007997466) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 139654620708871) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401671) (lf 837768492375031860) (lf 5973401671) (lf 5973401671)) (node (lf 7852564565) (lf 1022407286104293408) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111373) (lf 95663149137925) (lf 107763951239216) (lf 1812111373)) (node (lf 17114292399) (lf 102265185321018) (lf 17114292399) (lf 17114292399)) (node (lf 123709890896033) (lf 1035941170838618166) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3506491) (lf 103363622961166) (lf 1597587)) (node (lf 7046766631) (lf 1080966174076698682) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 918833285130780716) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 1144037464345411660) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112709673787531) (lf 3285391) (lf 114359142055956) (lf 112709673787531)) (node (lf 132503030849705) (lf 139652338728967) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553310987325458780586000) (lf 1026916379263418414) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 1144040764490956900) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966248267908) (lf 17046945799) (lf 7231970441589584003104) (lf 98966248267908)) (node (lf 11511025036863824265240) (lf 131951999451180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 8412643138097551884340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 1022435873809694758) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829775) (lf 139649654775854) (lf 7674728343549600366652) (lf 10805829775)) (node (lf 4765294659) (lf 1135019266887614540) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 139653278367798) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 6493974566855176880140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3440973) (lf 990874391325884436) (lf 1237127)) (node (lf 15637881001) (lf 1026932871938015237) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 927843783054671916) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 1144046260572782670) (lf 1958091) (lf 1958091))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 101165136543766) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 1026943867054456839) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 8265060175009817395246) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 1022418279878557708) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 113254932512773) (lf 990888686051000356) (lf 3825410071)) (node (lf 11585104750433446215706) (lf 1135002774213197870) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136904298930391) (lf 1008905279020679220) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 1044959920737026108) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1008894837821472912) (lf 98964972716084) (lf 990900782826569796) (lf 1008894837821472912)) (node (lf 918844288368394372) (lf 131951999451220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 8412643141396086767674) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 990888684440387596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384583) (lf 3211609) (lf 87970862596116) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 139651801792519) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 139651667558444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 139654889177172) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 10604306476) (lf 6936714446720102334490) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 139653278367751) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 1144039661355434030) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 846758100450377748) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 136348368306220) (lf 990895283255083046) (lf 14563942553)) (node (lf 4094074925) (lf 112160789856310) (lf 4094074925) (lf 4094074925)) (node (lf 16913268957) (lf 1144040761269731380) (lf 16913268957) (lf 16913268957)) (node (lf 2056379) (lf 1859804) (lf 2056379) (lf 2056379))) (node (node (lf 29140078370853) (lf 102258474139653) (lf 127557308317776) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 136350046027866) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 1080966172667232314) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391789) (lf 990900779068473356) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 87970459942926) (lf 1138821)) (node (lf 127004935774371) (lf 102263507550266) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 139654621020280) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 1144027568740614220) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3359079) (lf 7231970434992514236436) (lf 11476770955)) (node (lf 11745452175) (lf 136347495596039) (lf 11745452175) (lf 11745452175)) (node (lf 1071971074416656526) (lf 139654889177132) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114718439) (lf 1117018059967332442) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 125354929872996) (lf 14765211674) (lf 14161207443)) (node (lf 31339772796967) (lf 139654889267324) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839052823) (lf 8855274923874838855732) (lf 5839052823) (lf 5839052823)) (node (lf 16712114405) (lf 15235022880) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093911061) (lf 963865986695086126) (lf 114361021104176) (lf 4093911061)) (node (lf 1548473) (lf 1080966175754420282) (lf 1548473) (lf 1548473)) (node (lf 123709823844512) (lf 125351037141046) (lf 123709823844512) (lf 123709823844512)) (node (lf 3482023) (lf 81373255860236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 172037) (lf 3178821) (lf 107761669537806) (lf 172037)) (node (lf 3825606697) (lf 1135009369605242938) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1026919677798285356) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 9150621000632472748108) (lf 909411) (lf 909411))) (node (node (lf 112159850864772) (lf 3457393) (lf 14765162516) (lf 112159850864772)) (node (lf 16174686377) (lf 125353251864666) (lf 16174686377) (lf 16174686377)) (node (lf 114912858317001) (lf 7527109347266800336942) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 1144050660095754340) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 95666571690028) (lf 103364830920736) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 810743601041932334) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 1144027567130001460) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 1022420481317765168) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671546511) (lf 837768495663366196) (lf 7969885255928744820796) (lf 10671546511)) (node (lf 13624729795) (lf 113260301598798) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 139654083772470) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 7674566187574735667212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3211601) (lf 6936669407425293664276) (lf 204807)) (node (lf 3959808043) (lf 1117004866700378188) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 1008908577555300396) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 139652338729044) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3219847) (lf 990895282181341206) (lf 1187857)) (node (lf 12550824083) (lf 1035953265466703877) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 8486430111093989425198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 1130485979371716622) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 117656670355500) (lf 101166076067876) (lf 5972893717)) (node (lf 12685107355) (lf 918833290633904180) (lf 12685107355) (lf 12685107355)) (node (lf 136904298930377) (lf 1116991671688183860) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933528) (lf 1044942873944719428) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422855203) (lf 1026919680013271092) (lf 114362363281476) (lf 3422855203)) (node (lf 1026932878649892996) (lf 117658348109910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777095) (lf 102260621869114) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 7969822179145682452492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384581) (lf 3359067) (lf 7969732111551181389844) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 117653516222471) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 6040485932) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1117010363385856086) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 98966650789940) (lf 990888685379911706) (lf 11879456909)) (node (lf 101716973740181) (lf 1117019160485757030) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1144050656471875630) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 1022405086409916438) (lf 1859795) (lf 1859795))) (node (node (lf 3959644171) (lf 17046741036) (lf 114360350015526) (lf 3959644171)) (node (lf 12685107381) (lf 10603937846) (lf 12685107381) (lf 12685107381)) (node (lf 6510305367) (lf 1144052855897817140) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065756220) (lf 5903597691702104670220) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88253503491431971867082756) (lf 113254932594693) (lf 15571058792) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1035951070201561184) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 8412724206189379584058) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 118756651761676) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 7674638246268285353998) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1008908577555300357) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 837765192095219756) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 1008918473160212556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3539303) (lf 103364025614356) (lf 13624270987)) (node (lf 1450033) (lf 17046757460) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 810743596478529582) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 139654620708954) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704425491) (lf 131951999623280) (lf 990883188224344096) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 102265185058860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415303) (lf 918833285667848244) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 1022418281489170468) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279055281669750796) (lf 1026916381478387758) (lf 127555160834096) (lf 1279055281669750796)) (node (lf 1515681) (lf 927853684028194892) (lf 1515681) (lf 1515681)) (node (lf 827491) (lf 1135024762163740726) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 5903651734897633214476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3293509) (lf 114358739402766) (lf 1220741)) (node (lf 11879653543) (lf 139650459451399) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1135006070465789996) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 1144050658485141580) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 3391859) (lf 990876590483390486) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 131950321729626) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 837765194242801710) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587504) (lf 1144050660229972070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532435) (lf 3624239109) (lf 7674737335355692335136) (lf 118208171532435)) (node (lf 136901614280857) (lf 927837191353778222) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 1035926877187506228) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 846777891659677752) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455625232) (lf 927840484519739397) (lf 990906279847919676) (lf 1297089471455625232)) (node (lf 55531042021443) (lf 1117005967889727566) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 918836584605384762) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 87970325725196) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3375445) (lf 84672327663636) (lf 204817)) (node (lf 12550758539) (lf 113258623828046) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 1135009369000722476) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 139653009899604) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 3441021) (lf 114359276273686) (lf 5435957263)) (node (lf 31339638579221) (lf 1080989262411497479) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 1080959575597416494) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 1022420479036063758) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 125351036813317) (lf 118758262374436) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 98966650437684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454570648) (lf 8855446060660679245876) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531562716496056) (lf 16845946950) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 1080962875541815348) (lf 990906280519008326) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1080981568917209174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1116994970223018042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260709) (lf 7969840193544191967244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646737) (lf 3490139) (lf 6936723450620822208532) (lf 1646737)) (node (lf 25841409253391) (lf 123154228576340) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465167) (lf 117653784674348) (lf 5436465167) (lf 5436465167)) (node (lf 16980484301) (lf 1144039664039788630) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 10604306486) (lf 101165404979226) (lf 14027202705)) (node (lf 103916265447573) (lf 139653412601863) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623812) (lf 927840484519755828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 1022420479572934678) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 810743599364210734) (lf 101166881374256) (lf 837756402512576650)) (node (lf 138551150198964) (lf 131951999451190) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843297) (lf 1026922976333217846) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 990869992742436876) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 810740302977712260) (lf 126452763508790) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 139653010407520) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 8855464078357723643962) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 7969660050658608447502) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c8c37486e10eb6193432c876d162e1bcc32b92c3070e4ae414e8221006200b496883f125a64b560b28140a5731ba4370875b259e4ae2961c6e90dc21d6c3b68b17259e33e496a92b981e6021c2aa92b925854b563b68b1704463cd4772827d1e794b4e29992c2a5a31314043855507e6126a967c559259b134c0434f23986e188c514833b0b5e081c3b692cf192e3c8c96652cf8eda35da791c36303ea0e5c79152cd8ede34640fa8f26a5971cac6dd481b919e206a964c7111183233c46086dc901f237440752c7918e21c23d7c8d50f5d4b1646387d4a5871db495ecea11ca615f47454f7595e23dd437486e1257a1d6a960d2a310594af63b68b1706864ab27bacc370d76188c3b68f751d561db475086570c9a15e42bb8e531d16124424b855501e249227bacaf1186e188c3b68b171d421aec32b864d0ab2153c0438e8b01e2125c2be8e528f57235c3d54d6782de323607d8086986f28a4578864d0d7e1af461b804100863dd479385b11eb531661b58367127530de07f86e10dd21d6412592c10eda1bc43268087249a014c2f18b011eea3cd42e78f5e94532bc437886e90c9a1b849618a290c2e1afc35e85c30eb2171412580ff0086021c011824b067607fa578c6e90c9a1b8431086bd08361d5a514ca2915e21dbc6468f55067630dc62c8d14986f0d9c61b4c8d8eda3ae2574c0fd010d28a69618af10dd21b843ac86230c423d545148ae906c60d9c6464a298c9a1dbc5148a27257a359c0434ae98dea19343708c37061e00fc1b68ae9010e4ab46b3c6c301fa0eaa61bcc371acd4b0e57886f50dd21dbc37092c10c2e3d541a1875b1e9205ac1878ef505c6359c68a8c3786d630da960c6e90dc21d5c0b8875898b30dc462c52b989764ac62b58f7095e31ba437092b90eb62bc42ac856f1ee12bc63b692b10dc21ba495c87590c4618849598e9915e22bb43ad864d25824ab475186c3098a15e472552c18eda2bc4576864d0ab24acc95684d30d854afe42f8502a57b28a451392aca5771f6c3d04819a40e206295cc33b0ede0dfa3d2c0670f4a21ca95ad2b50f454ade43892b5918e21623eec8c70fb94ace5768af1010d4ac6374864d0dc2185c35f83a30eb14abe0798086830b05c40434183830a009c0c152ad85720adc04352ab84aa0dac1a74831906220d4440486b919e21aa5b3c38b16cd4aa60b8824b254f03fc043523d8ed205e491e52a5906a20c240ec81d254722e444e52a18ed20b0c1a5529f89b623627aec3dd1eb949a62d09268a53b0f742e847858cee1e1294dc6730156488294cc0ab0786112a94bc4bb09294a56217846aa527106404352918f4a019a410c8c7104120964418824a51f176c315479d8f3a1fb2946c6790d794a2e34a86c2915322a431f52898d221e3246dc7370f191e4e3c988daa50f1284357525d8196125a43bc8e710ed221e03f8083039d1e6634986bc8abf1e64443455b80ce497419a45318ab6020c2af452b8a621bb42955285886e10d401945d58b421752941c5a90d320fb439c85e68efb1c2c3be5281848608f42e248a58f3a229431f48a78c7e0a0445388dd0ff549fe3bd863f11b2239c452527d90a622243fa487f8f3221fa43cc8dd10f149ee0178180a4f317ac2e952778b5616b401948519172214293ac5690cfe1e22939c6670942108c0558448a4e31c243ba526f8d5a20a646d88dd11651fe6333926b0d5a1fe447388b09003169c38d867b0b891e5e15086ae89071684414882d0f261e5c3fd889911520a0c2ea84830c7d1e6e3cd8800a4db1ff444dc8cf113549ae12982a1050147f68fe863ea4d30f742ea52678c7e21f445c88a8a4cb095c1618352a4c721dc47388d8a4c322e43ff525f8666019c92ec8230f4b22bc3d2525b87620fc218ac041047a0774101430b86161b9c18a411180a208fc145821c821f044408786fca4b300fc38c812ea4af00fc0b48086a497176c209924aa4ab077410081ff0e3e0c3a929c1dd040144ee02983b7085e0fba89cd13907f60fe489d5139a27e100489c52518d32493e217865ca4970144925524d80a209040434127821a049a402c10d02d2049a153c805054d492e110803107e549260298413010d491e8a486a9228502c601e80b0900b20143edc8d70fb5491611e805103ba0882921c28b000f014411f822280030044003800100ce0f7c3cf884391aa210a920c4c7010d48fe3ce88d90ef548f61a886db0acd48ee0fa836f0f2948e63b5867b0e361e1291bc3410686021a91ac41d010d48ce919877b11b21e7441388bd069618ec36e52338c6218d436e834b24632304467882aa45f042c096479587861c3c055859f0b72223c3ca922d8fe2213c915d205245318f4225522780f61572912c8530c7e1e6445552238d42126a26dc8e7104d135626a807f09b5488624f921f88461122902c673240947fe2cf87110cda47fa90ec1230a05486e33f856ca4330b3c189521790ee13941e1879d10be13fa90ac28f0371484e2d385c2a4231f0c46387b0a41f0dbc0fa812320e1483619d830ea417105c3ab47878ed61e1a904c70d0ce20dc43ba520791ba20a2902c0ab04e9480e160834aa4031dac3c251ff83ea16e242ac7af11aa21528fec8dd114d47ee380866f0ee947e61618350984f0ec4206871707a5189e12b8255184d189631280850c4d) (ReplayFast.packedGroup 6 0x37ca978c7170c2e1d5a977c66d03ea09ba3b0c76125d7014c29552e9835e166a2e1c7172416170a970d0f92563062c7e95271a12a062487f523f8e6614b4372875a8ec31ccc295852d07720fc23afc75f0dbe1d82918c59d14c3155c530514d831206547d4510982ca058c3ad4fe98ab2166a7adc6931e8710bc24b4f2d8aaa14aa44ec3c3113930de00f8021030122768529109031e3fa2241c69309761b0a034c041007e30dc034838109060d84977877b86760c2a241c069071230dc021887109061c6451482bd12ee2bb433883890e12227412a877a904f1d948a6477b8eca1dec46c88e7104e0d444e0c179158d22761c083891479120e0348389186e010c438848315da26142f483890e12167c338876513d607d4796448380d20e244bb4069986e010c438803f00d2006c020807725c6120c38c833b14520c2c15e86ef043a0d843ac90f30bd21d943ff8671138209541a58827105a239c45c88d9113a3d0c938899e9e873d0c4fe8ad914c716845314f438eca49c2531c68b0e564bc24e0c6710eca289c4c489f11456167c38482110d161cac2e9923f112d1ffe4b28941126a251c2d0868b0e56084412b8f42890730dc97192ef0eca010c4388069003601dc975821d21e6298c4bf89d7136e27742cf866904ae0b0c1a582110e561a2c416848311721ffc4e04a6380d201dc00d8c3725c64bbc975821d21e61d94021887125d219c47ad899f144e2b64129911d0b420844395868b105a120c45c8a630fff1ffc44e869305024b842e94f5b986e4b8c97792eb25d219c415f870d0eca3d6c4c4825524613d6e61b92e325de4bac974801b0ce21c340348077043a1d9495881f521e601047ad8a2aa5d34b8c97452f18422174a977cc59136e0dc44a3479d8f3a209a975d2e325d54ba63868765008621c449a894725d22582976c6e50a3a1d6a975c9b10eca010c438870d13e227f44c192e9a23a19a48a6526da4da0a02973c59f111620342da82e90bd20c843ac52e58e1219a43bac7650ee94b8e1c28383125943ce2d490f2a5c317a496fc29f0d7d432e8a990cb0636452a96ec8130fe722e43f952dba2ba427c17291a2a5b300f402184cb08e94b5e01f80411de23c841728f40a5a31a4c2608498a4071a2c395821109051dde3b28776a23b095c90150f38c1a1cc476a507da1e641f40c4911ca59f0a7c14052c59f7e063c87652bb83ea457295cc69309821b0a95ac60d21cf1a3c35f4fb39f4a3ecc0c790e69f4b06240ca8fa4a563095c16092318696453691f88269ed7146c37e4a29807e01045144f5f8ed2095c1a54c37986e0e2458a4f3585d2224644888b9102530de79a807700d230dc306801b043e26a457d8041140a3d6e108914c9e93223c46787f09e6b30dc3068afb13521a2c2f4804310e22b9c2cf803f00823d244f3871906760c2c1888a0506c20ddc15e872b042225cc51b85d304a61da479a4f49808621c457381f512e53d0e2e98f35a5820d2a793c6510d853c8e930882c9e3348c436e4f0183ea3c8277dc04323b93bd634984c10d7930de61b86df0a964a2458a4ee183ea452a76ac68f0bc530de58a872f0d221d641ce86be95e31ccc2a78756930b1a5415986be90e3169c38b86170b85152e2a58c37130a21c2514c33b0621261635d876d12ee00f40208984931b22e444849859e7a3c9c1338ed490e3152c01e80430eda195c2378a5b007a010c7b28f5b08823b523d1c7d7037d1d8e46387a300cd1bc62598659a56a019a2a5cefb0dc21ba45788c370c4619344c286c314523c8c4c68ee10c1a17a42d787630dea1bc432c86a30e763d9478c80e90a961d5415c80870aaa05940b58ef5006e3c047af83fb1e6a0acc1038871000e07a279cc067257607da79ac7090cd2167c188830f03d60d84796c5b50eea3c1644788cf11bd3c0677a803701d20fcc01883b11eb6100415988719e0a011c7a48159043e3cd418d822d24bd152e7b286e10dd23b8478c80e90e761d6c7b5840702b6161c2598859118e21c42a585490a163c041f9802f07623d6c27e8ef502d204a2780c50f1ebd3bf60b180869df711dc61b8985131a19343618af10dd21b8415c92ad246e1d6c2aa855925713b866b389990eb5323643687bf91aa1efa530c559010d26660b68c8c931b193432b804d00a612544c6875513323b8453048bf91ba22fc36e4ee19eca3d7c23d8ee494c31bcc02780530dd214bc5308f6b0a263d7a4ccc04f1e092636027876d141a3c144c6831b1e9126360288f34930b30dc578898d0dd21b844c2875b0d76266491b4edda58a1f0a4cccf6b1e7a1bcc37486590c9a013c026805100a63c147728f35053a3d7c297827d0a2626623dbc8d70f6d3b5e620836718c126164c2898d89a6133c95849858eaa1aec31186590c9a4b442ac84c10a9e4b3c924804f009a014414e8edd130a3bf476b8f0104fa12144c64985809a261477d8ee0930b3b744c28efb8a2e3bea4c2c0510c9a1964026829d1e7226147a14efb8eda2ac276ec051009a013c76e8efb1e5a145c2428a60a5a34ac425d92d10c9a013432c8051053a013c7a48f3d1e0a3b9479a8985863609f44c252d3820a04d2968c0870aaa4ae63b692b925874b0c2bb85791c894b0e724857d1cf94ae63b68e910eda3dd673d857b1c8d3c8e61b860d0c462bc43268f750d86)) (q (ReplayFast.packedGroup 6 0x4e9e1b9836d1a2d4e961208222a74701ec26f53a1859e0c3a9cfc35703054e760b08140a73701ec2b253998c661dca9cbc2c106a14e5612a834ea7271a8432e539189c613fa9c7c2cf0df90b7e43188751182140c16f874489631964258538d8f261dca9c5c6690e121dca9c4c09d01a94e1e04b80b0a70b05b4043536f8e624dba9c1c7cf033d4e061f68490a6ff182c3ab537d8dfa4dee1da83cea6f31cd434b878ca6ef1c4c460537586761d629b9c83510b14dc601482d8a6df182c9b2c5e10bca190434d928126ca08729b6c5e90a6a1d029b5c1e103fd4da609183730a0e1dd49b3c86711c54d960ee85c4a6c70f0c27f844326c3214443253278ad24c9a9afc6970e6a104420f85e0a6bb450c8a0847b202d4d6e121821ca6b30dcc3ba53578e164c529aac3c51066019a9a9c67b0e361e0a9a8c88911914d3e8a085132191170e30e85c2879b19f41e69212a65319ec994534d813603329a5c7152606107c3ad53498f26232a9a3c42324fd4d16261859aa68700bc1f85341839a48da99fc24f0c514cf638185ed0e854cee0b4812aa67307d446a5337a292451439f912c90131e8440482a8a66b17b491ec66b24794cce25c93318ad21662997d2630ee94cb63388774a6571efc3c853298e36484a92ac733010215543af92550eb54c9e33f8782a64b026c06753238b1a1d7a990c4b9085e1242158c72f0f190ab615882ad010d4c7e29a875ea63b16cc98dc4ff2633219c44953178ada1e0a98ac66f0ee54c4612b9310a6270de491c531186da1dd4987d29f069d4c3633f9200a6171a7446d530981fa073a83bc53d024607d483b527f8eca095c1b6927ea60f0b7c2815305848a081a981c7150eb14c061268628a5f70fc4976c02f02814b9e0898140a5a71c1429e8740a5571e8440482aaa53b14ac29484f3028149ae2f485b2a4ab1c5c314523d878616ca919c53b0e8147e6126862ca23b1cbc85dc69d0f193e96129888e8927193c249499987620fca473d1fd113123763c7879091af14e43a048d58e224b9a467c04b25f523363b29232918f013485d48c5884a48f23fcc2a10ff1230e02092548b87169c2e148bd8e524a723cac6730f2922e637692ec916f065c7d248af8ed24472456c04725a522ae125899891531da495548a38d0e49aa1a7c769069d16ce2cf85b28ba316842e841f9807207e20fdc03903f507de01c81f6878f00ec1e343c580760f121e4c03b079102b601a80ac826f011c09b4135808e04d209cc047027104ce0238132824b00dc09240bd808a02f205fc045017d030602280c0842b012410a42138092084a1e5c03b0795225e3b491f887c3012c1f043e380960f8a1efc04b07bd0f9602583e48ba716842e947ef91ba1fba430c8dd10c1223646e888c8f53239c3d4488991ce225a41ec8af10791fa645787e88fbf22bc3ef4807915e201a3d9c8af0f65216e457885a909322bc4244847918e228a41dc8c710751f9e46387e68f87231c3e147b9918e1ee241ac8c7108d076e41a81da902f20d440b47f7906a1fda3e8c8350fa1219e444886690a7222442947cf91121f3a447c8b91151220e45c88b690eb233c4664811919e2042431c8cf10c52106467888e906720cc420485d906621d2425c83310b920e6419884a9013220c40447eb91061faa3f0c8830fc1005646b80149017235c41c42cd91aa0b323c7c8d50f1d1f9646a87e48dbb231436e47d991861b723d4c8bd0db918fe456863e8f4f22ac31f42cd90160b320edc7d903b5019e3d480668f431e9c033479f8f42019a3c8c79f00cd00563c88014a4f31a0c2d0927886971da41a543538ed20d4a1a6c76906990d463b483508ee71d943b947798eca1de28fdc76523f5159e3b385668b6b167c2da45b78b3e16da2dcc59f0b7148ee339923a876f014c1db448780a6121a96ac04f25a928a638c8a289dab16a476a4f5b89763d6a241c67909054b6633c92d88a971dac2a547858ed61e12944c76d2511236e3b688daa5ff03dc05852818b4e4a0292dc05324b549d63b59274a4a708f49294805807e2012925c2432495049e01f8126a45f0254058421d80a2087210fc051043d08860288220844b014411243f380a60fca1f8c05307e10fbe02983ee87eb014c1fa478d8eda1e32111c051044508060208200816b00f405a41e98b5a07a21ddc5ab077504b601f812c825300fc09440d1809a034206ac04d01a9179e2d485e6a41300fc9174143809e050a0a2c04f0289051e027814681a7013406940cd809a0332067c04d019d02ce01e80b2816f00f405b412b807e04aa0a0c04f028104be01f812e8b8b169c2e245c98b4e17222f2c5a90bc9178e2d485e28bc316a42f041ff808207fa103c041040d080e0208202840b010410243d180860f421e7c043079d0f5602183d487a7010c1e943d780860f5a1afc76f06bd37ce3b292088b8f169c2e345cb8b4e172a3c5c76b0f151e263b587888f071dac3c14489809a1222613c7651be521c633a887084d3010c613426584d209947e152fd870a060a3c7c78f00294bee07583fb0de142ee066809d013e19721dcc3f30b560ee437e4f999f3241240c790baa5f3195412f825d0dfa4bde27884f300654bd689b91c10b0e4712244c0f309124bd2243c487076f0edc1f852f5813e033a979c04d00a20a726f9c7670ed2) (q (ReplayFast.packedGroup 6 0x14dc81b904515a20ec41e784590b35177e02a804b207600bc016810b07e6400c17985c10e3e0f4c81b84fd152e2a1c39f85b1204e0c0c80c45c180aa012480e946f204e1cfc54b89e509fa0b9481b90190b820f4a179c04b2076012480e85dd0dbe1c64134871729ee40dc80c84fd0b622a1a08bc04b2076012480e924b208e01540b28411028a1584085871904d21d4c38b9003206e409c18a901905ca16c44ec405580924074025903b1dca3b8c02a81650a4210440a2802f28fa177c1f940559dc63b94025903b00aa405c0b081ad028e050408a85250a4e1bf202ac049203a012c81d8ee51dc6015429285270dfa51f40f281170442089404083870281045e025903b1dc63b9429385250dfa410c024901d0bb653ec9bc9047161e1cfc813946f05e60bdc8178197200501568218049203a012c81d8aa50b9a176c2ef94fb00aa411a02cc7d5037d01567718ee528fa160c024901d009640ec02a805700b6016408b90270e7e2a5c0a2808302be400c0df84fd0faa40dc42383b10c0a16bc1e9411782c651bc0a282d3022e1bf2552d04300924074025903b133240dca7e9245249640642e490470b622a1c552853915c953f692594fd02c61d7aa7ec145249600b43af824184820882a7dc5db0bbe1d5aa7cc1dd03fd53de10183150492178aa7ac5e726b61782a79c5cb0492484aa78d0ef1f82063c83854ef82d6049aa4bc703292d53b607b80ff08dd53ae077934ca9d31ae4359865ca9cf53343ba54e58d8a0ea43af54e3a46e021c311875ea9c310bc25d9380a9bf1a3c30686bca7bb19dc1bdc37b27b9537646487448d8f4ab4362c6c70c821b12a6dc67909961af245ec5a11179536638a8784a9af05840a15263a4c6159aa6ac77326921d02a69c3ed27ce532429985e725aa090ca68c02d0439533e1ec849d0921533644488d8a997238444186aaa9930fb439c8528a98f17e43a052518b524942a62d4950b69530ea4a8740901f203c46544f9902221d446082eb09f21d12a60c6090d1e1af2a5fc1c30aa2166aa5ec69111b552ee45287eca973071c9a254b7872e1d6aa5ac98d10f952ce2d984432963214c449520b87ae106490554af8492081aa56c2bf0f5152ae20c83d0a9530c8429a875aa94f0df43c354a584aa0d2aa51c67f27ad4a5625c9294a9431bbc186549f8cc61de2a4ec2cf24320c340b48128a937223445954998bf216d4a4a8742a92f17e42d95495911a232a45dc7f71175524e2f585b2a923198c3b9548f8e1a0d9c3ba548d8cc64d62a45c70b0ee552263118069010d521e26a84df01e6126aa42c115022e5202a41c0fd0b22073aa40c74f0e9a1bf209dc02d004e04eca0f5405821e51c289dc3f307de44eca02547f828a51f608b81150df951ee04980ed01611ed641c87b4a8f313f4a3bc105024911d6320864f08dd11b623a864708d951d623484570cb951ce16a825d06bd51c60b38128842b173c10a546f82c609041a2524f87a60f3c33e924e8b7700d4072879088b716ec22d83d0a8db192432d8470a8d700b40148186a8d305b407791bc9017202c1e585af040d51563aa945528cf19d431554658b161b0aa31c71f0b95126641c87c88927124c24c546181fe137aa2fc07b0ac5517623084dea8b703e426e40138266004c109545988260fd27a1c69d1e85515e320864f08e151563aa862ca8a7044c96a5451a82e04a42b28719021d49be331926ea89f16148cb544d8e3a1e2aa25c45308c61972a24c2330072011c0a79290a88f093c20f87550c5d511624680d0a88700940435441a5461f6208cc1190df950fe11e821ca87b14840a2543b8a161572a1cc10d025150de3aa8344a86b02540595433812603b4067526fa4de1dcaa18c24704014a4e0a69429020e1ec43e18134a37b010c9495131a37a1614898542f8f522322a16c2c3119950ae78285b2a247037406d9122a853023c05f542781d2037c8075189880e10048c4542589d6138c72e5423a84635d43898e6ca8471c143838d42a8434d243bb541fa5ee14b29b4c70d26d1507637786fb0a5926662068998a83705e4988541986ea19c43bc541782d604baa0ac16f0aba01fc0e754139cd638f46b98eb32476324a16bc2d706bd504629b8123281f138c281540d81ea02daa05c161028d50261cf91a2a80f1edc3e054058d321972a01c0950301500607680b6a7ff204417553fd8e3a0dec16792010c920d7a9fdc12305d54fe615f93b2a7ef08d494853f586ea4cb6385932ca7a319ac9e853f3884a112a9f8c1230a0d4fbe43b87caa7db1c543ab53eb83d60ef42e553e980f604a29f3c6990e720fb42f053e5883e18ba9f1c1f50e2216d29f0c367115d4f7e38b85caa7bb1c7490053db8e2a1d6a9ecc72311814f5e38e837d24014f5631a8350a7a707d417453d1878616e29e7d2850cb94f3697c835ea797153c9e053c989724f1e21793818d324e029e2c67d0e3e484a9b7c71726dd4f0e39893baa7831ccc9dd53598e1a4d629dfc72f27754ea616193a8a77b14e427f53bb8e320cec3ad53b982be05029dbc2cf06bd4ed639c85e2903b1cac1088a63103a0c729d9c5a10e5623027d2c68d1f494ec61b9870d0eed4ebe3d488d8a75b02140408564a7571c0498a53a9857e345a906c7192419395627584e51ca94e9e0b281469ae34e9c6b883651c11) (ReplayFast.packedGroup 6 0x3b4ae954fb82ce50e2005c0450015177e20685de8c8b03b4a7d4487881e121a2a5c6450a95496e206925aa4a7010492955b385a656caaf3c72f25110f3630c83ccabcb20c41a855e388c21b0aaf0c41f0ac906161258184abbf107435d95dd849a18baaedc52302890c160b4812f060a0c0aac1c3cf2b060f4aaecc40701d61e42aebc0f9016d575620d85608f1719fc3c555d3812650cc35080ccaba31cfc19955cf8e721792ae6c04702a21d8a0fcc22f0b62074c0fc55cb8e2e1712ae4c647092d571e2a7852aab8b1a8424a54438996134ca2183ceab87160423f84aeab8305743b155bfaae204a2adec0f7245d215642a84aea3f30f141f691f8ab7703e42309434ab73201c3eb5235849a48d2050c0a301421972adbc0ff049a1aec15d55b58bae122c1f851f98d7647e2ad9c2d1006550fe0ee943eab630ec4a8755af81e6135aad6c693085e56ae33c865cab5340341754ae98cde1094221481982c22ba218fc2c3063e20641a5538f8ede4e3aad3c2d105a64a12ad2c679085e3d6c14480f1118d568e2118442ab431c54993559f8dca1bb43ad48b98a561ccc45c8528ab3b103c1f8559b97ca2f0c2be8bf2ab331db434f878d0dd61972a2fc07f28bd335e34e869f0d2e335aacbc5a10d062292acac2cf06ee4832ac9c60d0ebd5646470898d0b71563e2d585a707a5524e3309492a64b03bc992558d86ca0d32ac5c0f5245d562633c824d0d7646f4235554988020ebc23c9548ab0f4a444398548ab0b0f3caaf83b30921046608d8118ab0719f42e25581875e5562abfc03b08024a42abec411010d549e0479526aaf710ec257557987ca20e4033550181f25402abbc58d2aeb05bc2b2557389320f8aa91c16f2a4555c601380b0a86f05c4a1b556f8bb60882ab6cb0f1dbb3b740df556b88320f4aab4c41307e5559e07a8465016555960b88755083e1582ab1c0f50165558607a80b0aabf0ec420683ceaabb117426b555b882e1572aacc3fb07bd555e1278086aaab20943e355538c8e126aaa8c08b01b202faaa7c6172a9b19d435f554b82260512aa4c51707bd551e1249248aa8b042c02b4931a42250a2496c931125a021aaa1c41b0b22158aaa0c10d2a2d54fe00c8021010d54f60f082d8aa77005c00f8086a4b349640944303821e04a217ac30305ea1bf2a9cc3fb08f212ba92cd259021d54de23283ceaa6b1ccc39883f2aa67012c1d79354aa63093c31542f782560bdc18286fcaa5f130c530552d8d32178a17fc2ff100954ae04b80990cb954a62df83d0a9f308f4a7c552788f602faa92c27d01790f861d785cf07c14d360da934caa4700f407a8086aa431c043ba42918cea3bd2144c2890522197213bc513026909b6136863504ed547e024951d8f422094197551b80720544023840b27ed546601580d0aa2f05ac094522780fe489aa8ac029019907ee11481d303f5544e12782470b8900164249291000a0f7a3ddc0e70f7548d607f9234aa2300ec2019290aa1f105422c83ce9f07023c05e48b7916e3e0c0c68f8aaa1b223444c529381b64a4a78fcee91e3e3d041738eecaa1717c47305509829604140994e378bd638daa83c0ed01260332767cf4103323b3aa82c16b0ac93bc60af810b02513ba6a828ef105c23ba2a82c2e305ca3c820f2c3af03c9540e07980932a0311840594ee7aa02065c0c68ee6aa033bc40c48f0aa9ff1b8c90054fd9dca04a2a7dc09301a153de3e28134a8df1aec99f545d911e20b41a8543d82ce04ba9b9c7cf105d4c7609a8c8d0a89079628781e4a51f0434096524b81b24a42821c7af01791d462d385ad0ea1403626d880c9dcb009c0594b0f829a04d2572c0e725552b46013812a959f1bac37b852c9557107c3154aa5818a125a54bc351150f18f42b34a818b4e16b4124820294ef19ac1e1931c93cb3da47b185871e2d276620a83d08b8300fc2e049c782d204ba475c41501f2117426f483d8b4e16a4038806f0c511ef607c945c8f771d8c02c47a581f2135a3a8c2470405181638885b105d11706086809524ed16f62d385a90793020c0408628878b107435d830981fe1372005c04700164022179c7a50a890796203858108f20f7c9b984ae822f0b94095900280b7079416c405782ca50f202ac4110ac1002e02a804b2076045c290904307920c24801800b206e09a41d885df0e3e16f42e0904680170c2480183c9009640ec08b85212086142c02a8049203a13f4475800b138e015c17985af062a40642d882e5208e409c3a8946e80af013c2c18581202e40fc0b080fd010e493411e902705ca4062005c4fd0a16002c004805700b60b6c38e81250f761ef441e885d078a151421d857f0aea4112184c3c9009640ec08b852120860154024901d24120c2418287190e3e406481385df206e18148238243251d181639f85b115c9177e1d883d28793012c81d81170a42410c28580550092407404283e70826103c20692450442411c81f9037203200b42c085b105e613f4801920928e21c7c2cd8ace85e7002c02b805b0a8a0f2441e8872822f0154024901d009640ec9259047022e410c2ef8083010a10340a38145206e00b4089810b0442403480182f309fa2a5c53b853b150207240c490168bbf045c821804b2076012480e924b208e177c0a2816102be058c80190270ebe1cfc54b8aab09fa)))) (q (q (ReplayFast.packedGroup 6 0x5c9e33b8782ae4b0954b0148a9a53e22a2b91c2f90df95c8620a8490ae3f010401f8312ae3b136ca52571b8db60d2ab06c15f2c195c661f687390d3253d2b8bd23b1d19229e2d0868b0422229ab8ac60927cd59961e19664adbf08442ea565389765b7cb295713a38a46cc27e909eae23105c2b2570f882614aab86c52d0a5613c41f8570b8c8a06e2ad2d5a509055c26091909eae0f451c85b81951ff513e627c88deaca719e425d9652ae0b1cd476a5703897610bc23757019bf64e2c6fb56ff814259da7cfc19b1f3d0fae1f594f4ace7578420f9672a95b1c9ca5656fd8e4a50bc46b56fba632140ab7cc41707ad489691295a2adef1c6cb7ac67b0b955bce02180410b955bc638283c3263659f2b77c5e927cd597e271965eaddb218c27f56eb8e4e3602b74c5a10d12109c44756e7acf238fa9ecc5a127b15b9629c96e391ae5b2eb6584feadc3205c47256dfa8f61252b6ed52b0169599646c88772c8e139446f886311c22144b3293f2ad7b0b0c38596bcaca359441a856db82f2159ab6cc70b0eca138cb3156bd89c65af2b6bc08309b15b562d883c6ada71c5ca5056d18786568ab67c12313d55b363508496ad9717a41de9212ac7712e4b1d56c9991e17ac64856c782aa140ab62c5350a055b0e2f4867d2b955b0640387c4a68f19bc3469346ad7f1a3444756bd8e5a2332b5dc1792cb15ae63a084f7292d5ade26d887709ca05e4b4156b580a2014c2f356b384261fa43e256498d065922a16c72728595ac646f8776ad5f109422456ad8422228ab55c6830be21c8c2e956a9807600d422656a78cfa484ab52c0370076141ab51c5f10e461d0ab50c67d0b8d598e2d09662ad3f043c096569d90ce2052b4dc4a12b451a961e1870f0b3e1094332898d10a2223c91e86a508855a6608e8502ad2f4a8c45e40c381860402b4ac66d0b655a4ea5893f2ad230954b27568f89fe5a3643386dcad171684344888e847b08f4185568982f259e4b43c831069d5a1634488a491af1c1446b56838ace18f41a7562d8e0a58b29dec4e327795a064298814acff18f41a8567d8786525ab3dc3d308d959e60bc9646a25f44bc0ca9096952f21dc26d8a9691af1c9446b48bb91761abab3bc119030d59d60419673810218baa4cc66703ea17e4a4c85b50daa3cd2843d0872c723e2a9f7d64727de0682a4dc6850bf219841e184a1292e526c3555671abca591ab37c7cf0fe959b6b2e966b905659a62b386391181599e0bc8bf2accb063c28356638e522302b30c6970e6a178ab2fc5390a053aee34e8ebaacbb1da443d888111824a9431d835289f31c1427c565b882e0f3ab2cc4e5084e159a933c42524cd3aee2178ebaacaf518c2e2965588320f3ab29c42f08e1594636c888eac9f02ac3398272a4cf499cb23509ba1363f840ca9132ac9b066c89948cf88f2233ab25c16928714a1e3429286ac2f0844b0b56498be21ab275dc4b9092d3ac675885ed1d75119e6058b8304222d3a22ac45508ce1972b23c4e52c8552663309498ac8b065c0cc8f94ac8710942b35641aa5602cab1fd49b0d5958f63d4888aac7710bc92e563981ee02dab1bc64107ab193c23543b387660f52b1ac41707a54a5633f9294a96b1c3c33085f909ca0f0c21285b3296a159ab19c6870d595866a509619079d49ee015927aac630ecc1e7484b80ce212c257562f8e2e182c9b785c50b9210341d8867d079d58b639285390e8958ae84990fd031e3f62b14c16b02550fae02983eb006547c629c91f0ac4f03e491756258bd63b02458c8891161588e2f88eaeac4304640c0561fa47638fab0ec4e50acd586e0918d72a9e753cc3169212ac335284042841903fe1712b0bc7230d0617c42e993510e8558563338272ac271d9c27288bea943172ca7981fea93b19e4349842f1eb61244a3d85df08dd4976350925c8c7f109431f888f254a21f446253fd8e3a4ff41c195f7243150c604a80b48f1715a43c55219859e5274086921928620c3aa4ec2cf293a0804040824702520c3a0b1c6df2941050e0b18142ac2317a4356560f818a124ab06c10b0285582e2f49609853e1b12b03c6690e1216d2b02c131037149062669240ac071dd494f92a0ac0357dca39526d842249b4af655ff84ae1a2ca2ec76928b957f612992eeabf717b453155f98e2217e4af555f7805200b40c055f58dbe4a22a5dc2a104a652ec1394fc181560dbc7e055f386e2094c1508df32be34bbcaf7c7f711c94b3626892cca7c3523c94f93e0abdb17ac53154a585820d8ca52550b8bf2542aaf5c3270e4e1d0aa44c62129114f363b793cca887010ca21553387f254ca17bc16905ed00160258004a5f31dbc97c43b980a60ee2ae8c07b2871570e0ae95d0aa4b101cae151f9881e47e29c8c70b27214ee60479524827701d409d525582164ee2461c08324a91fe634387f8847b08f44614819809e2062a93c0df2a4d0f8620283e084ef054413b548382ce520aa34c24f28d151e60a89478842b08bc10a5455883e515299ec7232679076e2d281daabd3105c2b055db82ca576a22dc41d08b556d620995b4aa8705bcaa15437849e50daa94c4192a5155be121956eaa6f105ca9b54978cc2525a45ec6891179530633a94c0a84f0914100512381be448a932c0eb284d22b60a588aca0871da4932480381ba0aa48218802aba7) (ReplayFast.packedGroup 6 0x14d4723837d239653243125365afce1c14a4c8e2727ae356cbd79495102e3a64469871b26ca57aaa4cc67f0ad249d49eb935306c2356c74c8c85064e5262b65c2c30e4e1c14bce561389ca5b2c43d85670e3618e4b0946379d8a39040bc84252cf221f443d888111824a9431b97e8afdb19ec9eb57eb8ed25d2c6b457e9aca2325abf3c72705862a1abcec17909ca1da4b9d88df11b25e7446057e590560d42bf1d38b299a57ea9a8d35125a55f86a3e8140ad9719ec38d853d0e0a218c43a96caafbf302c2f88c10ac2714f427287052c265f4aa10c727064e0d9ca108744afbb5c0436257db8af2394abecc745064e35dabebc2c31ebd5f563b993150cc638f2be9c7a91196217cb65d6cb25a55f466b4968f1a514d962f485f126ca3a6abe7c7050bf25a3c71e57cd9ae635a4a17c59f285e531a943c665250d5eee39c97ba87a30ec41e853cf8d264f3a98ec151263956360bc958caf97193c23957c98e0e57aabe3d3eb24092a1e0bc8a86a98f1c0ca6357c589821662543c7690e0a139454343d58cf2132c20f841707aa536abe1c04f027a4b32a2ac4c10b360eac95c86c50c8e4e04127945498770da41b28c3aaf63132cbd8521f815619cc90f57c18cb60a72bdfc67725715ef60bc9642af770fb429957898d265e22bdcc677130959a60bc9668af5f1c1416197aeaf6f427c837818d0332417ca1a8f96a7074e0c41757b580fa01ec1a257b18cf24a2abd2c5972baa1662bd1c1931f7d5e5e35686ab2bb21d02bc7c11107555cf626586c4a8831684a208a62ae0352fc2cd854d25595b9626585989ab339e4bd88d58ad1f167c1e1968e8b4b06e41c38644858b169416287a8abf359f42fc88d71c395256b3e94952bf159ae38296e4aca70dbcb0ac2530542593aad4ca232b520e2c5bc55a99446369a90dc7050b3e5e3a660c8750e0a167c6604ca184ae0da405582a106961e74b0a4a2394460e141c18bfe8ff317c410887f897cf10bcb294a238e4e1c14b3583890716288c5f3867b27ae32825f3c7050e4e59ac1c5921b17ce1c142728bfd285b0db4a164a238e0a1c9cb35838b0712288c6fb8ca19942486a6fbc37d1bed328616187690e4e1c145a38ca1064e048c1b295a9115d486e38287272f4a59aa6fbc71d27ae486c3c34a238e0a1c9cb35838b0712309cbdb87050e4e59ac1c58be7184e5c046fb87050e4e59ac1c5838914465c063828727297a59aa6fbd74b1bee37eab35cdfd1d221da416184e502f22a1eb2e966b150d5ae638297969e73095cbd44df782460afc193870506e60bac40888df2e79288e5118bfc99835ae44604a238e0a5ed4465970111c223644c684db14460b0c1b6834b04ae2d1a511c7270e0a287c5118df7198237e42fc94970d0e5e8c93787412c0e0f0416282a305420a942a08f38af6f2e445a38bf517b2167cbd557b58f262ff4b80d73b2e0159b612982a104e14d9639c936499430b0c6a78ca109ca05e4b369042af670d8491c57b1864e58b2bafd75f1bed5ebe19397ad82460d9417557ab84ae0b0c393870509c6230441590430696064495f5335abf6543499a55a58d265692bd4c82706955e9e1b59724aea31a3cba857a587162e429d7cf67275d530e38283c329855e8e33187650e0a1dccbcc88e111be263443a96b885d3204417457a18e3e5b8abcfc3752391597e382965eaf3b18e443b961caf3701ec15d57998b3e4ebc9c55797864e0afc1b993faaf2b0fa41dd579382da073a9ffd3ff11bd5b8e29c87052dc55e461939616a6cb484caaf9364af1f58f4b3e481b8bda19b4bb0431d842220ac40d831caeef048c3d49776af1b210caac57858b425e12bc5c1eb04e95e2625d928caf0f04f4af057858be25bf2bc1c5f12f03410cbbfd2c114c55df61b696bca9bb52b4a6e538da71a232aba8c6752ea15dee12b974e950f05e45438352ad731c142fc96b8ae7309541b597392ef34a7c1a554c38bf2530ca4b5777901a0baa99ac70526695dd61218222aee70844b5557718be21742bb7c8670a055cfe0bc84e50ece048cb9f576d8142061aa4ec4bb293959461b482550cce5942b7ec70509c65bf2bb5c5a90c4a3dca7a4c66105424f8c7a492eeadcb138cb725769812a558abb3c2c105dd5b8e3d4885f11925b8abb2c86111315d8e102920eaec307d49f1889191220bbabafcc5724763702b29c6930976594c2ef846aa01b0b0412a81f506a24034177575d81560f0c336898d10a21fcc91e844d2c9e17a4b04c49d2c1141c60fa836f20e14a2e159928aa6e74dcc0d0575b86421d1abacc725257d5d5e050817ea57f1c1427185390f524afabaac2a10d590b762da82dd0e851e2633b8788aea7136c44557518c121afaba7c68d08462292454c36b11524cb2b5fc4272d7d5d363ba86332c395d2e27281230e0a0b040bc83652e7e159c31e86391e320d42ba4c1232e895d1e33a9212ae8b237c4318502a6db4f9c9b694c8ad0b1684b4253998bda4f8a43cc8790f264e64b0e530fa61e1ddaba1c2c12e83095c1a8573f85821c1443d888110fe218c40892a50a060bac1a8873d0c761b72b9ec7732e76198c6fc573b86da1ddab9cc36b265957fe2d095feae6f03bc06757358dc6169c929830cae6747148e5873f23455cc638d85c4ae5f219c3fa572d81563f4ab95d5d72c721b0ab94c7370df9)) (q (ReplayFast.packedGroup 6 0x57a42b0841f265118de3b48d632e963a4a301c31502ee168c2d093650e4e4de43b48e732e96351a2d1c3150b4205dc9bc85a30716302a2d1c5a10b3e0df491c8f5106d2322a18ac17726ca1c14393873b05861da445f87a91196217c4508a230a6214f4969874509fe0c9c54383150b4615dc6ac45a38e0a22fc46592d30bd21ea442f853d09fe530c9bc85a30d2219dc35f82b7040e457c2d8838b16c5168e31b8602862b0ef42f4872705861da44f693291a8a168c2f685b11a8e0c548af4a87a6ca2284511853d0e7614c46fb88d38ade47ca450c2c30e0a1da439388bf119605dc73a962d064e2284469838b16d1234e3b482c30e4e05dc38288bf2dfa232cb16832711a617a4a618a872f725eac6514a878c6e4de46b148d38bd214e438285af2d1e17b49bc86031a923492450c2c30e0a1da43938e75117e232cb168321257e0474b7e81771d6238e44508a870ed25eac1c48cec91431da4161872702ee1c1445f8e752dfa1ea442f853909fe17a495f811d119658b419083bd1d62228438f85c911a60e2cbef48a18a721c9c161876926f2228271cc5e90a721c142d7968f0bda4de471c8d4911413ac638e837d27ae0c3c32086ef0f193ab612283aa9ceb05dc9b28ead26ca05dc3b482c30e0a1c9c460887b1cea1ea4406838b2f5e2d72756c38b17c539d639382c30ed21c741be932724721e141c58ba32cf239d490d8e709ad70a7cb274315862a5c126a4c69129b52bbe38e9326950f19d4bd049ed8e4e0b0c3b48d4b064e1d144658f67117d234e34b87350bc60e24a1f48a18e0a3ac4bc2942f1d5918de2f885ed1ac9180e6b1942f1ad5168e6a4942f1a8905de9b297f30c6e1a8c382872705861da47ef88d32f325084b9d88df11b2218c43a88c12766136c16296a50a0613fc3a287410c76168c1de8405065217a430188a1150e19d4909871f13da05da543caef02ef0db408f835102ee1e3a469cfdf11a618dc382872705861da4a26939b1c822a1c407968f0c7616846bb8eb91d821c7c33a86090b8a484c64b81eb077a0da4902972f09fd4e6e7ef88d30c6e4d94393873b0cee4f5c9cd859f0b423d9c7b685310b16526491c94c106c23a6c6b78e3b2e7e59e2a4cd7eb1d314e6e31b867727ae3f7c46987050e4e0b0c3b487a92dfa20342f497af27365fa4be8544da6ca3a2c40786772fed3f7e9b287050a723f7c31b93650a721c9c3b4867727ae3534ba58e7a950f18dc38287270ed214e416188d31c825a3c75c8675117e5b8c465871f2fb1234e38288d30e4e0b0c31b979d2931234e4698a86a75f15dc75051318b521a3c3609101aa564bfa543d7e71d41234e54386372202288c2bb88d2a20318dc33c93d70e0a1c9c16187692f6249d42b483611eda23043d4882b101a5f5cbd78ca6950f2a1c31b93650e0a203c6a6867927ae3f7ea168e8a950f4d9439382c30a722a1c73d4637a6ca5fcc31b48858cfe513231bc7050e4e0b0c3b486371182221446f973a8c6f18dc511853d0e764d942988f66910b4ebc31b8a230a7a1c1439382c30ed2230445f87a92dfa1fc4465885f0bd21d1427f8327077a22147628d77285e3ae4a53867d0e3e584a442c637144614f438287270ed20b0c45f88cb0e8a0c9c4608885275e4afcb7e873b26ca14c4afc97cf1fbe1c6c33d96129fbf38d4be68eb309520df42c481bb031206540cb913122023f7cadd91c2abf30b0c38287690e4e1ea442f88bf11964ebc31b8a230cfe57e438d966aabf314f4382872705861da4afc942f2d9715dc74c55f98aee3a729d7c637144614f439d93650a621c1439382c30ed23a1cafc8e8b275e5ceaafcc7690e0a14f4a178e7f2bf239eab09c53d0e0a22fcbe955f98cf61da40bc9612a9871c6c33d96e2a94f3b147208eb91aee199438f8c970b92095405583692f1518e638e94a68c6f4d94382872705861da4bf986370ee218e4bea857311be3db446046398e0a1c9c9b297f30ed20b0cbcc96cb1cf63a6429c973b101e19f446f8d5b0e3e218c43a966a8c6f4d94bf987050e4e0b0c3b497f50c7218dc7504639a6ca1c9c31c8e7b1d3a389c29c94c3101e3a64bf68d5a8c734d94bf987050e4e0b0cafc863902f259742b357f7a7ae3532afcc7050ed2230445f87a910f6232c445885f2fee57e4bfc97fb0e3619ecb3557fbacf238d2bfcd6791c395fdeb3c8e3cafeb1c9c16197f5150e3a82bfad3652fe61c1439382c30ed215a433f9353289a3db43d4880d2f5e353429c97ccafe713942718e7aafe319ecb7957ef8c12171abf4c67727ae310412a923906c22614b988ca703d65f5c3cec79d24094e6e33b93d71a51488e03f939a8197032c911544d86fa5132912c423244957ae03d84d8a6cb4d94a5e95eaaf234a7cbeb55ebafce4d94382838911b64de41c586412f2257ac5f8579186da5cec46c84db2fae2d12af5c70527ae2fb45a28beb2f222d7aa4dc6632f512cde1c58b36a6cb5f9c9b294998e0a5264469c7050cee4f5c6ad83652f5e203440b84db11a65f5caf58ce90bd25ee29b2d7e70e0a4d94a4ccea106da5cec46c84db2fae33a41c38bf2a6cb4d94bf38a230a7a203c6fb8d5a901f1c1439383272f5e203c3a254958d0a128c3555365afce3a7438287270e760b0c3b494991c4e4d9433d8e99190a486ca4a94c30bf2526c1b484e11ab6) (q (ReplayFast.packedGroup 6 0x218c43588752cbe235cb1694c702aa047c2f48e0b2fd21a3c40f85e10f7e0f6409985189b531d942718ae90e4a14e424086ff0dbe382c347938b2f32178446f83191b515fee2408ae902ee369439285392716237c43a88d7298e17a46db85772c9a56a29c8d3791c362ba49c88dc92ff305dc6c44d8582ee36129c8c38507062ec2897d12f1fb94d9e29c83c326ae4d9c9c84d978392365abfbc5732f895fd633597eb8156529abf4d7d5065d59f6b3e97e79e0a4d5a6cbcd972f895f7e3498490afb306f40ce57d58bfe08ccb03427381d603941394dad9b5a232abcec53d2b515e2e3368fa4ac9b1a3ca6d4e6391be4e2a6d6c79327152ba6bc587192f3a39b424086692916398cbce871915d238fc33c8dad0afe1c74bea83bd1d3e15e472884bb085e5932a07c537281d5f5638c979d0dfe36b4bc588e1131a120433485b30bd2398c5748e3f2f1239442bc8e9e95d31c64bce8e6d090236b4bc586ff15d23a7abd7d74f109936b6bce87191b5a3252914d3f52f5e23826d6d78b0e325e746d68e3f06ea48a26d6c7192f3a325438c979d1d52398cbd88cf704a65f4c7288e6d09025e2c33487650b3e36b447096bf1d3d5f4e38f949cafa3460c816827d22dd5f3e2b98592af9b09ac8d957af86ea5d72914c4812f1619a438c979d1cda1bfc3ba88e110a2398c1e18c952eba02ac91457ab87864892bd3c2572d7d2ba69c588df10c6238442884e507862ba42c084feaf3b57d47315693878619acb49578d89ca0f0c28357858dca1b7c2995693893e4892af6c3c32d263cd23efc7df1045534e2f58c089cc75e74bc597851cc61c646078bbf2f1a2fbc38c8bd109ca2d3434e84810cd21d942cf86ff0dca1b7ca4588e111be4a8c1c28b9917020b0caf688c118121cb4a698be0af3b398c38c8bef1cc61c64bc597852f3a5e861c48b4caf3b1c64240866926da094c598578d87125e12bc5ce630e321c7460a578781fe1362bc2ce630e32305ab73cf031e0a1dd29d9c53723314db63b2859f2d7e23849c54e638e321c74731838b1d8d398e1c584810e323a7c736938b11b221dc1c18e0d2dce1c6474f8e6d09024e2c1c18e0d11b221dc73196bb1ca1398e38c8e9f1cda0e0c70684e51b7212049c588df0eca1c6437f86e505865e649d9872d1d7e3a249e4976a9b5b4fd464a4d97a93a15ca240c71909021c7c75b838b18051206240871f1cce0e14240871f26da33746ed82571b2e57d47318dad0cc61bfc1b69602a6db1c7c24083891ccd363637f86e526d9120624093791b195dbe331948aaed74f9ca6497872f755cfe34c94d29b1b1c7c6c697049b571adc32e4da987b221ac28c420b8d161c8c2d084e50eca198c2f88e651d6a1dcc93787e70092082c2a088e111be09ec95188832d7e223c43188750ba21aac21596a52f1a5e5a657c03700761422240c71f090232bc6c6c383180d32be38f970509031b7c3c6871f0d221a0436f90bb195e36b437f83851b5636a4331877311c24a8c3b285a10e4617c4732926f042209ec6c6888f09021742b9dcef106154d269a49356995f1c7cb9d8cef0e3e32bc0bb838519855cee38f838107125c126d4cda902ee2e52a66c1771bfd3ad639186630be253526d5cdff02ee36aa732c6632d5653343b94e0390460cba6d6c71f0e3a3ae438e871f1b5a0e147014dad8e3a1c7c73287191d6a05dc6d65735969e0a8459957059b5e05dc70257038d0a1a1c66d56fd88264d0a2e1c7170b855b8e30b86c48b871a4439785c2adab1244954c41107e5170e33a86172a9e4bc42e186bd25521d625cace071729555e20e9556a6c34d8427f564d8ade11aab09c41b092557e63c987789c0f0e2c703538d8d321b7c37085e324a208fc0f1828504391f9e3828663271a235a009c7c30fce004aaf5c43b2abd570e0a381410e6651f2ad1c7150f0556268cc908d09fa463aa92c4250ce602ac224840127e5547e0b38126a9870a7c13654a79e060f0cb49522d815619cc916549989ca37d2a34d76f102951362bc8d3691cf239c531542d86de3562174cdf306e207d417488dea727096c9c95421862e4f629f1d6071e0a4e2a9e8c1792d5e16140cf53b983d617a44004a238cf2288a9cdc425111d4e6640094f90bc54d962768014a58319b49cc52bf8b4e5daa91ec6f92e69486e20296d4a2bf0654b264fdf81be54927a8c23b2b853d1606e93b8827701b409d4f358e1e4f42798c6792e053c0e387923c9d6319b49f14e79809a51a273ac67727ad39ce9248087009a124a16fc70705bd38e601c951e8c6f0cdc31b4d6d8bd217b42f08ec09ac717a42f685e11d79356633693e303ea3cd26a5c6790d7d35262f68eb29a8f0f0c9458985093a17a4ad194b1247935161b28369188133b6beb92c12ee50c76161831d2fad328e265927519170e643614431899611c42369457086255aca6d4a8784aa3102511c4cb0d8527b6a3d89992e0518ee43d888111824a9431d8350914319e435e95890d85203e25d84908c6f092418546038ce25e9a2d1c363192d0c5604195ea82ef4d940bb831509c613941c58bd6862b1c14a1685a3062a16840bb93650e4e180c31b853926f2203c6b646378ed2352cba58e788c070c540bb85a30b42167c9b287270e76180c29c8f6707124de431b88a1010205c40b282231e8a3c0c18d8f309143) (ReplayFast.packedGroup 6 0x6f46c8949d1b1106f65059291094a06f42c4411f8e3a047c6dd8091059a5f4c2408669023e167c37f83870706360465a8da51b220d26213868d24fd0b362408669023e030c37f8d892dce0dd4625423dafce3c0a08fcae902ee120438e811f11961e4c1c1938b1c1d047e57487270122030c38e86ff0e8214d40e485970b360426265857281232ba40488db702ee0e0c7054091843212046d684810432398c240821927161bfc24080c3043219a442085b503d62ba4a4b83bf0076226c08f823d2cfa1d942cf86e50dbe238446c888310ee0f9c3a08cc10e8614d42a081d706425f54296810902ee0b1c18b96ab059a381c6e48a3f2792374c6fa8685084e5964bcb888f01221e3a166c3772e75042611e811f09022ba410c967d0cd21d94061859f05b61bfc5058d891b4a04246c893c92c7636cc1058cb482131d042a088830d0a109cb2c9797111e04241a482cc87cf238444187650e461c9c6d98d89279236446d28685084e1ab44478263189508f608f8481043219a40618ae90e321bfc37295a92f3a522c47088df1d6a220c43a9495298e1c9c6d9976b1b21047e574811f070644c210ccae90e3a0e0c7ac411f81862ba4240871d11ae234446588830f26047c33082191b7605dc707823d070233e211ec6870d5a0a8464b421989022ba40618dad11ad047e9c58ec481872ba424085f901861bfc40f811f1c7a39ac2fe8e9c81871bfc2408ae9103e08f408f85ff272217f454d84250dbe1a3c2f485e12d6a3b5433487650b3e4e2c47086c10afa395c1f38bd5159202942bc8e5f2ffe5ff4bfd8219259a021c0e380c2959308f408f86ff09022ba440f85ff27221094334938b11c22144224849d0bfa1b049108e5f0bd215f472b97ff0d891b06240811f0dfe2ba440f823d0bfe4e442fe85e90e3e1c7472193e71cae15dc72f8d9717a917fe2f68e3b1cd217f6334966526ad08f65748e5d047a37d418cc1771b4908f61c18bf283b705dc6c8411f8902207c3348ae90bda17a408f81db047a397474d868f0bfa522a11ec1db0cf2120457485ed0bd21c7c36f85ff1cd21a3c2f085df047a132c3608ac91c8610bc18c4ac983b619e42f4848115d217b42ff8e690d1e08f426586c1103e4e2c470857d1cae5ffc5ea45ff83b6120440f8ae90bda17fc349868f0d2a3934679866926da094c64845ff903e076c08f848115d217a49c585fd91c6157c2ff423d83b608f46d485fc8bff19e4a6d86bd2b525e7424e85888bfb120457485ed1b650c66a76980283b7120457485f91cd65f342408ae90bf2207c74e81db1c9e304c9c588e1084e19a43b2859f071a324c7d28cf483b72ba424085f90dbe17b475e86991ac60f642f493e71d0e1c947358539103e3a7427287650dfe4e2cbcc88df10d621d428c962d063236da08fc48115d217b42fc85e92c9a047c75e8e9d1d4e15e472793e70aee3a1a08fcae92da21c9cb268481103e19a43b285ff0bda17f42f4859f0dfe1b7c11e8ac91cba2b1474d979d02ee3b54a458df50412238446f88e506ee0e04930886310ea33a4a1f8745023e0c840ac8e7b06164f9c08e8e470a06142434686db09ce13a42d88c851f4a094c21481db0f1e1e4406d8282847b120457485ed0bd208f47348e5f0aee395c9f3938d8af2390a11ecae90e4e120440f86690bda17a437f86e70dbe56a4bce84e502ee522c47088df0fe6218c43a84ff0a061d142bc83bd0b620474190938d1c9a374c76a837704794e3633c86e30dc21a4c25d95ad1e621b0412880a5053e4e341388c90ada3120457485ed1b6659346d28da98e3e1b7c2f4868f0bc2177c57486e11b3256a42bc8da91b2159362f497db2c9a2ba424085f919262ba424085f92fb639acc038cf504a65b42c04c21d066e5e3ab68cae9090217e42f48e6b300e33d474e881f0cd2047c9b696d11d0d601e1c097ccb00b463c2d89150b0071b8c370846f300354ac05857ff95361b7c2f48ed5047e1a3cb5a85e10902207c33487650b3e4f9c1f38e43084e5ff404382b52ff55ff637286df0aa204f429657fb98fa3e9467057db8376120457485ed0bf217a475e8e9b15fa2c0426597db1c9a15f474197dd18195f6e2408ae90bda17e4be98ebcaf9b36dc0bb8e0aada34f9c7275325a28a06647fb51319bd605dc6d04f599c1e05dc6dd4da98cf212ec8988f30903f2ba438e8e6f103e56a424085ed1d8217a475097db1adb4f9c2bb8e8a903f1b7c38e8ae9090217e476285e91cde35b4362829f192e1c7c40f85df0dfe0acc67c85f91d8a17b4760868f0bd2536c720866b1b52224c4299325253136a612985f91d8a17b4760868f0bd2536c72083c30cd63cd46d4886510a21fcc7ac93252f9a112a992c4251d413d661b0964e9b530f0c6d48f591ca64f9c9de8e8a9eb3094c335859f08465d3c42692989adb120438e8ae90bf23b142658e410cd61304729849d0e3e1b7c40f85df1cde167c6b696d1109a36a47ac8cf904a65d3a7acc71d1cde2ba46dd81770702383a6d4c3c31eb135b638e8c96903f17b42fc8ec51d821a3c6b645e5834e4c9208fc76504f2138c57487250a72120437f86df2ff64e2cbcc88df10c621ac43a965f11ae58b4a63811d0bd20c8408f8377061650fc2f28ed507b236dc18c8518823f2ba424082db0dbe36a427187250a724e2c47088df131a))))) (q (q (q (ReplayFast.packedGroup 6 0x19bcb5746598cc61dd22ffc6cf0ee917f62cf866b08461e9a140d7d704223c8c14044b784920802178c70d06de4fd409188df10220bc2240d5f7040910ce344926888531c4c09182ee85af04b494782d6878319bc9ac43bfaf3a3aa429b8e8886930024020803f06210b1e25e8aa4858b4b0c7ba41d5971a05dc5ba40098dbe12040048ae903aa0d2416287250a720efc163938b11be21d4a63857d251242ec5de42c7858a1c745c18ae906920b1438e817708662e6a162c38b00110a9e2cf969284c710bc407420b8e4e17b49a895fa83ab098c0ea834900122ba438e94bd070a0e2c9bc820b054e2e0c0bb8b950ff2317a105c00904c64de436f838b21760e14a5e81d506922ba424086ff0cd20b14163817704ae0efc105936d1b1d0efe1a48ae900120e141c584a6858f1204574834903aa098c00494bd070a0e2c9bc82c50dfe2e5410597e31af90b165bf81772fc62e52131c4b706922ba421982630bfa3672131cae90692120413181d500120b6c37f86df21760e2c1628de302ee366a162c6870bf213949c583e724de238446f88d907820efc151898d1106218c43a9607059a2dd42fc926f0cd21d942cf872702ee5e641628a1b1b9a0b1c21442638e3a2ba41a4843304c516265bb857916e107560ea85888bfb05dc6f3458980120e241c58588894f2e3c0bb8b7684c7098c6cf42a79b6a05dc70441d583aa0d240048ae90e3a0e246598177070a331a131c1771bd107560ea834900122ba41c48cab02ee0e1465f41d58dfe12043308ae90bf24e2c470898d0b6a220c3b2859f05b617f4342842724de1aac44782630462129c15381d48bfb002436f8ae9069242ec240938b11be139437f878d10ea1d9434f8cd719524f6473283172679162600486df25122d2a2a0c691251912deafa8008869300241c4838b16820d2436f800921760e2c5d944a5a53e4b921a4c0090716120425286690866167c37f8b8b06922f1a252c00907161c745e94433870a002211ec4c10b250026004823d19c20e1c5ea423d80123664240871d1cde19a437f8bd507063784114c2c304ae08661b697a883bf1c9491941d78d1e53d208fc41307e1030e2cf978a81231da4bbd400981221c7460c84812716047c57480090e4e36dc57480090e4e1b4c10c81df090219a406186ff11c226342d983c12c0e00e446f887511ae218c08f80910e3e1c6436f81d70d021a1416682292b525e743a58a0b2faa08f46068da107da4f9c2f382430c5e12dc20f91eb23ca12b4abc423d8d0a36420ebcae911c2220c06184810cd2075c35686ab01d62634b03823100121c9c36986ff0b660f0401c88df10ea236443187650122167c16d82cd125e1e843f081d5114a109c6d241d58462098c0ea81f683af2ba400487270da6030c46f887510c62384441898d09020b6c37f82cd141619a435686ab01d6581c11885b3078200e411e876310b212bc29e81d70e950b362a096c70e95075e33486ad0d5603acb0382310bfa16ca004c21903be120433480c30dfe23844c685b3077e0f04b03803915d2237c43a88d71106236411e87650122167c16d87410e864b4cbce854109ee5f54bcc81d7094a0b3493786ab01d600242c484af086621645578762801319a435597d500120b1c2fed57f10465fa2219c4af086621649e48aff0ec516263a085410eca24bc214c6ab01d600e4bcb87a10f1e1f8421481f704c62292219c4af14de1962166c4a50432237c43a84330599129608f8091182510ce57481770186235c3438433094a3634898855f87023392252cb95070233ca219c6852e060e046e942cd823e030c37f821915d2237c43a87412f3a077c46b8db704531a146c88da1279236ca10cc11f012208643418c1284331bfc3b2848115d2237c43a80c311c2263433487230b661d0427b97990a8214d499e83c111ae220c951811f0dca1b7c2e985d1062e0f6410c86ab0a523a1a10ccae90e46030c47092a30ba6237c43a86ff0902263499e97d52c0e0b6c71c80eb24de36da0efc4810cd2030c37f88e1131a16cc1e0960711be21d444192a3047a1d9408f8ae905b638f49c88e3b0e461a0c93c933d0e82330435686ab062e08a42a080eb1c71047e10c811f0122030c240938b11c226347818bb0837b077c130411f823e02445f9411f837a196c33c809101862ba424086ff2fa60b34265821907ce0ef4235811f08dd0f9e334942b27150b36ad48579178506f604886e30dc256b45e18481043202440de86e717e64e2c21388d910ee58740ba835f2d762e7210cc71d043106f638e81bd0433024460c41bd812206f4bd88377072906f60618ae90dfe12041b092e511be21d4bce874b2b52218c96986d30a06055439387230cd223844c685b307821b8c37095ad012206f437086790dc61a3c32e843309022ba41b092e511c2263406186ff11be21d43a597d50cd216cc1de96070072238c2af87190e3a0b6c2b78219059a11b4a3d832f0162209406b92230f42011482042cd8dc219e4371865d00721a8c24e944b091216240058ffb233a099c5724219a5fe11b435d91f6837b39342bc8e9a823f194433c809725fe578a048c481018608643348ae9023e56a4a4588e1131a581c37f979d11be21d43a588630e821b4c28181550e4e16cc1e08233195e3c0c471855f01221c7c16d832f1046) (ReplayFast.packedGroup 6 0xa0637586e304823dcc3ac875b083e095c16183470b5216b413c82250b4e190c9008281075605bc1ca81af038a23741088eaf1d821c2479048dd8c96194c5678edb008223741248f2b0936021c2428a7085031b8c3219201048220f412b83470b5216b413c82250df2169c14f92af061a49dc345821105024e0c78d52778b4e16a47578c912afa35ba7b9c5a904f23dcc79785a704223abc38182570586190c371927724023c8476052778b523dcc2d382111d5e20f4161864306c23d7c95288e5192255f46b793d724334b947604f738b5216b413c8f59844a3cca790c66904312b3e78d82410df2169c3718f29061a4e0a41ec5a90b5a09e41128f330dd61b8c12085e90eb209e42d48f2f02ee2b3a3a8cb95042233222decf591cdd09062de8f73048216f432585a70c8616a441e8f21073a1afc6a48ebd1b6e0cec10887511df23c6a790c39d107a1b8c3218397240216f432585a70b5a1afc6a4927719ea0d0419d8381040635cc70583671df23c8241ec3970d464cf419d92191eba0e04371864324024a3441e5219a67a0cec9bb86e30c860e5c900883d073a4862946ced71ea548669a8921906e23cda93bc83d1d89486615093509ebb169c2d48cf319ea17ac6774f2f9d7e36e41088cf69e2311dc92d4d49a67a169c2d48aa51a923af2580c6690e1256449c542418b5216b41204acf8b4e16a49cb8e66956354fc094417d8caa1be42d385ad0dc605f24f2ca0d160208444d7483d8b4e16a49ca417da4320d7a0bdc17b02fa49da37bc70f1e2116f62d485bd2c0e1d542d386f7267e10744f283a50b3516f6b03833b1502169c2d486f7267e107441e936d049e16f48de89e50eaa190c371920115622b3c7a94ef99d664a5c6b94acf8b4e588a558c6e30c86480432986550df20d7c1cf859d245e4dca37bd6070eaa190c3718acf28de1bdc1a182b929b6586a37bc6eb0c96194c37b85a9009e01340298b01092a14bc5388f5d15613bae73482111b312b3eb0389e50eaa16a42d6824f0442190c95c811f251a3bac2d4804f141a2c044d78acf04222ac47978ef90a263caa775d60706764a3431089e50c96190c36184d30b5216b4127822124ae48dc5048afd135a2a6c10896cf1dd54a364f2864b0c86581c36184d30caa1b8c9798343072e586a4f2c5a713ca3a8c94696070bd20cec1c08d612c4b37f4abe8c88a8df169c2d4946e93cb2794946546f883a51ba4f2d6070eaa16a42d6824f0442192c32a85a70c861b8c1a1839d072e0e7c979829d24022794079841d29124cfab0dd20129114a36b03833b15024a34b03833b150216a42d6824f0442169cb128f331e4a0844b0d8ceeac4b169c6d7960706762a046848f2503ea312a946c5a70b523abc6b7928d1921588e9c18f24ac37329c0fa8c28ac0f16a42d38625049e47943258643073a1b0aaf1cd891c3638fc0bb8dc8ab93563464b836d18c156361b483751c1d56163fb8274aafb3ac4ba994a4aaa703dcaa3d53b016153b64bb897b1b511b0612686c0a9b7192c32183a30d854e0e76b93831aed3b5e76b837106d6346a788c6692dcd3b2e7658f1104ce3c3aa47c84307bd50ae32586430d7d4ffe11b80e705554fb62d485ab0a420fca9eac3711e014f266f9948f18c14e5e73485ed1cd94e56b128eb8a7230a8467c53839d7207d464b53778b4e16a46b485eb1add4dce23785729de73c947a382e51de54db62d385a900fe01f4314411f8b5216ac08f533d8b524cf29a8c5a70b525b2299ed33d0bf217ac75f533d8b4e16a4b118eb6a657395c721857d1cb94abe2d385ad284d4a5e0fa8c92a51b07d4792527f8bda4afa93cc75b083e4c02934d2232467106c26e4f239e461c72910d61b1cd53d261298f48a3cb107436051319aea048c73650a58a9e4fb284bcd77024639ba820c6490ca21afa7d2ce6b1cda17e47334f758be23032791d5a91cbd3b5620d92cd0ac93b0e20d92ae8fdf1fbc3fd4eb5a28e16148f64ea9a28e47cc2c391ec9cc7048c0fa907a9c9b1904ae44e0980ea01cc01f804100f227ac959920f153529fead48a7e9c0f0dbc4f34de3880a4caa6e6c4192b091d16bce87449b6b4ffc3ba4dad8cde1c042f894cb262936a63108623010d36768a38195031642dca1c91169b371904aa94d978972124a6c7d03f090a478a6c6c7011d69358e03680712bce159266bc69300a60134217929699831a5c39a96b4997f104420d849099670dcc9d896e105dd2376020954689d3104402b8521005e0fba273c3c31fb907b60918f8a8153298c5ca40a782460f0447187cf0342029c054819d11be218c470898d0e1619bc1e196e71e6a4da42848235081607b427384e902b62372657c3c32149303e31e827497f7014cabe4aff86d202ac9c18ac895d31c3cb474ae585825632564c36927292a965528c0e955f1a2c1404aa587163b0a537d3d526b1286e3b384e50e265dda466c67106ea1dd245dc42f2d99209e1e19096903f199434382a11176593a407c2c102461fe69b983508c131824b9844338e5210ca3f0c4db2fad0c76395831c8e3b1c7475447a789ca4dda02dc5a90e720fb434c97bb0dfa179ca3e805a8f4310dc064849a8f1f0d940bc93968e3b0e2c5fd4719904e0d42369c6d70d961b4436c88cc889b4a944728778888b113431984448d8316a42d3862a8d3f)) (q (ReplayFast.packedGroup 6 0x123426c4ee981e6103c246951907e13b9e01a804524952b4603e808115a202c276fc0df2afd3b6ea0b800906053b6639594409daf121423f91cc9d9f145c09a4ecd82ce073a6a4d5731159017e02f80631a913b2e25c94009a93352409a4ec9875e0f7a71cd6b3026535263e2884907bd33ce1fd9290959f0ffc948424181e20902540c7112ec1279620384af256e151246ec107263920f62c886f88fd30ff4ae047df8dd6192c3c681268ebb0dac3ba475189c6141a360c64b0b4e190c2d486250d821b0a1f3c70907cd1be60b781ce8dc703d40e74655810604a22f7c1a5039d14be02780530a5d17060b5841b0ac505f60a7831b02fa0ccc3f48822853b03e423080b6851f1514bce85488503232c3a04241851e4d320fbc3310fbe07da0bec22d0636084a0afc5e90eb1049e2d381271b5e090437586e30502057c3ac85e902fa0a741be837918963424abe8d80853b049c140815f02fa0d8412086eb0dc61d6c3ac85a91b66169c6d7864b0c8636ec3348709053a1b0c2f78d8929ce17022f7c6eb0dc609043ac85a71b5e36ec38486690bd25b9c6cc45c18bd2283425d84cf1b22522445e85551b410a762d381271b5e1c24334828102be05f41b086eb0dc609043ac875b083e17a439d85a91b66281c505864b0ca616ac6db8629044e0a742e085ef1b4e153c6d095690eea124447096971b2117be79d8f471e2e3d8c07381590956497a2e0c5a91b661a0c2d38daf0cd217a424e94cb25c90a76093828102be0e6c0bec6eb0dc609043ac875b083e28342d38daf0df2190c2d49201075636ec0b7817d053a18a20bec64b0c861b0c07e948882bf0a042d381271b5e090432586f90c861b8c0be92011b76057c35f86c323ca0a76124830d18964f54684417d8b52049c6d985a71b5e36e42f692bf0736049c6dc82810c96190c351942b0d8605f48f28227049217041b085a71b5e1c0c2d48db30bda281c50582411e763d1c7928f331e2e3da40738159053a36ec33492e511c226342d984031c7207d4955429d8b4e0a746d745c186c216a40938db30e46169c6d787030bda14d4792874111961e4c9728dbb053b0df462581f51a110a0609383991412283412086eb0df2169c2d686e3053a1d643ad8281049a188415c8087040205ac1868f1f1a110a763718643240236ec2d382410df216b47a9815f056e312c1008371061a34220afc5a91b66169c6d7927f1b71049e093839902bd0a0637585a70b521b8c93c8758840705e474e415f84060e1c101838102be049c1b085a7173a301c59a82c30cd21c240bd415f8406057c1c38c188443198c3348eb284070a040af8cf90b4e33bc3348709024e0d8461482210406329a110c2811852057c67c85a719de1c2446688e1131a192c3218eb10bd21afc7ae420386ee5c94664417b84aa5ea20afc12706fa057c1208f4682bf049c1bc81270502057c15f832704060d841cc839b070e05ea101c2410dd6169c6778cc9185233dcabe85e9260505ee2d685a7040a192c32a839502f617a40be829d28f62cd42d38ecb04063814388866d03ea5d840ca8ecc8407169cabe8c0682fb16a42d68243044105ee12086eb0b4e190c3718759130a383475b8c951a9255f20afc2810bdd049e140875102fa049c37c865506be09047a085c102be4b5c0bd83270dd616a42d686e30702089467b875b1e52514c4f2415f8482057c1c08ca682bf1be432a835f1e8217042d486e306920c34187817b248a2b3a093c2410c96195437c85a90dc6057c77f8127061a0c3c9229255036606dc7858203053a33240bc8ce8824f049c2f7cca7070e2daa101c6f90b4e16b437194270619057e09382411e821be42d385a90b5a1b8c023831b029e3ca411082250532490c922822704863b7c79b830d1e9e03744f48d6926ee17bc404412784823d042d485ad05b60c8c0af8f290442089414c9243248a02041218edf1e6e3c7c7a78203024e3c2a101c5a7011e200c2f58387180d057e1208f41064e0b6c2d385ad06363bfc3ae883d0102057c1018ee88ebb0b6c1208f410dd6169c2d485ad0b561b8c0858ee91502080c7a780850b9e3d2c1f993ed027e1d7460b483d828206cc0d68f1502563b9a2e0c04f00a220f20bec17d0502170446e83810b45237667c8373194d168e76b8e0f0b4635da0bec2810dc6190c0be836d06d2480464b417d91ba05f466448dd8dc6190c1c08c61240256323a8c5a90b823b041408cf304821be437187511e820e1c46e830f247a2b3e92a883c93cb0c6c77f48dd8b5232442d38eaf0b5a08147808d6e8ea316a41c0836d1729170632194fe850316a42d68279044a3ccc2e082810b4e16a42d682111d5e0e0c3a8835706ee0e6c6b78205192207d478e8f0f1e0e09f40c58ed928f63b323a8c5a904f2090432a86f90c861b8c90083ab06be3b04a7587511e6e09f476f47518b522b3a2e0c28104f2090437586550df2190c2d486e30ea22794108838307320e84900835f1d82170418d88dd1e5e1d6ca298eff159f0dd464845c19e823c4c0cb8ecf0b823bb246ec5a90df219541af82410dc60c6c1938d6f274249542e08eff1dee066476447518b5216b47ac4281850216a42d68279044a1d44799483d9dfe0c6c7944281907a0b0c2d485a705020d847af882d254a4a8c4728a631d5e486432193d724ed) (q (ReplayFast.packedGroup 6 0x763b589c1002e007413f95a1087a167c1f7867708e6049c4d68a5b1f6a2b1c335876708863bd453684390d1a139c24e922504a2094ca74923c89cf537c2734443887a09fcad0847314b619ac1f78ac7088601d403985e9294e02aca7644e7938201cc00b801d008601e40688a6d07e21362219c2110865136676b903308f240c2239c27f2bce0fba221c27f07de579c54d43ef887a09fcad087ad00e6007403b807907de2a6c5228a910e5e42ec9bc8a5f09b22a2c1f88629094217ac85291e107ba29d21f7c43d04fe56844e0807300ee110c4d68a5b160a25dc15d82a107dd110e13f87ad00ee01e49bc86290e5e4c0c38a878d0c820e5c900443d8f5a01d4039807700f24acc1c5891484ff1eb413f8ae300ee01d403980790f5a4acc1c28a8484ff1eb44e08073007e01dc03c827f134a10f43178443131615a4577899112fe0aec49a81231dfe4222221c9c1087a268c4cd89910bf2198401f8043296a529c1e1818f214d10f64e089ad13361c0c90d94bd131626444cb928909ca14e439a8a770bda268213fc7ad00ee01e413f8b0d158610f433b94bd15524a2439a862b1dea15f4534443d84fe2a9454a807700f21eb431789c100e6010402182bb12de0a841f78a570ad2466c8c585b1229d0fbe01e80431e2509fe13f83ef088610f454d4443a4ea2bbc5488361138a17e47a48952887b09fc522827f12a619ac1c283ef04fe167c1298a9114f6285c34383690c7d0fbe13f86a324362a6c5228385142e254c12b84e684ff09fc1f78e75243627ac3ee8a5a87df1eb401f803d008601dc03c862f160a17e41f78fb5214e3facb67819b06fa46c21f7c03f294615a4b6790b484ff1eb44e08073007e00f403b807904fe2bbc73a862f05760fbc4ef83c30bf22534150837d21163f440cd918487df01cc13f89c100ee39d415d80790f5a18bc5778075008610f42b083ef156e11cc551443d938201cc00b801b008601dc98580d126f2087c4de9173231a09f481a43ef80f201d42b083ef0a722a9c52389570cc217e4bf543ef80ee01e43d6862f008647649bc89bc84ff167c3d6876b002e007403b807907de10ec33583c30fbe09fc33b8691139e1d9c21292890e6a18ac77a86bf0d7a241421c849d29d217b422182512f5e299213fc3c30cd610ec4e08073007e00f400b801b008601dc03c862f12b64c2c06884d926f2087c4de8f03214e3d5c7f5903523aa45cc4458f4f13ba10f413f9596937b17e42f68af292b701dc03c862f078601d401f80430ac224142fc8f4f21462a9a482c3c31df511ce29c91d887df1eb403a807700f2292c31784730ac20fbc79589bd139615a48f844738e6e1e34239838b120911ce3278641007a010c2b4847287df01dc03c87ad149618bc01f83ef154e291c2fc81230ad242d21f7c07900ea158403b87ad149618bc4e0803d0036007402187250a72294c33f93270ad24a5423986df07de193ca7a927506c21c0c1c2838b12021da40bb82c112b627fc7dc881a94a700fc5298f730bf242c2525d21b297a26f45258a47070a1d9c392974b1421273e53d8075007e010c03c94bd139e15845518123214714e4851463f8ece18fa91ec6bf0d2225da7eec6770d221afa7daca5b07862a6a4efca910786294a273c369015600f4021879d13be39d41be84e715211e761b481f50f3a52924efc369015600fc01e8043138a277c38783c32eba3e347ee882d07362b240c48fb4a43715a496c5219858632827b9cf73148947964ef82a1127547360c790f8a2af010402196f30b92197cb0842e780ea01dc171c2e3068a0b9a874c03f007a010483d826b1f2d0b8e01f804105c20b8c83d42e7807e01048ab82e7212941a602080432d4110fe1b8866f0b3e07d483491ff1be623843f9843f111d41a642088df1be510fe21f8274a0c71c0438689e29f9b19d47e64c59807e01041b0877b18b13f3602080432fdd2b66021887121e62b627e0c2bf1e393ee609189b093bb048c4ee4f73824626f27a0c3c31e813da638b8f529ec700249ba4f5d8952475a7acc9730f5a25827a9c041008619f42e54f4f8246277a7a5c6772b453d066f98f0523fd3cee33992989e3f00fc0208f1e9e6f57e4459496b831606247cb496592d643cc4b244f99be60dc419382bf09f12a1654289fd02ee289a4adc95b2e96251a797c0ab02463e4a795c9d70bf2277a794c03d00863ff48ee844123dd3c960fa93e28c0b18148ff4abf8be22b6255bcabf0bf22ada790c32705d13c3e78784729e3f0df43bd4f1d8b3e4b2278dc1f51f813c5e8348fb9031e43a24e0c3891381382654d96cf0f5a2bb44f5871300ee38245638f1506f228f278ac36f02f2403277fc03f007a01047c9826720f127064bb89c115363bfc4f5812300ea01cc01f803d00360104021807700f2398c7cb92b301565b4c33e8a5a93832a6c77f803f0082282419d8381061628f41b0837d162a25dc9fa825511b2136c4e088969e270f0c0558fcc9e1f10bc26e4eff87020e2477f4f0b9f16418c0c590569e0f289c3d68a369e0319a433889609dff282454d8b0d02ee28f20bdc67102f5235e12a92ee90671c3c53b47e3a692235a3eed23b12ed1eb638d97f083f3038c13381f90fc61f7441987ad243600440564ef7875e019c41c943b07bd3bb60798eec87a310341e84eed881e) (ReplayFast.packedGroup 6 0x11344b784e786da5f5c94f91fa889b005c4a082c30082010c00485c90bd24b8c00e87651382316430587fe80eb14f42d8801d06d601d4226868705423cdc0afc01714521bbc19d800902be1ab2226c01d06d616c42738251889a5f5a03ac01d06d616c44e0801b00ee08742e388b300ea139cbeb92a511ca1dd4380825115c5139e4fe8675140101d600b800900ea01cc03b80790d461a1c15086ad22ae17a49598ae32cc2139a2e3c01d240e1e4cbeb87750e02280a2d8c01713820104021899f28c6197c49a827f003a0dac4e0898305865de400e836b0ef114f600e80170082010c32f94631e0109460208043002e00242e485e928c619d400e86cf0e023d7c552882d0c164a8c5008a6315e507e63f988e10ef1007600e8b15071600744934069803a01a200bc2510716270447881f90b620afc12883850716005c00e892703f2198c480870d0a7916c61288385002e07e400e89c1140a260c27d89f0802f005c128838b123d14f61b38f38887f12148c8443d8cb611ba1f7c2a12bf909460fc8017160a094453683ef11c22a6c441801d162a198c03a8073007e010403b8079087e14f4586843d14b63da49598ac72d9e13949b485b120f510f64e0843d135914f64e089ad0bd217e4576906914b610f621e9286887f007458a870d138226b4343843f24dd0fbe00b8b05003a2c54a4681f884a3005c1288b0503f210fc1f78ad312ee007458a8663138226b43438df32be6238457688830d5e1ab425485e920d2296a21fc9c1135a10f6150897687df00741288b15138226b40fc807500e600f4021807700f20fbc52d84b9085e11bc4bb867d06e2094c6f995f125650fbe00b8251138201cc01e807705765cb44bb425187de10f421f81f9003a094488e8b0884a344743318250887b0e141c5801d124e10fc1c581f9138223c4331853d064e1c1cb0b93e1087a28aa29ec9c113064f844f844fb8cc64f8221fc38b002e247a21ec73521750fbe4e0838b11e109469f08385146507e64f5838b11ed0066a5281f509b6235200bc251003a01a433c804310e2006400b89c100ea01cc00d807700f20874879837f070a26b458a89772566296c0fc8afc84a3006400b8361003a094458a8b0d141225dca118a9b0ce20afc19381231b6909461c28250874b57bc90242e7938226b42f485ed2cc22682128c017003a0dfa00cc93b13d6006400e89e720c626c44e0897f002e0d84338825304a20e144db4251803a580c4f3401993d626c400e89e7008621c41c289d7136e1c24301893a802f0074021801710e200644f589e71276275c1c287091362180c4db4019803a00641288b1512e60e141b18a3684a331641b88947070a25da00cc01d00d219e402188711382006c03b821d21e600645028983128227f44fa89ff03f31d94129868b087d006603b89c100360874879804310e2010400e8019135225cc5738afb04223b8200cc2bf00ee270400d821d21e6010c43880410d461d9400c8977126a25944b0838504221ffc8a585b122d5006603b89c100360874021887100ea01cc01e804100f200649598ad9133e0e141088a271f8e452c133878c8033010495d4017808200744e080750032006c03b8017161a278c4b78b0906e2418c10e834514060afc1288ae303ea07e48654251803a2c243b289c1134a00fc02080430cea3f342e38a9515ea17a43958211288245ac27d907e802f01d403b8017068a26c449d801d13ce27ac1ba80771382006c10e80750032468c8b8831b21b207e61c58140802f01dc03a81f9068a006400b838b03020944173832711f50b9e01f803d05c73f54847818f21f5094600e83731c0e25ca0fcc977003a2c541b889c1135a01d4039801b008201dc03c821d14120d14193915322ce07d410892b31f9a2bf200ec3a5007e010400e877b00e60e9400e94d9138201dc15d82e312fe24ec8f28904803b0b8c00e8075007e01e417381f913a6278c2b283ef138907e617381f921d209443d68771007e01dc03c8e750c5e25bc7ac87dd137a42e2173c2e7003a37da173c1f905c6007403a803d00f2274c4f18565138a14f40cd8ff683f30b8c1d28251007e01040fc830b13c60e1421e89b683f30e9402191b3007a3f94020915d003a1eb44e08073003601dc03c82e71cea528c317821d0576137c8e59171230e470422081f885cf01d403b834485c70e9403a804100ee0b6c48a82e305ce4574172834523450b9e48a82db05cd0b8e48a82db074a01d401f807705c6427a48ac3a50e2a48043c3867f003a15b2482c3a5007a0104135d1871fa609ac8a843a586fa0e923eec9c1003601dc10e96608f1b095c55744e7937a2afa239c71127a50e961b08251070a0e9438a872f07160e5c3ac85e911ee24043d6891505821da412889c12afa4de43ff43a5803a01d403c856504a20e143b8803f00820e947838a21142e28cc4db9077128d0e961d289e3087b27140bb89b0874b0e9400e807500f21594561801d14fe00fc21e8a7a888717e47a4443d82460fbe29e90b2874b09441c2803f007a006400b804102f2061c1f790f120be3eb4172819521fe0e9487643ef803a01d403c856513c6274c4e2853d222909fe4e0825704aa24d2128c25104fe2c3400e87ad15da01cc03b80791cea528c31784df160a296c2fc8f2884ff3c7c128ce0912ed)))) (q (q (ReplayFast.packedGroup 6 0x5c9204a57802e4b3240cc0171031294e00b95a69497005cad94a47802e54ba522c017246928f600b94e2946f005c9e64a33802e507a156c017055928be00b93409457005c97c4a29802e48c2513c01714c1288600b8d669157005c4554a17802e4ab2508c0172509282600b924c940b005c9244033802e00ca043c017010d28063b7818293ff00241cd839f140206a40868181073e0e6c0d489fe940712dc3af49ff8052280caa089ff0ebd280e18682cf03052806906830b0dde0b443ac89ff8c2e12da4fecfe504ce457221cc0a308712326be48953119127d63b697288447088c9d282430ebd27c62a7859293d7070c7f449e7802e106c95349918d0e26424c5d7ed1315249e02589268087101c02147a78ece1e9a34dc16f0d35278e3888f148f3b09543ce47e980961fa20bec22d02f90b162bf82c493bf1d9cbd349dd8e2250b24ebc66d1501274e37985b0939f1dbc9c949cb808a3b7a2f7c1610bdd1d76338875c938b1c149de42c7885e0b1a4e0c70f2f1926f633594a6936f19acaf649b18e0239924b7c71312dd21e6385887892c30d8c4b049ad87f23b2201fc411007d26a62789794934b00249d049a380124e3a186c00906190c4e0048312861f002418749a1834e53aa4cfc70f1a8d266e387975c932f1da4b2849918cce52ea4c5c37d27f910c633c843090371c1c40d49898cf22f9a4c1c68324d925feac7924e92ef1ce4b9f49738e2235624b7c2c12f59259638993fa92c31c44806495b8ece5d2a4abc7672d7d254e38394ac8d4b1d9c352471f8e3e595a4a6c4d12885251e01d953292831994b4d493b802e107c1268d66926b08dc3dd492781d233ca48fc14b020a145c00894f680871604021491586de3452482c36d261d240633f925091f71c4ca0844958c82191c24a48f78786474a478c02300de07fc034488795aa1ffe565857914e11fde4cc8f308fc305aca8287e10e6615723f0c16b28a10c4600483108fbb1f74bce871d0a6e2f823eecbc9178a14ec5e847ad8c22439a3d0c0932ac51dee00b9236819f122406980cf09ba135c04e86952b551cd65ff857917e51bb600b95568d37221c2b140118f66212405f801107bd18be0aa82e5065d180e094802f00fa02140fe95bf2cf5179e339817904aa499a2f0c0170dda1d5cacf824f2709086e33f87150ebe0e8c90040cb802e1a8439c83ed0bce032c3d0821b250a4bdc09f85328b931c043858e5a8b8f00dc01a8f848b6305ac76d453d8e4a14eca634333845a0c6c1999555027114563338253054209ba174ce6703ea1c4433682c104aa0d8c1748eb12ec2222c284c89509b61fdc1a8818f04e90ba61748e670cda39bc1a393c906c6095416081f50e2219b447088df11b21fcc40884db04ea0bbc0c7835085d317a41b182550582399c0fa871105b6049c3b582e91f4a4e5c33b868f0d7e0a7c15b92ef040e1fc43f6881109b644041778351031e3f0a174c76b0bd20d8c12a82c10ed2399c0fa866d0e2a366417485090e421ccc3988e571cd217ac73597b919c25f5c775868b105a20ac18f92a31e3a14542ea450985821da4388859f024e23543ab86fd09b61384beb87a919c21cac3968e691cae1a6c28d85e085d336641b182c11cce07d433686ef05d223543f08ce085d317a41b18e6703ea19b437782bd0dce0ba4bdc8fa52e3a2352174ce670e220af473782e91cda3c846cc42e98bd21c4437782bd0dce1d6419082e88a030afc193847289ef427c0ca8fe4894b00ac0178186889b03cca22434981ba038c7bf42e780724fda13fc1510269061638a85e90bd61d5c3988b9482bf1424366850080f320bc952887f11ca159c319877880ef005c0438185049a1d62034c6750c2e572a021c1570a220a3c64688ac8083005c0278efc807f148402b802f07e500f6385932f2c390076004839d06160c3c12281e10401006e30786bc802f005c00d82bd069200241cb971e8037007401e87090cd22704020801b1306095c01f97a88037006c01fc04106da007200dc041007a007497288d909b6010c46f8875007e0c8403b89c10036087438497d70e4e0b9c3a14043808627044d297d714050106020801d271600f2020d2e313e2010c51987271382262451e803f064201dc00d821d003a00f438486690b3e1d9447088df131a4a8c43a88c12bf62e54b3085e90b661d1c27b8a16807f005c021801d007a1c2433492e3138200fc020830b06c201a451e898913e228cc3ba88e1254657ec03ad379172901a600b8041007e0c2c1b0801d007a09fc0344073894a5f5a021c04304fe010400b803f06760c2c1b08a29057a010c00e803d00d31c2433497a8808701dc4e0801b002e087400e803d0e1219a49718009007e010451e898913e21cbc19d8759061617a41b08043145e43cc5ca94e714c5010e9718a3d007a16bc03b80790d464de4314403da5c6005c00489c100e600f400d8041008601dc0348989144e518c7a985c90cea08744f88a11128e0aec51782a100ea28cc3058b95015608447e24075a5c6270403489890086005c51389470082518c33a8a2f05421a1c00485c90bd20074380926e80d316c400e80170082010c29e807528c625841b589fd2fae20b4952888311ca1134571806915ba1a1c150815e889b548400e40758b62007400b800900ea25847a98941129a) (q (ReplayFast.packedGroup 6 0x48b43398255108224649028a830fea214c367844525362a3c24e86cd14b9068e01c803b0346283c4da89450e26141491641a3807200ec01b87950e260b0428282ef102a219c0af884f0f9a00d401d803703461e644ae84fb12951e6601b80350f9a068c01c803b245a160c5264795806a00e401d8037137624e44e8922d04aa218c902815f0fea1f3c42981a309f7161c222444789f627344e18447136913ee01a8039006e13ec3cc8795151e254450a866704aa05e413a966f03411e6601a803912b2287453c8abd0cce095438982750a0a1fc227dc7ef0b421e644348a1d14f213ec550876905821c4c39088fb09c65a32434c8690aee29ca434c035007200ec01b84e50e26141c28288690fe2205c2bc82ef0582284c4a294c309051fbe50f8a7d088e2aca3ccc7330f3213ee01c803b006e256450e8a7905821c4c1778813102a263443391ff02be13ec55a4799806a00dc3ca8951142a09540bc82c10ff11e5601d8039006e1394389850710d2205c17782c1057e27ba138c27129621b3e01a803b13b51b3630b87988b731cbc3ad45b7812a05fa282c039006e2a4227dc53525e1111e01a803702f21b3436781a087bb00d401d8a51157a0bb633993f284e319842db41c78e1e524a0e1c1c3038e021a104c37b0b722494490896306f600ec13883dd03920e2c57588ed0e2e111c30f8209155a153c39993cb0eb627a4020859b068629ac5038a5b057e29641769681128108261c58717088e08243318a990716072427d8a6b12da166c432849d09722144b548a5889f715f456242098bd200ec01b853504122a64535870b09c622f4bb28504888f0e2c2d08a070e562bc45568a9909f60b0c1c18a3a87bb09c41bd844707ba2bac38b879515e22ab23cac663140e1e5439585a1153213ee27184fa8f2b1e544d5821112ea29fc3f788a289f71c2c3b2803b006e1ea4406885f05da4c7c28243dd86f61f7c3b6911d07121cbc48987170eae1d6429a85570a9e0cec9d283f5129a0f744ca838509f50f7601b890714ba263c4fc83dd04224202483c7290eca168401d80370e16138c282885f0f52241c4fb82bf137d241e01b83dd2159111e1388913088e24aa176c039006e0c8419d89e90e1a0bb23cac2c30f290826476861f0c3a17a4341803b006e14d42ac854f144e291c54c8aad0e16138c282872910ca4a8c2e985d104120f6448389ab0d420ab406397c12b89241e5318a06888f187438b837b0fbe447422383f50e5e44743b687170bd2198c48e898112160f7448349818fbe16c401c803b006e41d42df90a089f7272427d8a18929b043cb14491d870a1cbc1c493bf0eb60c844a688f9123a23d24a6c037130225f44c3870d057e0d9c6da491d857e2072223c72f223a1db44a6427186f61684138838b088e244c30b891c929b153cb8691092b85111e1c5891307161cbc38b87570eb215641a0891d10e219d4348894d0d7909c63b28035007200ec57588ed1606185c33a89e1130a28c44ba8a6b13562964338825308465d3c3f6884d04e2582422340418e2e153c39987570eb6187430f83430082014c5178a0480831ccc2a795c7253a52e40204a318e2e185cb9e83cd142e15645454a2f945e4d124f0c6170521275629a89b786421d7a4b6c70b12d92486490838b161525b601d80370ea1258e1bd85b912c62496589838b1249258e01c803b16011e561c08a3a8b7300d401c803b0b721e54570896314aa15a4442927513c20d841bc896d23fe28c4336889504aa56124b1c5b915821e545708035007226dc54947958e365fb499389e114aa2a4c4b18ac08b7300e401d80370b721e544ea8959156a48e4bf6836106f2273453c922d143a1c4c408976693ab16e43ca87150b421d9c52789d51cea5fb44c5895f15b62a0c51286830bcd275601a803713aa270c91c836106f24fbc0bc89b4949f258c01a803b12a22a0c339836f24724fcc1bc884d142a21dc26d82551189258e212803500761c4c551886510be214443b844b0cbe19cc90083792cf225123cad5a1007200dc5248a4f24725fb41b083791376290c50782c112c516e6ad085b90cd619b44a545b9806a00e454085b912b226dc4a845b9950200e4544836106fa0de43ca8a79007200ec9168841123216e436689b495132a04a6c8039151229e43ca923b06d227344c58a1c951300d401c803b27e626dc4278a8f108216da540d5a11492252c54094d914a2290c2db870f26322a8a540c03706fa0de44dd89e3141d224601c80371272257c4a287110582224448c45b7807200ec2f585b686f70dec55c49db895211124b1c4e50e265a94b4e82ee923300e401d87110b710dee1bd891906d2258a367c7cd09ca218cb52437b95022be454d8a890e1e2b5c33d86cd172a1c4c1bd89da8d9b1b3c3668035006e05e40d08a970f952a6e01a8037153606843e6886315122a8e27296a4953705e448cc91907062e5254ac2ef25ba09d2548c86310225a9436d82ee950b19a49728f0515092a2e1a1875e95032ae45448a810e161394b5288632d612a1601c803b0e1216e2540c37512c529fe01a80392cd907e60fc8274802f005c7614a7b802e3b5253bc0171b5129d600b8bfa94db005cbee45c3802e170a363c0170d8d29a600b8e7294cb005c9e74a61802e5f0a1f5c01707d5297e00b970094b7) (ReplayFast.packedGroup 6 0x38143d481f5101a0bba46ac29f2dc51226244861712da2352244d4d906f212244b68de092a325446fa496da9b20e647ee49699a220afc6be48899b020afc68d4489891253641bc8e7511120afc6874889a9b20de46bd44898bd253641bc88a3172a0d8473a8715111225a4244875b064225b44ba881d19f625cc6bf4975993625cc661496d9886207460f4489a9b20de43978de0852f0a5c244865c911322244b4c38911ab53641bc8de0911353641bc874d0bd2228c5ca83611cea1c546878d7b18a2376c65d8a630cda07d444488d492c7313c6868eb11b9d257e09189e292bb17a44eb48158e26048ca6c836100d2185c99481eb077a0bbc40a88672932141a4acc1791b491e9e0bc87a72fc925462bb8dea929f1f7cad24353acf220c41a949458382071453b4941a16e505c8f9481b9036323a44ac2d10401224e0e681cb112629dc2ab85910d8d224e0e681cb147a29dc26894e490a71c2cba6481b87162cb240bc7df0df9204e018802d09e91d0675185e906f658922e8c5eb1d611436392889b10ea4f642e8850d0e811f661b78c608f9b080419b8eac86f7262c1bd838507062daa3a2c1971f7d1b3e34596de8a031c143a244738aee2f921bdc379247214041c2837b06f21c5498694d9070211ca280c50106f20dec38a92010c920e141c182db05ae5804102920f166914061bc837b0e2a4804324930d29b20b6c1c28e99191e3acc71a8767084a399c16b836f024602ac77789910f990dee1c2889506f63a6474f81f50cda0dbc40b8e9d0cee0e0472e8ce90246094c6d282bf064e14044b9881b102617a474d87f30d1e4b7c137437b912a0e1436782bf06f63adc1938727070a0de41b782db1cce048c50d8eef138e3cfa3e6c38119dd0dee44a87110b3e1b3c3b387cd09ca1f641bd979d064e1c9ca6e437b912a1f341c287670d9e13943ec8f2309ca07d4388859f057e1d9c16d838522620dbc17789d7102620342f487a90af21cb43958e5106f64f9c75f47d9870a214cb0f859f12a620344a047cd87021b3c1c28e6d0e4e225433687110b3e0afc3b38ce104a625144a987d91116255c4498eb11c86395c2f48fa50f9a13044a5c5771cbd251644a838519c2094c3678e6d0b3e13ac72b8893102625061b785008d9f0e1436784e51b31224e336898d12ae3ac472185e927ce4e5a367c6cf070a3662367c895070a0de46d786cf10a648ec6c446cf9b5e07d46dc87130ece0b6c093876b1b4e5e743678db31126362433f836f0af236442179251139e0974b8c82050a624562449c3c326363cd2367c66d03ea167c38987230bda4b04367888b11261ea44339306912b0e146478c95190a167c3b388951912214c6378c7d09ca048c4e0885f12a6312a44ac38518960e146428767191e167c44a8c930bf223242728c7c912b0e146478727057e15fc642876718fa1394bce8ae918de15e4a4e8c72902f17e47588895102e14046d244739c3631f46708e6b06de399cb298f490fe217a42f58fa5102239a438a87310eb2366419082bf08e524fe31f86d92ce124e618f85170ba924ce04193a2924b09241278310892b125436149218aee3a7a48ec2fd03fd0ed620c83b507a5246618682d1043902f601a80e32521004e0a88549191a09fa007c5a70e2e1bf2006c22b00261ec405e800d001e38e2489c16b2ab5030623f80c0920f091418649058e62182c38b875891f7103c24695ae86a70b0c0bc835291eb05e456448ed9a2e316c7588dfe9147536433b88a2869b1b6c1a648e986f20df468b48a38e62183495a83a326052246a6c856e90d3217c4068713024625bca54850290a70de493a47f9ad0e596231ac427007a596431a95e48feb05e448247ef884a498c98a47cd8d2619dc35e47998ed61a3c33b865c8f2b19dc3614747a4225542367c703298a1d1a366c0ab10a21fccbe384448a0b1c6c6a682c1190209541b18e570246141473d455f838a0704043450582f21394b3883511c3a20ac417932710c61f3c73e84fb8a06160c0ce43dd8ce61fcc42880ab24550dee1ee8e83131a39fc1bd8e870cee39d43478d4d1d6247fc72b85e907861af470e84cb2f120b1473e4447854258ca1bdc44706f61a1c2af444787ba3a0c1bc898d0bd217e474487150e624804981867f067638746a681f51e6a395a1bdc66d0b3e26347588d4d0702528c6728e1d04a60dec73d43dd86f2220c4c683dd1d0e199c34193131cfe17ac1c0975519c90f7673a878529b2353438d8e89258239fa1bdc767273509d605a80b7004e4fa20fcc035007200ec01b90791f0e119483941a386f608240d1836103f20ddc13a8385162509d601c803704ea19c449c870d127e0afc659427584ea1fcc47083dd0eea1c2c4e14275806a00e41ee893911ea09d41c6825312f90f76386935911be14141c28a9883f307e41bd4271806a00dc3fc41f983460d8449281f9128a23a42d0803900762c044af897507121cbc2e1893312d2198c3bc90bb11c2253c4ef895883f307e412a8253130e0e2451d41f98ce200d401c81f883470d8401a8039006e0df41bc8447034613ec7a595a326a6197c448827104aa09d43f887f510821f3c42981a102f21b341ee8a488d9b00ec4e891ff15990f7636783dc84e3283c50f8a2d04e2289227dc3610f0200d401c803b14fa290c4a889c3142a))) (q (ReplayFast.packedGroup 6 0x2e541c48cb70542094c4b68d791306370a478c4a3012223c488e8e3c91e31c4447884a3223a199c4c38e1d0e6626024c3c5771c4d2606a52882b1022218c26d83630e2a4ce471a867b24720e5c3ad85351c36048c21493eb02bd25b62b6935292ab07842e548f186f6128c38880911c5a3704717866705820d8ca52838909b6333c47882a11c561e346c348f185b61c543988699267222bc71448d58cda4ce2457c73111a9128e2518e2f07162e9a251c0910e221c5445782c106c60954a52882d09b61fcc2518e150cce385c1c4872f19964ce415085151c2207ac400860b1c262abc6c144a38e2222bc04884a30af2388a251c4a30af2389a3cbc32103d61d6c2e58535077a057a251c4a30d0a0e243cb85791999235630593988f2f199ca52882d11061e5a457c37b1b9222361c58b868e2331a43888c630af2319a388d11d18dd12266b083259a9a086e2bb8d5a818715dc640409191aa024410d859f09121da4a6c83611cea19dc4518715064a19ac061888d05821c44457895518f2311c63b872b084a2b940bc882b2bfe230461184eb2f720acc9458c750c461884bdf8a570e6644243b048af91e2136c45748f191162034781896f0bd226da446cc33186a30e4615870f09ca59e40bc82c30e565972061c76904aa1814061882d10fa0d2c1618d012cf2340a061c7f30186266c6958d6b25710c9604883250436167c244876929b20d8473a88a3079a09543028d251a3e33f469089810e1e0b0c39584e51e311816160957d294a17a4416882b0ebe263440883210c090f362cf8769185e31146358c6518ce0b04388872b09ca3c64572409192da086c73a85e911460f34244888d012223c44c3497d8f9e25f2061c66d08465a2c0618d6f071232924c3c21b012219b42448255079a0c943b48e75114634746928981105a5a2c2138d20930339d419294d909120d841a582c319f923c612a853529b20d844788d2b133620cc416971a91e3108c4788d3f1e0652c479d48f1884619b412a859f0ed21a24b45968523fa20b443e888b109a22641a58f03117a1b6c69c97bd2536153c6a7409192da17a433b8e7504360c941e6859f091230bc618866b18663c0c4cf888b0122306a446c88d11e220b44c6896d0bd2086c244957d064a0e246378f0318f92236478882d111a2264451848904360c941e6896d0bd255f44c08c6b1842298c6224981931a1da43358f0318e2308c63c842312eb095cb4548f192da17a410d84892afa53641b088af915e25d2446c96d0bd2086c244957d064a53641b08677240e223445788f118423c0c61148f1aafa4a2c1c3849d164223c4592497595ca30941c38b2892db25b41cc94d892db53647a5839726061ccc4b683cd0d8a162c137d2c304dd23c638882c10cd63c0c1e1888b2966136c31e834a91ab0c942b68f4a879b3d2c1e6858b064a15b21e6c67729b21a4c6454325843616bca4e8324806300bc01882d8864b0f342f495a10436122473a88a32bce23541c388f1064a31cc2bc8c8891e355f4192944d1ac1235659a957d16d518cea9d953f030d17560dc838701a10f36ad094d912da0f341cb93030e664b0a1eec085010215721e6c96d0cee261438a95a1091253641b088a304de1ccc981832106820e8c36284cf079a1d5c1a1841b010d0f364ce89fb063a2aea192c769190a33a46ad8e9b1b4a391c12a866d24065292137c2c51d21086e24488a31e9639d433b871512ea185c994898512da0c942ea826f2b420f34bc4845911e25b8c50b821b0aaa4b0a137c48904de0b0c19288a31cea53647a589750cee185c4c2896d0baa23d4417887f105620441b09329077a01a40f5882d07ba386cb5d84290ada0a4468e426f864a12244518e7529b23d2c4ba86770c2e26144b685d511ea20bc43f836126520ef403481eb105a0f743f9817904aa2354b5d84e50ace18cc137829f2dc6553c22c86931b0523561928489114639d4a6c89750cee185c4c2896d0baa23d41b09329077a01a40f5882d07ba3624ad097891b2a15e46c545d580d207aca6c83610baa340c16094a5105620442148d928bab095430b9329077a01a40f58f4b29b20d84161834b105a20ac1ee88110baa327c6a98d210f1a116446a45d5858610a472e4325891253641b08e750baa260461a8c49064a22ba4c0c4890baa095c4ba861712da53641b08179069e0c9462545d592ea19dc30b8985091239d460d8c1d184a2b94192c48912ea185c4b68677130a0c9412b8c28864b20b4951926112ea185c4b68677130a122439d94d91146068c1b08e750d463104648897918521cac3458211063a1e3453182830baa0c8c19280dd07fe4aaa4bad5e7103612244ba88f5105e1f3c416885104aa53641b0871513023a8c9938e352d12399a4c0c5791c9625f4a4e8e3492fb02ac33993d092eb206c2448e7511463a647498d51071225b4a528da319ce17a4bbf481584aa19cc31f4489a9b20de440a8617091225ce5c9838b1c091226a6c83791cea1224af38d1a8f534c9c68597f51a211226a6c8379091236041c58b6c89130afc40a85e9091253641bc88a3172a0d843d48c550246275a3d4c2bf0e561c3c2d0876709ca1ea476c888b1d62307c1c48c60902b1224a6c837911462e542d083611cea25b46fa88891b02318468d88150ece139439587130246) (q (ReplayFast.packedGroup 6 0x37e200cc18506f2568430580190f2e0e2c6fe4797830a0de4ad0860b1722006616b86670c1619fc38a95a10e6606141be83610f52353c16081230e26529400c882b1d1a218c408896f0f2e0bba3d4c60b2b421ccc0c2837d06c21c541e887a91ac10966350925d04b219723d4c38b16c1096622c82592da51e760f197188cab014412180868c1706141cb860b030a0df439982d706f2024498186550cce1ea412a888916be060c0bc8f0d11ea2dac416930b0f3a255c5ac48898716356c3d4838b0cce17a447a882d11060e1c2238ca68f532d541c58d1a8f3b0e2459b465596ca0e2c6b9460b830a0df41bc86550c161e741c588888c1719540c283790f3a048c389871505ae1ccc0c2837d06f20d843b5838b024e37d4b4f876709ca1ea42f4860b104f0e1c66447a982461c4c38a93030eae0c8429a946912c9182e048838b13020a84399818506f20d847a48e050c164c0c1d1908a8c17182c5ca8ed91b011e765ce8751971e4c2c378c5791711195638a8733030a0d841e8865516ee0e2c6d246558e2a06141b087330cfe0f4416b86550de20e2c1c38ce88de32fcc1c48b448cab1ccc1e882c102465f5c41584db10c6204446a896f08520c840f5875b0a6a057c1de85cb1d320e2c5f442d78e6606141b0871505ae19541e88c8507162ca232ac18506f231841c58b1e8c0b1ccc0c287150bc7153ca5b447d857e3b621e8c2c109ca05e454b8868806300c4b0c83cf12a90d4e1cb818485af06141be882684e30f44b9083d683df1cc498141ed82b224d20c2c1ef030a1ea430281ed0caa1c5490086490c8648e4986876b05ae1cccb4f82711cb20dbcb8442d78e2a07bc0c287a90c0a1954900864924724c3404883531ce2396474a836f0156138c389812305ae37b43b482c1294a20ac26d966310d21cc474942d787020b5c67382a1210d0d4e38a81ef030a1ea430281ed0caa48043249239261a09c63ce923b1bae51cc16b8205131507be0c28715240219041588c848343138cb468750830b0dec91c818512e606141a98605084a1ea40f687152402197c91c809105820d8c12a94a5105a20bc42887f30f9e02ac0bc8aff240a54944be964f08923c24138945d0342054c0f780eb08fa1a9c56f86f0830b0d4c3d486050f3a0d4c3d4860503da19540488185247637720c2c36f03ea48e40c291cb295e45720c2c7152402190491c930d0bd206142f59417172a262c39892530bc50d4e38a92010c820d4c1588c6086a718144c78c7d166a0e1c6258c2904ae0d4a4c7c7152402190415847a98caa1ea4413cc4107162c6a3d4c37b0caa1ea40488715261a356c1c489ba8f530dec302865501221ea46a08d1704aa30ecb4447a98c0a195491c89b50f5209544138d3d13365a22413c6550e2a48043209239104e0ac44e1482784aa1a9441688f48f53109432a87152472344c68a8d0f09ca1c3c1e187a91e76061442785352dd91816413860493170dbc0fa907121de53c40c4940d2235081e10394af06821d7a302c98b03da195438a92010c9248e49868d211c42319c3028dbf1c3251cc16b97629317195438a930d104e348470c9417024626ac84f4827904e0dec38a92010c824c3415881791b91209e32a87152402190491c930d06f60ac46948e3518de3724174812312c1120638792172c8d07b60f686550e2a4c34048837b104e35cc694837b090207b432a87152402190491c8175056235a41748d1b2c8e21f454386a4904f0e2c0c1448183da195438a92010c820ac46ad41ed8e2a1e1c986856d139e120438a92010c820ac43c3898b2a8248e498696f9286205d432a865f0b1a07b44c789c32c8e048c4cf882693870dec174498f90360dbc0558f8b0246399a0f6c1ed131e206a0f6c36f015607b44e149cf89021c5490086410562262caa0930d2472386c71a920f18dd120632a92390902195491c8205005200b43e641e183c2081200cc2c106c600624dac715261a15fc4da49cd82321bf49b8818693934c342b649c39a76396478d8e18931f30d46338c77131e0f0c89749bf898612fc043499d8e1e1c4c6b4498f935631dc1e1899c93171c5498692010c820ac491c865513160c84048837b03060e1c174898f1a8a26fcb5b880d12de329c6948c411a1248646b949bf99d23a747138c85243236924ddcd11186a34846818c9f243235524dbd30d136b15b43c3460586c618124c5c7150f0e480432086470eb61cbc399875f1316104c20e930d0ada12442cd81c92b35262e04892390ebe1c543ad873126020eac0d4898a8f9b0e0c0c3465586761c54900864324721e1c048876b02c626d418787cd27861d7c25b82490c5200b432a49b58dde0b4425b93028f9b058ca8b85b102d600b439982010f9a02142c6855c82c70cec0b1830b0b624eea4d5cc6706de34824cfc3c310fa21ec428886327e6066c4e0499d82463e340cc906493370da440d499580fe021415d498f9c16346c7028c61111206144ee498b86f6060a4c3c5110025260e87c91130d52446240ac36910290ba66a18c7d05d237824c0c37b1c1511ce2398bf2915f1ccc45748f18b0a160c8f548afae1e1d5a388c58521bd128e38884a306f623c439888af21763722457c2db0d3222bc398871505820d8ca5284db11aa42ec71a48f18e22260416088f093030dec0488dc91b8a) (ReplayFast.packedGroup 6 0x166a390c71327e11bb60b680fd0dd9178e00497228b4f0434a014017809a005a284c0d9123d141e20a946087a3041c20388dd2f3a004a1e6c45d2bad0f2607c84152ab90d4e2df92528287044c0a1421b820a2c3a0f7d47d29ad06860b7855c830b0f0c40d409181025e6a018c2c1024651a4214401987920d4c482821b03420e2c0c2839b03de1c54397875b26960e2400c837d06f20d84048818300625684913872f079a2ca41e88b1a879b1cbc12a83cd02f20f443fc911d09ba23d469643cd879a354c6818d550f06327a1e6d4a509b621a42718bd6806300c41e4c21b03420e2c0c281ef06a61cbc98185e90e2a1d6c29a838900320df41bc836101220f249939379079a0954283850907a22fa21e6c81b079a169c27288328b4f31fc63384e31065141e4dd968916ad0f2638a80910032068439783530eb64c0c9a5855d26f20f2210dc1a105620d4c0d0872f071606140f793030bd20e241b0869716822dccbeb882d2546298c5e641ef834206141bc81ef07162e2a0f7c1a1030a0df41bc81ef07162d520f7c35303421cbc98185e9030a0df41c4801906f20d8404881ef0436138c09187130e5e4c0c2f487150eb614d42d385072df623b22d3c4e318aa140c432898d0afa44744b1450789c6048c389872f260617a438a875b0a6a141c66196fb1269141e7a48ded0afa44746e7421b9bce314c65e8f491bc907be38983530e2a0684397875b0a6a0e2400c818506f202444828b950716048c5c684e30a0621949308b97163e2db4b568b3a806319ec2d3835303421cbc9a58019030a0df41bc87150ed600c437e937b10265b4a0d0c1ef11aa068410d812312960d4c0c2837906c231846e48df5247602ac3b384251c0a4fbc4828889172a16844c888268a0b15f46e941ef83de06840c283792b42178c6fe41ef834200640c283791bd5068638a8741264e086c160876911aa048c389894b06a600640f78c8118de138c33285051036167c1e181a10a0e1c844329303131a49aa282c4e30e2a4c9c6378769120a3244642966310f659e20f7c7150e824c9c10d82c111aa252c1a9818506c2095428281ef0f2e19ec48287a91c4e38ec2d087290f4d1ea6160876902461c4c35287a91d3610a42d0872912a91e5e38a93271c6a1a9474c41ef89c60b0409187132476275c3cb85e903de38ea282c7150e824c9c46a821b0e2600640c2837d0a0a39fc91d8e1c8e83086c46a81230e2600640c2837d0e8232042828e7f13c639ea3a0c21b11aa0d4c0c28361109e25743a08ea50e5225b23a0c731120a1d04981496d84aa0b042d087a71d21257642788d50436048c389940f2e3a217a427c84f191125560f585cb077a06823cbc59f05821da4394963d0ba1086e46a894b003206141be837906c21c546208d1b1a9a1e5c10d8d608f2f4c9c3cb8d28926b3ac42e885e903de2e5246ac18506f237844a58353003206141be837918fa0ba472b89051cd216843418e5d102a24d2284c255058219b40fa88d513ae1424758494b812236dc0488981030a0df40488d73012200647438091030a0d841a9837906fa4ea47358c93244209544a58ebd0e622414981895d1d65252e39685a10f4e3a7249ace1b2b42252a16bc02905ad23de5b08b91165655f45fa48f5a226161487648e982f22e5a444d6671739213e2bb8c84903f094c254881e909b0514406c7df28f9030e0618c848f070a843c645e38aee37d2251d60f14d105ce0e08172893f03c40434473a0de417c0c58f9685b311cc5ff4259a25a46a42c391a6838f16fca5740198e66061438a85e304b20e2c0e3843b003206141be896d1385096600c8b25012206141bc8019038e2e2c1be8b5b179e2f54160838919422d020e3c733030a1c542f181c704b2128a16bc02705b1096616b82c10cfe568c00c818506fa0de41b080910ed6127c98582e918fa39740938e6b04aa05e41a8882d0fe61e0c6cc825919c20a8428a8aaf03d658bc7344259885e09623c1c019093e4c2c5ea449fab42006424f860b9cbe0e2c5e4449f8032127c1c58605978e15e45d9449fa71a397216bd5a1003206141bc8dd91bae378498585791b95071e0e38019030a0a9e1be8d42838f00641c5818506fa2d6a00cc18506fa00643c181c71a520e2c5ab41c78f06181400c82d70e6606141be80910e2a182c905880d054e4c2c6b98091030a0df416b80190c0a1e0c39987150c16482c40682a726160f0c38784a90156111442788412d2a071c2f493e71add0a9e1e1857f09aa3d742bf84d507861f7c3b588e91a6602ac3b48255093e0a9c7f388f70d0202d43c0952a901b18143c1801905ae06141be837901223454406930b1ad1203612a87691aca12a4339857f09aa34bc9398685084621347b088a48f535c7440647838c0a15fc00c8733030a0df438a876b024615b43c186432d3e42da305c6050afe00644b64605803206141be83790c161814689896d2ebd182e39981850e2a178c30547979ab61a96055866704aa1094b3c817910fa220442887f3254a1124b2786a7132d182e16b8255003206141be860b0f2e348c2b68d4f26a659e46ae86a510f91e5e00c82d70e6606141b087150ada4d4c1e897171c3d182e399818506fa0d8404887151abe0f4474740198e6606141be837906c2024438a95a10c1600647478d5f07a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437c7f990af23c6142481f446f856219040f080090bf64804397864b0e9644749bc83890e921a8c1858759134a092420f86290b7e11bc1c589ef07560244bc38a8313f62c8c54d8a87202244fc7db9139218a14248334b23986230d42508b2306d22e2261acb2106d22e1a618caa708fe11e481449ef87161cbc0f080090eb217ec20f89a5034216340c18c1a8bf70ac488e86a313de17ec1c2838b1847060c2394c019f3a065482849ef870a0e2c0c1839b0032308a0f0d11d03c20e2c1cc83850d460ac460085fb15110786351911d0562300423784170bf627bc1d581710aba1d541c2872f0eda07842668b37966e2ad20f0c41702e207824f7c385131f00641bf446f8c9e19044f7846f0b16263a4f4c9d713d1263e91392328bf7193c3208c31244e263c2fd4c318b1a1644a2b4c1d8332065c7cb44d58b161352600cc01183930be0a9814d20a1309620283ff23a1308e2b988dc9843121481e4c1f8b1a2b2a553caa716e1307600c8c1c95172a2c0c581891f1130762b98c1ba22e42dc0c78ffa953746d454d83f9235d30061c592fc88db106c2364bfb849623525f3d0df174f45dc18d91a696af105c2364b37959e06545664b2d8e9e588258ac0db01c23e02589c1951fa500368939017160a43240069120961b02441d54b0ba2862c267f98195215d2c1689690c90636448227ac025144d0786ab2875306821deca9f802509ea0784ac14b038d52475a580c1e304392bfe0c48197220d2bf60a58155219d2bee5b48af996360dac5aa4ac38ade2b2a55dcab513062aec0c48ac295eb15bcb1b4aeb8d061a1c5a449d781ce275a239c47315d64b12579c18f03223f92576d05d03363eaa575c47303122ba60ca8fac95cf05340ac90ce95cb438c86686a921bd27be32097ca8b5b27bc2d64ae3a32e45dc8d390df207e2b8606e814f00192b7e19d830c95bb0e2415d4adba392445c0c98ffa95b3451c8e4818d222d2b5e01592a895ab06340c4909c95a7290c8fb4acf9fa63ff43548ff2959b2b3484645639266158a566d0b90d5242ba565d1ed233a1aa48fb4ac99ede16c2563c3fb0f752b16c02919e80ef03c403b4ac3a11a1aa485c4ac1a28642bc0c49112957f2adc89348dd91ba451a55ed0b7228e062488b4abb93062ad40c490ae957318540434ab7a11a062487c4ab5a48e449a17cc2f926d52ace46380cd0c8e00acb6a4aafa8f61a7424b8f43086e02d2556c42f0ad52aa67fc8193238d2a660a78a98887b192421e4aa797822ecc5da96bd17112a060cb910494ff29fc5408fe10316440a540c18d15012a8655091249513060c45b4a73951229ca551c04721b910fe21f901e94d729ac8004aa19f9e06548444895861e22541854a9ba05646d4869886921312a6618d800c93b7011c4ed4a8f810a2a3a54bc2d106212a4e03f807b0ac12a4620f862d151f02042b045fba46611ba2f9c5f30bf6300246ed14d20b6062c7c948d582e20d1245bc8b711aa23747cf905295173e8c0ca9054951359147f1819521392a1e0cb81991f1d2a0e126849e950306647d44a7fa2663eec0c990ea94fb3e6c0ca904e8ab705642ad4a7982320d5cbb648bf94fa29e483542818e0e22fc1404a7da13606640cb8f9294f3457c7dd4a73a26a41b40cd8fbc943317e42f88e3093bf277c50c474b8eda0594a3f474988220fd2364c7490d921d2a535c1951efd29763308703298a531a0f0c1e12a7a003a52dc2d70df9296658f8367166529560b2954a94a3012c02480452035293e994841f1479293601b803b006a3e324edc04b13b5286650c9049029e4182524c037007200d47c343f3892610441f94a439486300c2f88c00945b28b4119823b22c1290e2fc94d281a303b404980d12865017e28b810700bd28be0238a2e947b18b431282492de90fce34e8497092610d41f94a31890a46924f7c0e713dd16b62d689ee93f303a406d902493bf054c4fc45ad81d6277a0f0c1e1040a16b437e4a2f809201148024a2da2aa08d48d54a2580a208fc0434a1faaa250a47d04a1da87e2874c0442f58012190432682f50b9528761688312943305540a9814b2185127e026849e942b0c6c1984a13942647bc1ff91e2942710241fd91e8941f0364072901e93fb4084a93919293d327a480780d91f5d27ee4fd89fd01ca037c7bb49fd9f6e036480849fb81c203a406d8f7a93f305640a6904a93ef0134076808693df448c932901e93d3038406d8f7893c73c3c26f49e1863654724efc0dd2021277622e9528881b014c206808693b7011480349d781ba038c7bb49d1820a04da068c39301a1273e0258ace938703e426f49bb8e2e484a4dac4110a4226ae0b28562932300ec9aa498f82de556a4c5c76b0add260623d95270f6a26b24b9c1b324a925b60d6925485f7002417d86fc92c7258c8be823122a9258e1198237229d25768b4822b22fd2556289827709320f924a5c23f043924d6aaa832e923f02ac59848b791aa066445b48f581564fca476c3832c0123760c881931f0923567d98f0a801b09f40064869890a247a427c3fb08f2247a284c4850a11209e8f68ffb0882476a409d02108f6464a3fcc47f08f240ea3d4d00308f642b2135c233046e4542132c26b04ca27f23d3d1cd1fa51e5e312841324b653ca3c1c41509bd17fe1b582550ce217fc1a547418a9e) (ReplayFast.packedGroup 6 0x45fc17e94f8937708e435489cf2522478c20289bb08ca557a551c1190de300642b744f589ea2ad2299c107161d12ae3788b8e86670a8463041199ede0ccc2558119083e55d208cc119273e0ccc25595e102d62af2255cacb0666106c2b2816f02d60464299433387360e5c00c83330aaa1ccc08c850b15861d3c8a38f71235a2a8c8f6919d0b625f846178237216e438401b8047115a1f143df92910fa612ac0df4ad38e3a56a45e447358e6a2f0a00ec39900390b469d282d095931d9cb7440a38146061a0d1c73b0345030606f80c0888f199c2234a858cc65252317c2330c5d27460a594768ac703d42b149a982962742371c1670dc5182633b86088f3316a43cc42638d26098a48ec247123910d621a89a8814f2a1405342cd8e0a0b32559c70f24512a46381942e83ef08cc0fb49d38e1a36d24e1c6831b590fae39c83ea86673dbc199855502323bc49848533a73e2af2199c3330e66155408c93091386123429989d328f65c1a4e1c3330e66154c28584770d463dc487085b1216e046c45680f911d6270c23187c523b66004424848b135a479a199cf710e6616c435183330aa6516cb834119872e04640b58a912bc2159420d8aca95232a4408cc39b02322af2553c04b008a40e23a3c74703712a8e07380e923292a6e0b595be95231ccc7b88ac89503012c5514a198c9a195c24d47798ef21c2cba2461f8e2e187c3ac49e3a6f6557c2994333883603f426e4119836a046208fd04508fe47b208cc119244648bc08c86a3023e4d4cb39922306ae2b2c19984a52c691d1e09e85212c261592199c41b09be19fc4f1411faa82142c08f84771432069408d411f82321a8c9348a1902de57845614119823e562c08c811f034a11dcaa0850b02373fec85b90450236438208fc1192a82286404a873b0a160d5c0d98387030e277c0169719044a46b4870833322f5046e3a388ac823306cc0d4801915021cccaa083572e0e025456181870e9e046c299811f1ee20462540c6a3246603f42a9945b14335504b834a1381e648ca001c003161d283e674857919b527be893901701ba00324ddd1dd1606463a4b5c41f0e9a15823a4c4792325194e73f96cb1d450e4e50c83928b5716ac2d486530c965b52375d5b9037d0b46a1f822505a20c3234dd5bd117d17ce0a990928a131984333881a81a700a405840d181a61a7488e80d102d6158465f86470a62015499095d50d464de45488a93151e42ec375876d0a1255042c6964115ba16fe4c18acf03162ad2284c0d3223a03440b58561082e1a8c9bc8a9121761b7c34e8cbf0c8e484c29897a50b7e2b4a1f9d1471ff6062c88b43939c6e38ca069c3930d46034c507439381a64de43a480d102d614d429895d50be61424a1c83f32f4a15a47788393286625aa1c9c3932e1517ce0698a9301a205aca7e85088ac73b94a38450981a603440b595d50d464de45488acf07e62ad4aa084f58316260a1f9c0d313dd0a1e61091de84132c845b78b3d17522e1c5d7836b0f19078619d83aa81a70344158864b0e5e1db42d840d183c2142434d82090d46034c068846908ae0a1c07b8a8f0575082606980d12b7a034c34d850908d21a8c0688457050e0e6439d838b2a0e4de423083f30e92276c232843b01ee13d4509857f04120e744ef82bb044e09344dd85630be62c8c5604a1381a61a6c28484690d46034422b828701ee0f7415d4563a2922b54540905e8a13034cb1c80d089ab575c2cc4287850e5662068c0d101a64de4351850909aa51ec1f984610ac5135628480d109ea034c9bc86a309aa2a44549922f157525ae574896a8a13034c06884f50a1248bc27a8abc8ff31c5490040d1a23a034c39780d126f21d24158864b09ea0e2c3b686a30d3613543fc8a13156a2b3400c8385032e2ba45534a13812a2cb226ac46109a91fe61c2801926f2447406980d109ea1d241c58abb0eaa0eac1b08aa70ff22b0234dc4f507162aca27ac3a10d4613d49bc8a912a860e2c60f869a89eb284c158864f0c821a8c069911d15c603d40b7838b039e16342ab846b09ea02c4aa3802b0c3e58d227aca1302de034c07a838b039e1a8c88e8ae30562193c2c6872f073e190423593790e76082421d87490712541c27a4a13a81a034a27ac9db0aae15fc566875914262bf456b871715360f4c11384f496471fe442580e901be405a574c7f91b1d2b8e20d859128b52b5e509903f23c6437c8cb80dd10d12a6e3fc884b1507037c075902093f72f9c5714509a8be03e42cc40d381a607861c593a681a727ec0f0937907160e242988a930a12034c066869d15ae4c82284ca8313f6078429885690b160e2c3519379152214d475d87490a112a0e4fd81e12e0e05bcaa18b570ac127ee35181e1153627ec2b1937907160e245418ab3870a060c55e4a9ba6f207841c5838913f642ec375869d0eda0fcc5498ab2950f0dfc1d54a838d3a550c1f980ef019a00ac21b96d493f707844fd86a3141f0e245478a93057514269bc85090ff225aa4fdd37903c21a8c2988a93152227ec5078563166d283ebd296d70b3127ee0f089ef8a621a8c9bc8a912a86307a14bc297118d25ae5e08bbf1b1a2eea3a5c0e301ca465a314c0e3141d17ee27b91368ac7106c2c585628b8b07f42e245bfaa8606bc1f9446f92d62ba482f41e183c20cec23745099426)) (q (ReplayFast.packedGroup 6 0x296e1ba8c2c8a6f2e546d8904319e10efe1df8e570a7614dc73645ffa40e1e4c2ff42ef867e0bba524c4cf0992021a4ddd1470b0647ca4c7c23925212616be68e6a92fb305c5ce8b8502ee2f524bccb41167205dc59d49658c8e193c3614941a8f602d4aeb8099092d24762678100915329f4863489d94d64052443cfc92106065488f46eba7fe039c37547b59bfa35846d38ea50c3e33aa3a3ce2f01563222360d00304fa4212325c67d2941190e32586430d821af2067c0f3019d1c6633882550e311bde1fd8401239d1b6e349849a8d53107c20d86c488db105c236461f864e0c7217cc67905f1029e00c80a70ade3dba222c04d00a6124a15acf5f0696095458c42af855e0ad404340a78732029a1dac35703710be623a86c285df0cf4043417b85860b0468140a7814e1ccc94480a7001a0e2c5fc838b26162ef42bc8bec814f1ccc177854b0b6200642a983610a6a05ec1bb86f7076a15d435486c5093a575c17c96f9014e31f46a18e1b1cce19c46f980ab03ea238442887f3181e1122053c44518de31044bc881b014e05d444e44458e164fd447088df10a2218c408861f1ad234a41e180ab0889187e79786db1c690be62a587170cea0be4a89861e8d531aa463e8d431be63c143a346a98c2e17a41c189650c5a1aa21dac01905de05ec1bb86f70cf2120c95a83b518fa350c7348e430ce237cc470898d0e8e26146708253159239723a3c5e90c2e3ac473343b585de00640bd83770dee1ccc2a983b50d8a133c3a380690e2e1d643bd802312391d1e1bb83610a6a0e0c59a870b27ea237c4318811180e2dac36dc12303ea140c36d8428876b0bbc0bd85530aaa0e0c311892d05de05ec00c86170cf2152c26786c315ea0ed41aa94808def1ccc2a585b11cde35dc84b8c970dee15d472087b51e5e575cb7146f79d56120c72985791d4105ee39982ef06c21d1c4c7800906761d6430b888702f6378463e8e5f1c36399c97288e111c621444be8e5c82f71ccc004833b0eb2185c2f483610dee05ec30b85e9070e250412b8a4902f2321474c8ab31c4d1bde6e486f71c09221e1b0855505de1ccc3a3898f00120cec3ac86170c1a17a433c8887153e39a47338a7725ca133c470928b254633845318d98910f0d842aa82ef0e8e221c4c7417b8e162cd40bd8b84910f120c399800906761d6430b89bb1152221c53b48a98e1619e4267928b14b622a45248c2894b705e46428da502f70b0c0bd4a498e1622a49888a438cd2206a4ddc6790c1a17a45208c61172a360453b93f5099e238494592a314c633224b2cd290dee35a24a0ccd30dee33ba3a3c2ef00320d847078747192e095460c80190e66002419d87590c1a3b042f48dbb05860e1c1a5977f19f11d1e00c8535212e1d1a3dace411cde5be46578eb885df0bbc3da47d1a81a3fea3dac019001a0d8429a8ec51cd638f4385866f0eea237c46c886310ee3a74b3c84e51c16140c1bb92208f4f0afc4b247478ade2502177c019001a0d8429a8ec51cd61c2c3a38377244235cc6498df311be218c408815f0a060ef436d82ef03d63be433e93de8e8f00640068ec51cd60d8470582031926095499688d909b6225c6db419d858206743e587d109b6239453746a998de1bdc40d462d97623d0460342f980d21c5c43882f926f911be23790948c5300acb1a963680ef013403b43e987d200ca2ecc5851611052638a8564801b0e6400641198d063032006c7df0736003205fc3fb017d022e3d3908c801b18a4551800d244648ba006c1190ada18a49cf81191546022c20f95050c521a8caf080810c5a05c4b39867d06ae1ce42e681650292142c0da89e9001615bc3b5877f06fa29e4a3585d70d3217640ff926913f600345248ae905fa171c24583fb2af118a63548aa3244602dc351808b02321aa455196732446119423486290efe0df4058802929411aa60458aa3083e541423943e3875e0fe41f1448b846e2572237c1951fb50bf6589908c85cf44f44c0914081172a8c08c82e70836541435187bd0a16488c93495770aca137c23b816508be1164354846f0e8e27a41ab82fd0ade1dac3bf808b0a3e122cb7f446f95460b9c35486a30232106c91184df08b215940b295772a0a1ef428581b508dd0bf617e90c888df11bc17e8f988d531a8c173841b02321ef455195772a0a488c93484df08b24f9c2b7932914862b8c8a442e785ce046435485230a3a2a8c911856f06fa0de43b5877f14b602c2354c2e71de21aa40d68b368d530b9c5518ef124461be459b44f5831e260a173cae509ea2a8c173839b15690b9e9118119008e142c0a68a9b159a00dc45687c50f7e1f4c17380e7137647bc2c281be8c5315bc08c44f595462bf408c8acf15ca142c27a95770822105c5619541034e2b343148ae9115a2b5c3da87c50d521eccaa890209587260c561837d282e063c56644f589ea2b3a57ecacf24461be427ac4f52a822cda05fc8ad00221f12045c7b5017e3f4c8c9918f011640823dacffd23d247740459046817f293461282390b8e2bf40a98f972152400c045c9ad01161ed405f4afd80161d8c00087910f62210c05f89ad206d2b8e7fe819521712b567f681952151171e85681951fe10bf62e380471f7e41bc8a49127227a052c456823901c6378a173d197233e03a4204879105ce08bc11d915122ca) (q (ReplayFast.packedGroup 6 0xbbc7234031a656095c1a7868d0ed2006401896bb10fe0ecc1b08365247231dc2fe8eb31cea35a21d9c03102f200643b48c772ce21b64160863f0bce197c9eb8c4080630064bf987691d3a39ec7138e9f1cea14e44e287051ab63a641b28c59006216840f586091d350d3e9958e451c8e393c33b801927ae0bbe7288d3704e71c944ad424d849a15a4ad0827319ca33dc6748ce10e4a256c4428ca684e709cc2b4834f2b4219fc177817927ae4d4c28483b307b2314c6a643d982f2095c160895b2e821b44392882d12ae39121d9cc951d6e35d48988960869f56842b4867f1d3e4f5c6a293d726a632146ad84431d3109ce1b09274849b00641268cdb04e63392126d703049a31dc332836906c248e464282ef2cf2267c40d42ef9c8615f472b424d84ae1da463b8665049a0bbc7238e7b1d3e271474c97ed1ab63214b29927d24e509367218e5d084605e4126431f9b0a3892177c179127d0b262cf97aa84e715f4674424d8c7e02ce365856680f30e2c03c8e0f071602ca111d1371fca062c88340b3870e02ca10bd7b70e8a17ea090c00904e503267788472818b3fec8e4819b216d02ce05980790b7902ce54586d700f2085c06284c3097215cc6dd8cf91d82095c96582110166088c8bd40b38b2215640648121025200b4013822521ea447c0c580b31f91048656c88dd06c25004b02831e819351ac5359439044a221a062ca8b0dae01e40e482171b7633e42cc85730242166c2ab85ab13d6111416480c50ef6289c01f80c905de09342f483ab06c25f5c41692a314c63b02177c6e105de51ec1a782450732058a1a7c5bf1d890bbe09782ef07324bfc45b42ef95763b1201fc03f09250316062960f007f00fc0dc42c98b36129495481b51b2d0b1e1b28369187d085e34c87312d6a072416384c3097212fc3bd85731b76165c67c8a470c2a54b43ac82170dfe0024bc783612fae20ac43188111d1650944ea42c783921a6439896b50b32166c2b98557058e1dec51386152a5a1d6410b800906fe5e3a03cc38b00f1098e1318f5b2b5a2664a3d843c84e30ecc13841218d260b1c33c84c1088a27aca44978880f31b5c03c8a8b09820724be2857304c652747ad94c128f61fda03cc1211c1636dc743836d1d3a05e4275807905860d4412a8c9284e70bbc3ad412195161b5c0e482c91bd637841a7963b19920f6425c847708761c2c331877511be218c47088830fe61a1c2718a3f1476166c29a84ff0a06048463082530542111c28a86af046a1014139884a869f0f641c38de10e16198c3ba88e10fe637241a78cc887b30dd4630434fac2a3182165c32708a90b261b682c91b42395c3be88d909b65f5c64342c9870e0db41648c57069e33843858c6b0ef90b261b681c90cc632d45038a0b1b32095c38584e30efa237c46c886310d621dc26d8da502f2591c01e83511b1210b421586d505920b2c25c80150b361f0429a850309fe54241de851907b24c846cb947b08e9321e1c38ce498ff20c4bde434f84ae0d3a63cc70b0e02377a429c7010e4a0b0463193b0869f0db4275817900f20d3a36bc38b070e214c95e45678dae1b4436c863b0acd16cea8685b290a7214c282cdf50a0a37aa429c36d10a6391473d81791b420b0c31a8e5690a7214c2be836d18ae3692429ce4719b605e442990431b21214e0bc836d105e4a9443f88e510a6390a4e2c3c30bfa219c4e24c779c7e5fe470d4c7582ee32d262cc2c118b1076e72881db1c8531ce0438a170f591b4e1b686d293ab39bc6bb90970f4e27542814c71a36e1444868428185820a02635c2c30e5a0db446c8c6309b631a6beb8ce898cf37442be8dee98c7236443b88df0eca13acb3442dd90ea1c1c33085f905ba3c7262cc1232eb1315eb5e8e5c98a715f469b4c519e622664131434d82f20d34b414c4f989e26c2286d6a3062e1432627d4212d4522c645886aa95170e2c5454c478dde1d6a545c3831515215606f88552851310e2fc8eb095cb471428890d895172b945454c3b85821c1c31dc7690c75308627597bc93db19e47ad89ed04c52a2e6fe8eab1cfa0db46d396bd1cbd11565458c20813302dc0588ab528ea115433c809908d51b4e3699346987302ac7d6474583361d1261ac72d05862302618d09f226e06248834c2fa5c2449a3bec36d0cc61df2612d2a511ca527a610d0611f62063c8724c1f85fa449a53eca7d23911ba6241826e8dc31b8437487589533037454c4c0f8d2611145f38cbf0d8d2f9e323864f0d792f26004830f16af1bbc3ac4b2d9d2205e46fe4b2388d2600227acacd09ea2b3a58cc6f10a612c56116823722c92c4e58a80d9202d2c2612381fe9607020c03d84dc95fb377c29d8dd494b325e45a648f195fa23c452c4afd91e2451230cc61b0c32021a57dc4152c612bd62c190ec86c70d8c57d49d989761a4caa689d894b316048a1436394b20d8c1b88b9a92d326ec4b48ae580323c8a4b4c96907060b62571c36b165525a64dd8dfd1d560db48e4417b82f625a256bcad706ea0db462b4ad7990e0da46fd4ab581f22ad2561d46b04012ad6aeb938728952ace8f990e10a26479a551d1c91537451c0cc8ffa94fb451c0cb90b694f330ec62d836f1a2d26164c28aa494df0dac5ce41d5978a07545f04a6b81f250d20f3c1bd04c2079c1864a438ce2290a2dec5bd1d8d) (ReplayFast.packedGroup 6 0x14463980d304491ed60d681af140d17561c3809d035a06bc26a81c50d8a238c50344d5813a07242b7409d824e0e2c04e8a0f00325c9c36f856711ba51ec0dc813d0baa1aa42b296e509a917562cb89bb1e4502761d5809d282e283c33b80190efe175499386d108e5190e8268189217917561d58a0f0efe006404e94170d520e0c09385d5027e1474aed86428bab0274a0b81b928f611ca04ec3870756049c507867700321dfc3da93272f7e166c36884d3013a4824239409d837214ac2ea8ee9013e02723dac3ab141e0d841c38383024e0e2c51d920908e60a7400c867711e21b0c38e868f0f6928ee0dc852b147623ec2268ee908a2027604e8798947700641c58a3391e23c8a507c383150d1eb63d68224940f43848bd91ad233a2a64822464388e61dac14e86430dfa0b5c91180b093d744540c58ff693ab27540c9819b20a927567c481911f452716576819103263e52155d6c1055526663e1827e92df04bc096807b2ae125065078cea8f531ea485545f3928205642f94941a2560554835493f8e66159a435c86b21f90fae8d090fd03263f6212fc25f07d524863918db291c7034c9ad43a5846e0e92469d209116d2316904928f0371000e00181be87d311141f48492917f1b7c372852c910b11fca14486ba17e402c87b8a9921e919fe33f94309053147c7b54003808e1f4c3ea87bf00061d8a143c28708f211fc81c44bb81e612ea2eec5dd1f22062c82c45dd832a06247d343a5845641f2136d10d031242aa02cd2c700b1098e13682630749076e0ed8dd28b53089439c85dd0b51207e6168c33187a05dc61544bb891a12ea0c3c095030d1f667be87d92025146620384af256e14620c3d46b146604fc0c348158aaa154c04346138c262ae23ecc1951ffd1b8681686e121ad19c66628cdf02ee32c22d4c5a92dfd18268949091032a3f5a2b3c12f025a505c09d4519880e152226ecd331a6a343464e8cff19da34c225dc40f09b912c69d68a74891303dc59143bf8e46256a192cd3f172a05dc68342c58be252444148a84824f0e2c09382c509fd049e1c58126858f3094beb4127824e0b1c19284ff0afe122427f857f19023a241bd838d0e0e37ac16082551cf605e41a8882b10c60efc72b97f324390c9609384ff0afe0efc19244a987f612c21d2c36d14b50b1e09384ff0afe0e9424484ff0aee13fc1bd89210a7615fc6fa87690a620b1c72e43a589fe049c2bf89210a760c921c6cd450fb10c9629888d2858f3d9c62c426d84c60b1c68c426386de0d941b98c5e824f049c00c838d0a9609b425d867929be098a136c3d9064a3a2c6a68e7b190238742b38671084a02ac470898d10a21fcc224844b093a0ef4438826d1cfd0c961ec84ff064a14642bb8df51d42321471382550ace12a41d245198a324eba136c1f51d62582c13645198ace23843f98577190a389c254920504a61822254c1eb03ea01a474c438d80320f6427f838d0a323a2c6a68c811d0e37cc47087f3110612a4643451980320e0c2bb83d91bea3a846428d5b1d3a0b0412a870d293512a6af98515088e146473f438d80320f6427f857f0ae220541c685771d3a389c31d84a91fc2575c8df463b8c7632121c6c4ff003220541c6837e902b3a2c6a68e7b19023a1c70e86630ace02ac25488e110a25aba1ecc3d906ea0dcc620438d871a0d8427f857719d2321474e881f1c4d1fde287851721a91d1646c84db0aee37d46348da48dc3460c54c916e8dbb33a474d82111b491b6674b923b1c491b5eb1c84728da302d405b95d72c725cac015802900fe01f4362868f2c3218aa365c07f01611a96849912b032a3f6201fc9410d3200fa346ce6b1c7a1204759465fa51e22fa01fd40d28f6575ca18803f0b3518fe349947b1eb6250231dc0ab1c4d18c62c5842a8c130e3467445fd8e5a3f022f3c6750d8516ae38094908acf37cc1e08c6e8a3307acb61450991c61c349ac86310db911c6265867908e11416adb875e89ff0e0c15343d99aee0dbc64b42a7871601e6153803100f22a2c27f83d91bd513fe0e4933287b337246fa8de109d6318400c83871c1a332412984ff07b2382c68d97bf02460dbc14f965f2e5e593a27fc0191c1a14e4b788e052fda346cb2981230fe2218cb2f42a787160a9a261c16b12d50a9e0188079054e2a2a25fc2552c9e1fb422ac87709b62312216c425102a0da405942a7887a072400c9333054e1304bdf8e750b360a7c29a94231a8a10b427284552cf221f443d87f310c6140c0919691188110b6a1181791a86386c7368e570582308427587250c750a9e00c843d054e10b45528e8707b21c944ad8d72885b07249998019087a10b40bb8455049a312a22ac01918ed10b664a824d1c7d0a9e21e81c9266600640bc842d1c3639b472b8c7d016e3084055872509d60da461d82a71fc910f600c82ef1cb910b654994b888575c1ca7783f280630e2c282838b00610f6673a8984876717e452e434f8a060c6639e896e85df0c6474f427386ca0b04389863a849b0da43524031951601e41c3824d006233d46728ce919c2006473a8cf704e6329a018c24d265600c42b495a1110a49d49a9942306c20bbc34682570ed20d3c0bc96bb084e21f44408567111e4a94ba082c1188219b46b4434f9d3a356c74c8c8508620b0409181f50cda029454a42ef9c8a)))) (q (q (ReplayFast.packedGroup 6 0x2a9401f8bdf18222d945cb885317d90b8e4ea82e2824f1ccc29588bf0a5a014c45785e0807f00fc1cf812682e716048e04127864a05cc2158127064a05cc01f82ef0c621e22192c03f02e6049c00c8bfb064a162c0b885690ace505c1c59437068a1b1459b82471002504a2b3c0190df90c9601f8173024e0bbe00c82ee824f049c192893f02e6153c0538a7d064a049c0b9854f0add0c962b3803f138e0c922b3c03f0ace1e642cc96270f111e660b9803f0ace162c3cc97b5245d1e6601f817317f6271ca1b8383072e1b1455d8d711861159e01f817305df05c49d68344830f0bbc6fa4173807e05cc4028187064b0e5c1994173824e061c1928473070e05ca192c187024e0c943998566864b061c2398187064a049c1c5803f24124cec0b4852b004e0d141ce8387049e11342df86c511e23a9a192c03f03720e5c4694187864a049c01f8799245e01acbda87330706061a3ccc38b007e1e2437880b51e451e261cb8ad88f0308bc4e746fdaf6a02da36cc17917291b061b793ee8d4b355c72d86d919050abe34a82af28c9192e39389208acf049c2b384728c63589c99894308c1300dc01d90a88bbb1ccc2a793da8bb31ccc38a87f9014e1d6a2eac5d52f4643b22eac18d03323eb226ed12d21fe062c7ed43f18d8a1b0c209868f07e112c6074957e88df12c4ade846f225912c6938912c85af56ec199409d917228143af403f807e02740e482d70962049c26e8473157a15a4b1c45a995fe064487644dda41248540b942d7813a00fc16b84b1a51e0e640e4848bab7a0cce19985fa85af00fc1cc809d0392049c1c1838702e6098c6184173a41204bc46294170ace52fc0b9852a813b00fc1d0809c842f22fc2589784813b00fc04e821705ae0e3619983990bf50cce60e8fbf033641ba16bc127013a00fc10b95bd05ad0b9e89b858523810b5e1c58473157a1bc4a3d829d1e460e3405a4217a41204bc94792150121082e0c6905e807f082c01f81c10392049c0d6839b136e22fcbc284110291082e01f839b070607241c5856f0b4647220cad0b7222e06448e441018baa465a069c5dd1e2d02fe1998cc8816b23c414e89ba807f085c507876b070e0e0c1d581270a1600fc2398c1f2e0e06cc0da877f0f02277c05a81950afe15342a886310ad20404a3584a50c66596c1138a4d017e146c06940bf9616002c4eb80bf158e171a0cac0b5141e0eac00c8383013a049c1c5800d1309034e28f85a90f3102d610b803f08e606d400581b313be283c1d597070f021dfc60f876b070e0e0c093852b016a15fc2b4946b2abe16a452689ef0916300456a87bb0806082a05ac217007e11cc0d981270a56283c1d597070f021dfc0da80190ed60e1c1c1838b01a602d479140d3a8d616a205ac9df01a6307a01fc2170756283c00c838707060274093838b05ce065401f962700af0a7455e403fa8f61dac1b085990efe1e042b480b7286202d401f807d037200ac014802705ae147402b95db2c3207fc10e86fd15d24f94ae78ef309b90656a3d800d1d4e065455e829d071b142c0dc8ac1027e04f402b85852e220812173c2e7064b166c14e859685cf00641c582e72c4e28ca173c01907162af414e8a32842f283c00c838707164a3c90481270372159ca0b87390a563ba49748a32817f450c8379141202e432457480be840b43b4173901682e71ce477440d393de160c1058c00813b027409381a9070606cc94780d3040a0adc15c81730a9a154431942058f1219dc1c3809d070651ac1a48789013a06a40698111286206cc94781b5024e142c351857f13d2277c4f78c1f180206fc24587d30fae1efc40388ad0d820aa2088c5692dc9034e04e83830f120e1c06981110cee1a92069c127013a0e0c0d98789251e00640da81a90716034c15c83992b7a1e1445f97850822085c91c95bd024e3d6c25283f10d1e4ed4aef8f230bf617641c68d45160a33ea069c09d03661e249478019036a06a41c58f23032a034c102420ba2f21f6454c8608840b15b419240d3813a06a43c4801907160e0c791819503664a3c1c381b5090651ac1c580191e460eac4ef970704161dfc22c80d30c9608120cad22f2c4e488c47840d393be0e2c4f78c1f1802082c4a084590d82192c0ca80d31f960c6c7ed4799939a277c4f78c1f18023d1c7718a991e650446a35811082e714ac0b9859b00a6295a3c4c3830f12098c04e95bd073206a42fd928f01391e2604e838303522a1a352d46b06910c9644e88a90d4a221c54c8aa0841727bc2c289fa813b0274192820a89ab062c99b4325a8f6049c0d78399070622dc2b386df0f0a098c111420b813a0e8404e82b7024e082c0dc804f14c2297a105c09d041658e41cc856d14fd082e04e82b905660e2c1cc838309aa006491c87891e46231445b938708ae1e64618838d103e35d41b48915064a326c687820b19f513561c1809d0732098c61892090371034e1748c4b1a12398c6d7409d824e027426a80d28bab464c810918f130243e226ac1c1039206b41cd8785117e1aa40a443498f5a0872155c6491e4d034e26a8127013a1a8c28581af070606b41cd838701a60fac2ea943f04c6258c8c1910321ae456c7f08349029e041c09a82670555175626a87b5013908963498e4d0d85034e04e940d0baa0e1c04e84d5038a070433c84c90f6a) (q (ReplayFast.packedGroup 6 0x2d3c5cd8c0b182a1f7cbc18b82819314442878643269d02ce084859b00060e2409680c9297a0e1426582ef0e02133425c84c7084e2e8c5c68b4306da05e40599346899b2edc5d28b8f0da62d12263c2ef0e0215f425ccb9f17122cfc337941a85df2efc5f7857d17c103262b984c708c24de41c2818305de1cdc064970c85df4de45588ab90afa0752096c59b00064de49df95e7070a15cc26684c70ef616e43af871726022a1a084c59b00064c2c88e937907120e140848bf109821f7c60a812d1d02338c6f48e852f06367a096c7df097213ac096882f10fe590c5d7412d8fbe130429b8c1117062d3cbc18b9a8213000c2cd930b223a13049bc8ab10006166c1c28c2707124c2c88e84b909824de424e812d0212172417786fd170e2dbc5d48ced1679172661381090b920bbc4e18bdc8b931c0427582ef13861b643f74109954a198c5268663084a0422096c0030b360e140c18389261612e42609379093a2c8c2e48701154223844288883025a2e8c5d58b6f0a1a2ea2096c7010cde1a7c49f80a515d61aac09687f88b93166c25c8003223a17245d6493f9696506c5cb45c9884a19bc2cd8003070a309c1c484b9261644742609379154a04266048a97169a2e642d0887d04ae2bac44740038212000c750412182ee312a084c59b0212048212dc4c12b3504862cd800317f615cc228845f08c2048422c825b1d3a356c74f8e5d15da2aea12dc4b9093a172474e8e471d3e198c342949111c2220c35585e90bf22b52090c4cd098e048401f893f097211cc12d818297f7166c2bf857309722f2e27f959a976b0d5c1d548e78b42095c473400380062ed42bf8c19007e13fc9e585bc976b000c1c18c188fbf05e45cd44898fbe1222429c7df10a520a63ef882881331f7c04c42fb8fbe0bea55ac7df156929963ef9756852f1f7c14b4a0f8fbe5b7217ac7df05e9178e3ef85e283df1f7c0f741638fbe058a4a6c7df1299033e3ef80ce93eb1f7c4fa47e18fbe1f822d8c7df0b61268e3ef95c2932f1f7cb3b48c78fbe2992050c7df01410c163ef830491871f7cad646af8fbe268a144c7df05110c0e3ef830285ef1f7c17b465d8fbe496231ec7df29d118d63ef94048c271f7c89d45d78fbe521226ec7df2901097e3ef944a84431f7c463410f8fbe043a0b4c7df0cb9000e2cd857308c2132c26384cd0972116412f84cb098e133425c849d0afe000c01f84ff00124f2c0ed89850d0a198c0b48a0f11c22364441887709b61aac2f485f9132e5a9cb5d8e0482d339b47068db906da05e41618634800715fc0c188890442175cacd850b044643b488a8fad08e6442c183815b01c23bc40b4840321e2430426e823300050886444877b0c26168cacd87330eb61bfc38b82210eea236443b84db0c7a59645ea463d9c86374c69b961d0c7a1e3a309d3c12b35097e230845f08a2097a090c7330241097e1c1959b04b6097c2ebc9d31825097e24e837704460ccc0ba816907562f545e18c13053e21e4342866311661aba12dc7df0ede1dec399875f247e22e446185d70c26197409d825b04ba097a461c8c325f52cdeace852a96470cdc19c89be962b129c5f74ab995722ef2589cb730a1a2f3257fccb919b232a40bb8cd495fb2fbc2538bc695f72e245df8bb302ee2dc257cc67929bd265e6f08e4302f2109c342899718f92bb646f88112d72369256ad3c51d312b1e380870b1cd92aeea48948d0e1634ea55ccbbb177e2ed42868b7095632f5c5bb8beb17da14345f74aa1a9224c545d5442d82f210b254bcbad17322fbc6108be085db02ac176412f94b63062096c73f09b9020e096812f005e020c1e74a6d86ee269252fc37514bd298612b8253163d297e1b68b1e94bb0e741864a5b86ea2cd2277c4ef26c91436380949111be21d43b286830be214344d84a4f8e4628ea526ccd11b8e4f84693420d841a174a523d6ad166928fe2bf84fe94771a0cbb84a0fa93e283ca4842818b4217c414049d396d62f545c28c1913d60dcc09182bf0cc6274a519cf75182d285636b8aba941f0db463c49fb97be2dfc6088bcf2efa2e5a4f7cb9d2efa2e124f5cb6b182e0c9c5c249d98dce311a4e3cbcb25ca2f4a4a5c14d037d05a60b489c68693252c1a445dd93b21b122ecc5dd0bb127a60528b12936f053c4db48af8aa622ba227c44f15f5275e01d8ef692731cb449c46038102180a27cc76509f127560e48a6c8d371a6c56c49cd8e36293a4aac3fd12a926de1168a14933f19ac4cf48af917e22ba4b1c7850c4925760b380f52b7d25060d59254814f153c053492184920c3248fc513130112fe1b484be922b044c2db48e3804201b4094448981ee122405b48d386d20dd45cd48c5af3a2bf20b4c169066e2ac2454d43f152e087244ec6910f1112a623d84a8910f501c4e842c58e020b12429c6b11b55179e34885e6903f50fc54b935a900f0ae43288649142e186435e84152e8d200652482aa8ff327ac8a241bd837a2a5c13042a99046201c15447d9962a25723ebc5a714f91eee5c28727182d1ed620787988f5b05e45cc45a980565952105cc310b52082c83747a5825e11ca3ccc4610f491e2636294670d851bf61b98af88c631b0c2f0c6c50d1e18aa215c42b1731175600680d08acf0e841cc88b684471754111452d923e2eb2215c17917dd0c963ef947485df) (ReplayFast.packedGroup 6 0x243ac889b071202442f4838b07320e141d0829f0cba00744828b9500321d5c5318cc7198a32ec385887e8eaf226444f87930f361d5c6638cc52ede32ea3abc2110ead1976397876d0cb91d5e3458756914b00249df88950eb205ac53b48a3944e000c1398a289137579c3f7c38500ea1fbc1cc838b07120e142e692431676084452f9170910f000c2cb487f8d0649ba33fc23f0cfd219e1cc92752c72159a3fec8f10fef1fdc38e47ef870a1fbc03a47f7ab52182a3f7c38b07120e1459d838b070a2e643458211073a0e641c5838507422e6c91c8b932bf6227c3cd875794c21d5a3f3c38b070a240c1ce839907160e241d087e711fe33043f787f706d623ba3fbc7fd0fee269c0bb89928ffb2bdc0bb8a8c8fef095c108868b0eae1ff444d8929124648e4afd89168fdf00641b689288fcf0e2c1c4829f0fde1f9c47947ef871623fa3f3ccc10f1a246a3bac88711590c163998305247d1d5e96783aa8e3f013c975471581a24efa369c1fd00d11b4691c881a81ab03545d145958006165206ac38b1c3901e69c4807901a9106699385690996288c38d84312c6e1b14347956b083200ac315807d01611b0633b8ca28d3f295c50b86c285031c8c1404685860204a4017871e8cff50fc48c46438d0a22922a0c0090e660cec9dd87590aaa29da23dc8db0729004606f847b002114562a68551142d143e38094d488fb000c2c584c30aa2153450b86c7025e1eec3b885732f62288c3478395182e17a429a87010eca2e142878bd516a23034272847d14c62dac951837711a25d6c1d5450f8e02369474d8ce914c622643c988cd190914263498496898704bc24484c3070a1dc42b9877117aa304c5f28c17158e52443f389d311be17e4004886310ea301c33e966a89871224001812f0ee2143c4be448989120e143b787710ae6253cacd4489825e000c2c58a8f0ee225f4944937906aa0e64348876d0ae6060c2448541098622da1aac6a9113904be09783830a0904be001854f06aa1414097864282c72414606412f81a22f5406885350eca1c2cbf98be50e5a04bc5b58123057e140c4338508825f198c3b7877106ee0e040b1812f166a2d440f587752bde1452321c3550006153c0688b8487831c2cba483c086ab000c2a78a3f06aa14142dcc385182516ce6338de68a0b000c282854f147d1416001854f0a0a4de45f289ef17a9143e06889fa8a0b000c2a78a3f06aa000c2a7850501a21dc44fd45058a0a000c2a7858b03060e54acd842f11761a84a3d8491255200bca8b8472877308d48ae435586aa1834001858b0aae156436343558006579c2ac85570a9e162c2a58a170d8e25943a787550e9a0eac287838306aa0ee4bef959a8a1f000c2a795e70a0a5ec451f83948a0b1dc42b944cd842245e225cc6750c321af2224cbb30afa2f12059c0b319ed0c7e1f69381253a124c323807b04410c6694e840f2b3a4bb4b8643158d0a1a1c57f42ed82ee2d4a139c5050755027e21288a680f3027c0b4400384e6000c2b4876b0afe00fc00480790b364de4aeb8391054e52f439b930b062a0c0c23984a503662cda03cc273007e000c73a82730a1e000c2b4857f00f200fc2cd95d706fa0bb445b8ef103723bb429542ed807e0df49eb83870892592c586943884e70bb400183190ad20c7c176800304e60c6425c8bc7162a52f45eb871511461cbc88e85c30eae2fac5db8be90bd222f4387866b078616ca176c00306320bb42b484cc85db000c13983190972190c25c867f2cf221f442881790ad239d400c84c70b720bb233fc179297a2f1473a801909d630845ad8b7317a20d943968c3a8c872e2c3b386770d2252f42b4876b171a2db473a801916aa2c7c5078b9902460afc05585391da25d6218fcdbf1c32006418f44b989722f1c00c8b148b730d94055853784aa203a25cc569097213365c38ba1003216e225cc4c70ad2060c25c80ab003213340bc842d06d2095429b824d101e2d9229bcbcf0d0e0e245a044cd96aa2e2c5cc8b6d06de0afc39383271436168403a44b9897214dc26680190b932e1c2dccb6f02ee2eb2266c4cd1b7914de6268c65003231140bb8c6c8973131c055853700325fb425c8179049a0da412a967105862dfa25ccb97173212e45c94537898e2e2c266c17906d20df488344c7963e2c9458e8177069f00645984319870a09ce001834f0a1e15a413986771bea3974b338c850c760da412a880f27ae356a139c56904e50bb62128b1b01560bb479d84cd16c509ce5ea88891762591c43d886309ca39d400c94230a6e048c28184c710f620446308c95063209ca29bc0191cea591c43e8851084a310405586731e7623d42668d688a1f0dec00144cd8cee48e438d84cd06c21b447d384fd27dd133693d95f72c31131e05586c0897317e44de4449841619fc199434f800615a42cd837b069e10e600c95e2869f304c00c834f030f061c72e434f8cca060c24e80191112109421c95d704460df4a1184b909ca591c43e887b10a2218c408844901563184620895b02460d3a25ccc3918f910e600c8e6d1c1a093464a42d785ae082a177c179171502ce6708c751991000e001838b0165034e93d843881930324069412d8fee31c2084cb9b182a2f4c0bb8b82816702cc0848003025a0bbca5e8bf1178215f45f142ef87124de41c28bf11822))) (q (ReplayFast.packedGroup 6 0x101c98e827f0f8a1ecc1e5908d2b12063c7e9956708ca024caaf89fc879746742c691990a2207cc87c810704fe1f143d9857f0912465c0b388e312ba3f4c3a583cb01de221481043cb880e0544023851104fe1efc2dd82270f8a216c00983cb0882463c20691bd2326467c23c85f712a90f2e1139539096a464c3008a05233d09c61ab918683e74674a7d908d03e6463c24491970afe16348cc8511080e09c48108a8310d222b48c987c52abe216c21d8fde84e353ec8469197034e51ec4d085e51fa61a8423b874b079610ec1388183262615ca1e5c4070a2204140a58037008e12bc425851910b21f0c09b832906c70e7c8bf41f3877a53ec0f995890b1a46720f9d4fb211a052c244919708ae15fc26681f328f63f4c3a5919d0b1a0d8c8cc41f38912465ca7d908d0296133422b84010076011c2bf8a83095e212c42c8857044e1ee441d89d107960b6c0f9880b22a1133623b85e508fe408222bc43b0882115a244c58f2339115ebb48fd287ab500481043d3880a467a1e2d25528f60bf21b1c51113c90cf61278a0486130c24811847920490c2623f8a3085933efc2c18ff6856b1a1c2f888b12ee509ce2f68832847b1a64941816925022c020e1c1cd0396021a04fc6bb0b3902462a78733013e2bc4372852f0ebe024436284d109a61dea048c1c30a9e027c3af824b0e662bc4372852f0686000c52b80908387153c15a409f803200942b9854f047a1884311860d13e2165c40c8760804b132c01286230c42027c139854f0e821c7c0e14273947e027e13984cb0b36027c13982b58e3e224a04fc4cb056a082404f845728f61424acd42b58996164c139c09f004a188c310854f0412568413995232dca130c60c42738412153c66b959a813f027c1398893013e08242bf8cd70e3e2f2a139c4cb0b35082634880071445027e01284cb15f2153c3a6928918a215fc5e54025813e224cb9e84cb17ce0094238806d00de01c4aa9409fae7a132c5f3802508e216742ac8557013e01bcaa9409fae7a132c012859d0aae2f9c238867908d603dc51382452b960f4c01592fe804b0094265809e804b132c33c86bd2e7a15642ab86c7056e0824012802311c6554c23a83d300d207fc1cc8bc88413155c2ac973d0cf21af412587532aa611d4363833b004a008c5849582813f5cf42cd83a9264502463af83a90b3901de28e851b09e213cc37985530e66155403b80a70a9e142c23b84910c8e196c217920112fe15ac8f6919d23ce476c8708a810dee03ac4d6803b1072024411380670296053c85b91ad067a58a2048c5550aa601344fb88151ff603bc6ce405980b20a3a00ec41f0c6e021a003c2c9003a0e2c1c48385012209cc52c809f0fba14c415a95b704124de400342b5871609cc048809f07422b4c29888f08413598426682e6813f00741c58389070a09cc52c825701220b243b487e707320e8414f8505151e2a4c15d86910fde042424482b502d657542b084b926be0f5452182e70412027c57e42b58fce0e2413980910a0a2a4c54782bb07420e2c1c283990fde0424244869a84e70244164801d0fce0e741cc838b07120e8413982b50006227a15ac0190ab203442ab8a1717be2cbc5e78c1106d65af2139c091059200743f3839d07320e2c1c48385074209cc1ee9227056a2b72139c0190e5e09cc3ad875f277e1c5c2f4836325ea23da15ac01905860a7c15c82b70b861e6c1b182b5105a4a943f988e5138e0c24602973910350c269728b3311ae2da2048d4bd26160b2400e87e707160e241c283a1053e02442c49379110e0f142a78a5905ce1e341b58b2502ee2cc2173cc0902ee2f32048c389132a0244985801d07320e2c1c283a106120b9c00c84c715a615941b492f4878b1da46088b33169e2f045f88c0b04aa199c21388a685cf4c2c1c4899506120244164801d073a0e641c5838507421db414f937911b6490c1e282e706c600244d1866515c62ff2332cb050e2216145d342e785ce19921e2cad30aca0f12338d01d06364022332cb470f1a2fda1e2d30b0e6e1a5c34883c48b131cdc3f3838b070a0e843b68887030616c443343c5878a23c218ac67115490b2600e838b07120b2418a8b7717021c0459c82570fe914f640692d48a0b0e843f38886862b0b2400e87e7073a0e641c5838907420c542828b7f0eae2de2282c2b9056e170c3cd88a3148634149f08cac862b1cbc164801d073a0e641c583890742141418a928916fd0c562bf872f01a2447418a4505871612869858588878b2c0c18c4315853e4efc3ad875f0dfe17a41e28b7925ea0d9c937868719310b26164839907161fbc5c142c987160b2400c8b8285930e2c5bf801d0fce0e641c48385074214f42828b83247249d418a8b7116de2ce43b4825716e6128433282c916f5141698585048a7b14f438e95a91b2914f61c58b7f07120e6400e853d0cc221fc1c58b828a7b14f45c1887fa4722dea29ecb8116fe2ce42fc859f0ed20a7c12b86870d5a22d4459887523fa14f45ba930b16e2109c5bb401d87160e1400e8b6c8fdf57d43c2479b8b861cbc452450581a2221a00ec7e7073a0e641c58389070a0e843f78019113600743cd887f0a0a227c32e8b96913f09cc2ce487f932a44741848b9106c60b9a3cdc7ef00320e2c1c28b9a8eaf221c32ec54f01a100763f7839d0e5e) (q (ReplayFast.packedGroup 6 0x465c01f8049115209e40604133864204c401f8085224e46740248f3d0636459409982fd11520a4c14d8325286104ce042912700223cf4aa091990b062a2c182871d2f3a182a080c0b9010a05d40dc8ef102ea022e55f8085834e02148cc840d219a0044045850b0a2e464c20881a0811702e40d480852332022c20d841708220402045c0490abe06a420690cd21f2041c0299193090a022c3e2821506c5022e3d988492aa2549c4d68fd3232e0f348c740858022103486681a921f2018c8cb839b230e467414e81931fa5018e288858107a1017e0ee956e8093021484680632332012487c8011035206cc89390cd233a010e021805e810b012487c80812871018e031804905c1018e04080850022159402490f9224e55048468063014e065c8c34063a24e012487c919d2a820044545858500bf465cadd82fc8093018c02480110266093c893840d219a053c08383c71516142c09a87c910ba017c8cc83d1051e465c201808a80bf093c8938011078e2a2c02f8f3d03210f1e12791270266018c02f8f3d078e0f248cc81918a3e0e6c8c381910b6242321e3c13300c60f1c8cc83c98b0246742309196878f00441ee424f8266018c127832f88c24672127c24f001601240ac813300c605d4113807d0022465ca278a8b0a1602c48ce8ab7004e11940fd951710e646648c4828e849f51ec09941fb88c211948cb84b1231d04ce7e992b1065e449a031c06302ea01f405b8c2e80c7018c810800b02ea04cca068fd28267012420690cd029e01f4008805f044e021401a80d903f6465c26b84772abe55448c787b102660f4c3b141fb81b2029401a8049081a43340a7805f044e07ec3c887af08fe287a0fdc4010317557c8c7406380c606bc8934063a8024ac202fd19300be062c87c81fb224e012420690cd020e08543e287b300c63f4c8ce87a1053a4084a93919680c7062c87c80350092464c0fd9127081a433408382150f8a21240a7805f00fa0214008824f00c61d2c26b84770a2e0f7c4d683ad079e463a127c04b044e01f40428011139e4a448cf83fd07f20fec8cc918f232e5be430d84de842b1034866814f1d9d07ee0c592e100be01f405b418b8366017c8c9807d286a062c0d4912683173f4c0708035219a01241138517036a408424295510f621f0c3f4821b23325504846408b88ba463a02fd19d2326012c024822700be3f4c01a808b224e1034866814f0316465c3a583fb0f2206a43d790f92a4e069a0c5c0490116449c20690cd029e017c7e98035232611648c781a921f2041c0c580d9034f06bc810418b87f2012c113801125221f1413b81352332142c1ee408b80be3f4c040818b21f250e417e405f8876464c024846108ca465c8c7805f224e056407484790115017e8c983af00921034866814f0e92022c54181a700be43e2045c04b080200ec11387911086251c04080850022560442589d727650126040807d010a45fc5048247049e45948a8919f03a60e7c89384cd0792022c8cb81fb2326012421d919d08ca463c56283af078e20fc41b87eb108608541f0827908ee19144094049a32e093c1e4824722a201f4042808114124594113807d286a43e424480e9007201243c887af2a4e0f520fdc4cd00fa02dc8bf8247049e13348ce919f03f61194c0241fba2fe093c26683c9048e454401c807d010a0204504916500920e7c893808b232e03a411383ff0f3e1f6c22b81fa87ff05340ad8153219a4664aa2908c81171334042801101161e648ce408ba2fe13341e6808500220e7c893808b0f7a4672045c477048e093c562918f0792454401c807d010a020450491650092467c11380110d46120ca1a808b280243e481094290f6220d4423876307c2181c0a6815b23261cec86689b523310f268cf8011081210141ff9197231e464c1e488eb07621772266d17f073e0bfe7e9912705fa30bc0cc82ff230d12260a68153219a3bc4846432f832611a2099c08100224c2420690cd0266041c170c1a921f104ce20690cd0102021407e865522ca0c6c1249151029e089c09987c7104a0cbc17084698736461a22bc2db007d10361cd896d211a461c1ad83c5832243e20f9c5230a3a0bda049c41d0ca90046008919c8117038406d83d51fa5004604990cd0afe022c8cc858d0b163bc48939197211a03a40a9840d157e0f1481081f30a42464c1fd80110f450f160d883c4881b142c04591990b1a024c8668ef1211a07ce8938093219a05940c4954b21f1022e04990cd009e14d4001858f232e101c2bf808b01ea51ec810847f03e643e442a843b016d07ce0898095034a0602045c093219a013c29a800303e6022c1adc113034a4e720f9c0931de24332049c57f0262024c893919d03e6465c2c591990a22000c026801f0e3e54044878fd3054e06641da918683e70d6c0f98093233a238c001435b86b640840f98093224e3cf4aa0816b21f211fc949850b0a2e464ca8b85b108220154017953486b751ec02681f3012646741ad8c2e8797550487c435baa82000a0f9c093224e0bf48468093224e07cc8cc818928f643e4049919d0796145c8c984110a16449c098857f1e7a065c8c3840d076a0d6ca18846924f6184a206c2a703050f2e049912701d205342bf8edd115907ce049849d0a6a166a049c57f0912465c0f990f9020e46742c691990a22) (ReplayFast.packedGroup 6 0x1ac03b838b039d01de6b1871f009a013c0bf81b900ee022c2bb891082ff008400f8385071605fa095ca8b01150326036806b00a6008400f802300de01c4064838103ba00641bc8e7526261e14095803f01621b7c37381d70c5606041af8567208107760648385162d0326064801903b9032606481dd92520e2c58b40c99cea0774064893712f625244a18971127a33041b28327063a259a064ce75003e01ac05881f303f626cc16080c883f739d4035801f016207cc16180c99cea01ac00f80b103e609541b4802300de07fc1308021007e05fc036812b0cee1dac029804f00e2159c1ca834b19821a447ee882d0c5622740b4935324721c6cb7b849d08a211ec1cd95e90d9a032406a41f380de01b41a28021003e00fc0bf812b13e628d44dc832708e60e6c17141dd80da01ac010801f00de0acc34a8387016205fc0ee8a3913e61e5400c8e75146a04ac1a289b9064e11ccb15858f039d07761c48b17141a00645888177153d01de026804f00ed06de028804f21b2069e8b8831b234504e648489110afa243a098c66b0261046e029804f156503e6150897a81e301b4035806f00e224b41c389ae818f436c23f900680ef06e4487405b8e561b3a019d7351821005e39c869925064f9cb5a8243083e005c2a880c7137e021c968849101e2259200bc0772f7605949f395e10e721a64b5a93e7083e4a0c12180772f760594043860d0e9e04e407c84bd002e482ca438a19086a10dc2eb84dd028600cc16a805a81f31244b078657134501de9f3841f2506090c39c86992d6a069caf0808702721d54053851d0df61bcc37284770a1601dc25e801701f2366c2ec92530ad60c344a6811a834f147437293e7083e1a6428585cd02d606dc24893c71b9a191c0d341b79e5a1b949f385cd032e5384b8a86b507ae142c0d3d3170ad642dc8ed91e721c20fe41d78d48832f1bcc37293e725061a64b3a8933085e19f424d8169052a08f203bc6e500ee124a063d3e7083e4a0c12187390d325ad42a793210aa24f944df84a3010e12442498dcd0c8e031c4bb943f0dca172a0c8c1792f01062ebc8877682870024525881682730fb49b7413386da0942098c4e5084a4d8a08bcb671ae9044e232856281f703bc07d84c50d2601f403f878907da1252080c23704761ab2076c76b0cee231a060c53d0a464e9a045c08b01822ff40768b9106da04045a382c716f104061c48bfe81db0e145ff40c180321fda045cbff07122d1c04583851721022e5fc8bff16f22cac04597d7254a239406085e9000e2ffc5fc8b2b01161a447ee86bf17fa19d49728bf481832fe45ff8b791656022cbeb882d2546298c9bc8bf681730ddc1678ade81375b143af408b86de0dd45b08e7517f9012608581f302890116022806d00e201bc0359546808b011481383970092405c7c08199205d0126022839f204d011602288e32006013c804804900a219c44d4814f203a08b449a4045804601bc16d804503fe4062022c2db00890126029903b009e145c804404580da008408b4043860253e2008c043224e11a4021912700220114024908d1d9a1b8c7e981932ba243e2024c049230e022c0cd8fd28117010c8938049230e03d491783c48093010c1cd91268087012487c804323320114008919d2a82423417e81972b7651ec8c39197204211fc2c28bb9044a2fe400685d505b1012602191990376004479e8175185e2adca8b80270d961f82021c1bb008a010c2858511219a583455f82fd02862ed448a40438022160c0228bd90a6a3cf402490cd00860c143fb4043a33a06ec008908d00862afa024c1bb008a49548468abf05fa065c08982710b6d01160088f3d010a449c022902101824334023814d009246640458fd3006a038405c919701da43e404d919d0b06144408088fb0976113422f845108b21a548c7816908060a5414782ff10e61f649484101809246640608085224e160c008852b151503b6042912701164ac205cc0492332030486680110172018c87c40b980924664042912701160304866801105fe04e4099917e811701248cc8085224e022c8cb85870171022e0229021011601248cc80c1219a144c8c98011065e23ea05cc0110172022e02290212802022c3e4885d0f8a01248cc8085224e0304866814d008e00448ce81fb0b060194147408b808a408407680c1219a02148938533245e43e2024c045204201240459197002e05ac8468045204202148938189036a43e2045c045204206d404583cb02d6021489392b1018243340229021010a449c02480ed13ee29d420b9193231e145caa484990a65030602281b7204102e62858a8a808b040487c804503664332022c03f00120214893919d020243e406d80b900223cf4098804522fe0bfc04a95bb232e03048cc9541211a065c8c383b5109e16144cb91930a3e2a2a060c10121f20214893919d008a45fc17f95bb232e053406d80110b0e101c545850b00b101160429127029a00fc16d919d020243e406d8045002204cc0609541233204e48cb95bb1fa606648c3830722a209ac70194492a220ff48c795b1232504e60a68587080e2a2c2858139191a0a3a060c10121f204cc1908085224e05348ce908d05fa00dca8495bb0f8a465c3d9818b01821f620c5c045124e07ec4e5818b2325030608090f9010a449c8ce82fd2b76))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c045409b873e000a002c0e908f2001204cc107130d00f62c780028047008c1a2809a804716bc090803d004600fc44482cd03061a8c21d84cb013215a43609275083210c488896372ba64c141d186b1074e25bc2ef900b03f217cc51690eb154e443c06d84a88133048401e84cb03ea008c2d1803f1112060c04c837f20ad0b3601f80250a960bf2151d27508320e9c0884099807e0c740918b6a8057132c01285e11445008e1bd803d024216bc04d82a30742132c0e68023007e1dbc4a7802b0d8a0be42ef956b005e4e7404c402b807e1dbc4a786792ac200ac013939d07420fc404cc52b2b35008e265876f0b1a10c401195610c520262151c03d02420dec04d97b1099616bc18e803f0ede13944ce859f0b3614d4b728295192e33e484b894f0cda094c2818e5312ae21920fad417287a166a04dc03f007a04842d7856f13121cd201ec363054600f400c81f501364e44762409b85460bfc1b1831d09ca16bc4ce809a83eb0bfc1b181f5007a0c7416683711be6238446f87f310224bbc1298cb5057e10a2166c2a300320bfc1b1866d007a16bc18e8ec519f21a1c1668eab05ba3b049ca963f0ba10b7600c8ec50af2394c16e88b5088e17a46b642dd803213943b3836f1b750b3615181212b420d8c01e82ff063a19b427285af133a167c3b383d901363b1467c83ef04a63d246dd87f10fda0d2c9ca836f1ca5026e09181f51e4a37cc17885e911be0c84431809a85470a8c152c03f18250a8e18e82ff007a0d141518ec719ee57cc64a42a389ca167c3b385f9119232d42fc87670b3e13944648dbb0d0e17e43b3859f09ca232433085af133a4e2c93793e307ce238446f82a5054626344418863102221d416e86ab059a282cabf882306e61b541da84fd0e7a0baa1dac7790c5e1b221a2c345072300fc1bd8b9c807b00f41bd83451c1600f417f831d09ca167c3b38c6100323834621888b12a6360201ec2ff068a0c741c08e0b0722383c33084e50ece31842d18df31e4a00f446f85e90bd6109c5ca8dd327ce36042fe8dea872300fc444436f908217f475896ef1d150d8e01f8b3486971d9c2138642868b0d1c18e803f02f22dac1608365063e23649728c19065f00644be431f90ee136cb3f831e864b1394390431f89ca5b6a174d7bd10621e3a090c2ff0b5e0c94174812118de257c6e441218b5e0c9417482ff247616bc19282e9078619ac27282ff063e0c9463085af05d2048400c8c94864b0bfc01f837b176219ac5ea84e5078648ec18fd369192d0c7601f8bd4860b005ca6442ff807e2daa098c5970b3214d424e813085fb253c39a42e3a82e50f400142e18afa2e2216bc58d04a10b5659d838b1991065e34b876d0e720fb400b8977253a065c18f42c792663aa214bc0f3052d0986128859c83f72e841c58e1a8037006c34781fb00fa098200dc68f09a2006a158c1d70d8a167415c82b700d50abe72e838b178d050e2a8854d009e120cbfb804f2f7d005e1f68016801b00340a1401d801a00720e1c00d038503b600680ec855b00342ca429b801a221a14ac00d08f90a4e00685408503003425c4271801a0aba135c00d0a290986006869e84a300342614003801a000a097c00d025d093e0068806847b00344004215801a1bb2109c00d102907fe006855e83f7003463941f3801a18620eec00d1491076600689be83af003444941cf801a25120dbc00d13cd032e00680ca8303003449d417f801a29ea09cc00d14ed046e00689d48203003436340f9801a2282078c00d14ad03260068a52810f00345224077801a46f2038c00d146d01be00682ac80db0034515406b801a289a029c00d1441014600688aa809f003450b404d801a2842022c00d24ad00c6006808680474e1ca36402180422e0c00c8b7300422e0c9858b7501a20e145b68b8109c614e49bc8b8116fa17c43b486a3050247d45a997ed0c4900863b288f911fa1a749bc8b7d00420ac45c040218e02198c3b988df10ea238444192a30b421a0c2f889b11b1a1c8cb2496a3003e0404355815d0842576444787e504f60764109401f8d0617c451d94cf0d550036006806d00d601bc038801f0192003400f804d00a601442498030803f00841c5801f001a0084068857f00a201b403581cf11e10086026805300a2124c3ff401f809a014c0288493008a03c2006c00d003e242402881dc803f0144222400d801a0724026804f02fe06e2006c051008a014c010801f0046013403b83e90e3e0034078cae914cd01de0368021025201dc036806b00de01c4aa3833280ef0144026805300da01ac0e78493071601da042c2d714f901460288021003e1f3461b8051810a01b40358051039e0e2c1d08011008a03c407c8b0680a30214029804f0afe16442c7852b09fe0142042c06b003e02c4471847280ef2ba45384045808a15fc09c807700da01ac029804f00de01c404285910a56032627f892c810b011409c8053009a4b4457481c91211014608d890e808b04e41cd8139073e032403b806d00d604e40e78051009a013c1d08383008a0214520836d036e502486c8ae122e104e609c801f0042075c0c041dd80a6013457441d7827205fe036806b00de01c41c18632827304e403b806d00d601bc038892c8273013c02681b880ef01dc2bf94bd00a60134968803182720e44018407780da) (ReplayFast.packedGroup 6 0x163c8e0808d0ac610ec7ef83c6811b002c08191c50a16001486c9107020e09fc3e4885d02a2018c8d98403017a0a3c8e4858f238250f4a3887c10f561efc0238fe5011a11042dd80e5046602b418083a904c902f62858103238a001486c9107020e09fc3e2852b00c646cc20181510016059c023857f0b0247248e09309081e07fc14e82271fca02f47739187205e013c25d410b83524c22081c1030a9a4724a0b8df70add040e7aa80e10015018e0058f5500c6105c070d1c90093059c2c6804880c7002c00290d9238a14ac1d880e12392543ca7d91c100c6441a070c00b01c23f9408982ff0b2503862bf8005117e14ac8e2850b0016059c86c8f5529f6557c883843b020e09fc3e2885b2392163c8e08303080e039425787391e21036e8e58043846a08bc8ae804322e1019e21d856c80b327242b7400ba26e3d54005857f0b0a160c8e091c508361f82024c2f10b61002e024808b00163d5430595a90e3a2a2c39985b08093002c0b5800521b244dc7aa80490a1604a4aa085b1005e040c28f8b0f23761f148e482231092162ca9b91c1236611e4ac040498092002a025c345006101260b5800521b244dc7aa81292a8216c40178027020600e48dd851704462c3c8e495010f8a54dc8e088492a9246ca01cc41105fa4aa2005c29b000a2b948e290d9226e05340458a8b0a56472400591c12b620a748d98fe50806038402c400b800a43648e28ae5029a03a42038058800b002c00280490072012cb06829b1515012e01c8049000a002c042859b0255012600591370b0647142c291c1083600142bf8160801f03a400791c0807300140058a5507a1001600591371eaa055c01c91c50b0600148dd85270a4a012402595a92e26482438e810b00120bdc3ad404b801644dc01c91c50b06055c3054049801644dc01c91c50b06055c285813f009610ec03380492381019e0ad80e913ca56a428c404b800a557c8dd4005801644dc01c91c502b6160c0ab850b027e0ff4147886d108626b41ef91b3075a00148e08415079e012622e845915450016285813f007247141fe800b226e056c0ab8583051e21b442183e507be0eb44d691b310e6216c0748005096612bc2fa843b2caa472a01cc52123761474291816502ae002c89b803901b6019c2c291c12392106c2b28121029201241fc83cb2365012639d804b02ca002c89b804923961d5404391a3002208dc22b855a809305940058f55031e468c0248084831f17a41908759001200fa0a4c0e1078a3f92090c15702ca002c89b80db00ce16148e0841b23923d5406081490add019e00583d100ce4704005913723925504add84f680cf055c04581570c1656a438e813f0a1614848dd85230a3a00e4005913701d2019c1138213093a583c0908e4880733d5401b8039213e457417d920880cf0fec025884b00ce10ec41c818e82af069400581570b36514c1e841a5801606cc1e8418fab0255648d983ad2cb5055e005818e81b7059400591371eaa05640a991a30092427a007c0e101b6003c7f28ecb205d04fe09f800b02ae063e1e491c882af002c09f84772382166c23c828a827f04fc0ab8a8b027e002c89b85850b0647048e2841b02c305942ae41579de2002c89b808b0b0a02148e0413f801644dc09f8157238a160c0454157827e11dc7aa8521237611e424291c1205e106c067413f88ee002c89b813d027e16142c191c12392471420d83d50aca40bc4488a12827f002c778860b2b521c7409f83d5205e06c4105413f8e6611dcb8991c9027e177c92d826926fd04fe8dd852908f213c4a8791c0801f3d5407380e101b6461c7f2902f2802191422984630511002e4b6800f238a04fc8e084070b02427c0ab902f08fe002c0d2910715e6215421d940c801704fc8e0800f238a1604045813f2382055c817847f001e002c2c94157a13e51ec0b0400b827e4704005902f01be063c7f2800f238a427c0ab8037027e4704203858106b6142c1cf83a12346004411b82f32b0e212cb899733087616a4ab3418fa13e063c1e9416195e60f4a09fc35b07ae441c8e48161027e51c4175909e82c30d8c0b043d9891a46ea1ebc36301fa17ba1adc1ad281505860b0930885d70a7457941abae26113c20a84590f06135caaf86da801f003c08ac58d2391003e0b083d7001e045409f9308822b05840d68140801f0d6c88383d70a4246ec28591c1001e06ac09f902f130246cc8e4947105d6427c0c78fe4801f0f5c29091bb238211e41fd804b0a3a148c28581611eaa4b5492a802f022a427c01b83a1002203ac00791b3135a20e41cf91a304660554033400f882e58d4007856487af06b49d343d588ee1214145c4e9237508ce8d1822d046e08cc8b89187051645721e9c35b220d0d4e8d1823306a645721e8cef104150f2e22c96f9247215d21e4c58b00050f1ea3d902e878b03a406d91c92382540c81743b58b0a4724add91c086a7468c116823b22e20d4c8e543a785a60c321b7c3fd080646ec1d891b28517091414594d086c7163c8e4434b807e2a221a2c3371d5a0c32029c24500a50c7620d859103410bfe22e940c85fb1cc439c856085d7119417e427784ee126417542fd8b1a15b2178c55d0e661592175c51307c5078e28592c7051d05a61d895b508b655bc2ed81e3090e05a216ec58d0df10b3611f80528243)) (q (ReplayFast.packedGroup 6 0x3b4c0c98f4c80a72c7c0bc8b2880a31ccc053875a8087029c9e040159fea064c8e1400f801e3e6a009c41f0ca9003e0c990d680171f7c5f84005800a002c0a4913680170014005902f01b23f9406f91c1053a4722005d47b000a3f9407183a1230d001600791c5002605cc00a902f002615fc00791c5000a4364005909f020a052c021805123762b942c1827f226e47243e287c901fa06ac3da885d0eea3f94029854705b63b9c196803f2f26468a028c015205e003c8e2800521b2002c84f83fd10d1010e23b8015205e003c8e2800521b2002c84f810515ca09fc8e487c50f66554414e8fe4802b004c2bf800f238a3d542c091c100a200541fb83fd07b2033a00ac051001e47140098581238203cc8e48583226e0014572857f21b2002c84f814b006e011c7aa80152e26105422c950f0086033caaf83ad0f2211dca4791ba802b003c8e280130b02470402880f30b0644dc0028ae521b2002c84f8105029600dc023805d08ee12348dd8015135a46cc021805e802b003c0028ae5238a4364005909f020a052c01b8047108a210c3db886d024a151c00a91a3065a1e4202ec00b213e1794a198af3220d014600791c5002616048e080f30b0644dc0028ae521b2002c84f8105029600dc023827f0f821f143db80532522010c8d9845728f1010e20a822706a605b40184013801e0014572800f238a001486c800b213e04140298013263900561cf80428027018402e805300a2216400791c5000a4364005909f020a5c4c8e480132f3a000c2c791c100c600548174063801e4714005909f000a43644348fdf2bd646ea00ace790029018602e8053001e471400290d90016427c0a58037008e0bccac3979d0136472202ec053001e471400290d90016427c082814b006e011c02e805f8f221efc13f405da346003c8e2800521b2002c84f814b06a646ccb89854510da21bc3df87b713520c8ca3c4053801e471400290d90016427c082814b00ca101c201840b07fa0dbc8e091b3239646ec04282152346014c09b87c70f8220943db805d25b6274429f833080bb54a44ee84590189014e00290d91eaa0c6c0b4917080a3003c8e2800b213e001486c8f550f8626a402884070806102c1fe91c12366472c8dd808502d208540d34051800a4364005909f0f8626a400791c5258e052c01b95cd051e152419491c90136468a00ad1cb04720ea48c3400f801e01748dd400f802a01440058085238217ec0298065226e003c2bf800521b2427c082814b08f2145c4278135205e1f14a00885b2af501760058051041617ecade8053002208ac11c823122e2472c02f915c80a700540289137001e15fc00290d90016427c0a58037008e02148e080530ec61f544a5405387f610048dd91b30762014400585fb2a6e29f2028c1150029010e005947b0bf5005600a800521b2002c84f8043082e10448dd80510a2e22b2028d1b32382001486c87c510925522021c0152382001486c800b213e04140a5804302de06842b2850b0e7604d43e387c5104a01448d18053136e45c41668011046e0cd2028c00521b2002c84f814b006e011c02887550022472c0758409131d014e16d800521b2002c84f814b006e011c8d192db00a600440758237252255fc20491b3038e472a021c043220e00548e0913701d2001486c800b213e04140a585fb076a04ac285956c808744dc0058189213d005600a91070016427c1758194802b002c042816f0215002e0058015220e010c8e081670216002c02183632381005600290d9020e002c02191c100c6005418e800521b201848e24015802a01dc8e240158016010c8e08167002a40bc8e481af0119005600290d9020e002c02191c1011e01fc02e80d901ba3f948c3801505fe46ca00ac0432382002c0b3808723961f1c41287c1000a436400a9171010646ec207805123460c6c7a840838b9e09da00ac00b0086470407e8167000a43640238f55144a08fc20791bb075e09dc00a85cd03a2087c146828504be575a03fc08f000a43640a887c50f661f04083800b0086470407e8167008e3e0c13c807f230e021c8e5951b22ba09140188415081e46cc8dd803b075e09dc3c080150b9a45c40e8821e80ff001486c81510f66002c02191c101fa059c0238f4522e2024c8e5840b0472544477391b3079a3f92021c00b008602b488380d701de40bc03f91c5000a43640838ae508fe24c413f407f8016010c03f8f5501c1010e021807780c6002c8e4858d1631010e00290d9015a441c0838047238a0544203804300ee3f942dd87bf00c101de021800b2392471400290d902a202b48838107022646cca3d902f13961f14030cae504fd010e8e491c50016059c1138061006201dc7f281132366020c21d8043239628140f291ba808708ec02191a28107002c08991b3015a441c00290d90f4240bc48f91bb0826472c06d823b234501de113800b02ce026421d84412366020c1a9807706020ee48e5409980c24714203800521b202b48838107013202f425a8ae51332216205ec581238902668e2858100c24714203800521b202b488381070016059c572809904fe18043e294712396216c119833d2a7246ea056d4fb0015018e00594fb00c502362c7930880c7018c8d98103238a100c00290d902a2142c0059107020e09fc3e287c910b6217405e828f2392) (q (ReplayFast.packedGroup 6 0xb3c004825d0096038c127820114b9012e16786510c920134077804b01fa0e7c01889212081012e32882cf009a1924004806d01de1ce4078807d009503c6328876f156a0b3c32480ef06ba03b40ee9041075654c40788685062503c618088b681df107435f404b859e012c026c0eb067229b40b3804d075503b6076833f134a059c06f40ed867603b407581390ebd03b607e80de81d70b3c075920d059e03ac18781710626091c0bf40eb8706106c0b580eb01da00c407884c50b8252f439a40ed859e0e0ca41834481d70e0ca4180de81c7092c48340d9853623c454540d3874e51c2054ceb50b32022a051c3f526f2566a050c8112d7102365668acf03360012029c263007e0e840dd8a790c4a13d44e2808d00a60e4a04cc0fd1079013e1738b94808b0e640268045056e0e8434d816b009e06dc20b841f17ce028404c9638814301341d080450d36550453f404d809a01141d0859713761fda022c045014215fc2b740a1809a1fdc02283a1009a000c061826b09fe09442b98c1517e203ac5f1949d0e4a03cc0714045800e39d401f80a9014239d401f80a306f201141d08c228153028c73a803f008a0e8408880a90dad028e73a80450742028c1bd92752c720d2a051c0450742122c73a803f008a0e8400388b7014318fc39a4045814200fc1d094170006022c47883a1000e028401f94170006022c02282b3053a56dc05197890e69028e1d0804d05921fe4111852d15ea0e8c26a40a19cea02842b782b7009a0e84001826b0b1609445f180eb01dd02861d08383014215fc001826b054d028673a856e808b0e84aa08003131601141d09541000601343fb40458742550400182b7057223c40508805008a39d426485708143550408683a111e21ae435980a100060acc1cc80d90c7a028c22888ed0706034c076857081b30d740f3803f01b104561d095bd0719028e47880a30c79044e1c282d88123024451f410b83ae02441a18341021603c4ab282ac82170d0c07882b0820f00640128572820b000c164808a82070fb400b852a81e715f45f840ef97e203bc2be8bc081df2f4c27180ef26f23062077cc050a6a30546058aab0bda5e244198bae81d70e842cd826b17c653045f8857d178216644f6857281d3179c60c40e5839607341d081f30d89038e5e08e7506f62ecc5ac895b1711038631c803f06f60abc0c182ef222d026e21d863900a606ec04d805303760fcc31c843b00a606ec070803f0151038631c80e10cbe29fa070d43115b1026ea18896f1579014e04d80e1015618e401f911706f6014a070d1470c72547c04d80a501c20de406240e18c7200fc0c140a986f2060a04dc43b0fa2451a039c62d1669018e1bf806280d345b48c0827d2055012619d804d00d20eac4ff81d72bce09e4024839514da0b3c0b3835f26120aaa024c069067601341d581d70012152caf38279039e0e0c0e281af0ebe1d645e482930d521cc40248a8b05a2023cbe8406984f20ddc02180e3147e09e41bb80e30086579c00c8a8b00e60c1c034809b275e3a2a04dca4312a2026c38486528137095c10c931105862562039c04d067602a41bb80730d8a1d7c021809b2bce006418880e110e21ba4aeb857111ba0f7456140e1809a01cc02195e70dd2013419d875f2bce09bc349954f2df102a613c833b06ee013403980090ebe038c02187590e621aa41b095e7003207fc3698a8b04f203846d087450151038654580e111320394345821101d2325c7078e8b04aa24e2074c2110d16290c4a88257058624e410c87091cfd03967578b951d8219a4384822881c7579c1ca40a99b764b946d740738c1a010c1bb83612bce00640398db31b421ca430b85e92bce006413c80731b0236ec6d98daf25ca1a2c47088d9254621dc26d834d0dba174a039c6170bd2038444c8a6301523abc0398ec081c3481c3c997d71c1e4b9470240df809a0ddc0f040a98bd21834054404d800e013204dc6e716ad013602683a105720adc1ce809b0de101fe00c807e81bb1da461a40db82f20c7a06cca0114c900e628f803880430e2c01040d7807e1bf2067c72b041903363b589008187162c01e40bda7ce4a0c12183ed002e1a6424d8299043a1ce494e807b2a290276109809c815b0d940ce409f82b21baa02ec72709f101361cc82b9056e027c1d0839d01360134056816b12260174a0b40ad87320e8434d409f87420ae415b839d013601341cc8968813701ac001809f0ebd01361ce82b9056e084c3af81392b260accbba86210d6e1aec35889d90e664bc414982070122152c91f88b9027604f4110804d0cb6125c39a404d90a607a402683b6813319e423540938046301a047c0c306d2254202ec87100b9021e6a081771a2d02165cc80191735020e0c080870b2501fe91c896280ef060c0ca406384c6001202fc55700bd01864698b3280bf18743af405d912a04a40169427074d0056a3d911707e6306c00a81af2e6e009ca3840159836018403180ef1836059c0d7839b002a01744a0800f073e0fac766859303b21234247852b00be0a5c289864906be01dc124830d287901de00a875f15521cfc3d68e7680c701840778167035e0e841cd8ecd073e1644a1e9471061a009c066838100c6303c565806591d22fb2031c41f049229a2030c39b00ba1b9c377863480bf46e40c98fee80bb) (ReplayFast.packedGroup 6 0x8c2bf8066804f009c029c0670045009e036802306f6021400c802700120df473a97ed27ae18e4061864111b60e2c9bc8389000e060c03f8053130605e407182ef0db20b5499a8b6c80a710945bf8e5500ca0c54b21887d1102214495290431bfe377479d8c5a804f008c1bd80850032009c00383890716060c04d9379010e030c04080230876026c043805311b61a0439b80c326f20dec036838b0306001c01380190ed61dfc1cd80030a9a03044f189cd147a038c40d8983085a37fa043c0070cee1a443f7946501dd020691c80df01c6189406589832999014e011843b01364de4171837b0716060c042801900a6000c0688a93151e2dfc04380b711aa0b2a029c023013610ec1bd80850032072c2c6839f0736503491c80530c4a5cca013c5af00460dec0428019000e0e2c0c1809b05c64de401380812f7e030c3128aaf09ea03cc5cb4027804610ec04d937905c60dec1c5806d030616bc0428019297a236c0618625004e000c50a853500ca03cc2408ddc804f190400c86250046026c21d837b010a072c2c6839f07365ccc90088bf273a009cab180528103008c04d937906f60e2c0368019000e16bc042808100060e7c1cd87ef0c4a5ccc224899f2cf20b845c64081a6f2162c0688a8f06aa03cc2d9406d86f601b46be8c4906d203b401f8b7680cf019c04d406d80da008c1bd8085055e05dc9bc838905aa4cd45ca406d86f602041be86d12fda01b46f640cb9bb634f473080eb19b90206011837b010a006404082af02ee0e2401f8d03195603f41b28257101e02ac624408180460dec04283891bda344416a92390e0e0abc1b0812318aa35f40bd9379015619cc1298327172a2a549dc881c80470dec011808101960444074803f16d90446074803f26f22e545aa85a1010a1c9c00c8327057e2bf45c58b932f66286a074c03f010a0064074817726f20e245ad804f12f203ae1b2861e81d300fc042801926f203a457e8b73077e2df2074c03f16a5032e1be97ed29461b440368dc28103008c04080cb2fda00641bd803f12f9032e0428e6702ee037a040c02306f63814bf6839080470dec06580811b9237d401180e9019b382c73a80cc80472bbc01140e986f637d43b380851bfa03341be8de12f3a1394b7580e8819b00fc5ce4081911a16bc04280192946020401f80cd0fee4de45ca86250bda12ac98588c50a6247d2066d4a3007e16bc040808524ea15a41b0818307120b54066911711d22c7c2218b54819b37bc688844318a9032e1bd80cb019a03aca51803f0b5e021400c93790c4a060c07985f9223203f60bc8afc81e700fc5bf80f182ee2f3a075c019071603862e481fa819b16bc040c0450d221e5433b86bf083a39d401f80190ed64de43f7862b273e0e6c0408ab50f49032e0658e75019a0384022803f09061cd2070c019054503360658e750046389a065c0cb06f610e2065c37b0032261400c843d004600241be878b0fee1da41bd808501c205dc27285792f3a15dc5c281db1b4203a432580cb25061e7406640e98bf21c0c9698a910766232c15e81eb10c25a6418940e182f2008c33085f90ed21c0c2cf8a9d18fa366412a836905861c9c44b882d105620bc4c6887511821f3ca4b85b50e86531c276840303d607c4190832b0616264408e97d8810b006407494a3010a49d4986871d0dbe00fc5f7803f182e42ec2bc8bbe810b03a41bd801929461dc401f842b01c215a438e80eb010a09545f78361022e0b041a8882f0f9e20ac431803f17a21c4c09184e509f503ae07494a3007e0d3a070c0e906f6528c01f80190856045c9a980e102460d3c5cc8961180503a61bd80eb01d200646ef8dc7013637c4272842501e200fc0e497ed0006317470085350e1e0f0c9b08f3a81e300646f884251bbe10acb23887d10a203c4bf68c5d1e763802078c0191bbe026c6f8842b2c8e21ec43184e5022e1c4c09189c10a06380429a923901df0e6c00140eb81d200641bd856d0136371a074c0e901d6006464140eb81d603a400c80ab01de5fb41578117007e0da412a83470856203a077c0e900321a941b480ec81d703a400c8e2481d3006407497ed01d603bc01f8bac81df0064bf6811724720d8412a871b0cf600643c7842d097e20b4340829f0d9a12743538795154903ae07497ed0032045c63d8c6d09ca0ba43138389192903a61a3801901d603bc0bc80e906fa18e46fb86d118da120429a80030392131a074c0eb01d203bc00c81170582036c42f8325030a31b2077c25501d6139400c80ef022e257c1748e3281df03a407640eb81d2006407580ed86fa0012075c03f17a103a600c899b01d20da463d40e986d20064636899f2cf101661cd80e9035a07240e081c501d603b410b805881db085c3c340eb87360e0c002838b2b9103a60d78733003206b40e483a1038207141cf88af0ade281c32a8f63007d038e5f481791725037e6d7838b16f501f62a7829a80db0da4002402b809600ac06f82ad0ff900ae02286a901be0b3c02582ab06be1b149ee9541061e05c4ab295e10b322494a5e8383052a15cc074802a809b23c4045404b870601340258112809b012c1c2825a809703ac076804b01fa134c26793dd0fee15ac4dd404b859e012c1af804d066e0d14a7d89a4809b0134167804b06be0e0c97380eb0062103c295404b809a)))) (q (q (ReplayFast.packedGroup 6 0x14e4271966b0012033416f8b5e819b3db416b8f66815702ac0698c06815702f406680c10846032c07e866f17de0abc9ab936707862384428844b01562c9a066c0cb17de03f405e82af17ae1f8c9b385e905222fa2065d4bd17e502f65f982091749027624e84c1243e030202dc0cb06ee012c072400b813a002c951926101c203b41c481110d0e043c9bc80ef019a5dcc02d8109070a447407880c104ae121414140178afe0c141f68017017a13cc2958141024e10bc9ce82c6801720b41c280f1071204440059043021d038607e80e1011615dca5e811681c30e14a5e811701fa13ac34880f100160e24003810f0222288c8218c7f01c1034e0038032818303045c4811317661c2c5b88afb17860e24af3872f167e2ef40c5976f06ce23845ac92a31ec617a45319379177503061c28bc281370a6c04d838926f244749df838507360e7c0a3875f01ae51640968b5d16864f845c640b5808a0aea04dc54f00ed026644192a307161a8c34e8389032e2e5400fc723003d023e099809a808f08b402340818732004203fce8907162f82036c06d154901de03b829a80eb143403a402f805e02045f9402f805e153c5ea85510a6a005c606808f182e02745f98d8d18261a4c272859900fe03ec07c8281176209cc603408f8a9e305c00b8c0d013a14d42c68d8d052a304a040c02f0a9e023c2c68bd509ca027456385350102140c43188df27ea2cd2040cbc317aa04740918b6b0012026423c80b528660ccc239808103060d645008828816b2ba428d851f0d5e25f204cc0091eca2b04585818328660b3c4148ae8811f2f0c01785990182047a017cbf3005e2f0c2c8858b0a9e02745638bd50aa214d4272808f18265b94269817f176204c4603867503e60f045b580090b89023e2729491228e237c46c886310ee140c0c49658805f153c60b809d0a6a005c2608c0d1b1a304a007c00f039a489a007c3a1001e3b3401f81ad004e0e7c1c381af005d00e60478004801f059c1cd839f0742003c2c68591007200c4a38943d0c060e9a01cd5bf08d9003e2b1800e805f00e4503400f873600bc01f84ff035e06a40d6857f004e0e7c1c383eb00721b84435800f03263f3c7e48a991efd00e6a1f839b01a500be37c82dd0132059ca1c9471005e3dc400a80b512d600e43628acb050e124c5de413585ca0e7c8d64063abae50342cc406194be018200cc01900c5002e00c800a82530064ae4406180320182093c0191559049600c85bc8243006456b411780322f8a089c0191781044600c8b4e821f00645c141098032305207ec01917e103ce00c8eaa81e300645cd40ef8032302a076c019182103ae00c8cf881d3006476240e38032325a070c019175d034600c857080e700645ea8b6b00e63062041c0190ae501de02c807711b619049bc930b297a1cdc3b683a1070a072c1cd839f253a0c6405a80d101c622fca0e8797061e020c070800481c70064985937900ee016439b81cb253a496c46d83192f9e11d40e695712739038600c81831ae20dcc005898281a348fc3af96fd273901de1cd80590b1a164439b876d070a02d403b401382de004a041c03f16aa00fc041403381a200cc027c053154900ce00c80d100662f4c5e787650cc6013c46d930b07121a0434b8bb316822f342f8838517162dcc157842711cd013e01980d1179e00645e28bd326f22c4a019c01101a20384074803301c60a84593403381d20e2498593790e0a0e14019804f15f6296433184a7292226c4470827b159103a61c2806c81c72d0c1c781d481c314e400880d126f200cc1c2806d1b1a013a019c019071200ca068c01901a20e1408440d18d22288c06880e103f60e145c58b730712139c52c40e1870a03443488a23297a4de402781d501c21f8c9b393570bd2238436286bf25460e24260867514b22bec21980de81a31a4451194bd17c22f445d6935711be4de41c28c0917325b641618b80809f013c5be409d8032306203ec54f0e6601f40e581cd073e4a74093809d0ebe104c0a086152685033600c846681970ddc01540c18bca005205bc3610fae2a6a05ac1f528e20024087409b98960e2c58e4047808e053c4f0408d85520cd2043c165109902161cd80048107045c1768b5a807b1b0ca32803c80db01b45bf40818b8e450203fc5990b2625945f3816f010501be409843e80db03c45cb406797c215dc5f74053982e021460a8053022e523446c84db070a305408b8373173210acba197a080a7021460a8b3106ea506400288d909b60ddc60a8b3106ea2e642158255112e2e02013c0190add008e05a84728033009c011843b06f6021400c806700da014c04d80c3000601fc351808706fa5fb49eb864101020a9ca5f854d011a58e4aee806f016e287453993b50bf25c14a8540b7aa8204a477882d303720d1424f408d8d460eaca23808d04ea55042df408d942a50c4046408780fe008c013837b007e02065ce8bf3166a09345ea407f80fe009c1bd80cc80ff01b402980230136000c29a8027087601fc74e81790d1a5fb4152407f80a6008c04d8027018610ec1bd80851cea19dc02286c3007e3514340868f111201fc64282af1ab618ec29b407f885a310464883bf18f901b60dd806d0046019c013843b06f637f47488b2d19121d1c12a8369033e11543e5406d86f60724013832e80cf) (q (ReplayFast.packedGroup 6 0x41c2808b00161d9400b80c10712007c01b866f2756108c2bd88e1171a2f744ba8b42806f03041c4806d003e1c9c01a8011070a1db4005857b171a242c4868bdd01aa2d0c161868900d6034c10880790bd25164bba85d3203a20748ba889901760ca419583db0bfe4aaa00fc0ad070a002c5cc807f18122d342198899240e0db4beb4017800202b404580670116005c00f8bdc802f000401a802100da022c00b85e90bda018c0328bdb0aee2fa200bc035013e005c06a85771749005e393800b0e0219bc98a850f11c214ec9518a63002d0086000806d015a00d4045800b16fa2e043808021006e2dd42bd81df0182232c04f879327562dba01bc4a1011500862f485ed00c6019406f401f8aee2faa00bc38916850006000801f002e022c1c480210aee2dd2010c3850016198c2bb8b8d02662d0a00fc001070a002c331801e802f00041c2800b0cc6005c00fc389171e2d140998b76802f00041c2800b006e014c380808b0eca524446f8875003e15e406083890042005c627800b0cc62d240998b94803f022c00f80170095007e004800109c227d4005803700a61c04a4888e10116012c00f8020809715e4060401f91064a8c1c280530016198c34e83890192026400f813316910006005803700a61c0404586630eca2e14497892b17e616ac47088df2546220c43a82d90a16012c6068a33023226c416296a31b1a293c06786ab041e057418b8543095a00049ec84ef0f3d012e16c808b002e1cd201bc0370e2a0b6201bc08b006e012c1c28750809700dc399800b00122e745c282cf07020ddcaca807116a249540ba8bd517e621e402a87fb148e303201bc08b00160d1c085976f11c22364441804b170a2fcc161803701b5012e399800b2616012c7b1410b81162f5498586048213002c386870b16b5012e2f48a850181005e3518016808b012c0224025804a0112055c0ab0089041e3188044807b00f4022409181220112015c02b0089041608380448093012402241038286011200dc01b00890406138804481ff08f402240fd87e2011207dc349008903e6628804481ef18fc02240f183e60112077c91d008903b64b2804481d30be402240e7839e0112072d6e300890386b72804481b3410402240d39a960112066c11b0089032e5118044818b0404022404f809e011205bd72b008902d6ba88044815b579c02240a991860112052d4bd0089028e7ad8044813f120c022409d8a96011204ac61100890216307804480e71834022406d8d220112035c6790089019633a804480c71afc022405b8d8a0112027c03528a9011e0218046808b01145e7838b1cd60116022838b009d01160278045007d011e01a81e0808b01143858c931b6e011c705836b04aa1d7446c84db0406225a023cc93008a011c2bf8377004e5e7a027cc1316fe0114385838916960e145cb836d0315013601a83aa808f011c026804f00da2dfc0318b65024601145cb836d00b62f7c2a7829b00ca06ec0564063a7962f7c0228b9706da2dfc02dd6bd0089013e2dc804d808e13fc1c1803f27960e2c4c2404781160e2c753404581da0e2c0744037966a29bc005403587320e8401a82230416001407b800707324e1c094838106be02d41678ad0806b00d41d0829b2a82045201ac05b000e0e641d0804f006a001405b92552a820134add8105264a0664864851117c900d6027824100c60e64002839d07420e1c01f8a8b036619fc01a8aa32c4e3ad201ac03f05b62a2c02283a12a820364add8037264a0b2401a819913d2432489e91210806011a027c04507320e84aa0807301fe013c0c18387007e06cca0e83450575013e1d0839d073201ac039800515365504022838312e648fc2958105009e47e40cc933680e755040398383009901ceaa0800511e20482035c10d012a1f342d34063873200141ce83a1225a11bc8d6818d033243fc7ed824112e656ecaa08ae704b2469c15689f9235206fc095840703c61f5202dc3a107320cccade820a80ab0b640818734806f1164283402f8cc6199c071401d804e26ea007c02f001e00fc0e28037073e05bc1cd801d179100de0098530805f5054009c1cd00aa01ac113873b00c616340e4802f1ee2003c2c883a1073e05bc00891ad216e055401b8acb002625ac3a7824922f607bc8b181d321c204d418d817d054207da01bc39f0b1a46b400790b702aa00dc2c891ed0aae15fc46791e7014644746094055805e003c2c685910afe0e841cf816f0ac2015420f8417159600448f691ad216e479c304823700b5018e01783a102de075c3548560805f07241d0854f006600ba02dc155119d012e0128033009602a42cb84c1005e566a025c04b07420094055805b0c8e193c95c8a23018215f45d894bd01a9016e02d804b08e202141ba8b2080b7016c2c984cb00c5016e02583a10d521644362896503860924039947b044a016a039d163002211c47fd82671641016e08f80c080970e6c21d83a100960314bb48194809710ec02580631ff5012e002843b014a064c88b818324f6547c025805b0d8a52ac4134025804a1cec2bf86a32bce01140eb8011025e451c073810b235a08dc04f8159283206fc47087d510a2208419a82db00e62ec404e96e2817b0dac38c40ab8156034c5ea40ab8156032c05e80fd17de2f5c9ab88df10ea218c33a87650e4a) (ReplayFast.packedGroup 5 0x1640e080110716006c01a801501b2306c00b80d101f209ba020c041007b004401a86510c920054000803f007a0ce419b847301fe02da01ec001007e005423980010706025c1c381bc806f0054105401b81ea4e1a00ac015006e000400d81c90005006e0008383006e0054000858d147e3bc4008808300d614d402280c3297e024400f811d006a0334081801b007a17a42d28475077a011c1b080b3024a2b1c0c3804b1bc236640c88e688097057c42f88632d6e237c4668c60808f005401b80110002163451f8ef1020616941114045802a00dc0618001147e52fc00880450006020c2a6806b020101160208037804e005600a8037008a1b8c02c83a100220e2ca06809f04dd011600a80418392000200ac0011de2005201bc3f307362b6a019c0e70ebd005600a81b880631bbc37a80a7010d00be0038dfd0e3a03cc3808da705862cb405e8c88804b009c75a4013893a00d42d689db0162022404083a50026200c40483fb204500861bb803e803f00040528a3e802f02540428030802708dc046401180020e0c1c38035000e004409480bf005e004ca4f88d909b6005c0478c28802f0a8412a92a11969004e07182a101d5002e02c8046800f0e2c000c0130002005c00380770016007c1c282610736009438a8020804b000400b800700ee002c130839b003e0e14029800506da2e3403a8b6c800f007c0008017000e19740194013893a002c00f8663002e00041c48385004a004c0e5839b000a4de404d836d00a62e545b682b505a9009600f8001002e001c019865d0535007e0008017000e002c0228001002e02941c2800b04a20e6c0308004802f000400b8c17004a00d400f80ab012602d460685a116d62f540058b8500ba2cd2012c01f0016005c60b8bd516d62e142d580a111bd007e005801712fa0ddc00f40178002002c0128663002e010401b93cb067624145ea8b9d17ca3034385948b09c6168446f80dd170901060008017006e0cec1bb80b900be01340fe81c2806f00dc0008017001600943b2810916d6010432c88df10222f54bf98b850f4e4fe419081628083002c1b88b34806f000400b804100f9005e000801700960cec1bb80b911da01340098a02802f00040058025006e2f545f28b9d17e6005c5c2404b81262fca01bc0012796006200bc70b0e5a0b0c631877c8003005c00083850031008606b8004802f002c0008b6b166a37cc46f8875002e305c4f587bb0a022f5200bc021011600045f9857717ca024c38b839700a100060008017173a0ddc010c00b003f296c0024017868e00045c2800b06da2cd412a941911b2136c444889680034de400080a50042))) (q (ReplayFast.packedGroup 4 0x3142d680fd001e54dc0ed935d09b201bc09480b3007628bc00983f908f212140f68069072e4092009c7a902a606fc3e987bf0436031a007c0ef01d203c4b1a400d836a0022005c00b0012550414d400b801200442cc80e114d65c1a004c001007e006c008800b067600240078032801300542398001006e0e6c004801515790026008801b0122034401b801b002200d414e805b00e6068c01f833b002a0e6c1c3881f00160274076804900120b6ca3d873b002e11940549459003e1bbc37d89d900620eec00689df015e004c560401f8022006c01f800b006a0a7402d80e50676005401b839b28f60c4425b8029005a02c403d81450371006e00d839b006d006e01c80230b3200e40118011055a00d402d801f0afe006ca3d8037002a000407b81b9007e008451f852309d20e1c1cb851d0106207c23280cb14a219342f181f903b64d7418484d900de07b420083f904d9008e01c801b28f6004401a8037002a000407b81b9004200bc02d80231582161420f89ab02ca13a4b88850b040900e600d801500ad00de0208001002e00f49db803700b22a2c00380388083000401e80150022024451f803500b22b6445b804f009a0a6c14e80830b4a0cdc2a6806b08ca032c291851d05ea041a01ec03f0001006e00a8472802f0104000803d038a) (q (ReplayFast.packedGroup 2 0xc013800d0012589caa0800b2e0d0036005800500060072002c00b0002000c0028019005e010c5454005800e0012005c009030606a4004400582520012001c0010012004401f800306ae00aa001c0090366002c51f808300220034051806b018652fc001854d0202142caa081050afe1294a3580fb006a) (ReplayFast.packedGroup 0 0xc1c180008007001c00580030012009400240098016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36676 : (runProg 6 (evenMask 217) (s36676,get4 s36676 0) p36676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R Z6897 u46 46),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R Z4354 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5042 u15 15),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,Z5574,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3741,Z7100,(R u68 Z171 68)⟩,⟨(R Z1151 u31 31),(R Z4563 u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u47 Z1988 47),(R (R Z5164 u63 63) u86 86),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2806,Z5809,Z2806,Z2806⟩⟩,⟨⟨Z384,(R Z4066 u15 15),Z7357,Z384⟩,⟨Z1328,(R Z4708 u63 63),Z1328,Z1328⟩,⟨(R Z2158 u46 46),(R (R Z5317 u91 91) u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2947 57),Z6208,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4193 u91 91),Z7646,(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z4963 u15 15) u91 91),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u47 Z2459 47),(R (R Z5430 u63 63) u91 91),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3204,(R (R Z6730 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,(R (R Z6981 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),Z4394,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z5061 u86 86),Z1871,Z1871⟩,⟨Z2709,(R Z5681 u109 109),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),Z3793,Z7145,(R u65 Z218 65)⟩,⟨Z1186,(R Z4589 u109 109),Z1186,Z1186⟩,⟨Z2033,Z5201,Z2033,Z2033⟩,⟨(R u117 Z2848 117),(R (R Z5837 u63 63) u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4109 u15 15),(R (R Z7422 u64 64) u128 128),(R u14 Z453 14)⟩,⟨Z1394,(R (R Z4909 u15 15) u86 86),Z1394,Z1394⟩,⟨Z2224,(R Z5355 u109 109),Z2224,Z2224⟩,⟨Z2999,Z6362,Z2999,Z2999⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4234,(R Z7693 u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4992 u15 15) u106 106),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5480 u63 63) u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z6767,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R Z7027 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4420 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R (R Z5087 u63 63) u86 86),Z1937,Z1937⟩,⟨(R u117 Z2737 117),(R Z5707 u63 63),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3837,(R (R Z7187 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R Z4637 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2064,Z5228,Z2064,Z2064⟩,⟨Z2908,(R Z5868 u63 63),Z2908,Z2908⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4130 u86 86) u91 91),(R (R Z7473 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R u96 Z1438 96),(R (R Z4927 u15 15) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2258,(R Z5378 u106 106),Z2258,Z2258⟩,⟨(R Z3073 u64 64),Z6494,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z790 96),Z4270,(R (R Z7758 u64 64) u128 128),(R u96 Z790 96)⟩,⟨Z1726,(R Z5010 u15 15),Z1726,Z1726⟩,⟨Z2606,Z5525,Z2606,Z2606⟩,⟨Z3424,Z6796,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3708,Z7071,(R u4 Z153 4)⟩,⟨(R Z1070 u86 86),Z4520,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1965,(R (R Z5114 u63 63) u86 86),Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R Z5774 u106 106),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1299,Z4681,Z1299,Z1299⟩,⟨Z2083,(R (R Z5276 u63 63) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6076,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4166 u86 86),(R Z7562 u46 46),(R u68 Z577 68)⟩,⟨Z1500,(R Z4945 u15 15),Z1500,Z1500⟩,⟨(R Z2292 u106 106),(R Z5402 u63 63),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6669 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4301,Z7821,(R u65 Z845 65)⟩,⟨Z1788,(R Z5026 u15 15),Z1788,Z1788⟩,⟨Z2660,(R (R Z5550 u63 63) u106 106),Z2660,Z2660⟩,⟨Z3495,(R Z6844 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R (R Z6916 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4366 u63 63) u91 91),Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5048 u15 15),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z5582,Z2693,Z2693⟩⟩,⟨⟨Z175,Z3763,(R Z7114 u46 46),Z175⟩,⟨Z1158,(R Z4569 u106 106),Z1158,Z1158⟩,⟨Z2007,(R (R Z5177 u63 63) u86 86),Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z5815 u63 63),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4080 u15 15),(R Z7373 u46 46),(R u1 Z404 1)⟩,⟨Z1334,Z4722,Z1334,Z1334⟩,⟨(R Z2162 u46 46),(R (R Z5326 u63 63) u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z6253,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4198,Z7662,(R u14 Z653 14)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4968 u15 15),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5453 u63 63) u91 91),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3208 u128 128),Z6737,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z6994,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4400,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1887 53),(R (R Z5072 u63 63) u86 86),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2715,Z5687,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z243 14),Z3806,(R (R Z7151 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R Z1207 u32 32),Z4610,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R Z5211 u91 91),Z2044,Z2044⟩,⟨Z2878,(R Z5851 u63 63),Z2878,Z2878⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4116 u15 15),Z7439,(R (R Z488 u78 78) u106 106)⟩,⟨Z1403,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1403,Z1403⟩,⟨(R Z2236 u111 111),(R Z5362 u63 63),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3013 57),Z6410,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u95 Z734 95),Z4246,(R (R Z7726 u64 64) u128 128),(R u95 Z734 95)⟩,⟨(R u96 Z1649 96),(R Z4997 u15 15),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5494 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z6775 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,Z7038,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4481 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R (R (R Z5094 u86 86) u91 91) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2741 117),(R Z5737 u63 63),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z322,Z3858,(R (R Z7201 u64 64) u128 128),Z322⟩,⟨(R u57 Z1253 57),(R (R Z4647 u63 63) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2068,(R Z5234 u63 63),Z2068,Z2068⟩,⟨(R u57 Z2914 57),Z5962,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,(R Z4136 u86 86),(R (R Z7488 u64 64) u128 128),Z546⟩,⟨Z1464,(R Z4932 u15 15),Z1464,Z1464⟩,⟨Z2267,Z5386,Z2267,Z2267⟩,⟨(R Z3077 u64 64),(R (R Z6532 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u96 Z794 96),Z4277,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u96 Z794 96)⟩,⟨Z1736,(R (R Z5014 u15 15) u106 106),Z1736,Z1736⟩,⟨Z2610,(R Z5531 u63 63),Z2610,Z2610⟩,⟨Z3430,(R Z6814 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3715,Z7077,(R u68 Z159 68)⟩,⟨Z1090,Z4542,Z1090,Z1090⟩,⟨Z1970,(R Z5131 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2758 53),(R (R Z5782 u63 63) u106 106),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3902 u86 86),Z7302,(R u4 Z352 4)⟩,⟨Z1310,Z4688,Z1310,Z1310⟩,⟨(R u57 Z2093 57),(R (R Z5291 u63 63) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),Z6114,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4173 u86 86),(R (R Z7587 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u14 Z1508 14),(R Z4950 u15 15),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2388,(R Z5407 u63 63),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,(R Z4309 u63 63),(R (R Z7832 u64 64) u128 128),Z859⟩,⟨Z1802,(R (R Z5030 u15 15) u109 109),Z1802,Z1802⟩,⟨Z2666,Z5557,Z2666,Z2666⟩,⟨Z3503,(R Z6859 u46 46),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z6940,(R u1 Z14 1)⟩,⟨Z935,Z4374,Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z5052 u15 15),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z5657,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z192 1),Z3780,Z7123,(R u1 Z192 1)⟩,⟨Z1165,(R Z4574 u106 106),Z1165,Z1165⟩,⟨(R Z2024 u111 111),(R (R Z5186 u63 63) u86 86),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2834 117),(R (R Z5822 u63 63) u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4092 u15 15) u109 109),(R Z7384 u46 46),(R u65 Z422 65)⟩,⟨Z1338,(R Z4728 u63 63),Z1338,Z1338⟩,⟨(R u47 Z2196 47),(R Z5332 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2955 57),Z6302,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4214 u106 106),Z7667,(R u14 Z658 14)⟩,⟨(R u95 Z1595 95),(R Z4972 u15 15),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2498,(R (R Z5463 u63 63) u91 91),Z2498,Z2498⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7009,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4409,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z5077 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z5693,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3826,Z7165,(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4620 u63 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2053,(R Z5218 u91 91),Z2053,Z2053⟩,⟨Z2892,Z5858,Z2892,Z2892⟩⟩,⟨⟨Z493,(R (R Z4120 u15 15) u63 63),Z7448,Z493⟩,⟨Z1418,(R (R Z4918 u15 15) u86 86),Z1418,Z1418⟩,⟨(R Z2240 u111 111),Z5368,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z6445 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z742,(R Z4254 u91 91),Z7746,Z742⟩,⟨(R u65 Z1689 65),(R (R Z5001 u15 15) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z5501 u91 91),Z2576,Z2576⟩,⟨Z3385,Z6782,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4497,Z1023,Z1023⟩,⟨Z1952,(R (R Z5105 u86 86) u106 106),Z1952,Z1952⟩,⟨(R u117 Z2745 117),(R Z5751 u63 63),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,Z3862,Z7250,Z330⟩,⟨(R u121 Z1270 121),Z4663,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,Z5255,Z2073,Z2073⟩,⟨(R u57 Z2920 57),Z6009,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4149 u86 86) u106 106),(R (R Z7511 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z4936 u15 15) u63 63),Z1472,Z1472⟩,⟨Z2275,(R Z5391 u109 109),Z2275,Z2275⟩,⟨Z3093,(R (R Z6565 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z811,Z4285,(R (R Z7802 u64 64) u128 128),Z811⟩,⟨Z1761,(R (R Z5018 u15 15) u106 106),Z1761,Z1761⟩,⟨Z2634,Z5538,Z2634,Z2634⟩,⟨Z3458,Z6827,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,Z7085,(R u68 Z163 68)⟩,⟨Z1099,(R Z4552 u63 63),Z1099,Z1099⟩,⟨Z1974,(R (R Z5138 u86 86) u106 106),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z5790 u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4054 u15 15),(R (R Z7319 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1314,(R Z4692 u63 63),Z1314,Z1314⟩,⟨(R u121 Z2123 121),Z5305,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z6130,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4180 u86 86),(R (R Z7596 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1518,(R (R Z4955 u15 15) u91 91),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),Z5413,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3158,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z877,(R Z4314 u91 91),(R Z7844 u46 46),Z877⟩,⟨Z1814,(R (R Z5034 u15 15) u109 109),Z1814,Z1814⟩,⟨Z2671,(R Z5563 u109 109),Z2671,Z2671⟩,⟨Z3530,(R (R Z6868 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z6958 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z950,Z4385,Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R Z5056 u15 15) u63 63),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,(R (R Z5664 u106 106) u109 109),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z208 65),Z3786,Z7131,(R u65 Z208 65)⟩,⟨(R u95 Z1172 95),(R (R Z4585 u63 63) u106 106),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2028 u111 111),(R Z5193 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2844 117),(R (R Z5827 u63 63) u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4101 u15 15),(R (R Z7397 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1344,(R (R Z4904 u15 15) u86 86),Z1344,Z1344⟩,⟨Z2213,Z5338,Z2213,Z2213⟩,⟨(R u121 Z2976 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4220,(R (R Z7681 u64 64) u128 128),(R u14 Z666 14)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4976 u15 15),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R (R Z5472 u63 63) u91 91) u106 106),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3337,Z6749,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R Z7018 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4416,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),(R Z5083 u86 86),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2731 53),Z5700,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3830,(R (R Z7172 u64 64) u128 128),Z281⟩,⟨(R u96 Z1228 96),(R Z4629 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2058,Z5224,Z2058,Z2058⟩,⟨Z2901,(R Z5862 u63 63),Z2901,Z2901⟩⟩,⟨⟨(R Z518 u15 15),(R Z4125 u86 86),Z7461,(R Z518 u15 15)⟩,⟨(R u96 Z1432 96),(R (R Z4922 u15 15) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2245,(R Z5373 u106 106),Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z6468,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z753 u111 111),Z4260,(R Z7750 u46 46),(R Z753 u111 111)⟩,⟨(R u65 Z1700 65),(R Z5005 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R (R Z5507 u63 63) u91 91),Z2585,Z2585⟩,⟨Z3415,Z6788,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3691,Z7063,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R Z4509 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,(R Z5109 u86 86),Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R (R Z5762 u106 106) u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R (R Z7256 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),Z4674,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2079,Z5265,Z2079,Z2079⟩,⟨(R u57 Z2927 57),Z6046,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4157 u86 86) u109 109),Z7526,(R u4 Z563 4)⟩,⟨Z1479,(R Z4941 u15 15),Z1479,Z1479⟩,⟨Z2287,(R Z5395 u109 109),Z2287,Z2287⟩,⟨(R Z3100 u128 128),(R (R Z6627 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4291,Z7810,(R u1 Z823 1)⟩,⟨Z1765,(R Z5022 u15 15),Z1765,Z1765⟩,⟨Z2646,(R Z5544 u106 106),Z2646,Z2646⟩,⟨Z3486,(R Z6835 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,(R Z7091 u46 46),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z4557 u106 106) u109 109),Z1129,Z1129⟩,⟨(R u47 Z1982 47),(R (R Z5152 u86 86) u106 106),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2782 117),(R Z5794 u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4061 u15 15) u91 91),(R (R Z7342 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1319,Z4701,Z1319,Z1319⟩,⟨Z2140,(R Z5312 u63 63),Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6182,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4187 u63 63) u86 86),(R (R Z7626 u64 64) u128 128),(R u14 Z609 14)⟩,⟨(R u96 Z1530 96),(R (R Z4959 u15 15) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2403 47),(R Z5419 u91 91),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6719,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z887,(R (R Z4329 u91 91) u106 106),Z887,Z887⟩,⟨(R u4 Z1822 4),(R Z5038 u15 15),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z5568,Z2677,Z2677⟩,⟨Z3536,(R Z6879 u46 46),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R (R Z6900 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z914,(R Z4358 u91 91),Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z5044 u15 15),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z5575,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z172 68),Z3756,(R Z7103 u46 46),(R u68 Z172 68)⟩,⟨(R Z1155 u31 31),(R Z4565 u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1990,(R (R Z5169 u86 86) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2807 53),(R Z5810 u63 63),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,(R Z4068 u15 15),(R Z7358 u46 46),Z387⟩,⟨Z1329,(R Z4717 u63 63),Z1329,Z1329⟩,⟨(R Z2159 u46 46),(R (R Z5319 u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4194 u91 91),(R Z7648 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R (R Z4964 u15 15) u91 91),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u47 Z2461 47),(R Z5443 u91 91),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3205 u128 128),Z6732,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,Z6985,(R u65 Z26 65)⟩,⟨(R Z968 u91 91),Z4395,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5063 u86 86) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2710,(R Z5683 u109 109),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),Z3795,Z7147,(R u65 Z219 65)⟩,⟨Z1189,(R Z4590 u109 109),Z1189,Z1189⟩,⟨Z2038,Z5202,Z2038,Z2038⟩,⟨Z2859,(R Z5842 u63 63),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z459 14),(R Z4112 u15 15),Z7428,(R u14 Z459 14)⟩,⟨Z1396,(R (R Z4910 u15 15) u86 86),Z1396,Z1396⟩,⟨Z2225,Z5356,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z6364,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4238,(R (R Z7696 u64 64) u128 128),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 Z1643 96),(R Z4993 u15 15),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5482 u91 91) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z6768,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4473 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),(R (R Z5088 u86 86) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2738 117),(R (R Z5716 u63 63) u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z315,Z3839,Z7191,Z315⟩,⟨(R u57 Z1248 57),(R Z4638 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2065,Z5229,Z2065,Z2065⟩,⟨(R Z2909 u128 128),(R Z5870 u63 63),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z541,(R (R Z4132 u86 86) u91 91),(R (R Z7478 u64 64) u128 128),Z541⟩,⟨(R u96 Z1439 96),(R Z4928 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2259,(R (R Z5381 u63 63) u106 106),Z2259,Z2259⟩,⟨(R Z3074 u64 64),Z6508,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z791,(R Z4273 u106 106),(R Z7759 u46 46),Z791⟩,⟨Z1729,(R (R Z5011 u15 15) u63 63),Z1729,Z1729⟩,⟨Z2607,Z5526,Z2607,Z2607⟩,⟨Z3425,(R (R Z6805 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z7072,(R u4 Z154 4)⟩,⟨Z1077,Z4530,Z1077,Z1077⟩,⟨Z1966,(R Z5127 u86 86),Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z5775 u106 106),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R (R Z7292 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1300,Z4682,Z1300,Z1300⟩,⟨(R u57 Z2086 57),Z5283,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4169 u86 86),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1505,(R Z4946 u15 15),Z1505,Z1505⟩,⟨Z2293,Z5403,Z2293,Z2293⟩,⟨Z3105,(R (R Z6670 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z849 65),Z4302,(R (R Z7822 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1789,(R Z5027 u15 15),Z1789,Z1789⟩,⟨Z2661,(R Z5551 u109 109),Z2661,Z2661⟩,⟨Z3496,Z6846,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3553,(R Z6928 u46 46),(R u1 Z11 1)⟩,⟨Z924,(R (R Z4367 u63 63) u91 91),Z924,Z924⟩,⟨(R u4 Z1838 4),(R Z5049 u15 15),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,(R Z5583 u63 63),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z176 1),Z3775,Z7116,(R u1 Z176 1)⟩,⟨(R u95 Z1160 95),(R Z4570 u106 106),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2009,(R Z5178 u86 86),Z2009,Z2009⟩,⟨(R u53 Z2819 53),(R Z5816 u63 63),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4085 u15 15),(R (R Z7376 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1335,(R Z4725 u63 63),Z1335,Z1335⟩,⟨Z2189,Z5328,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z6254,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4206,(R Z7663 u46 46),(R u14 Z654 14)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R (R Z4969 u15 15) u106 106),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2491,(R (R Z5454 u91 91) u106 106),Z2491,Z2491⟩,⟨Z3209,Z6738,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z6995,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4402,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R (R Z5073 u86 86) u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2716,Z5688,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z248 14),Z3808,Z7152,(R u14 Z248 14)⟩,⟨(R Z1208 u32 32),Z4611,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2047,(R (R Z5214 u91 91) u109 109),Z2047,Z2047⟩,⟨(R Z2880 u64 64),(R Z5852 u63 63),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4117 u15 15) u63 63),(R Z7440 u46 46),(R Z490 u106 106)⟩,⟨Z1404,(R (R Z4914 u15 15) u86 86),Z1404,Z1404⟩,⟨(R Z2237 u111 111),(R Z5363 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3014 57),Z6422,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z736,(R Z4249 u63 63),(R Z7728 u46 46),Z736⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4998 u15 15),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5495 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,Z6777,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,Z7042,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4482 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R (R (R Z5101 u63 63) u86 86) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2742 117),(R Z5742 u63 63),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z327,Z3859,Z7205,Z327⟩,⟨(R u57 Z1254 57),(R (R Z4648 u63 63) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2070,Z5247,Z2070,Z2070⟩,⟨(R u57 Z2916 57),Z5970,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4141 u86 86),Z7491,(R u4 Z548 4)⟩,⟨(R Z1469 u31 31),(R Z4933 u15 15),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2268,Z5388,Z2268,Z2268⟩,⟨(R Z3078 u64 64),Z6542,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4278,(R (R Z7768 u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1738,(R (R Z5015 u15 15) u106 106),Z1738,Z1738⟩,⟨Z2611,(R Z5532 u106 106),Z2611,Z2611⟩,⟨Z3451,(R (R Z6817 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R Z7078 u46 46),(R u68 Z160 68)⟩,⟨Z1093,(R Z4549 u63 63),Z1093,Z1093⟩,⟨Z1971,(R Z5133 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R (R Z5785 u63 63) u106 106),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3935 u106 106),(R Z7303 u46 46),(R u4 Z353 4)⟩,⟨Z1311,(R Z4689 u63 63),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R Z5297 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6118,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4174 u86 86),Z7589,(R u68 Z587 68)⟩,⟨Z1509,(R (R Z4951 u15 15) u63 63),Z1509,Z1509⟩,⟨(R (R Z2395 u106 106) u109 109),Z5408,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6688 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,(R Z4310 u63 63),(R (R Z7836 u64 64) u128 128),Z864⟩,⟨Z1805,(R (R Z5031 u15 15) u109 109),Z1805,Z1805⟩,⟨Z2667,(R Z5558 u63 63),Z2667,Z2667⟩,⟨Z3505,Z6861,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z6941,(R u1 Z15 1)⟩,⟨Z938,Z4377,Z938,Z938⟩,⟨(R u68 Z1854 68),(R (R Z5053 u15 15) u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z5658,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),Z3782,(R Z7124 u46 46),(R u65 Z202 65)⟩,⟨(R u95 Z1166 95),(R Z4577 u106 106),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R Z2025 u111 111),(R (R Z5189 u63 63) u86 86),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2835 117),(R Z5823 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4097 u15 15),(R (R Z7387 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1339,(R Z4729 u63 63),Z1339,Z1339⟩,⟨Z2198,Z5333,Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6306,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4216 u106 106),(R (R Z7672 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R u95 Z1599 95),(R Z4973 u15 15),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z5465 u91 91) u106 106) u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3331,(R Z6744 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7010,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4410,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R (R Z5078 u86 86) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z5695,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3827,(R (R Z7166 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u96 Z1217 96),(R Z4621 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2055,(R Z5220 u91 91),Z2055,Z2055⟩,⟨Z2895,(R Z5859 u63 63),Z2895,Z2895⟩⟩,⟨⟨(R Z514 u15 15),(R Z4121 u86 86),(R Z7449 u46 46),(R Z514 u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z4919 u15 15) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2241 u111 111),Z5369,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3028 121),(R (R Z6446 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u95 Z743 95),(R Z4256 u91 91),(R (R Z7747 u64 64) u128 128),(R u95 Z743 95)⟩,⟨(R u65 Z1692 65),(R (R Z5002 u15 15) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R Z5502 u63 63) u91 91),Z2581,Z2581⟩,⟨Z3386,Z6783,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3677,Z7053,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4498,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z5106 u86 86),Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z5752 u63 63),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z332,Z3864,Z7251,Z332⟩,⟨(R u121 Z1271 121),(R Z4670 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,(R Z5257 u63 63),Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R Z6016 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4150 u86 86) u106 106),Z7512,(R u4 Z557 4)⟩,⟨(R Z1473 u31 31),(R (R Z4937 u15 15) u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2276,(R Z5392 u109 109),Z2276,Z2276⟩,⟨Z3094,(R (R Z6566 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z814 1),Z4286,(R Z7804 u46 46),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R Z5019 u15 15) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R Z5541 u63 63),Z2635,Z2635⟩,⟨Z3469,(R (R Z6828 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,Z7087,(R u68 Z164 68)⟩,⟨Z1100,(R Z4553 u106 106),Z1100,Z1100⟩,⟨Z1975,(R (R Z5147 u63 63) u86 86),Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z5791 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4056 u15 15),Z7321,(R u68 Z367 68)⟩,⟨Z1315,Z4694,Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z5306 u63 63),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,(R Z4182 u86 86),Z7610,Z595⟩,⟨(R u14 Z1519 14),(R (R (R Z4956 u15 15) u91 91) u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5414 u63 63),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z879,(R Z4316 u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),Z879⟩,⟨Z1815,(R (R (R Z5035 u15 15) u63 63) u109 109),Z1815,Z1815⟩,⟨Z2672,(R Z5564 u109 109),Z2672,Z2672⟩,⟨Z3531,(R (R Z6873 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6964,(R u65 Z22 65)⟩,⟨Z956,Z4387,Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z5057 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,(R (R Z5671 u63 63) u106 106),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R Z7133 u46 46),(R u65 Z212 65)⟩,⟨(R u95 Z1173 95),(R (R Z4586 u63 63) u106 106),(R u95 Z1173 95),(R u95 Z1173 95)⟩,⟨(R Z2029 u111 111),Z5194,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2845 117),(R (R Z5831 u63 63) u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4104 u15 15),Z7401,(R u65 Z431 65)⟩,⟨Z1349,(R (R Z4905 u15 15) u86 86),Z1349,Z1349⟩,⟨Z2217,(R Z5339 u63 63),Z2217,Z2217⟩,⟨(R u121 Z2977 121),Z6350,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4222 u109 109),(R Z7683 u46 46),(R u14 Z669 14)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4977 u15 15),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z5473 u91 91) u109 109),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3339,(R Z6760 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4417 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5084 u86 86),Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z5701 u63 63),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z291,Z3832,Z7173,Z291⟩,⟨(R Z1231 u86 86),(R Z4632 u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2059,(R Z5225 u106 106),Z2059,Z2059⟩,⟨Z2904,Z5864,Z2904,Z2904⟩⟩,⟨⟨Z523,(R Z4126 u86 86),Z7462,Z523⟩,⟨(R u96 Z1433 96),(R Z4923 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2248,(R (R Z5374 u106 106) u109 109),Z2248,Z2248⟩,⟨Z3052,(R (R Z6490 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4265,(R (R Z7753 u64 64) u128 128),Z758⟩,⟨Z1706,(R Z5007 u15 15),Z1706,Z1706⟩,⟨Z2598,(R (R Z5508 u63 63) u91 91),Z2598,Z2598⟩,⟨Z3417,(R Z6789 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3692,(R Z7064 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4510 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,(R Z5111 u86 86),Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R (R Z5765 u106 106) u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,Z7272,(R u4 Z339 4)⟩,⟨Z1288,Z4677,Z1288,Z1288⟩,⟨Z2080,(R Z5267 u63 63),Z2080,Z2080⟩,⟨(R u57 Z2928 57),Z6050,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4158 u86 86) u109 109),(R Z7527 u46 46),(R u4 Z564 4)⟩,⟨Z1481,(R (R Z4942 u15 15) u106 106),Z1481,Z1481⟩,⟨(R Z2289 u106 106),(R (R Z5396 u63 63) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z833,Z4293,(R (R (R Z7814 u46 46) u64 64) u128 128),Z833⟩,⟨Z1771,(R Z5023 u15 15),Z1771,Z1771⟩,⟨Z2649,(R Z5545 u106 106),Z2649,Z2649⟩,⟨Z3489,(R (R Z6838 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R (R Z7094 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1130,(R (R Z4558 u106 106) u109 109),Z1130,Z1130⟩,⟨Z1984,(R (R Z5154 u86 86) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2784 117),(R (R Z5795 u63 63) u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4062 u15 15) u91 91),Z7343,(R u68 Z377 68)⟩,⟨Z1322,Z4702,Z1322,Z1322⟩,⟨Z2145,(R Z5313 u91 91),Z2145,Z2145⟩,⟨(R u121 Z2944 121),Z6184,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z637,(R (R Z4188 u63 63) u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),Z637⟩,⟨Z1533,(R (R Z4960 u15 15) u91 91),Z1533,Z1533⟩,⟨(R u47 Z2406 47),(R (R Z5421 u91 91) u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3183 u46 46),Z6725,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z888,(R (R Z4340 u91 91) u109 109),Z888,Z888⟩,⟨(R u4 Z1825 4),(R Z5039 u15 15),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z5570,Z2678,Z2678⟩,⟨Z3538,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z6904,(R u1 Z7 1)⟩,⟨(R Z915 u86 86),(R Z4362 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),(R Z5045 u15 15),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2690,(R Z5576 u63 63),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z173 68),Z3760,(R (R Z7106 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1156,(R Z4566 u106 106),Z1156,Z1156⟩,⟨(R u47 Z1995 47),(R (R (R Z5171 u63 63) u86 86) u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2809 53),Z5812,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4074 u15 15),Z7360,(R u1 Z389 1)⟩,⟨Z1330,(R Z4718 u63 63),Z1330,Z1330⟩,⟨Z2160,(R Z5320 u91 91),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4196 u91 91),Z7650,(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R (R (R Z4965 u15 15) u63 63) u91 91),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u47 Z2463 47),(R (R Z5446 u91 91) u109 109),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3206 u128 128),Z6733,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,Z6986,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),Z4397,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5065 u86 86) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,(R Z5684 u109 109),Z2713,Z2713⟩⟩,⟨⟨Z228,Z3801,(R Z7148 u46 46),Z228⟩,⟨Z1192,Z4599,Z1192,Z1192⟩,⟨Z2039,Z5203,Z2039,Z2039⟩,⟨Z2865,(R Z5846 u63 63),Z2865,Z2865⟩⟩,⟨⟨Z464,(R Z4113 u15 15),(R Z7430 u46 46),Z464⟩,⟨Z1397,(R (R (R Z4911 u15 15) u86 86) u106 106),Z1397,Z1397⟩,⟨Z2230,Z5358,Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R (R Z6398 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z732,Z4242,Z7712,Z732⟩,⟨(R u96 Z1644 96),(R (R Z4994 u15 15) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z5487 u63 63) u91 91) u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,Z6769,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4474 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1946 u46 46),(R (R Z5090 u86 86) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2739 117),(R Z5724 u63 63),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z316,Z3840,Z7196,Z316⟩,⟨(R u57 Z1250 57),(R (R Z4645 u63 63) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2066,Z5231,Z2066,Z2066⟩,⟨(R Z2910 u128 128),(R Z5871 u63 63),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4133 u86 86),(R (R Z7482 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),(R (R Z4929 u15 15) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2264,Z5384,Z2264,Z2264⟩,⟨(R Z3075 u64 64),(R (R Z6529 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4274 u106 106),(R (R Z7762 u64 64) u128 128),(R u96 Z792 96)⟩,⟨Z1734,(R (R Z5012 u15 15) u106 106),Z1734,Z1734⟩,⟨Z2608,Z5528,Z2608,Z2608⟩,⟨Z3427,Z6806,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,Z7074,(R u4 Z157 4)⟩,⟨Z1087,Z4534,Z1087,Z1087⟩,⟨Z1968,(R (R Z5128 u86 86) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R Z5777 u106 106),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,Z7296,(R u4 Z347 4)⟩,⟨Z1302,Z4683,Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R Z5284 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4170 u86 86),(R (R Z7577 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u14 Z1506 14),(R Z4948 u15 15),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2294 u106 106),Z5404,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6672 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4303,(R (R Z7826 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5028 u15 15) u63 63),Z1790,Z1790⟩,⟨Z2663,Z5553,Z2663,Z2663⟩,⟨Z3498,(R (R Z6847 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R (R Z6931 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z926,(R (R Z4368 u63 63) u91 91),Z926,Z926⟩,⟨(R u68 Z1848 68),(R (R Z5050 u15 15) u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2697,(R Z5585 u63 63),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R (R Z7117 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1162,(R Z4572 u106 106),Z1162,Z1162⟩,⟨Z2010,(R Z5181 u86 86),Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R Z5817 u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4087 u15 15),Z7377,(R u65 Z418 65)⟩,⟨Z1336,(R Z4726 u63 63),Z1336,Z1336⟩,⟨Z2191,Z5329,Z2191,Z2191⟩,⟨(R u57 Z2953 57),(R (R Z6289 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4212,Z7665,(R u14 Z655 14)⟩,⟨(R u95 Z1593 95),(R Z4970 u15 15),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨Z2493,(R Z5458 u91 91),Z2493,Z2493⟩,⟨(R (R Z3258 u111 111) u128 128),Z6740,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z6997 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4405,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z5074 u86 86),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2717,Z5689,Z2717,Z2717⟩⟩,⟨⟨Z251,Z3809,(R (R Z7157 u64 64) u128 128),Z251⟩,⟨(R u96 Z1213 96),(R Z4617 u63 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2050,(R Z5215 u91 91),Z2050,Z2050⟩,⟨(R Z2881 u64 64),Z5855,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4118 u15 15) u63 63),(R (R Z7443 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1409,(R (R Z4915 u15 15) u86 86),Z1409,Z1409⟩,⟨(R Z2238 u111 111),Z5366,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3015 57),Z6424,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u95 Z737 95),(R Z4250 u63 63),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u95 Z737 95)⟩,⟨Z1659,(R Z4999 u15 15),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5497 u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,(R (R Z6778 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,Z7046,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4485,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1950 u46 46),(R Z5103 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2743 117),(R Z5746 u63 63),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z328,Z3860,(R (R Z7237 u64 64) u128 128),Z328⟩,⟨Z1256,Z4649,Z1256,Z1256⟩,⟨Z2071,(R Z5250 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z5974,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4142 u86 86),(R (R Z7500 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1470 u31 31),(R Z4934 u15 15),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2273,(R Z5389 u63 63),Z2273,Z2273⟩,⟨Z3086,(R Z6556 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u96 Z804 96),(R Z4281 u109 109),Z7797,(R u96 Z804 96)⟩,⟨Z1750,(R (R Z5016 u15 15) u106 106),Z1750,Z1750⟩,⟨Z2613,Z5533,Z2613,Z2613⟩,⟨Z3454,Z6821,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3725,Z7080,(R u68 Z161 68)⟩,⟨Z1097,(R Z4550 u63 63),Z1097,Z1097⟩,⟨Z1972,(R Z5135 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R (R Z5787 u63 63) u106 106),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3970 u63 63),(R (R Z7306 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1312,(R Z4690 u63 63),Z1312,Z1312⟩,⟨(R u57 Z2100 57),Z5301,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6126,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4177 u86 86),Z7591,(R u68 Z589 68)⟩,⟨(R u14 Z1510 14),(R (R Z4952 u15 15) u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5410,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z873,(R Z4311 u63 63),(R (R (R Z7839 u46 46) u64 64) u128 128),Z873⟩,⟨Z1808,(R (R Z5032 u15 15) u109 109),Z1808,Z1808⟩,⟨Z2668,(R Z5560 u109 109),Z2668,Z2668⟩,⟨Z3527,(R (R Z6862 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R Z6942 u46 46),(R u1 Z18 1)⟩,⟨Z940,(R Z4381 u106 106),Z940,Z940⟩,⟨(R u68 Z1857 68),(R Z5054 u15 15),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z5659,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3783,(R (R Z7127 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1167,(R Z4578 u106 106),Z1167,Z1167⟩,⟨Z2026,(R (R Z5191 u63 63) u86 86),Z2026,Z2026⟩,⟨(R u117 Z2836 117),(R Z5824 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4098 u15 15),(R (R Z7391 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1340,(R Z4730 u63 63),Z1340,Z1340⟩,⟨Z2204,Z5334,Z2204,Z2204⟩,⟨(R u121 Z2973 121),Z6310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4217,(R Z7674 u46 46),(R u14 Z663 14)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z4974 u15 15),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨(R Z2502 u111 111),(R (R Z5466 u91 91) u106 106),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3333,Z6746,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,Z7014,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4412,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R (R Z5080 u86 86) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R Z5697 u63 63),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3828,(R Z7168 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1218,(R Z4625 u109 109),Z1218,Z1218⟩,⟨Z2056,(R (R Z5221 u63 63) u91 91),Z2056,Z2056⟩,⟨Z2897,Z5860,Z2897,Z2897⟩⟩,⟨⟨(R Z515 u15 15),(R Z4122 u86 86),Z7451,(R Z515 u15 15)⟩,⟨(R Z1420 u32 32),(R (R (R Z4920 u15 15) u63 63) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z5370,Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R (R Z6448 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u95 Z745 95),Z4257,Z7748,(R u95 Z745 95)⟩,⟨(R u65 Z1694 65),(R Z5003 u15 15),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R Z5504 u91 91),Z2582,Z2582⟩,⟨Z3390,Z6785,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,Z7057,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4501,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R (R Z5107 u86 86) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z5757 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z333,Z3866,Z7252,Z333⟩,⟨(R u121 Z1279 121),(R Z4672 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,(R Z5258 u106 106),Z2077,Z2077⟩,⟨(R u57 Z2922 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4152 u86 86) u106 106),(R Z7518 u46 46),(R u4 Z560 4)⟩,⟨(R u95 Z1474 95),(R Z4938 u15 15),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2278,(R Z5393 u109 109),Z2278,Z2278⟩,⟨Z3098,(R (R Z6568 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z817 1),Z4289,Z7806,(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5020 u15 15) u63 63) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,(R Z5542 u106 106),Z2639,Z2639⟩,⟨Z3471,Z6829,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,Z7088,(R u68 Z165 68)⟩,⟨Z1101,(R Z4554 u106 106),Z1101,Z1101⟩,⟨Z1976,(R (R Z5148 u86 86) u106 106),Z1976,Z1976⟩,⟨(R u117 Z2780 117),(R Z5792 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4057 u15 15),(R Z7328 u46 46),(R u68 Z371 68)⟩,⟨Z1316,Z4698,Z1316,Z1316⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5309 u63 63),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2941 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R (R Z4185 u63 63) u86 86),(R (R Z7617 u64 64) u128 128),Z599⟩,⟨(R u14 Z1520 14),(R (R Z4957 u15 15) u91 91),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5416 u63 63),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z882,(R Z4322 u91 91),(R (R Z7848 u64 64) u128 128),Z882⟩,⟨Z1816,(R Z5036 u15 15),Z1816,Z1816⟩,⟨Z2673,(R (R Z5565 u63 63) u109 109),Z2673,Z2673⟩,⟨Z3533,(R Z6874 u46 46),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R (R Z6970 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z964 u91 91),(R Z4389 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5058 u86 86) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R Z5679 u63 63),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3789,Z7135,(R u65 Z213 65)⟩,⟨Z1178,(R (R Z4587 u63 63) u106 106),Z1178,Z1178⟩,⟨Z2030,Z5197,Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R (R Z5834 u63 63) u109 109),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R Z4105 u15 15),Z7412,Z440⟩,⟨(R Z1363 u31 31),(R (R (R Z4906 u15 15) u86 86) u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2219,Z5352,Z2219,Z2219⟩,⟨(R u121 Z2979 121),Z6354,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4224 u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z4978 u15 15) u63 63),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2506 u128 128),(R Z5477 u91 91),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,(R (R Z6763 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,(R Z7023 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4418 u63 63),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R Z5085 u86 86),Z1928,Z1928⟩,⟨(R u53 Z2735 53),(R Z5704 u63 63),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3833,Z7181,(R Z302 u15 15)⟩,⟨Z1235,(R Z4633 u109 109),Z1235,Z1235⟩,⟨Z2060,Z5226,Z2060,Z2060⟩,⟨(R Z2906 u128 128),(R Z5865 u63 63),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z526,(R Z4128 u86 86),(R (R Z7467 u64 64) u128 128),Z526⟩,⟨Z1435,(R Z4925 u15 15),Z1435,Z1435⟩,⟨Z2254,(R Z5376 u106 106),Z2254,Z2254⟩,⟨Z3062,(R (R Z6492 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u14 Z773 14),Z4266,Z7754,(R u14 Z773 14)⟩,⟨Z1712,(R Z5008 u15 15),Z1712,Z1712⟩,⟨Z2600,(R Z5522 u106 106),Z2600,Z2600⟩,⟨Z3420,Z6791,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3696,Z7066,(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),(R Z4513 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z5112 u86 86),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R (R (R Z5767 u63 63) u106 106) u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R Z7274 u46 46),(R u4 Z340 4)⟩,⟨Z1290,Z4678,Z1290,Z1290⟩,⟨Z2081,(R Z5271 u106 106),Z2081,Z2081⟩,⟨(R u57 Z2929 57),Z6052,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4161 u86 86),(R (R Z7530 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u95 Z1487 95),(R Z4943 u15 15),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2290 u106 106),Z5397,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3102,(R (R Z6650 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),Z4294,(R (R Z7817 u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1782,(R Z5024 u15 15),Z1782,Z1782⟩,⟨Z2658,(R Z5547 u106 106),Z2658,Z2658⟩,⟨Z3491,Z6840,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,Z7096,(R u68 Z169 68)⟩,⟨Z1135,(R Z4561 u106 106),Z1135,Z1135⟩,⟨(R u47 Z1985 47),(R (R (R Z5156 u63 63) u86 86) u106 106),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2785 117),(R Z5801 u63 63),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4063 u15 15) u91 91),(R Z7349 u46 46),(R u68 Z378 68)⟩,⟨Z1325,(R Z4706 u63 63),Z1325,Z1325⟩,⟨Z2151,(R Z5315 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z6188,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,Z4189,(R Z7639 u46 46),Z639⟩,⟨(R u96 Z1539 96),(R (R Z4961 u15 15) u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2412 47),(R (R Z5423 u91 91) u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6726,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z905,(R Z4346 u91 91),Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z5040 u15 15),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,(R Z5571 u63 63),Z2680,Z2680⟩,⟨Z3539,(R (R Z6883 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3548,Z6910,(R u1 Z8 1)⟩,⟨(R Z916 u86 86),(R (R Z4365 u63 63) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z5046 u15 15) u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,(R Z5580 u63 63),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z174 68),Z3762,Z7108,(R u68 Z174 68)⟩,⟨(R u95 Z1157 95),(R Z4567 u106 106),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2004,(R Z5176 u86 86),Z2004,Z2004⟩,⟨(R u53 Z2810 53),(R Z5813 u63 63),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4077 u15 15),(R (R Z7361 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1331,(R Z4720 u63 63),Z1331,Z1331⟩,⟨(R Z2161 u46 46),(R Z5322 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2950 57),Z6238,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4197,(R (R Z7651 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z4967 u15 15),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2472,(R Z5447 u91 91),Z2472,Z2472⟩,⟨(R Z3207 u128 128),Z6734,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z6991 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z970,Z4398,Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5070 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2714,(R (R Z5686 u63 63) u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u14 Z237 14),Z3803,Z7150,(R u14 Z237 14)⟩,⟨(R Z1203 u32 32),Z4606,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,(R Z5207 u63 63),Z2040,Z2040⟩,⟨Z2869,(R Z5849 u63 63),Z2869,Z2869⟩⟩,⟨⟨(R Z487 u78 78),(R Z4114 u15 15),(R (R Z7433 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1398,(R (R Z4912 u15 15) u86 86),Z1398,Z1398⟩,⟨Z2235,Z5360,Z2235,Z2235⟩,⟨(R u57 Z3003 57),(R (R Z6400 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z733,Z4244,(R (R Z7722 u64 64) u128 128),Z733⟩,⟨(R u96 Z1646 96),(R Z4995 u15 15),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5493 u63 63) u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,Z6774,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,(R (R Z7036 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4478,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1947,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1947,Z1947⟩,⟨(R u117 Z2740 117),(R (R Z5731 u63 63) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,Z3854,(R Z7198 u46 46),Z317⟩,⟨(R u57 Z1251 57),(R (R Z4646 u63 63) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2067,Z5233,Z2067,Z2067⟩,⟨(R Z2911 u128 128),(R Z5872 u63 63),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4134 u86 86),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1447,(R Z4930 u15 15),Z1447,Z1447⟩,⟨Z2266,Z5385,Z2266,Z2266⟩,⟨Z3076,(R (R Z6530 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z793,(R Z4275 u106 106),(R Z7764 u46 46),Z793⟩,⟨Z1735,(R (R (R Z5013 u15 15) u106 106) u109 109),Z1735,Z1735⟩,⟨Z2609,Z5529,Z2609,Z2609⟩,⟨Z3428,Z6808,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,Z7076,(R u4 Z158 4)⟩,⟨Z1088,Z4540,Z1088,Z1088⟩,⟨Z1969,(R (R Z5130 u86 86) u109 109),Z1969,Z1969⟩,⟨(R u53 Z2757 53),(R (R Z5778 u63 63) u106 106),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,Z7297,(R u4 Z351 4)⟩,⟨Z1305,Z4686,Z1305,Z1305⟩,⟨(R u57 Z2091 57),(R Z5286 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),Z6106,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4172 u86 86),Z7578,(R u68 Z583 68)⟩,⟨Z1507,(R Z4949 u15 15),Z1507,Z1507⟩,⟨(R Z2320 u46 46),Z5406,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4306,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5029 u15 15) u109 109),Z1799,Z1799⟩,⟨Z2665,Z5555,Z2665,Z2665⟩,⟨Z3501,Z6857,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z6934,(R u1 Z13 1)⟩,⟨Z932,Z4373,Z932,Z932⟩,⟨(R u68 Z1851 68),(R Z5051 u15 15),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R Z5586 u63 63),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3778,Z7118,(R u1 Z186 1)⟩,⟨(R u95 Z1163 95),(R Z4573 u106 106),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2013,(R (R Z5182 u63 63) u86 86),Z2013,Z2013⟩,⟨(R u117 Z2833 117),(R Z5819 u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4088 u15 15),(R Z7379 u46 46),(R u65 Z421 65)⟩,⟨Z1337,(R Z4727 u63 63),Z1337,Z1337⟩,⟨(R u47 Z2194 47),(R Z5330 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2954 57),Z6294,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4213 u106 106),(R (R Z7666 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R u95 Z1594 95),(R (R Z4971 u15 15) u109 109),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2495,(R Z5459 u91 91),Z2495,Z2495⟩,⟨Z3317,Z6742,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R Z7000 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4406,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R Z5076 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,(R Z5692 u63 63),Z2718,Z2718⟩⟩,⟨⟨Z258,Z3823,(R (R Z7162 u64 64) u128 128),Z258⟩,⟨Z1215,(R Z4619 u63 63),Z1215,Z1215⟩,⟨Z2052,(R Z5216 u91 91),Z2052,Z2052⟩,⟨(R Z2883 u64 64),(R Z5856 u63 63),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4119 u15 15) u63 63),Z7445,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),(R (R Z4917 u15 15) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z5367,Z2239,Z2239⟩,⟨(R u121 Z3026 121),Z6430,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u95 Z739 95),(R Z4252 u63 63),Z7742,(R u95 Z739 95)⟩,⟨(R u1 Z1663 1),(R Z5000 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z5498 u63 63) u91 91),Z2560,Z2560⟩,⟨Z3382,Z6781,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3674,(R Z7049 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4489,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,(R Z5104 u86 86),Z1951,Z1951⟩,⟨(R u117 Z2744 117),(R Z5749 u63 63),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z329,Z3861,(R (R Z7247 u64 64) u128 128),Z329⟩,⟨(R u121 Z1268 121),Z4651,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z5251,Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z5986,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4145 u86 86),(R Z7508 u46 46),(R u4 Z554 4)⟩,⟨(R Z1471 u31 31),(R Z4935 u15 15),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2274,(R Z5390 u109 109),Z2274,Z2274⟩,⟨Z3092,Z6562,Z3092,Z3092⟩⟩,⟨⟨(R Z806 u78 78),(R Z4282 u109 109),(R Z7799 u46 46),(R Z806 u78 78)⟩,⟨(R Z1760 u106 106),(R (R Z5017 u15 15) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z5536,Z2623,Z2623⟩,⟨Z3456,(R Z6825 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R (R Z7081 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1098,(R Z4551 u63 63),Z1098,Z1098⟩,⟨Z1973,(R (R Z5137 u63 63) u86 86),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z5788 u63 63) u106 106),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4052 u15 15) u86 86),Z7310,(R u68 Z365 68)⟩,⟨Z1313,(R Z4691 u63 63),Z1313,Z1313⟩,⟨(R u57 Z2102 57),(R Z5302 u63 63),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6129,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4178 u86 86),(R Z7593 u46 46),(R u68 Z590 68)⟩,⟨(R u14 Z1517 14),(R (R Z4954 u15 15) u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5411 u63 63),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z875,(R Z4313 u91 91),(R (R Z7842 u64 64) u128 128),Z875⟩,⟨Z1813,(R (R Z5033 u15 15) u109 109),Z1813,Z1813⟩,⟨Z2669,(R Z5562 u109 109),Z2669,Z2669⟩,⟨Z3528,(R Z6865 u46 46),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z6945 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z947,(R Z4382 u106 106),Z947,Z947⟩,⟨(R u68 Z1859 68),(R (R Z5055 u15 15) u63 63),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,(R Z5662 u63 63),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z207 65),Z3784,Z7129,(R u65 Z207 65)⟩,⟨(R u95 Z1169 95),(R Z4579 u106 106),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2027 u111 111),(R (R Z5192 u63 63) u86 86),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2843 117),(R Z5825 u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4100 u15 15),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1343,(R Z4732 u63 63),Z1343,Z1343⟩,⟨(R u47 Z2207 47),Z5336,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2974 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4218,(R (R Z7677 u64 64) u128 128),(R u14 Z664 14)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4975 u15 15),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z5467 u91 91) u106 106),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3335,(R (R Z6747 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3632,(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4414,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5082 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z5699,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3829,(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R Z4626 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2057,Z5223,Z2057,Z2057⟩,⟨Z2898,(R Z5861 u63 63),Z2898,Z2898⟩⟩,⟨⟨Z517,(R Z4124 u86 86),(R (R Z7452 u64 64) u128 128),Z517⟩,⟨(R u96 Z1431 96),(R Z4921 u15 15),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2243,(R Z5372 u63 63),Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z6454,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u95 Z748 95),Z4258,Z7749,(R u95 Z748 95)⟩,⟨(R u65 Z1698 65),(R (R Z5004 u15 15) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,(R (R Z5505 u63 63) u91 91),Z2583,Z2583⟩,⟨Z3413,Z6787,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,Z7058,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z4502,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z5108 u86 86),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R (R Z5760 u63 63) u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z3868,(R Z7253 u46 46),Z334⟩,⟨(R u121 Z1280 121),Z4673,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5263,Z2078,Z2078⟩,⟨(R u57 Z2926 57),Z6036,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4154 u86 86),(R (R Z7521 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u95 Z1476 95),(R Z4940 u15 15),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2285,(R Z5394 u109 109),Z2285,Z2285⟩,⟨(R Z3099 u128 128),Z6623,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4290,(R (R Z7807 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R Z1764 u106 106),(R (R Z5021 u15 15) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2645,(R (R Z5543 u106 106) u109 109),Z2645,Z2645⟩,⟨Z3472,Z6834,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,Z7090,(R u68 Z166 68)⟩,⟨Z1102,(R Z4555 u106 106),Z1102,Z1102⟩,⟨Z1977,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2781 117),(R Z5793 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4058 u15 15),(R Z7339 u46 46),(R u68 Z372 68)⟩,⟨Z1317,Z4700,Z1317,Z1317⟩,⟨Z2138,(R Z5311 u63 63),Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z6174,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4186 u63 63) u86 86),(R (R Z7622 u64 64) u128 128),(R u14 Z607 14)⟩,⟨(R u96 Z1527 96),(R (R (R Z4958 u15 15) u91 91) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2402 47),(R Z5417 u63 63),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6716,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z885,(R Z4325 u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),Z885⟩,⟨Z1818,(R Z5037 u15 15),Z1818,Z1818⟩,⟨Z2675,Z5566,Z2675,Z2675⟩,⟨Z3534,(R (R Z6877 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z6976,(R u65 Z24 65)⟩,⟨Z966,Z4393,Z966,Z966⟩,⟨(R u68 Z1864 68),(R Z5059 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,(R Z5680 u109 109),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3792,(R (R Z7136 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1182,(R (R Z4588 u63 63) u106 106),Z1182,Z1182⟩,⟨Z2032,(R Z5200 u109 109),Z2032,Z2032⟩,⟨(R u117 Z2847 117),(R (R Z5836 u63 63) u109 109),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4106 u15 15),(R Z7419 u46 46),(R u14 Z447 14)⟩,⟨(R Z1367 u31 31),(R (R Z4907 u15 15) u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2223,(R Z5353 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2981 121),Z6358,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4230,(R (R Z7687 u64 64) u128 128),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4991 u15 15),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5479 u91 91),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4419 u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R Z5086 u86 86),Z1931,Z1931⟩,⟨(R u53 Z2736 53),(R Z5706 u63 63),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3835,(R Z7184 u46 46),(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R Z4634 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R Z5227 u109 109),Z2061,Z2061⟩,⟨(R Z2907 u128 128),(R Z5867 u63 63),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z532,(R (R Z4129 u86 86) u91 91),Z7468,Z532⟩,⟨Z1436,(R Z4926 u15 15),Z1436,Z1436⟩,⟨Z2256,(R Z5377 u106 106),Z2256,Z2256⟩,⟨Z3072,Z6493,Z3072,Z3072⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4269,(R Z7755 u46 46),(R (R Z783 u15 15) u32 32)⟩,⟨Z1720,(R Z5009 u15 15),Z1720,Z1720⟩,⟨Z2602,(R Z5524 u109 109),Z2602,Z2602⟩,⟨Z3422,(R (R Z6792 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R (R Z7067 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4514 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1964,(R Z5113 u86 86),Z1964,Z1964⟩,⟨Z2753,(R (R Z5773 u63 63) u106 106),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R (R Z7282 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1291,Z4679,Z1291,Z1291⟩,⟨Z2082,(R Z5273 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2930 121),Z6062,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4165 u86 86),(R (R Z7560 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z4944 u15 15) u109 109),Z1498,Z1498⟩,⟨(R Z2291 u106 106),Z5399,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4298,(R Z7819 u46 46),(R u65 Z843 65)⟩,⟨Z1787,(R Z5025 u15 15),Z1787,Z1787⟩,⟨Z2659,(R Z5548 u106 106),Z2659,Z2659⟩,⟨Z3493,Z6843,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3739,Z7097,(R u68 Z170 68)⟩,⟨Z1141,(R Z4562 u106 106),Z1141,Z1141⟩,⟨(R u47 Z1986 47),(R (R Z5157 u86 86) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2787 117),(R Z5806 u63 63),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4064 u15 15) u91 91),(R (R Z7352 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1326,(R Z4707 u63 63),Z1326,Z1326⟩,⟨(R Z2157 u46 46),(R Z5316 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,Z6194,Z2946,Z2946⟩⟩,⟨⟨(R Z646 u78 78),Z4190,(R (R Z7642 u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z4962 u15 15) u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2454,(R Z5425 u91 91),Z2454,Z2454⟩,⟨Z3203,(R Z6727 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R Z911 u86 86),(R Z4350 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),(R (R Z5041 u15 15) u63 63),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z5573,Z2681,Z2681⟩,⟨Z3540,Z6896,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36676 ok36676)
