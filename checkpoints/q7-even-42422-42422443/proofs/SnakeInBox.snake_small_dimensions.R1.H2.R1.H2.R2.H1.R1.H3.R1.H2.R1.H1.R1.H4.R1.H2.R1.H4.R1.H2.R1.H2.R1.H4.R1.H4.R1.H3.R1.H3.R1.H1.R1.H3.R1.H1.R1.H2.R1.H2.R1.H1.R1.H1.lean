import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17728 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 137998238957582) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 120960775290906) (lf 105015240155279) (lf 105015240155279)) (lf 12691900403601495359512) (lf 3309863)) (node (node (lf 5436219409) (lf 124809335144496) (lf 5436219409) (lf 5436219409)) (node (lf 855785096216887446) (lf 972891875030270032) (lf 855785096216887446) (lf 855785096216887446)) (lf 9150666052578913616040) (lf 3219847)) (node (node (lf 2214813717) (lf 990883186882166796) (lf 2214813717) (lf 2214813717)) (lf 14161584323) (lf 16175177937) (lf 8855355984270085161004)) (node (node (lf 11745419427) (lf 1044923084412551188) (lf 11745419427) (lf 11745419427)) (lf 1695823) (lf 136904835801273) (lf 1966192))) (node (node (node (lf 1646737) (lf 124809334915092) (lf 1646737) (lf 1646737)) (node (lf 62125695672337) (lf 846764697184600096) (lf 62125695672337) (lf 62125695672337)) (lf 137453719216330) (lf 3350935)) (node (node (lf 14161191059) (lf 124807723860036) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 1859755) (lf 9297942726354516951070)) (node (node (lf 34636831121431) (lf 127558113918988) (lf 34636831121431) (lf 34636831121431)) (lf 113263121064130) (lf 2007251) (lf 113261375242286)) (node (node (lf 12416589993) (lf 720658405899059222) (lf 12416589993) (lf 12416589993)) (lf 1071971074416656526) (lf 16980549821) (lf 138554572243056))) (node (node (node (lf 5167751181) (lf 127558583762966) (lf 5167751181) (lf 5167751181)) (node (lf 1482931) (lf 1044931881713664038) (lf 1482931) (lf 1482931)) (lf 69825364353055) (lf 3293529)) (node (node (lf 118207768879251) (lf 990869992742436876) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860077) (lf 16175177933) (lf 7896134291938117009438)) (node (node (lf 105014166282383) (lf 720654012013346830) (lf 105014166282383) (lf 105014166282383)) (lf 15638012101) (lf 8121131061) (lf 117660227125306)) (node (node (lf 12550758539) (lf 990896381692985366) (lf 12550758539) (lf 12550758539)) (lf 16174948559) (lf 2089209) (lf 8043744299713359953998))) (node (node (node (lf 113811198828687) (lf 1022420480244023328) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025301) (lf 990896384243122236) (lf 134702591025301) (lf 134702591025301)) (lf 130307766132901) (lf 3457387)) (node (node (lf 3825475609) (lf 828739301008424972) (lf 3825475609) (lf 3825475609)) (lf 69823216705567) (lf 909359) (lf 9371909846634584522782)) (node (node (lf 1351717) (lf 720657306387431444) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 2040055) (lf 117661435084876)) (node (node (lf 130304812884133) (lf 828752495148040218) (lf 130304812884133) (lf 130304812884133)) (lf 52232775721031) (lf 3244303) (lf 9298239994716249522262)))) (node (node (node (node (lf 1335435) (lf 124809334865934) (lf 1335435) (lf 1335435)) (node (lf 105015105904783) (lf 6493992592248802672672) (lf 105015105904783) (lf 105015105904783)) (lf 14564384921) (lf 3457327)) (node (node (lf 14026940559) (lf 124809335242812) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974287171734) (lf 120960775340120) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 909355) (lf 3441021)) (node (node (lf 4093861909) (lf 990888684440387596) (lf 4093861909) (lf 4093861909)) (lf 125907840344261) (lf 16174948529) (lf 9297996778346138517550)) (node (node (lf 3288670247) (lf 6936768486617095995412) (lf 3288670247) (lf 3288670247)) (lf 52232238784527) (lf 1007707) (lf 119861129461846))) (node (node (node (lf 109962438312080) (lf 137998775828502) (lf 109962438312080) (lf 109962438312080)) (node (lf 132503030849709) (lf 990899680899006496) (lf 132503030849709) (lf 132503030849709)) (lf 16980353243) (lf 3342663)) (node (node (lf 1243022086067363858) (lf 124809335324742) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 94905178124558541550600218) (lf 9224444023323630321834) (lf 9297996769550045495326)) (node (node (lf 52231030448159) (lf 6936651389728249266190) (lf 52231030448159) (lf 52231030448159)) (lf 4899528773) (lf 2023635) (lf 1474612)) (node (node (lf 3154485291) (lf 120956345597974) (lf 3154485291) (lf 3154485291)) (lf 62127843434573) (lf 9335178535360133824700) (lf 139654889193596))) (node (node (node (lf 94567664820362) (lf 138001326243866) (lf 94567664820362) (lf 94567664820362)) (node (lf 1532083) (lf 990906278371524646) (lf 1532083) (lf 1532083)) (lf 1810641) (lf 3490139)) (node (node (lf 118208171532435) (lf 6789068428839538032652) (lf 118208171532435) (lf 118208171532435)) (lf 8389107757) (lf 15906676909) (lf 9298086841542593069086)) (node (node (lf 104464343359630) (lf 990896381156114446) (lf 104464343359630) (lf 104464343359630)) (lf 6107537483) (lf 16712114405) (lf 136351925076026)) (node (node (lf 90673421238059478307651596) (lf 120956346155030) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16174948497) (lf 2040049) (lf 9298140911126400680014))) (node (node (node (lf 927837191354318991) (lf 1022435873407041568) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002839869819446395028) (lf 1044949475376365628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003074085041039229092) (lf 3408241)) (node (node (lf 10805780631) (lf 120955674509324) (lf 10805780631) (lf 10805780631)) (lf 17114325179) (lf 16175194319) (lf 95669054717996)) (node (node (lf 125905692565667) (lf 936830091722440724) (lf 125905692565667) (lf 125905692565667)) (lf 121510062301381) (lf 2039929) (lf 138552156323916)) (node (node (lf 8707709976289488486564) (lf 936845484885409818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 103367511432038389123694614) (lf 3211543) (lf 1022398488668962828)))) (node (node (node (node (lf 1597603) (lf 124804502077460) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 6789194540624220913696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12765696389844703002698) (lf 3227961)) (node (node (lf 11879587985) (lf 124809335259198) (lf 11879587985) (lf 11879587985)) (lf 1405189058262794264) (lf 1941731) (lf 3359103)) (node (node (lf 4093911053) (lf 846753702068322316) (lf 4093911053) (lf 4093911053)) (lf 125358017388738) (lf 958515) (lf 117659421818926)) (node (node (lf 3825606697) (lf 7674692292762348781588) (lf 3825606697) (lf 3825606697)) (lf 114912858300559) (lf 2056411) (lf 138552827412566))) (node (node (node (lf 1812062219) (lf 1022424877619511318) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833297) (lf 990910676015448096) (lf 132503030833297) (lf 132503030833297)) (lf 69825364451415) (lf 3178833)) (node (node (lf 12080816274) (lf 138003474939984) (lf 12080816274) (lf 12080816274)) (lf 9224227824150620029098) (lf 7584194605) (lf 119857371365406)) (node (node (lf 34636696870927) (lf 846754799297970190) (lf 34636696870927) (lf 34636696870927)) (lf 5973286981) (lf 2056371) (lf 138550545711156)) (node (node (lf 11745468587) (lf 990879889018322966) (lf 11745468587) (lf 11745468587)) (lf 12396576851988690042896) (lf 14093884496544902529086) (lf 119860458373196))) (node (node (node (lf 1171471) (lf 124808529051674) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 990895283926171696) (lf 12550824083) (lf 12550824083)) (lf 14564335777) (lf 3375461)) (node (node (lf 1253401) (lf 990873291277369356) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 9298240007367613317292) (lf 131951999451166)) (node (node (lf 10805829785) (lf 990906276760911886) (lf 10805829785) (lf 10805829785)) (lf 14698520779) (lf 16443547829) (lf 9298086856935755857978)) (node (node (lf 95119232770189) (lf 828750296124751898) (lf 95119232770189) (lf 95119232770189)) (lf 6107586627) (lf 3383707) (lf 139652339056726))) (node (node (node (lf 2214731791) (lf 127558583844896) (lf 2214731791) (lf 2214731791)) (node (lf 12819308711) (lf 1044949475913236548) (lf 12819308711) (lf 12819308711)) (lf 1612353545167224870) (lf 3359091)) (node (node (lf 14563877013) (lf 6789122472035066576908) (lf 14563877013) (lf 14563877013)) (lf 12819226783) (lf 16040714415) (lf 113261241024556)) (node (node (lf 125906229502117) (lf 127553281146900) (lf 125906229502117) (lf 125906229502117)) (lf 121509793800333) (lf 16712130777) (lf 119860592590926)) (node (node (lf 8707709976289488437388) (lf 120958896013338) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 135804116066455) (lf 3326231) (lf 1022420478901846028)))) (node (node (node (node (lf 598033) (lf 1022424877485293588) (lf 598033) (lf 598033)) (node (lf 8781505959233624260750) (lf 7969822190140798730272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 104576584825607806998102042) (lf 3391803)) (node (node (lf 1543675923) (lf 1022425980218163268) (lf 1543675923) (lf 1543675923)) (lf 16711622825) (lf 2056431) (lf 3473791)) (node (node (lf 18144022454287) (lf 990900779068473356) (lf 18144022454287) (lf 18144022454287)) (lf 12027664488512367419458) (lf 13651140118578578735154) (lf 136351119769646)) (node (node (lf 15637749927) (lf 990900779605344276) (lf 15637749927) (lf 15637749927)) (lf 131405532684431) (lf 1711436586065756220) (lf 136354072559706))) (node (node (node (lf 11476787339) (lf 124809334931478) (lf 11476787339) (lf 11476787339)) (node (lf 1080961229026295952) (lf 1044931881579446308) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 69825364451359) (lf 3473751)) (node (node (lf 10256777031044749778962) (lf 124809066037336) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1548349) (lf 8389500973) (lf 139648580960286)) (node (node (lf 52231030431767) (lf 6493974567954688507918) (lf 52231030431767) (lf 52231030431767)) (lf 14564270279) (lf 9224480056518695862450) (lf 131953475846196)) (node (node (lf 11745452195) (lf 990888685111476246) (lf 11745452195) (lf 11745452195)) (lf 114912858317001) (lf 17114783935) (lf 139651667968076))) (node (node (node (lf 113811198713999) (lf 15234482202) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 990906279579484216) (lf 103915996995749) (lf 103915996995749)) (lf 1876195) (lf 3359079)) (node (node (lf 5972893719) (lf 6936651388628737638412) (lf 5972893719) (lf 5972893719)) (lf 138551150149804) (lf 7584211023) (lf 8043744273325080887326)) (node (node (lf 11208532131) (lf 5903633724897170210836) (lf 11208532131) (lf 11208532131)) (lf 13893197963) (lf 1040503) (lf 9371927876426256826426)) (node (node (lf 103915728511117) (lf 972865486348091418) (lf 103915728511117) (lf 103915728511117)) (lf 14698569923) (lf 3293449) (lf 139654620758136))) (node (node (node (lf 3288473613) (lf 127558583877668) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 990910678565584966) (lf 12819259543) (lf 12819259543)) (lf 1117024664621449384) (lf 3408249)) (node (node (lf 3959676955) (lf 990879888347234316) (lf 3959676955) (lf 3959676955)) (lf 1144019321196232862) (lf 1657386792662171696) (lf 125355869110316)) (node (node (lf 1026919682631049378) (lf 7674566191972782178324) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707800064226900869260) (lf 16712114361) (lf 139651802185806)) (node (node (lf 105015240155307) (lf 104459913379866) (lf 105015240155307) (lf 105015240155307)) (lf 1108004270018969750) (lf 3195173) (lf 124809334849548))))) (node (node (node (node (node (lf 286739) (lf 1022413881966198798) (lf 286739) (lf 286739)) (node (lf 131404458762415) (lf 14764720154) (lf 131404458762415) (lf 131404458762415)) (lf 1549304248486395928) (lf 3375405)) (node (node (lf 9731956877) (lf 138003474677808) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974287270054) (lf 1044953874765119568) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 909421) (lf 3375485)) (node (node (lf 2214813709) (lf 1044926382410612748) (lf 2214813709) (lf 2214813709)) (lf 13624729795) (lf 16175177905) (lf 98967723868206)) (node (node (lf 95668787273890) (lf 6789140490831622602772) (lf 95668787273890) (lf 95668787273890)) (lf 44535523139655) (lf 9187586568371679461560) (lf 2031736))) (node (node (node (lf 1384601) (lf 138003474448404) (lf 1384601) (lf 1384601)) (node (lf 11216124826914660876304) (lf 1044938478380875808) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1126020867820241098) (lf 3547567)) (node (node (lf 12013723795) (lf 127558584139844) (lf 12013723795) (lf 12013723795)) (lf 34638710399003) (lf 2056395) (lf 98966650126366)) (node (node (lf 52229017165847) (lf 990873291411587086) (lf 52229017165847) (lf 52229017165847)) (lf 117661167575234) (lf 2007219) (lf 131953073193006)) (node (node (lf 15637815465) (lf 846759197344481302) (lf 15637815465) (lf 15637815465)) (lf 1071971074416623758) (lf 16980484285) (lf 139654083887216))) (node (node (node (lf 9887797121270329483274) (lf 124805307432986) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550840499) (lf 990893084231794726) (lf 12550840499) (lf 12550840499)) (lf 12913288357382309134366) (lf 3359067)) (node (node (lf 10671562903) (lf 666609712409772044) (lf 10671562903) (lf 10671562903)) (lf 8389107771) (lf 16175177901) (lf 8043708244528061857822)) (node (node (lf 105014031999119) (lf 7674638246268285353998) (lf 105014031999119) (lf 105014031999119)) (lf 15638077641) (lf 8389566565) (lf 119859250413626)) (node (node (lf 1417261) (lf 855766398881218582) (lf 1417261) (lf 1417261)) (lf 14027448465) (lf 2089201) (lf 8855401038958056620110))) (node (node (node (lf 783713206245908618) (lf 1022424878290599968) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 1044942878306500668) (lf 103915996881045) (lf 103915996881045)) (lf 134705812644037) (lf 3539307)) (node (node (lf 5972959257) (lf 846753699786342412) (lf 5972959257) (lf 5972959257)) (lf 69823216607263) (lf 8523735119) (lf 9371927861033094037534)) (node (node (lf 55528894341157) (lf 792714901499101204) (lf 55528894341157) (lf 55528894341157)) (lf 12249124497688531386380) (lf 17114783959) (lf 119860458373196)) (node (node (lf 130303739076749) (lf 120957285203994) (lf 130303739076749) (lf 130303739076749)) (lf 52232775720983) (lf 3326223) (lf 9372081014206750490710)))) (node (node (node (node (lf 1597579) (lf 138003474399246) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 6789140497428692369440) (lf 105015105872015) (lf 105015105872015)) (lf 16711885001) (lf 3309873)) (node (node (lf 10805715085) (lf 138003474776124) (lf 10805715085) (lf 10805715085)) (node (lf 1107989973884518550) (lf 127558114541656) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 614443) (lf 3473789)) (node (node (lf 4093861901) (lf 792710506539778060) (lf 4093861901) (lf 4093861901)) (lf 112163609419970) (lf 8892402629997261095088) (lf 112161863598126)) (node (node (lf 3825541159) (lf 990888684977258516) (lf 3825541159) (lf 3825541159)) (lf 52232104501263) (lf 1007675) (lf 125358687682646))) (node (node (node (lf 1138699) (lf 1022405086409916438) (lf 1138699) (lf 1138699)) (node (lf 132503030849705) (lf 990900780410650656) (lf 132503030849705) (lf 132503030849705)) (lf 16980353229) (lf 3457357)) (node (node (lf 99516071190675) (lf 124807858077766) (lf 99516071190675) (lf 99516071190675)) (lf 94905178115550791936065562) (lf 7584194661) (lf 113260301500446)) (node (node (lf 17044242358287) (lf 990874390923231246) (lf 17044242358287) (lf 17044242358287)) (lf 5436416071) (lf 2023603) (lf 117659824472116)) (node (node (lf 3959791659) (lf 82469680529430) (lf 3959791659) (lf 3959791659)) (lf 62127843434513) (lf 2089087) (lf 113263388508236))) (node (node (node (lf 112159850864778) (lf 138001460477978) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466531) (lf 990910676418101286) (lf 1466531) (lf 1466531)) (lf 14832771233) (lf 3539291)) (node (node (lf 14429642899) (lf 6936642381429482881036) (lf 14429642899) (lf 14429642899)) (lf 103916399665325) (lf 16980484301) (lf 9371873817837565493278)) (node (node (lf 104464276177038) (lf 855762000834707470) (lf 104464276177038) (lf 104464276177038)) (lf 6107553867) (lf 16712114357) (lf 138550948364346)) (node (node (lf 103915728511147) (lf 127558114000918) (lf 103915728511147) (lf 103915728511147)) (lf 8855378520966094717072) (lf 139654890193136) (lf 9371927887421373104206))) (node (node (node (lf 927837191354310794) (lf 124809335013408) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9002857884217955877012) (lf 990910677894496316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003074083391570215076) (lf 3441009)) (node (node (lf 12416393367) (lf 76972122390540) (lf 12416393367) (lf 12416393367)) (lf 105015911243935) (lf 16175194287) (lf 98967589650476)) (node (node (lf 125906229436579) (lf 972858889278275604) (lf 125906229436579) (lf 125906229436579)) (lf 114912724033677) (lf 1693419988264583256) (lf 139651667968076)) (node (node (lf 8707655931444491223180) (lf 120958090608666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 119311441748167) (lf 3227927) (lf 124803965206540)))) (node (node (node (node (lf 106663500726410) (lf 1022405086275698708) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781442908838841073806) (lf 6936768493214165762080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12765696389844703002650) (lf 3277113)) (node (node (lf 14027071633) (lf 138003474792510) (lf 14027071633) (lf 14027071633)) (lf 12416622761) (lf 1941707) (lf 3383707)) (node (node (lf 4093812749) (lf 1044938477038698508) (lf 4093812749) (lf 4093812749)) (lf 1630279) (lf 974931) (lf 119858445107246)) (node (node (lf 11342766245) (lf 990895282047123476) (lf 11342766245) (lf 11342766245)) (lf 114912858267791) (lf 2056379) (lf 139652339056726))) (node (node (node (lf 9597722763) (lf 1022425977131155478) (lf 9597722763) (lf 9597722763)) (node (lf 797232803100295312) (lf 120957017243680) (lf 797232803100295312) (lf 797232803100295312)) (lf 52232909938719) (lf 3244369)) (node (node (lf 12080840853) (lf 124808529166416) (lf 12080840853) (lf 12080840853)) (lf 1126004373065261234) (lf 8389501029) (lf 131951999451166)) (node (node (lf 52228882915343) (lf 855761998686928910) (lf 52228882915343) (lf 52228882915343)) (lf 5973352521) (lf 1859795) (lf 139650057355316)) (node (node (lf 11611234467) (lf 720658410059857942) (lf 11611234467) (lf 11611234467)) (lf 12396716465226540220432) (lf 14093884496544902398014) (lf 125358016593996))) (node (node (node (lf 9961448981879765196810) (lf 124809065988122) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1482805) (lf 990910677089189936) (lf 1482805) (lf 1482805)) (lf 1777825) (lf 3391845)) (node (node (lf 1677910037) (lf 666609716973174796) (lf 1677910037) (lf 1677910037)) (lf 103916332548268) (lf 1957999) (lf 136350046027806)) (node (node (lf 10805829777) (lf 990910674807488526) (lf 10805829777) (lf 10805829777)) (lf 13758980235) (lf 8523817079) (lf 9371873833230728282170)) (node (node (lf 103915460059277) (lf 846764694902669338) (lf 103915460059277) (lf 103915460059277)) (lf 14698602707) (lf 3178761) (lf 136354072559706))) (node (node (node (lf 3288473615) (lf 1022413883442593828) (lf 3288473615) (lf 3288473615)) (node (lf 12819308695) (lf 1044953873959813188) (lf 12819308695) (lf 12819308695)) (lf 132506789388489) (lf 3424627)) (node (node (lf 12416458905) (lf 6936696424625011425292) (lf 12416458905) (lf 12416458905)) (lf 17114325167) (lf 1144046262788145326) (lf 1409068)) (node (node (lf 810742502202319010) (lf 6493974571253223391252) (lf 810742502202319010) (lf 810742502202319010)) (lf 130306960629901) (lf 16712130745) (lf 131955220676686)) (node (node (lf 1433647) (lf 103360401735706) (lf 1433647) (lf 1433647)) (lf 1108004270019068102) (lf 3178785) (lf 1022425976460066828)))) (node (node (node (node (lf 1188989886728962064) (lf 1022425976996937748) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1450033) (lf 990893083829141536) (lf 1450033) (lf 1450033)) (lf 121510733439179) (lf 3473723)) (node (node (lf 1812127763) (lf 1022431477776384068) (lf 1812127763) (lf 1812127763)) (lf 16711622809) (lf 1958091) (lf 3506559)) (node (node (lf 34636831121435) (lf 990906276626694156) (lf 34636831121435) (lf 34636831121435)) (lf 118211393167559) (lf 2023669) (lf 138550143057966)) (node (node (lf 11879653541) (lf 990906277163565076) (lf 11879653541) (lf 11879653541)) (lf 1071971074416656582) (lf 1711436586065690684) (lf 138553095848026))) (node (node (node (lf 13624270987) (lf 138003474464790) (lf 13624270987) (lf 13624270987)) (node (lf 1080961228892078224) (lf 990893084097576996) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 69825364418639) (lf 3178841)) (node (node (lf 1252047977019793426) (lf 15235514462) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 4094124085) (lf 7315497005) (lf 112160789856286)) (node (node (lf 52231030431759) (lf 7010483402019495477262) (lf 52231030431759) (lf 52231030431759)) (lf 15638012103) (lf 2007157) (lf 112162668904506)) (node (node (lf 12550791339) (lf 990893083158052886) (lf 12550791339) (lf 12550791339)) (lf 14027448525) (lf 17114718399) (lf 9298185946023162839116))) (node (node (node (lf 96217938911371) (lf 16845094938) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 990910677626060856) (lf 103916265447589) (lf 103916265447589)) (lf 1859779) (lf 3424615)) (node (node (lf 2214797333) (lf 990874390789013516) (lf 2214797333) (lf 2214797333)) (lf 1564735) (lf 7584210991) (lf 8412679154799943008286)) (node (node (lf 12013838499) (lf 6936651393026784149524) (lf 12013838499) (lf 12013838499)) (lf 14698504387) (lf 8523800663) (lf 9372062984415078187066)) (node (node (lf 130304812916909) (lf 120957016735770) (lf 130304812916909) (lf 130304812916909)) (lf 14698569875) (lf 3326217) (lf 9298140915524447191126))) (node (node (node (lf 5435957261) (lf 124809335062566) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 972886377472131142) (lf 12819161239) (lf 12819161239)) (lf 1080992018976014504) (lf 3424633)) (node (node (lf 6107160603) (lf 720652912501719052) (lf 6107160603) (lf 6107160603)) (lf 4765294659) (lf 16175194321) (lf 136350985551916)) (node (node (lf 1368103) (lf 7969714097152671875092) (lf 1368103) (lf 1368103)) (lf 8707854109071898132620) (lf 16712016089) (lf 1753174)) (node (node (lf 97318524510351) (lf 120959432949786) (lf 97318524510351) (lf 97318524510351)) (lf 1108003719927611542) (lf 3309861) (lf 138003474382860))))) (node (node (node (node (node (lf 548883) (lf 1130507969604599822) (lf 548883) (lf 548883)) (node (lf 131403519221903) (lf 15571058714) (lf 131403519221903) (lf 131403519221903)) (lf 14564384969) (lf 3391789)) (node (node (lf 10805715087) (lf 124809335210040) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974287270038) (lf 120960238469200) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 893003) (lf 3391869)) (node (node (lf 4093911067) (lf 6936768482219049484300) (lf 4093911067) (lf 4093911067)) (lf 14161600707) (lf 16175145137) (lf 102266258800686)) (node (node (lf 1384489) (lf 990882087907393556) (lf 1384489) (lf 1384489)) (lf 52232238784583) (lf 1024123) (lf 2064508))) (node (node (node (lf 1646745) (lf 124804502634516) (lf 1646745) (lf 1646745)) (node (lf 97318524526761) (lf 990896382364074016) (lf 97318524526761) (lf 97318524526761)) (lf 137453652033738) (lf 3227975)) (node (node (lf 14161207443) (lf 1022431477910601798) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665770) (lf 2056363) (lf 102265185058846)) (node (node (lf 34636831121423) (lf 675618011176157198) (lf 34636831121423) (lf 34636831121423)) (lf 117661570228418) (lf 2056439) (lf 102266661453876)) (node (node (lf 15637881001) (lf 855766396733440022) (lf 15637881001) (lf 15637881001)) (lf 1071970524325265550) (lf 16980353213) (lf 138555109113976))) (node (node (node (lf 112711552835723) (lf 124806381305882) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 1044936279760240678) (lf 12148170915) (lf 12148170915)) (lf 14832836817) (lf 3391835)) (node (node (lf 14429659287) (lf 5903624713299868942348) (lf 14429659287) (lf 14429659287)) (lf 4094074925) (lf 16980484325) (lf 8855364983772758523934)) (node (node (lf 87971601760398) (lf 990888684574605326) (lf 87971601760398) (lf 87971601760398)) (lf 15638143177) (lf 8389566517) (lf 125356808634426)) (node (node (lf 26941055082509) (lf 990906277297782806) (lf 26941055082509) (lf 26941055082509)) (lf 132505178595473) (lf 2072825) (lf 9298122896727891165262))) (node (node (node (lf 927828394321764490) (lf 1022425977802244128) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857885867424759972) (lf 990900782289698876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 134705812644005) (lf 3285391)) (node (node (lf 5973155865) (lf 936825693675929612) (lf 5973155865) (lf 5973155865)) (lf 12819325103) (lf 8523735087) (lf 9298239963929923944478)) (node (node (lf 10773132750418941878306) (lf 828743699054936084) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 114912724082829) (lf 2089207) (lf 131955086458956)) (node (node (lf 130304812884109) (lf 120957419438106) (lf 130304812884109) (lf 130304812884109)) (lf 48934106488855) (lf 3195157) (lf 9372081016405773746266)))) (node (node (node (node (lf 1335443) (lf 124804099981326) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 990882088712699936) (lf 131404458745999) (lf 131404458745999)) (lf 16711884953) (lf 3178809)) (node (node (lf 11879456909) (lf 138001326522428) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 15571058782) (lf 1515577) (lf 1515577)) (lf 13355992209000642461738) (lf 3506557)) (node (node (lf 2214764557) (lf 990893082486964236) (lf 2214764557) (lf 2214764557)) (lf 1026932878649893058) (lf 974965) (lf 113261375242286)) (node (node (lf 3288670245) (lf 7969822183543728963604) (lf 3288670245) (lf 3288670245)) (lf 100949364644900102929465414) (lf 2072827) (lf 131955757547606))) (node (node (node (lf 1006739467) (lf 1130506870629826582) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849681) (lf 990906277968871456) (lf 132503030849681) (lf 132503030849681)) (lf 138553297944780) (lf 3440975)) (node (node (lf 10201768082) (lf 1022435876628267088) (lf 10201768082) (lf 10201768082)) (lf 94905178124557991190806554) (lf 8389533805) (lf 1294366)) (node (node (lf 34636696870935) (lf 675618015739559950) (lf 34636696870935) (lf 34636696870935)) (lf 5973286983) (lf 2056419) (lf 119858847760436)) (node (node (lf 3959808043) (lf 127553415364630) (lf 3959808043) (lf 3959808043)) (lf 62127843418129) (lf 69826438225983) (lf 7896134317226884448332))) (node (node (node (lf 112161729912970) (lf 124807723647002) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466515) (lf 120957419896870) (lf 1466515) (lf 1466515)) (lf 1810593) (lf 3318163)) (node (node (lf 14429708439) (lf 7674512144379207122956) (lf 14429708439) (lf 14429708439)) (lf 139100906021045) (lf 16980484269) (lf 117658348077086)) (node (node (lf 1318945) (lf 7969885230639977381902) (lf 1318945) (lf 1318945)) (lf 13893214411) (lf 16980549861) (lf 139650460008506)) (node (node (lf 97318390292621) (lf 127553415921686) (lf 97318390292621) (lf 97318390292621)) (lf 1728595) (lf 3416479) (lf 119861129461846))) (node (node (node (lf 1187857) (lf 138003474546720) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 120958896291900) (lf 12819308723) (lf 12819308723)) (lf 196820501119046) (lf 3457393)) (node (node (lf 10805780629) (lf 127552744275980) (lf 10805780629) (lf 10805780629)) (lf 140200551866543) (lf 17114718415) (lf 102266124582956)) (node (node (lf 99517413531813) (lf 120956211380244) (lf 99517413531813) (lf 99517413531813)) (lf 121510062301325) (lf 1693419988264583224) (lf 1687630)) (node (node (lf 8707709976289488486540) (lf 120958627545114) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135804250415303) (lf 3277079) (lf 1022405085738827788)))) (node (node (node (node (lf 204817) (lf 1022413882368851988) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 7674638256163890004000) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12765696389844702937114) (lf 3309881)) (node (node (lf 14027202705) (lf 124807321206846) (lf 14027202705) (lf 14027202705)) (lf 12416622745) (lf 1941675) (lf 3408255)) (node (node (lf 1302559) (lf 990896381021896716) (lf 1302559) (lf 1302559)) (lf 5302198343) (lf 974899) (lf 125356003328046)) (node (node (lf 11879653543) (lf 1044938477575569428) (lf 11879653543) (lf 11879653543)) (lf 131405666967695) (lf 1711436586065756268) (lf 125358956118106))) (node (node (node (lf 11476770955) (lf 1022431474689376278) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026328744) (lf 127554087010336) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 69825364451407) (lf 3260753)) (node (node (lf 1237015) (lf 127558584238160) (lf 1237015) (lf 1237015)) (lf 1126003273486450858) (lf 7315693613) (lf 136350046027806)) (node (node (lf 52231030431771) (lf 120955808727054) (lf 52231030431771) (lf 52231030431771)) (lf 13490512069) (lf 1859763) (lf 8855355988668131672116)) (node (node (lf 12550774955) (lf 1044923084546768918) (lf 12550774955) (lf 12550774955)) (lf 12396716465226540187664) (lf 14093884496544365527102) (lf 131955086458956))) (node (node (node (lf 9961593097067841052682) (lf 15235514394) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339638579237) (lf 120958090985520) (lf 31339638579237) (lf 31339638579237)) (lf 1712289) (lf 3424613)) (node (node (lf 2214797335) (lf 1044916486805815308) (lf 2214797335) (lf 2214797335)) (lf 138551150198964) (lf 925807) (lf 138549069316126)) (node (node (lf 88521290481808) (lf 972855591146553358) (lf 88521290481808) (lf 88521290481808)) (lf 13893198019) (lf 991351) (lf 9298122885732774887482)) (node (node (lf 103915728511141) (lf 855771894291628058) (lf 103915728511141) (lf 103915728511141)) (lf 14430134467) (lf 3227913) (lf 136355548954736))) (node (node (node (lf 5435957263) (lf 1022418281489170468) (lf 5435957263) (lf 5435957263)) (node (lf 16577454265) (lf 120959433162820) (lf 16577454265) (lf 16577454265)) (lf 132506789388457) (lf 3252619)) (node (node (lf 14563942553) (lf 7674566187574735667212) (lf 14563942553) (lf 14563942553)) (lf 17114325151) (lf 1974385) (lf 117659287601196)) (node (node (lf 1026915284316102818) (lf 6789122476433113088020) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8707854109071898132676) (lf 136905775456441) (lf 136353267253326)) (node (node (lf 26941189316623) (lf 127555965779994) (lf 26941189316623) (lf 26941189316623)) (lf 972895731106496662) (lf 3244321) (lf 1022431474018287628)))) (node (node (node (node (lf 1253521) (lf 1022431474555158548) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 7674692299359418548256) (lf 62125695688749) (lf 62125695688749)) (lf 1126020867820241098) (lf 3506491)) (node (node (lf 10134659219) (lf 1022435875822960708) (lf 10134659219) (lf 10134659219)) (lf 136901614280873) (lf 1958059) (lf 94568603549726)) (node (node (lf 52229017165851) (lf 990910674673270796) (lf 52229017165851) (lf 52229017165851)) (lf 118211393151171) (lf 2056437) (lf 139649654702126)) (node (node (lf 12416524453) (lf 990910675210141716) (lf 12416524453) (lf 12416524453)) (lf 936862535504150670) (lf 14020088513050675347516) (lf 139652607492186))) (node (node (node (lf 909820592747806859) (lf 124804636852246) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466419) (lf 1044936279626022948) (lf 1466419) (lf 1466419)) (lf 52232641437727) (lf 3227993)) (node (node (lf 1252047977422454807) (lf 16846127198) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 68723570860085) (lf 16175177957) (lf 9150503881753393463326)) (node (node (lf 88521357582479) (lf 7674566188674247294990) (lf 88521357582479) (lf 88521357582479)) (lf 14027399365) (lf 8389599349) (lf 113262180548666)) (node (node (lf 11745452171) (lf 990895282181341206) (lf 11745452171) (lf 11745452171)) (lf 132505178595533) (lf 1148555360443678910) (lf 117661569302606))) (node (node (node (lf 113810124955787) (lf 15571116058) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447573) (lf 120958627856440) (lf 103916265447573) (lf 103916265447573)) (lf 1859747) (lf 3457383)) (node (node (lf 3825410069) (lf 720652908340920332) (lf 3825410069) (lf 3825410069)) (lf 34638576082975) (lf 1040495) (lf 8855401012569777553438)) (node (node (lf 11476983971) (lf 7305586274501646270484) (lf 11476983971) (lf 11476983971)) (lf 14698504331) (lf 974935) (lf 113263388508236)) (node (node (lf 130304007577741) (lf 87967238717466) (lf 130304007577741) (lf 130304007577741)) (lf 981902380672499858) (lf 3195149) (lf 9371927891819419615318))) (node (node (node (lf 3288604689) (lf 1022418282294476848) (lf 3288604689) (lf 3288604689)) (node (lf 16577454247) (lf 120959567380550) (lf 16577454247) (lf 16577454247)) (lf 1117020815994978472) (lf 3449251)) (node (node (lf 6107389979) (lf 1044923083875680268) (lf 6107389979) (lf 6107389979)) (lf 13356277955) (lf 16175194289) (lf 138550008840236)) (node (node (lf 1324083581899038754) (lf 990879888884105236) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 8707854107422429315212) (lf 16712016057) (lf 1785946)) (node (node (lf 105015240155303) (lf 120959567183898) (lf 105015240155303) (lf 105015240155303)) (lf 1777753) (lf 3162407) (lf 124803965763596))))) (node (node (node (node (node (lf 1204363) (lf 1022431474152505358) (lf 1204363) (lf 1204363)) (node (lf 105015105904807) (lf 15570026522) (lf 105015105904807) (lf 105015105904807)) (lf 16711885015) (lf 3457325)) (node (node (lf 11879456911) (lf 138003474743352) (lf 11879456911) (lf 11879456911)) (node (lf 1107986675349635222) (lf 127558114476112) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 909387) (lf 3416479)) (node (node (lf 1812111373) (lf 7674638245168773726220) (lf 1812111373) (lf 1812111373)) (lf 1613893) (lf 132506789224625) (lf 102266258800686)) (node (node (lf 2751782949) (lf 990883187419037716) (lf 2751782949) (lf 2751782949)) (lf 44535523106831) (lf 1040507) (lf 2080894))) (node (node (node (lf 1646761) (lf 127558583746580) (lf 1646761) (lf 1646761)) (node (lf 97318524526737) (lf 855771896439357472) (lf 97318524526737) (lf 97318524526737)) (lf 14832853197) (lf 3260743)) (node (node (lf 945853788350218387) (lf 1022435875957178438) (lf 945853788350218387) (lf 945853788350218387)) (lf 94905178124558541550665754) (lf 1663147) (lf 7600896314765679738910)) (node (node (lf 52229017165839) (lf 5903633721598635327502) (lf 52229017165839) (lf 52229017165839)) (lf 1646665) (lf 2023651) (lf 112162266251316)) (node (node (lf 1400875) (lf 891795194289274902) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 139104664395965) (lf 139654620758136))) (node (node (node (lf 112711552868493) (lf 124807186710554) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 990895283255083046) (lf 12148170899) (lf 12148170899)) (lf 1810649) (lf 3473755)) (node (node (lf 10671546515) (lf 6493920523659648335884) (lf 10671546515) (lf 10671546515)) (lf 8389107765) (lf 15906676941) (lf 9150512888952648220702)) (node (node (lf 104464343359638) (lf 990895281644470286) (lf 104464343359638) (lf 104464343359638)) (lf 5302231115) (lf 7852564533) (lf 131953878499386)) (node (node (lf 90673421238059478307651620) (lf 990910675344359446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16174948553) (lf 2072817) (lf 9371909873022863589454))) (node (node (node (lf 927837190414786698) (lf 1022431475360464928) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9002857885867424759956) (lf 990906279847919676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003074085041039229124) (lf 3375473)) (node (node (lf 10268893333) (lf 972854491231764492) (lf 10268893333) (lf 10268893333)) (lf 12819325087) (lf 7449731119) (lf 95669054717996)) (node (node (lf 99517413499043) (lf 846758097832853524) (lf 99517413499043) (lf 99517413499043)) (lf 121509793849485) (lf 2023639) (lf 136353133035596)) (node (node (lf 6936768500368374268044) (lf 846773490995822618) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 52232641372183) (lf 3162391) (lf 9372081028500401651824)))) (node (node (node (node (lf 1597587) (lf 137998239514638) (lf 1597587) (lf 1597587)) (node (lf 7010555477762724118670) (lf 990883188224344096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1117012018962432152) (lf 3211577)) (node (node (lf 14026940557) (lf 127558584074300) (lf 14026940557) (lf 14026940557)) (lf 1405154423310975000) (lf 1958125) (lf 3539325)) (node (node (lf 4093911061) (lf 990895281510252556) (lf 4093911061) (lf 4093911061)) (lf 125357748953282) (lf 958547) (lf 1425454)) (node (node (lf 3825541157) (lf 990893083023835156) (lf 3825541157) (lf 3825541157)) (lf 114912858300615) (lf 2089211) (lf 136353804124246))) (node (node (node (lf 1812045835) (lf 1130507970141470742) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833321) (lf 936836689732173856) (lf 132503030833321) (lf 132503030833321)) (lf 52232909938767) (lf 3457359)) (node (node (lf 98966248267922) (lf 124809335406672) (lf 98966248267922) (lf 98966248267922)) (lf 105016045559979) (lf 7584194637) (lf 117658348077086)) (node (node (lf 52228882915351) (lf 720654007852548110) (lf 52228882915351) (lf 52228882915351)) (lf 5436416069) (lf 2056403) (lf 131953475846196)) (node (node (lf 3959775267) (lf 6936696430122569564182) (lf 3959775267) (lf 3959775267)) (lf 12396716465226540220488) (lf 14093884496544902529118) (lf 117661435084876))) (node (node (node (lf 112161729937549) (lf 124807857881114) (lf 112161729937549) (lf 112161729937549)) (node (lf 12550824099) (lf 1044936280431329328) (lf 12550824099) (lf 12550824099)) (lf 1777873) (lf 3342687)) (node (node (lf 963857191877664914) (lf 7969660049559096819724) (lf 963857191877664914) (lf 963857191877664914)) (lf 139100906021037) (lf 15906480301) (lf 119857371365406)) (node (node (lf 1297054836638023696) (lf 990900779202691086) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 13758980291) (lf 16980549813) (lf 7896134307331279798330)) (node (node (lf 103915460059301) (lf 792721498568917018) (lf 103915460059301) (lf 103915460059301)) (lf 6107619411) (lf 3514795) (lf 136353804124246))) (node (node (node (lf 1140973581) (lf 124805307940896) (lf 1140973581) (lf 1140973581)) (node (lf 12416606359) (lf 7674737355146901635140) (lf 12416606359) (lf 12416606359)) (lf 196820501119014) (lf 3482023)) (node (node (lf 12416393365) (lf 6493974566855176880140) (lf 12416393365) (lf 12416393365)) (lf 140200551866527) (lf 17114718383) (lf 112161729380396)) (node (node (lf 125906229469349) (lf 81370168901652) (lf 125906229469349) (lf 125906229469349)) (lf 130306155323533) (lf 16712130793) (lf 117661569302606)) (node (node (lf 8707709974640019669132) (lf 936852081955274778) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 118211661586583) (lf 3293463) (lf 1022413881831981068)))) (node (node (node (node (lf 335889) (lf 1022420479438716948) (lf 335889) (lf 335889)) (node (lf 8781505959783715618958) (lf 990888685782564896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12765696388194831515674) (lf 3359035)) (node (node (lf 1204243) (lf 138001460740158) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 1958115) (lf 3441023)) (node (node (lf 18144022454295) (lf 990899679556829196) (lf 18144022454295) (lf 18144022454295)) (lf 5839118407) (lf 679987) (lf 131953073193006)) (node (node (lf 12416524455) (lf 990899680093700116) (lf 12416524455) (lf 12416524455)) (lf 113813078204559) (lf 14020088513050675347516) (lf 131956025983066))) (node (node (node (lf 13624254603) (lf 1022435872735952918) (lf 13624254603) (lf 13624254603)) (node (lf 1080961229026328720) (lf 990883188492779556) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 52232909873183) (lf 3342673)) (node (node (lf 1252017190694215698) (lf 124809335472216) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1126004372998078634) (lf 8389501005) (lf 138549069316126)) (node (node (lf 52228882882575) (lf 78071634018318) (lf 52228882882575) (lf 52228882882575)) (lf 14027399367) (lf 1728691) (lf 125356405981236)) (node (node (lf 11611234443) (lf 990883187553255446) (lf 11611234443) (lf 11611234443)) (lf 12396716465226405969936) (lf 115457101795695841518534718) (lf 138552156323916))) (node (node (node (lf 113810124972175) (lf 16846127130) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740181) (lf 990895284463042616) (lf 101716973740181) (lf 101716973740181)) (lf 120960776274080) (lf 3457381)) (node (node (lf 3825410071) (lf 5903633720499123699724) (lf 3825410071) (lf 3825410071)) (lf 138551150198956) (lf 8523751535) (lf 139648580960286)) (node (node (lf 2617548835) (lf 120955809284110) (lf 2617548835) (lf 2617548835)) (lf 14698537163) (lf 8121147479) (lf 9371909862027747311674)) (node (node (lf 97318390243469) (lf 936836688792256538) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 3260681) (lf 138554572243056))) (node (node (node (lf 2214731789) (lf 124809335046180) (lf 2214731789) (lf 2214731789)) (node (lf 12416508055) (lf 990906280519008326) (lf 12416508055) (lf 12416508055)) (lf 1117024664621449416) (lf 3375481)) (node (node (lf 14564139161) (lf 7969714092754625363980) (lf 14564139161) (lf 14564139161)) (lf 140200551768223) (lf 1657386792662171728) (lf 119858310889516)) (node (node (lf 1026919682362613922) (lf 6936696429023057936404) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8117504253868195217548) (lf 16712114409) (lf 138552290541646)) (node (node (lf 91277957880799342247591950) (lf 120959030247450) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1108004270019068054) (lf 3277089) (lf 1022435872064864268)))) (node (node (node (node (lf 1384593) (lf 1022435872601735188) (lf 1384593) (lf 1384593)) (node (lf 62125695672361) (lf 990895282852429856) (lf 62125695672361) (lf 62125695672361)) (lf 137453719216338) (lf 3522875)) (node (node (lf 12013707411) (lf 124809335308356) (lf 12013707411) (lf 12013707411)) (lf 1116994424494424216) (lf 1859787) (lf 95668115193886)) (node (node (lf 18144022421519) (lf 120955675066380) (lf 18144022421519) (lf 18144022421519)) (lf 963883583378350274) (lf 2007267) (lf 112161863598126)) (node (node (lf 15637749925) (lf 120956211937300) (lf 15637749925) (lf 15637749925)) (lf 8781587041621250719886) (lf 16980549853) (lf 136355548954736))) (node (node (node (lf 1155085) (lf 137998776385558) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 990895283120865316) (lf 3959857203) (lf 3959857203)) (lf 69825364418591) (lf 3277145)) (node (node (lf 1252047977422446610) (lf 15571116252) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 4094124077) (lf 16980517101) (lf 9298077834343338311710)) (node (node (lf 105014166282391) (lf 990879888481452046) (lf 105014166282391) (lf 105014166282391)) (lf 14564270277) (lf 8121131109) (lf 1523770)) (node (node (lf 12550758563) (lf 846759199626461206) (lf 12550758563) (lf 12550758563)) (lf 14027448521) (lf 2089213) (lf 138552290541646))) (node (node (node (lf 113811198697611) (lf 1022413883174158368) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716973625493) (lf 127555697623096) (lf 101716973625493) (lf 101716973625493)) (lf 1603345246266892324) (lf 3359083)) (node (node (lf 5972893717) (lf 792710503452590092) (lf 5972893717) (lf 5972893717)) (lf 69823216705583) (lf 909391) (lf 9298122870339612098590)) (node (node (lf 8338730055520019054755) (lf 990874391325884436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1679437) (lf 16712130775) (lf 1671244)) (node (node (lf 103915460010125) (lf 127554086502426) (lf 103915460010125) (lf 103915460010125)) (lf 1761367) (lf 3162383) (lf 9371972927815693402198))) (node (node (node (lf 5436088337) (lf 1022431476434206768) (lf 5436088337) (lf 5436088337)) (node (lf 16577454231) (lf 990910679236673616) (lf 16577454231) (lf 16577454231)) (lf 1117024664621220008) (lf 3187075)) (node (node (lf 50031738740763) (lf 990882087370522636) (lf 50031738740763) (lf 50031738740763)) (lf 13624713411) (lf 16175177961) (lf 139649520484396)) (node (node (lf 11745435815) (lf 720657310548230164) (lf 11745435815) (lf 11745435815)) (lf 8707854109071898083468) (lf 16711884985) (lf 1867876)) (node (node (lf 97318524477583) (lf 120960238354458) (lf 97318524477583) (lf 97318524477583)) (lf 1549287205854838808) (lf 3260711) (lf 127558583681036))))))
set_option maxRecDepth 524288 in
private def p17728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ea2edc67f0bf91236331848c8037176c00d45d98bb2006a2e9c5d30035191621c82e101fe0a9c28b85870552122c28a84890b6e1a54343864508312cd62c38b34854b162c15242ad8b160ab2153c58b054d0aae2c582aa8b2b16142ca459b8b0a166a2dbc5870b6d10562c484148833162420c44118b121042209c5890825105e2c4841697030ef45c04b5783622d5a570c08d15c12bee2788afa960f138c5834a958b222a5256fc59115bd2b6e2c98ada95a7064c56945bd8b1e16f2547c58f151d10862c88420883f164420f42b78b260ada212c5910849108e2c8842282bf11740af446988b211a2158c59305610ace2c982b2856b164c15a446b88b211aa2d4c58d0b51265e2c289969737018c01c8b99807612a25cbc7a10e36087437e49598646116c182853891af235c4ac810713412e5625081c1037e14e45c9c3d507ae004a5c8c4dd08dd2e3e044839117190e3e1c7830306412e3601d8064971706ec172821497132e2421d84410dbd2e2636487c5887e1f125c3c24905ce2ca24cbc5890b0e1f9214dc29b132d2e162af8b6787ea0fdc18283208817102c5b34b83820204344744b8189d20d341d04997853200a248bc99713f6041c48b40c38ac20a6c06182848c2f161430b46918b0a1a425bfc5430966165e2c285968c0f19bc3034b7d820e210a5bdc9cf12e6041c47745998b0a166254dc1ad1535072e0e584a895d30f3c21884128d23165c57486908c5f19bc3174ac1886216ba479c8e311e6041c4e948e38202043447146179582185a1f5c3eb0a71196e0fd8201056d18b632d867d0c59195e33786568bbf19fc2ef805496f3163c2c9820105f12dde26e846c8bab19d42ea801a96bf0ed45af801a96eb1a7c16f86a496e7150c259826904ce058415c845f0b2e195433e868883fb07f40c14b718c76179e33f85e696cf10340144b5b81e62d9a340cb5b0bd5179634085e496df03843094b6d813202e21e4c3c9005119ce3d4863d85be1c6a28cc67d0ce61462201c4030bc219d431e4b6b8cfe177a5adc6750be91f263e48b5b0fb51f26218843b0f91177634085dc96d303341434b67812200a25b2c09300512d8e20185d78036175c31f4b5f96be17525b0c63d16bf19d43194b5d8a5e149420383f696b710d43e24b5983560b041544b57845213ac10a4b558552187c20c462387a60c1418f461f8c3e188c3254abd8b1603f455e4b538c46187a32ec66f0cb92d46249848f0736113c1fa46918d22185c2d8c5870b6214541524b4f956a1a0a5a6c55909ba16ba5a5c31708d92c365998b0c9693068414f4b47869a0dd25a2c5d7003518462fa86750c21185632686148c87135c3214b438ba216ba5a0c4d70b5d1986330848c9627164c29b824f04a22c4c21246858b26107c29b82b68b9b17343424aef84922be22e8c5890d221a542e885cd0d06191457784850b352cfe0dd84a8967b164c0dd82ed09de16f429582b6967701841d046438b122ccc3218b0c967306d457846438c8616bc2e8850d0d06165259bc6930c852c362c484150826121c58645b58b0e16d259ac4e30b692cce2c286910d2a17442e686830c8a105420984850a1e1652598c1c116130b9c5844af18b2609245784b2f8b26092417382b2846f03340a34235846e007c11a4b2d8b260ba45474b2b8b262a52594c567019a0a2a593c56705150fe606683f587f214a41fa4b2589d212a2591c35906aa004a590c5870b2a2c7e57b8b1d8b0e156426e85b096370d34567465f88ba060a324c5d10cbe12322cec59d091a1a0c349865e8b9f173c3244b19886a0d2c27185870a1a143c2d78ab308212c5e3438644962b0d74589c35b00250d3e1a9834f00252ace5598644962307f411c4b0f95ea1a5a586c5130b5d2c2e22d845d00252c262c98249056d2c1e2ad843b0b5d18ae337862a960b13e4581c6850d0e19a2580ca930ccd2b3e2678ace95ff135c57ec5870b612bee03081bb05d6085257cc567019a0a1257bcae90d212bd633e865a95e71234323866f0cc12bc617382b095df1624208850f0b3116be2c385ae95db03dc14f4aeb8c862ba634986828c1319bc304406b80d601a4003801d019d184e148801b0c26175e33285d695cf093429c80a505092b9617e832095c7064c0ac817695c307640244adf87a6107a56ec0a1013e14e256dc24305612b66120828495af152c0594ad581de00a2569c15902e92b4619a833706e92b3e2c981b509512b360cb8028959706441474ac981e60552563c33b00512b160ec823a9587012402584cf03d117e634085f895831744341859c957f161430b861d0ba2173c34186490826105428784850b392af61558517082d2aee1a180288ce31a0c2e886710a312ae604e80b0883b164420e4ab789e20e9254bc3d30b222a5c212835b06412ad634986169567173434a4ab1819a052a548ca9108492abe18e8012955b03341fb446788b2119a555c5670a712aa62c384e3069616bc2898410954f161c17080f9057e06ac1544aa5849214e2551c59107a610761ab841c9543164454b4a9f8b2609241584a9d8d2a18663438618953708fc15244838b0e190c32285d10b9a1a0c34a8595090616ba54cc5df0cfe18c254bc357152b0f4c2124a938d261a42548c3d907b6004a547c5650b7911e600e8023047511de23b802708f1) (ReplayFast.packedGroup 6 0x31c44478c8c8fe3211c08187f0911f223c082885c984f039c6134c8d899a147c63685a90b8e3232647c10b10850bde17b85bc991b113422c847710e131c622c8c7086db0db40254817902e043c0828810902f205c0808846991701dc03f87f49913001c0564c8786e20c4263bc087040208e2437c27104292196293853307e6125c24f839b10ce21944348c7710dd321663780ac990700cc0334c8190c604044264c7f90ce04044284c7d8c560d8a63dc01f003a0a7a63cc025004e0a7a2fac07d0be931de1c287bd87c21ef263ac0ed016531ce05c83ff96e20ffa312c3e10c4931b663684590b8a31c62e384769173116422e88b898df001c0254c6d8b4a22fa600c527180131ae02b83a098d3116422e819f02ed319e22c845b061d0da61b4833d0619319607780b298c71fe4086882098c3316c2c14c5f88b2116c19f830e98bb21ac3fc810310a917d62ea85f4917306740bb483d915622e41f2883c98b7116462cc025004611ea2a6c54d0b51315e26b855315f92f762a88bdc8baf175c1ff462586660e1418c862507612b8e5718c5118ab13242334c5385fa0c3a1f8c35707410fbe1f783f10a7117d62fa814e98a305640b94c4f8ae615e429c4c4996263122626cc470569312e1a884270841312662382b6962714dc5894c47894e06fc0e0867e985706940798c2a988b15841424c438b9e1a6c5834c41977a16ba61fc0e9019d2ece2ca8bb30ad530f62768a8e8cb319643414b13884a0d745894c3b87a60fca560c55b15812a962b0859315492f261ab839a8cf319e422f4bb58482159c14246498ada193433546038c92180a5a3cbc306160bf41f94715895e13da381c58f0aca308a34bc3bb168d086e2568bc90435195e34c86970cae193422f856d02c22ed210dc4ad0436166c1618706843712b410d82b90b35086e256859b0b2a2f64164850d0e061b9c25684d7036a2b6c16d8afd0d32193c27c821b0e2a05c426481e88ca7194c3344c3988be15b433cc6530cf130de2948582986b158414b8ad89867151415e859697bb13245ee40c1801a001c0608c0c98632b7461740a3814a028c29c437f8066020c024804b183a018c1a684f117c902a604c80a886ef0dfc249837686cf0dcc1b384a8985f03b40564c2d80f6174a615c57d053d0e8e2a8846a873b0e741d14bef80462fba614c48f09360dea5f2c4cf17c9309e04e80ac960b12b4582436f8482182a1b2c4cd0a9e16a2144c36506de12a2140c2890a560a02612c39300cd308e1208538984309340094c1f9552178260ec033010601922d8ca93156a16c230dc5350a4e0a1a2c5c58b0caa186c34c85b098372bf4152ca9d054930661ab8424955f2e4c60683f301922aba582cb050b29182e2b08282800b2d1400d85ed0c1602ec0028318982f0f4c1fb4bcd88622f3260ac09b016d304e039807114293046077825d053d303e0188054927301fc03a8938955317ac05b43b3831a2aa21d7c3af00320eca2f8c3bd069a13a42f8839a96f3021c1008b791735188641a83e3116517c62e182db0626302c3c34443888618842f84c0d97260fda605c559163a2c3c5bb4c098a56301e29b83f695230cd45484c0582ae0592601c1d702e9300629983f697ff0aec16286ec97fb0b245fdc4b90b352aae2c9824915552fe607880b297ef148c15a4bed84922fb25fac08b009d2fce27285b697e314f42cc4bef803a08e25f6c2e503760ada5d3c4b70b35192e14b8ba6855b192c2e78b530d360ab22a3c01d015914560b1854708bd0ab617085b50b66122428a82ac97d70af43364ba784822e9a5f4c24b03052f9e120829704c908560d8821497cb06c42544701896e1c02176c4ef05da16f25f1cb2309512f865ca82b497bf00cc00947398a8a1ce255fc2c3157e19125eec17108d11c0625c870097b7090c1594bd9858e15142cc47d58a7a1f525ebc0f9054d2f560b88bd3899211aa5e8c4f109512f3e2e7869b0b652f362a9853d08212f2e2598bc98a8616525e3c1b515b52f1601a8048958b0d445624bc386020c2a208c48308221214243859515ee16ba5e0ca9d0b6518963128632977f2a4c20884870b5d2ef657b859682b7056c0b9431f85fa0c7a5ddc257015d2ee658b84108cef15ac32c8676976f06ec10c4bb5851a09925d0c4c517412ece2e6867897630d1c2ce4baf8a7e15b25d6c1a508fd2eae0dd82b097532b740574ba78a96099a5d2c0bb1747179c2e94ba18a9a119a5cfc3bb069a0e6a5cec4b70b292d6e0d68b5a96ab14f425b8b5515d616525b9c3570852108a5adc2c30b2e2d3c1544b59811201a25aac3cf16970d242084ae9862611b2562c427084516762c281ad05861672309c1910c252af60d1847a955b0d2c2084aa98bb218041114a9b810e01a21cec49b07392a4617e832291c716145b946938b162d52343c349157919fe2c88a908cfb15745a5467b886a2aa233ac5671559196e2c9865a8cdf043c471466d8b162a6a332c1a116b5161e2c38ae88cc7162c5ac4661811a2b12154c58b055116ce2c385b28c0b1a1c30246538d0e194a32cc6930cb117fe33285fe8c6b199431a46278cca189a2f5c6750bd5189633a86248cab19bc330464f8cde19b2326c67d0cf518de33e86548c43188432746298c4218da305c6210c511806326860a8bfb193430045fb8c9a)) (q (ReplayFast.packedGroup 6 0x159c5ca4047808a011c0314d8d97260fbc0534d8b806a01326c4c49f0a71361e1738c489b0b0eec22b4d83836a0b62123c245048d3606203855f182d35fe5108a6d889a29b26becc27186935ee2b0854b052e160a54fc2b7153e090c16c4c378a4230da268c10711f1118623084d09af30cc431f4d33877634ca6bbc12b12ad2ec625b84e7176117fe0be85ff0bd935d626a84f89ae7009c0c14d71862611c26b7c159030535b626a855508dd35ae1748bc6945f35ac2268449145d35ae5428455146535a62aa856c965b09245964d1985d234626b3cadd016134161258d049acb0d5c21041b9837a06e40094d6386ae1a1a6b0c18106dd2f9e2a58be69abf0bc457c4d5d819a05126adc3d30a71356620b848b0551355e0128023090109d613a88c28ca7194c27b4d55820227b26a9c55d0a3135060bd828d0505340e12281b31a0511a61a68d4085e713bc1798a8e87470e8c3dd84689aa30c043dd4d4f97aa2f743ddc341061512be25784ab0f7535361dd8d4b869a0dea6a4cc7b1591072602084bb0391351e011801d046535160cb829e9a8706d412182cb05692f1e1658bc688330d2c20c4d4187760e8269fcc4716260ad269ec41f084214dc25382b49a770adc24e84a70b7a14a42124b2d85d20adc24e8b2c9317262c4f58107121134e64f68a1b0206243261cc4ab187134de1a484169a6b00d40254b39859e2ce2699c34d0d0d34c6046804e9a5f123c24d83749a5b0bfc1884d2b89961a5a66dccdb056934a626d84f89a4f05ac00949e793ce284a4e7c9cf021623ba4f3c9050206279a692c01b0c520ec2691c021004a0552690ca17131604044f54d1f931e27b4083890c9a3b126c2124d1b81220552342c685094e1082127c24f056d346654f849d151d345e0078cd49a2b008c0cb80ad04d1344e043823a9a2301840a44d0f8cba11c2686c4c109d20d345c0839b19522cee62983788d0f13c459d464783760bac15b448d8692123432a8b530c8e1a1a5dccac1079e10c45dc869499e710ac6794d0b81d6033a56dc1bb15b5342602b839c9a0f02740674d05837206040af4b1586a21082123c537048e2c542124d0382ce057a586c43901f62c32349c4e9074116ce1e986748a2710e407f85b50b66122424385130d2534061e98ac48c0708740d486030391192632484f8977b00240d981ee87932ef457e43c7878e0f225f5cc33169e2faa5ebc23f05762f5a5f0c59317c10016196800499ff063c64e4b958b262e52672c33319c91536095854c9937035464d4a7b8aa629ea05dc0d9017500c603a8030994701e46514a8186b62a02130c0ef04c132560438c94815303640544baf8aaa2eba66ec33f081d32f619d832098270b3466e4c05810632f233ec18718090dbe14b836e89bf137c33e4c038336300a5c8c075182524e604089388e0312b43804b6d8ab22e42069c0d316d92dde2ac8b7683fb06540fe466183421982678c08319e132a60198ca898a70cd46294c838106320a67ec2f518792f562a88bd4863f0cd418f438f866e0e3a572c33515c90866278806104312d961238b6499f72d4c347859899f32acc2db4cf78a7a15b2461c0ef118533561858cd5061d33d6047804e99e7132c2d448c3918632da05dc3e5013602ea678c033183a13c4031400587ca0012677c0d90ba933b62a48468973313a411c4abb810e019c55d8b9899d713a42858ce989260e82673c40707e933961c483b099c72a641d84ce1893a129c1d241e9891e12740f44cdf85fe0c2a655c08900cd02560d1809496cb091400947dd89d20d3426084a88f9703a45b241fb89820d345c081fb0f8f021c5cd46e388b614cc29383f30dc30cdc19046cb8f8e1b84365842f0dc51f1e3e587c7086e1f723e5c43d08661f2a60fc0ed02a91536655809b183d085e5b585e700aa000405b420f842e127410744c5898a153266ecadb0a9e336e24a85a899b333641ba416982d2057a540c3d9084529ee29e8c4092ab2554540838714f53366267804906ed18fe5a2863f0801335e548839c99ab131c2344cd383a212a2656c15702f90a26144804a806300c4656436d811e0db20f8cb450bda02da0f3c1e7092a07c2668ca9907691a06340814e997303dc65c4ccf86820c3a666c33b0645332e045804899930bf419a830a998f18542f7402d805a01bc02a4cc58146033a661c27904fe14e2660c0330106012a65fc27504da14e265ecc1d05d6320a65dc19f158d32e60d2829e996f2b740564cb586560e141d84cb3815e2b5c56e4cb18abe0c8a657c1a508f900d601a8037095131460c98c50995b0e1c02a4cab8256303a654c0830091329e0458028994b0e441ca84a8873313b42de436585a20d921cbc301062108161cb8399095107ee0fd82050951328e0e280429943008c012847e993f176464ec615051d326e0c7828e9933002c0334c97830600240314abb807207ec033426184c215e414f4095812a2aea64ac1ff030600240334c9386622d12029c03100a5230e1308c648cdf19bc461810511951fc63f88111020a1faa0f7c1e903de0234025460b810e08e410081ff0c15201e0388806908f171442348b9852e22e2648c81301be21a2646c0d3013202da451c5270a6a050409e828a82cb228c19788b48007000c0b24c7181c6036c40f4c6d810600cc031484798da) (ReplayFast.packedGroup 6 0x1164010801f08f52d6e22c845b199d066e38e821d0dfd05d622c845d03aa066c0ba4b55904221ac080885495df127c22c849108b60cf41bdc37b06211f9e5c382e715de065c12487e688e32d3458784709677283450b81c511f12c7e0da8b0894fb1c4c10e86f68fcf191c12781828fc3360c15947c3891e33a239cc3cf17991cd65428957070e29f2372c3bb07391a1629e8bb285db138c6e142af85da1d1c39a87390f460abc3f0843f0dc90abe15784291a790abe21486851aca0abc58486c48e731f0c39c87e68f871f0c22087a107a62dcc3b947c38dca1ce62148ade8dcb361c37247358e8e0bb43d187c30e6a0b6c624473587a6159c124873501fe198a39acd010e721cd458f8bd88e731ce425b8b20958b152455247c3958a0bb43d1878d087e1aca362c7c3087e10ec36247c38dba11043e14b0587a6157c3314ac58e8e3124173874685df133c34b42ed8e8e0ba41768ac505de1acc21e8dba85df30f43b942ed8e8e0bbc295853705d92bc6025804f098600d2574c4cd0b512b1654a849b1a0d252e15d85128e0f139415246e9899a0b3c0da8bf70b511b3e25c82c90b2d1a8608c894a88330f3c20c4691963a2c3c5b64677866e0c8a2dbc55b087e16da331c5911b12109230bc4370829184630b82aa8a1b06b4578447d88b211f2152c6910a1a1444152450d95fa1434348459d895a165a2a5c4ad17d5148e0cf81748a3b00d45704411879e10c42ad841089db2f3c20a44e78b22356a234c0ff1b2d0ff60c98d14877b0d341de42ed9a3a16f207fc0ff1bae377425982ed0a761cfc1fe877d0cee139c38743fd81fe375c6ee84b30a46148456285c30ebe1e041d484d909ee371433440ff8a4203fc3be8c190ed903fe07f85230eda33f435640ff822a18441fe84330cc603fc3b68ddd0a46152c6eb85510a3e147428d84ed07320b6c5aa859d0cee1ba4234871e8cef0bcc29146638c220bb429182f30e0d0ff629185c31bba152c6eb853b0a421dec3c0855509aa2f2c5d9868b07fa19745748d948c23375c6ee84b30a76184416e80ff16b51846176873e88d30d341dd8469099e0e6c1bf8b3a8b3b0b043318b4f16fd0bb617685230a9f170c3c042ed8a9e1e1417685230a7618446b586f285db1c3c291851b05d9139e273834b0b39148e29187868c73021c0ff82328c23136c10e8b048b5b0b7c35040c7818e052a291c5230e1e18442a58ddd0aa6375c3568d0f0b5918463088ddd0a46152c6eb870f1b0e1cfc2a984e51a1e0b7c57e46118efa18442a58de10aa614ec290851b08621dec06683f70c720ff4189867716ed18466f0877d08721ab22d6c4e51b51148e2a787850a46375c259853b1641148e6eb82db0a461cfc1618b7f0c221a22291cde10b5a0b6c2a58dd70a4635045d546cd9bca1b3c21886cc9bcb10e43e6c43f0f993766274839a9a830ae46ec8b7e967f0d3459f4c9d816e32742f74bbf966e2efa5d7c3fd0ce91efe3df87b695eb148428d83f28c23193457a854b1bae148c28d8b6d1a822eba147c611051d1a4e1ab86929bc7133c1ba4de18a9e1e146eb8bcb1bbf1a0c5498b4c9bbb153c3c24ddb95ee16d2578c2dd0551011e0238d0c859706d41658af08c73148428d83fa87d302d40bd863907d1152e2a587829bb31a24326868b0cba155429d85230a3611bc6a0856c9baf15443bf4dd59ac6112420e4b3f89822cfa5d9c555095a2eca2cac4ad1ada19642ca4dd389c610d42d74cf9886233e42c34dcd869637326e8c4ed07350ce619c83229b9f157c2c14b3588822cd26e6c4e31771372e26b8bb89b9315842c14dc780c21a1c55b83bf064537162e68bca9b87154c2d74dc186360e726dfc3d316e52e660ea8c508f8f021c3e38b9900d108ee046823a97a306ec5e84aad879e10bc5564dbd86921952289c2e10a252cfe2c98b3e849f06fc127469387821a4a672c07519c911c62ac84709b3713046cd451589422c22257c4ad095d12d625a85148caf14fc32b4481803e12021dec3bd073536ee2e1878c9b7306c411482129b6f135c27b4be389d22f8a639c0d918e536d629f856a8c8b03f43cd45138c8a2a7428947db887e1f6a6d9c2a105a936c60d884eb045208423dfc3a90f7d36be0d882d29a6f03f469b4d2788761e221b8c1b10425072616281a9043a07220f3c5511a4d05c60b88bd506e2079a687caf7179518e668786389b5b12b45ad4b418aa62d02559c58715662b026d5c4d7158134361de8d0c98af0b6c62b4da985c62bf260dc2df09ca06b460d4bc185c22a9c21f8bc095570f4c5554da79a8235a267dc4c303d530ce29b8c2106b61092338c4e3088216ba238c4dd08e10af615e8cfa847f08fc3388c32992b065464a4c2184963082696cd2d072e1092683c5630b79039e0738d0682d705bc0b5818295630bc455842ad81fe10e415684129b4b13a41de850a9b4701845c04da189ca2bf26cfc19303052b661788ad89b3b2c3c2384cfb99f619b259fc4eb167d0f5e64181448467065411941b987ee14bc29983d707aa06e2023c3bd008d360e6c182b685df0bbc69d41b9837212a26cdc3bd069a0de26ccc2f5151d365e13288c304d5237608988dc9a4f349c1d14d958ac60fca17bc4ef05ed364e0ac81ea9b23032c1eb80a69b1f159c5b44047869a13a4260839b1702314c0238378972b))) (q (q (ReplayFast.packedGroup 6 0x2c8c0c08218957b2efc341417384b605ca0b4c1b302d12a662b38a9083a3023c0e88289806a0a2205dc0bb065a2e8a532c0d908022dc424249d9827a0fd24c6c3491b9525de22c85490a71259e2648cec924f090413248f785be2fca153c517054d238e4318c53104d232e0728c9e916b064c6b743c5878a31aa459c21d1a5122ae2c48dbc915328ac0828a648a8f013402780070a8d0cf619e83ca914b2d3c2ce48a382a2054c01448a189be2c3c583489f8abe30ea286c2c30a1922762cd8aeb1559226e09680d702de331c565489981b2037c4af42b181b20ac2448c4e5112113be6ed859c85f713bc0c1416f81ae02da013c2fb0046009c05680b3001e05bc187460389b6180a448c55b19f10ff607f83fc90ff14bc18c48078752201a2cac59317a10d0e171834286b314f42ca41bd86b206f243dc1871959218e2158d2a90b309346c8426581fe0992135c0ff04d5099e07f82668caf03fc32b46038962180a428c18d193d07ee27481fa909f03fc47142bd8a8a0af2420c55b1781154629f8c38874715441d1400581b2001241ec263173117d60c885f4814b0a2c14180a51a15143607c850c906f0b34262482787762e7c1ce8cf1185109a607f8268904b045c05c481b81de2eea316c07b0bb101be03785d288ff008400f847e871b155c26c831708da18b41c6481985022fa414242eb80c213c41758bb68fa714f43e946d98876110436c431981e20c62403c34709b20e320e3c4b1035208740e3480381123092347c0d901ae296a30ec5611821121606c80b8837b06f402f803c882f18745a985cf0d1e105c242859a8fff0a140fe82868ffb129c1bc47f7821a040446f470381fe1c0a246c58909191c1e27483c117910b0616f81ad0e0d0a9616082a48feb135c27c47f386922ee23f7c97b11ee041c4ec474f895a166a095c133025626ca382c941025e249a268c97d09a2276a32fc8cb12ee040c4b3464781c22632313c06119c208622ffc563182d11ee2b380ff0482139a1b5c08906d50f960cc833b08f50dee033800b001235cc190436d84a2191a1b5c33707260f2a1b4c089066e0e4c64c832086870b84382431997f20c4607f8cb685f7008c01380b3015a03fc68b42a38b1a164c16a429d839a2f12038c88100e6202200cc45d08b62f7a00bc3e3013604bc639401580ee0c4400a8c8b002e1ffa00ac07f002a0a8c019885100323224080881c803301fc00a8311116a0a8c32f8033161601b429385330a6a029c14581a30a4e14cc22d8201053a333456380f107ed005603880150892202200ac01500660c4400b884110ba3224413401786860da200ac31100662c2c22e84591806025c1b683110cbe005400b806d10ee21ec42a8157022e006403381f30bfe02da00cc0b5002a006401883810726213445480b905f617b43138318862301f403f8803062221fc019836d110100c640c845908b6333c40c836b08b2116c0188c870ffd00c6018810310b90dae3f988be862301f403b87ee861b038c06a883685630f942eb42a380fe201a14ec497093e0e6c641403190320c443f980310fea114c186808502aa0a742938497093e14cc2508535028204f415883f7152220cc22a839b10aa22bc4548891117622241c282a30e9d0a7618680850a4e125c0aa814108aa16f414e837b16fe197c451429d894214d4042830d02aa050415b84530a4e147c2c185c505aa0a7412e802906d62bba1bdc49f08b2124422d85cb108e32a41bd47f5889a0c42018c0310622113440447f396b620621cfc09b18e50dae22e845b00660daa1c3c39315c90dae00985330a6a04f4053436988b2141c55e431186222062018c81900620c4622c845b199e21c2018c0511032125c24f8031107a317c1b4836b073e206c1888c27106620c43b743119032014441e836b0622206c24f8369092e0e7c3f9881906d2317c41281070fee1fd41c387fc904b20641b48c5f103a209440f8387870e1ef240dc36b18be149c29983f28fe71fcc083881a86d711646294311903220f41b4885100a2213c1c3884f093e20641b48497073e317c42985270a660fcc3de88588063014440c8497093e0dac01883a115c90c360128c6680632064431836b08b2116c2268311067e0c341af8855026622a445780750062178c3148cb48623116422d831106be22dc42a8133115222bc6728a990061218e22c845b190e22ea1b5c45908b60cf41b5484d917622a41f38838907b2bbc6334831906222cc1c388aa906720f442683e107c620ca426c8a707ce20da418c3890716229240cc89f10c6213444e8819184e228408e8c3d106222642f385f30892226c03f814e987b227461e8818991302745854c819912012233bc45b0ced226604d8899017130f606a8c2710610a3e147814e913b22746404863889a218a32fc19503fe197a44ec44d113d22661ef845b07c60f9c44e83391131307e0ef8ca897ef00cc570480380e201f44014b0389f22c0c2ce465b8cb60b5a5e7c02302a92f360428c1e86d3116422d8368904f04044134bb384ba31923a6c74d05861ea25d5c34517552df65be8811821a040c4084bab834611f25c3c19903052df65be88128427084c17c4873831e064443946178696185a5bfc49709221154285436b86d60c325b9c0e902a9186e293853508ba0a140fe861a96db) (ReplayFast.packedGroup 6 0x4bc4d745798e6e15e451349ab8e9e1b424d2c33b19422d6a306c031060e183249bc1a30b0511d628f85270b0511ce23a847300510c3e1878a6317851cde2bc87368e77158435446a186662a1a092c2e10e75046e092811b0d4104964fc8125126d15e64e18ae3135604a44d2457398320e741ec8ccd186d03ae2b9857901d633124e1c11b022e270a4d9c59106ae26d447541cd839a32a239bc9dd025a26ca384c5770ade14e2240c02109011aa607f8c228a87150c2a287368b6b13742da45ad8b5a1aa417187088b5b0b842d64a9f8ebe26343c046ed89ae2aca375cbff057e1baa34fc69f0dda0b243a5497f8366004a4b7c16708d123ee2a18c408a0313ec28048eb89862c9201bcca9009a33d401b83a08ff721b408187fa9033033440c48d391a625fc47d810713b9234e475896f0206234a475c10d020223aa4e0c9c91aee280a280c501095108c65cc82310242045c4fb42319352046c4e040798462285c03c88f8846301f403b8908845b159c56c422b845608b4014422f845e08c40144a7785c21d2a49dc4c11b49249618e83bc8cf72c642cc8683166e2a4c33d48f7953a23da321c26905b1080e256864283f307e410184a88e0b04cc49d412b884a0d74619411f82561c1408f8123124929d6654814a904b026c4124a63898e352a277c4d709dd029629b80a48c8f065458840db81b6191a1e2c4e9078922ce25888b29037027c40d482581aa209236cc4350db1244e04589128b03160465c43bd89d20ef244fc407113d05ce0ce817290ff14a443f42fb83260bea51cc00d1b19208e45e886d023a215a113c823044e21b2024c0350091287e0a482730289284665481d31949282e4cc89fd020e2462504c8ef0712254202ac055000202e249cc49f092e0e82024c9390091194e329845e93af2a1448f836114e926b65058a09031e28424bccaff16021fd2177ccc105de32a2113c10110ad08961138225005125964bc896512fa04144b6496592f2043c4b249799326287c08089f092d3280c4cf81011465258e48f8a03020628ca445c88b020a215a37cc4ab09621be24a8c9231182041c49a400980120574561425992a2096408e8123135125464ed89b1025e28ca489cc6f185d0e2e1c58a7691eb0b5c16a81df04d123964d6896291ab298c1b0891287170e2c4a848c991aa040c08088c8919b23344b488e513ad233647a88e50206233247ac8f512f11a7e15f82c30df901160228a3912710af634f86a50d6e0af43514939899e074c25447f78fee2dea039c93900e508061008a9a9427013c32f4995820a04044ca4921940a040c490491b8206246a4c4c52b014d19be0ec8d3089a319bc268481d98fe20724b9ca9f05ad23be4cd891b020e27fa12cca03022e27220adc25902b5231e4778b0b118e04444c448ef942623bc08989729617043408789048ffb12543fe48ed98be0dd246ec8dd145923865db88e1121e040c4f848e1820a2eea3f5c7eb11da25c23fbc8e10fee040c46348ed821a23b2472c101021a23921bac491093e0dd2527c89b14a128f61208266947314d42998b0a936b06cc33f49658212276a4b1c9b5146a04bc4ef440f804200742074961867e0c0466a48dd933604044ff42fb82b20bea0e5c1db0395231651c8a3d149d19be5c1896d0206234232fc66f0cbe231446e896091c31fdc4b148d591c204344b248118d4a0b0c35b47eb8202040c46a47e996fa1fb440887e902021faa5ddc11111d12ede50f88f90216276a5ccc9b1144a04b44ed41dd85760b1c3a541cd839a077425449ef99b2012a4c8c991020227ba5cacd99019d23f64c088fd020e277a47ac10711e92ade12082688cf312ac29f86791b69078e0f18cd290330bcc17a8818940f2adc5034983832206344c14a39947a28e255bc07d156d281e55b808100f223d24e6c69f043a1a724d6c9ad022e04744e649ad935a048c50348198aca2062585c0a716152906041803314823072492c12712492e461d08b03873a0d54191493980fa24e2039c07312712b8e08b8121024627e2505c18d0322282a039c08100e528f60c6819115c628f251cca3915c7061457185f89473063c51c4acf83e621ea323c0e30c8d2ade55b807700fe241a55bc8ef00f62852522cb23156d250e041802892732e4449c8942927b12b429e8b0280e701cc49e4335866a00a2520c2f700cd226e04d889a93431324233c54908cd24b629885250509183e297852501d203d41fb460d8922127c1bc45f98bf218340c48a448c1b293c2fcc18b03222902001c18f1936183430785e70bf2000c05b48f384922e52337c65f022219ba462c1090216231232fc8f30cbd04ae382812b022e04744964705934204ac38249a1925e268409b89dc8a9b03642a6434f869e2b3a5bfc3cf0866104a152c1ab0549038e06f80e301ca25d230fc6af0d7210c43584217842e174a051c0a3187d08fe2c2823e82570464095458797ae2a742db42ab81fa0aac30f858696e3247c5018107133d2d6e0cc80288beb03842fa43c387860efc0144b5387c62992246c2bf09192d3e07e8ab2823f26ac08f8936891b06ac25d848c961f08245c784a895df03fc12182cd19b52bae0d682df055115b623480ff0046067465b826684cb090414b826882c314fc31b864d08be15b40b0828d04c92b2e6e382f1094e)) (q (ReplayFast.packedGroup 6 0xb414d8d4305761bc43b782c905510aee1a5867b09c60b245dc86f4855700b41558d870f350aae01682ab1b0e1e72155c02d0536090c15582bb062e0b2c15c82c9189a1bda18bcd870f110b2e583843b0d2a17341658bfb04361bea165cb070d2a17342e4877d18961c042cd42bb9b0e1dc2155c29b059600b214dc02d05360b6459742a997f60f3c2ad843115790a6e58f802c8533145c268402d8e7e067c67e8787005a171c016819f05360a6415582a905760bb6265842b10c635346548a910dc90aee3c687610dea135c24642a985320aa43c042ab85321dec2a98431153e34cc21583650e1e0aec394429b805a067c14c829b0f3e1f3c154c4d7169d0a6e2e2802c85331df411fc4291ac9067e01685bf033d08561788d60833f067c3c341af96821e0a0cfc76d11421dea061c5c70f0100b6016874b035e33f406140c7984e197a061c1af0186031c22a8214818f06bc06182f100c21a1c1aa80c71595030e0d780c3033e08fa04acbef012908fe1e085ca818708fc01680c2849713a45788cc1135d08fe0d7823f04950936666839c849706bc0cf824b0b22115c213824d0d261c1c02e8cc1183230cc29085290a6625644d9802505ae32dc32f424d833e172a125c5cb06ae1a4c383805d0672004433f419f805a030c0d7819f089235920cfc02d018606bc0cf823f889a35920cfc1af005a158433985910f5208fc01182991aca111c213824d033e15dc4ba8cb704ca0a6a11fc5610b920d5c2c887a9047e115c213824b0aee15f44ba863d05361aa41ed83d9199a15cc1cd805d091e004c0f38c59196e0914325429b85aa359c605831305520e72125c23f1af60b542e4824b05360094059824d143e0aa6660865e85370a6c126cc371831092e010801d00ae342405983f10f86335c191849d08ce002c008817703de2e5c11a804d118d08fe20584471a122a0419c421585e23442061c6450f521e4438d879b05be2242016c1af19fa1e1c39f80c3058606bc1e084e909ea0e0408a821500c2368c1788d630d0e2d5c2168b0305ae00dc4a38327121e299c016807519a108563bd82150b92312c11f81ad05be0aa43be423f8e32086639c8712842b1c3c16182c1096e1d7a061c0c30e7d064e26a8d6d08da05ec18986268187172c0d7819305861e4c3c684ad09ae0b043888d3305e208fc12587610f12030c5d385590d16123432e82150de9064e0c981ae842b018410a81b1077e08641ce817b1ae1064e16181931a6608fc126879d0ed60f3c4e88d36849b0b0c155823f0ef9092e178824d04962c8c34384551a2108fe6ea83db07b22b2a0c9c70f0aba0b0c0d6819305da0b7c3d1879d095a136c1e7859b047e1a2c399865d05b60dbc0bd846e85db0aa418b41938aba064c16d83830f0d064e0c982df0f0d064e2c8856105860bb40618c190a4214cc65b83830f4612b45f58733052e0dbc3258265032609140c143838b2e1e02154c2c3079e03f420b82a8862f1e5c2cb879c85db08f41208c1b0e66152c3d141af835e170c0d782ed062e1ea43cd83830ea20d2c2718bb90ea90e0e3cd87910f921ddc6218418862f0bb418b83830eb21d5c3a9874d07d217243ad43838e861d0439c85c90e910c5e3c3831705860e0c33d876e87070b0c39c867b0b921dd218bc2ed0f120bb43b882c30b9210ec10d879885db0bb43c243158876086a176c73f0ef61e1c62585c905861db4271843b05da12dc53d878285db10ec161876704370bb457b8bf0835f1e1410d83150e8217046dd82c309aa1dbc0d7878e862b1cfc10d83830b820c543cf87730f2e0b0c18b842e862b0eac28782c30629143e26a82c30a7a1674345865d0aae12b43b884130d0a0f8423643ab895a0b0c3ba889d0f310e0e10d85c107060bcc3cf853d0ee61c5c5d88c4b0ec90e0e2e082c30eda1e0c18ac53d09be19642ce41af8b0a12b429e85550b3a24f434586890cba193c3268d6d08da13dc6b4856b03120c541d5838301ca176432a85fd035a06bc0be421b84361dea208c68315262d34345864f0cba156423683851b6d0bfe6a78bd50016004417f867e87d32ab418bc5cf0d1a2fc210dc78704361e8410d874b09aa0c5c3e4855b0b5e1a5458b8410862f1ddc21d8b070d3218bc18b88070a21086e2e5873f0f02135416184ad0582156c3b6843b160e310434a85cd04360bc42878545062e0fa2288cc4b0ed110463bb842f0f350aae2088511055515162a28728885f10bc20c4597858612b457f82c10d2a173410d42bb857619b228bc44911990fa62ae836f07d230d2245cd9b15220ef2153c2a71ab1104e2cb8683166e03f420a84130916145c30848eb86ae23ac0db89b293a70b7c4e949d18b9e1a345d3498186962bcc556448980ea338c60742ab81fa0aac2448ab2883303f420c48fb895a14f426b859d18821a2c344865d0c9a2ddc1f0856a847f151411f48f18ab623ea464c8c911e125c616a865e821f043c08281091301043e4b8810f13bd26564fa89951445246e516891b13fd23de40b88608cdb0b7c47b866c938713442d2865e859f00fc63e421580c20852112c2cf15d1085627882250429091616a82d7048a059c13449758a66149c4e148f192ea23c408389d093a7368454e8aea938714d433148d591aa29a24d7c4a307410d462c8849309360d4469a473793a6) (q (ReplayFast.packedGroup 6 0x1cfc1aa80fd0f3a0da626e8b1d0ab236721aac9ff135224d450180810d1e085e1c4821686a71a845454337937629644f68a5b01360ccc63943178b8a0f0a0ddc1bb05360104227831711c2259455c80c11802051c0a283f50a4a32a4660838f06d208345f243178376113c020829b050a0c5c55c80c11802051c0a283f50a4a157c04483370726172c1c3838f06d20f2c2d1837d041a012218bc1bb00820a6c268831719820eec1c143179aba010211dc1d90cc224dc11d42ef944a040c48a426d86660cac53c41bb8536115c5fc81bb09a107e61f683ea8377010414d8457080e2fe414281bb12ca19bc0ec8ae10b9608d415188ed099632a41a981f9029106ee020829b08ae101c5fc842f0b1a25942d083170376160457680cd0ace08dc1aa8859033a0514136801905de258429c4317862e010414d845717f2237403f842f12ca168c4b4858d022a03840a785f70c6a03343f3823706aa21640a282d3003233040e9835f040a10621b9c37307150c5e217858d00820a6c22b840717f20c5c4b285a10b460e145768581019a0d5442c819d028a0bbc00c8961197d0e16020845717f225a44b2858d019a05146548cc1108e074c1aa8205070910be020829b08ae101c14285ca883332d41f4c999020227f21c2c8dd1a4202040dd819106be25f451580dd06560e146924373870a0e244a740e381c60dcc54143d788fe2692086c10d119e040c4b5410d821a040447340e386660f5a06dc0db01c60fa220bcb93155e2624009440b8ace0db21fcc0cd00810a6e02080cd05360fe42268cc102890fe614283f90082172c22685670182270a1fcc29b07e3171421643e994320374070897a87af0cbc53943b18baa34943198955196a0e244a6434f865a0cc4537429b850a0a6c1a74373866229c21b7c33307622d8414e434f8856172a14dc34f053616941b7429b8082157c22683d706e6101c2af80cd0cea0fe45ae81450a660174102829b19510f5e02083cf81820f0c32f434f80820d3c2d283c38fce0b521c1c0cd06aa051a1b7c59f19e50db60668c0715f10d3e020855f089a030432f8355069d0d9e1c4848886ab033417883d6869f113418bc23700810bb64c88a1c85d7256c4d1810711b10b163f888608013056400442bb98ca02cc5fc8c611acd043e087899485530ccc2eb40c1816602c45fc80c0853b0ccc200429b83662aba145c71f0e460ea4390428580820bd40668563050a051c2e0845302a20fdc29b817e850b33f406685630042007c5b388190afe2bb212ac08d053a0d9a127c107132508fe0768cb284330b5416c87e1049e14d4128834e842b041c4ce4041859601020eec4e50e19069e5ff86eb0e4905ae0ee872505861cc2033c4ab0ca501361aa87a8808300b4597816b005a01040d3804d1b0e169459c80671662332a0fbc21d0e1d019e0a8815303522dc455c80af000e0db403382e7029506a60d4843508621dba026c02d02d62ce4173804d195205220e3ca1713d6040c48441bb943635544c741a7805a05ac0208d870b8e2ce43bc87930f3a1bfc3d184b10b12136458481a7130106a66938770808305ac0168193008104464e781050222237a0c9c2cd165d0106016804102d505fe145828518f22b32026c1471572270a020c23f0b8e171459c82ed166201340bf8235037601040c984dd035208542c481f70e4e1d843b382c5079e071a0c9c5890e661dac37f87a3058a064a020c72d0f2e1bdc3b182c514fa010448285a5121108563c687f30ec907de10e85890082242c0c98431058a1caa0ddc71d0e2e1c44389898d0e1506a637f86f50fe61bba0b5c05119fa0aa2028c2a9005a0a6c0b582e718922f1c4cb8051078208640dd87a909ba1e4437e879b0ed21c6c21883cf09760d240d48af3169506ee28a8593037501463d485cb0f220b9c624879b08621e8426b8bc70dfa145407f85930ac22a941b7829702f62b9c6d587f3042a1a643b48b970e3611c430481a9062607dc02886e4843300dc245419380820d24301416b85360aa401685930a2a05ac0c982eb078206ec01682a90a2a0e0c2ac82e7178e312412a871904321c4212ac2bb09720b2427281a90efa09545fd876111561a2a01bc4e919522e0401b42eb82d60b9c5e3817f05ce2f1c62482bb05920bac5fd868315260c5c38b8dab0e210c5e1648bfb0d062a4c345864f09ca2b04459878c85d70b9c62483170f2e1e642ad88fa85771bec37b87390de9064e01682a9053605ac28a859303260f0415d81bb83760db403082eb03021f0c5f142bb805a0aa414d816b032605ac1738bc71892145437f87a70f3a1c7425c81a90a7a1b3c34583830ed61384455417f86da2bec175817f030211e41e18b230d0d064e1738bc705ce1e4c3d186ff0f4e12b416485570b361a2c32e82bb03261c7215dc2c9095a166c345864f116505ae07f82e70b260a5c28a856115ce2a940b5821580c22b2c10a8305148905ae1738bc706de0aec0b58ad284ab10c439c8b4305921bea0e3c21d09b612c42a085570c9213e433586691aa6181412a81c687570044191438389d22e042458b1b19510d56163873285972cb401642a9805a2cb415442bb85ce09966be826485572e9c3af42a985560aa43d487911b9a1dda154c2ab005a0a6c15487790f262ab42e7868d1a862ff437f42a98556) (ReplayFast.packedGroup 6 0x109c64242558d9a2252047c08f10e6063443a4165861a059210cc031065e0cc4456408b98e23242022c08b08a6022c022844718b9022e04584550432011462e42198892022e04580450062149c24f85330432108c22b8c270b8a170407683f700a21e1c0aa88b70ff222ec457883910aa021419886d906c204bc24488088467116c49c832502e61dba10cc031060e011424f849106f2149c29985350a3e198c1f8408f90e621f2045c04501160c5c229804501160c5c22a8031060e127c248837d0a66108c2b485c10f0e22dc3fc8821117622bc03d80df06c21ec421a843106dd022e22687e9008b00c4183849f008a103411980ad000e0864047808b08a227ba047c219008a103411980ad000e116c2038339011e113c476408f9176309c24b849f1982012c1d28145023e023c1b9884d0d8108ee2a38847085908ce10c8b5508a6011210cc447008905ce41886d9101901162b48031060e0114226845506ea244c6608809115e22dc42a8821117604cc1c48075181e0cbc06f8402808b14cc2938569006201140b98457184e0fdc33b883304b222dc42a88390662026c53241738b9205cc23a8b6d18b6112402285c10f0e17142938497093e14cc296845908b6147c61382bb19020fdc6a18ccd00a20e6c4198c1d023e1b7c36e86c10db62044259859b09aa10420b9c0450b92147c293852d052e0aea0b2c86901b220aa022cb550b92149c28f839f047608cc2998031060e17042e285350cc615a422e844907e20d7c12a858302ca0ca41a78173008a21c20b9c1df02e5011663885c50ad2116c0228ca912720c941ef83c2808b125c24f852d008a09cc1328218869f149c24b849f0a6621941f9839b002a31c40288c1d07610ca60c688b910f1095629a851f0a66149c33183f106be11242e4839f047608cc2e285690942116c2be88f501b60adc1dd81df04aa0ca466683df078621a44338081069d0f0e00a834f10a6040440f434f9af200c2194c031060e125c24f88650736005460283b1069e0ca445343b196c60ec445643bb8a6a116422e85230c850e7e47b88171086042440942c58fe20b1464787ec871f21543fc810710410e2e0208154870f222c4364385924e367c140436d8042013a07cc0fb01f21d0a1a7c333069d0da60818900842b247410a8a00822304444f3436784922aac2d387e0862f318c43542d381fa1ac2144c47f08ee012c235800b0f75072e27e81ca80af015c5184255935a06444c1818d02022782125c567050d08ce40a885f020221120fec88f10e100260048182821b04343f741a78fd623f2060c20f190502464ae8101134d015e081891c8083034c0d38041051203cc2e48b488083034c0d385030a12010406080570122114c06685670fce186c20583f507ee0504178853716d20654119824b0b8e054416a833503fa0ddc0ac8bbc8497069c048819508a60104066856707ee14bc0bf87e7029a034c281850909fa045428e8d350b520d7c451816b064e35fc4a38a6706ce27c202bc0c10082159c16980410ace034c02b83688183113406981a70a0613f402080c10fce0c5c066861b0ace0234297844707ed0236046824a818301042b380c08497095469a41a78082159c06680d30512092c0d3845301e60fdc29b8b29032e172414f42858ace114c1b6424b851201042b380cd01a605040d384531856172422a8c790709069e02080d30fce092c0d3415d82ba364a0d3c04101a60a243f38567034e0f7c2e380c108a611540b58284870b33ac5b340f781ee3512169c0c109a10a2602087e701a60e14125c5c705a9015e3f382d505a6211c15181d3051203341c181450fba015c12543858082159c0d3836981822592144c4bf0b1a0a22148c19105210a2627d808f05110d562af80c0866f295c4f6810b1219069e0698041034e171c0f2c1e508590c7654b83f4834f034c02085c7089a069c2b383ce834f111c22680d30082130406685670cea0e0c0a283f5018214bc29981a7006d0c5e4e18970841f083c6d88ca88627241c4f4810314290a6e63481e281a7034c0208adf01a601040f2c4470b6506ee0e981e50951034e0dd8c7501a50a1652b8a510322264c5288a6b14ce037c04082a8834f0c7402e82050366105a0bfc51b0a420fda069c17f03760a6c02083df034e15a42e280d30fce05aa069c45308aa0534533899314d635fc06f80d30c760a72069c11516d6179c06989bd027a27c44a3824f80ea0e2460741a782fe06ec0a9845305360a1402085cb0fce19d42908cf315d2013c0d38217921e093c4f8417f80820c5c0dd845300820fe41fa83370636228c0c281530ace054433a853702fe05041ea82850b96168422a829b07be04541898c2b0cca067466a8216862706ec229804107ea054c2b381510cea14dc0bf82db06260a14143817b06d10cde1aa81bb02a60fe4020856702a2114c33a853702fe05041ea82850b96168422a829b07be045419b8c2b18f2199414f819d19aa061410bc0e3070a085c4f5438593960e7c545421793fe26a449a8a011406020406c821686ab06ec0a983f90082159c0a884530cea14dc0bf814105b61f9c1fa82850b961684146828702f6191c1eb8b6715ca0c9c462835486d30da43c343558376114c02083f506260a1422a829b07be04541aa89eb13720e7c5294355851a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fb464b82868347005401a81a3085a16442bb856f196e359c2e082470e12106c01ec2470b22029c6138c45050e0be41058181040e19fc62c803d17aa151a0d1c015085a16442bb856f196e00746b385c1014e309c1218c4905b62fb4143806902f6047c34886b8814f00542ba88c2806b10b401a80a7033316cc0cc40c986ba03240f3419981b600b2053c42d014e0f4c212835b1542159c65e8c3a82cb197c094ccc10219048635e83a90d8d046e0908c18821b043408d8135025204ec497411b821a046c4ee81311281043608681650e0a27520b2c11d024e24ca086c11b144d029e01a85cb085a04340b280150b22159412086a904d6106c32f80a70b760bec04540a7802a164405381e308c10596086803501b60b5c5ea8476821b00d406d82d50cbe043423f804e821b172c1798565085a0b5432f810d02ca148429b841b0332123c2dd8289116a0a0a0ccc2d50cbe15940b283db0a420bcc6608591151e0a6c16d8bd31aae2e5408f82bc82cb00542c884250926129c1ad835d06a207bc610848108ca14e2086cc791759036e59685ca806b10b401a85b3006a02462e08050807f05ec3484035885a05945508165006a197c21685c10afa16440d182a1007e234c4668b130ed60abc1d686b9002a233408683330afa232406d856f0aee15a45f68091198a2fbc30987f68123232408688d301b615a4143811f0332182c0fe83e107c6235c048833b12b1068e1ab8245183219fc0de82f9170e022a01fc57d01b6312460c810d16260f6415088d3055e0b6c46488cd057215a401f843f03fa068c305824c83fb233419984010c82185414887f6807f00fc35b41a9802a330a0b2c165006a197a0c2c6bb07521aaa0b2c0150ade15dc216816509ce05ce589824705a9059601a85c10afa15a4216816505ae0b545ea81730f521de436b88d3048e10f442787de82e700d421685690afa17040b282d505ae036c469810d119a2324123833304d2075450387f7032205cc21f863e82e71abc21d86aa82cb0ae415088d3119a0594157876b07521de20b2c0db11a6043446688c918921b1416d8179007e052636483a90d7d00fe26b8333095a1d3c34586830c9e2a4c3fa8afd010206442ad863e806b10b401a8493007e170454a8050807f00d421685770ade00fa060c6b701770b1c351403f802a33042498591084a0f4c356811f198a007402784c918b100d600a842d0b2200d41ae841b18661c2201ac42d007e16cc2e0803f198210b40a4842507b200d412682f109e500d600a85911b1600d44da84a8807f10b454a842d017633043568165085a029c2e0857d09a6109469f853704ce03040b5803f02e61ea43bc84b7174e0d1c345862b06c60ea43d14179887e05d6220876e82e7049458e86990d2a193c2e68ba70fae1efc38a412585c21cfa060c76b024a030434a85cd02d61edc3a787b482cb0e741268305084904861ec824c814f00542c88d8b006a029c5de867e817715dc21684250a6e2c14216842507b2330412680ba814b02943b540c1966a16dc3d640a58f561ebc21d80a4817710b42be84250a6e23d42c880bb0b822fb427940bb802a06ec6c540a7802a078c6c540a58f6e1eac3d787b50f661ee425984d911e1000e06a8002813b0e9c1a940958a0e0252047c0cd0459022e29480a48007048400140718856238a022c0d9017500c619682b0803712e4152401985c2161a00ac019117e00640188307002a01c41ba801a802b114c00a401b808a116423b84f5003200c445b833100361fe403888af06c201ec1db86330032011422c847700361fe401888b7066200540458c2f18ea027442a8839021633bc4448bb304c622140c78876811700641c7407188aa005200dc019002a244c41088550212006466088b7002a244c41080df00622fd40e1833109ea222433781df110201c41d98876802b006c2278019003621ac45f8031003222bc1978015008a11645d58477068a220427a85c3195e11f43c38885030a22ec07085f508822d7a00dc01b0b861e1c00c849f0a66022c1e0842311761b8c0d4408b8032115a00dc04508b211dc45f80198892111c226801900361694162401b885210ac11d85a5073d0066226801b0116309c00c84a10a66149c1fb8535056a00b429a851f0a66149c33181fd0a66149c1fb8045092e127c22c845b08ee33342e1839b10661e1c60e823281170e7c00cc0190037183424f8533084a10b200cc01900362fdc613808a8037309c0bc8bb3003614cc29383f70116023c52080511839023e1af85330a4e0fdc0b2808f0576086424b845b07022e7c66685d31a4a21742f38867106a22b43108824811714cc29383f708b60c5a00dc5330a4e14d428f8663047500662508535003605d40ec82d912e6006413982688037149c29985350a3e029c331842d06be14d424b849111ea030427a850b0776077c04782bb0116086400d8629076e2072060c4a10a6a0adc02282e90b95029e0228527092e127c29984a10a6a1164248851f0cc6006413b80a70a16170c6578787067609cc1f9839b056e083c060814904aa05cc1a185ad0d861b1c39c86c0814f011429384970b9609cc2de40198a6a14cc293845b014e0fdc00c8317828a047c49c832510661aba186c1a1182105e622c845d03be098c0bc42bb802a219c040885e84cb) (ReplayFast.packedGroup 6 0x1adc07d86ed0f21008607d8b7f0fa1003e025842d006a039c185802106822cb4007802500e601aa012c2d71425003e21680e7061600942c78565002a0c44007404b885a02340348035199210b4027804b0b96204435c8707021a0572034c035199210b402780690082014406d8b2b07ea34b407384bd019101a601a8cc9085a013c02580690d72172c383812080d300540af404f806a10b4027806900e60b5400780e706160d04087407385fe34b2034c2d700d2003c073865f06da0c2a034c2d70c96005407f85910255013e01a804f036a350c00780730a6e0e5c6a882b500d2259a039c015085a2b14696404f885a164401a80730a422f0c6a880910042013c0d34073885a01cc16c8d3e80e700542c8873a8097005401a811500e610b469684bd01ce0c2c0108025068202ec6a7808b034e33040258351023e001c21283d3019d02ee0738149009e02ec16c83a304c6069a073c00b00220d6c33f400f816202cc0078164814b0294073407380e6172a086c567187501ce01a8015085a332444f8591022a34b42a48073002a164408a8c19084a337c0108b8d023e330c0864165804a0c2a0afcaf5155501ce2948d5100e6160a095c73b012300542948d511186160a01ac0910b8600d207cc0f902230b4c3524091812207940284091812204442168785002a0b1c23d872882231ab43c28111012210b4155868315261e1c3c185530ce22a843b640a78872154c29e848316190246088842d0122029c35c812182ba0ae469f8810814f029c216878505720b0c69f873e814f00d4088809102561e1c3c1815f02ea029c5f681210f21057e21f815f1982029c08682e502c9057e21f815e82cb10fc3c2812184360774090415f885a234c0538d43011504ae048811102561ae4063815d8d561adc35783150d6904ae0488111085a0524095878682930ae469f869e82571e0c3b6844104361e12048c0910d59031e34e82c90d6d024600a8035085a1644475869319821e1c04882d70d3e02ee06380ba8123005427483570b22311c25484ff025202444694129887e1dea090ca7b043612dc3ae40e78fc610cc3f240a7814e3304086811f05f209ec2758db8814f130c46980a701ce13ac17c8578814f005446980a701ce0b5408f857904c62de417c820903d5046e3e0843f0d8504462e4803481d7135c6ed874e807b155401e40e38872080a069c6b3018310e407d8b33169902ee09180a6814b10e43ed408b984e02cc058801d000e0f6c60c8065023d00d600a808b085a00d406d80d308f600b201ec4d508d900d601a803d0d5a024661388e4811b16cc028408b806a00f40458d7b184e01042e088e50d71022e01e80351af610b46138d810b56014405980b118ca008c00e800d000e027c1ed8c190096019408f84250182124c253849b08ce05dc0288561050e1ffc0c181eb17161aec16b88d4807b00f42168199007a023401a80910b961acc0528015085a164423d82410e0615941798a8f165a0f6c0458399091e059408683fd192a0b5c1bf815d0305029635985cb05d2069c1208cc1023e09cc47a8a3c812301042e586b3012204a459689708123172c174806a811b00f42168199006a00f400a842d0b9602442ff847b011902462e58b2d01220b5c0874091885a172c59680910b9615942de849b0732109429085370116315417d84af021e0ae416a8269051a09dc47286b709aa1d3c34586890c9e193427b81210aaa33da048c42d0b962cb42dd80150b22043c16a8703083606ec0d3408d802a0f4c212812b094e0d6c1ae810f05aa0b640468366807b00d46bd842d007a36041e98035084a129c1ad835d021e0b540b982d918920236065827b0026057c034c1df034d00f601a8d7b006a170401e87a3085a01a4028808d002a164460c8c3701d6047c1bf88d30cbe36cc157408d806a00f403480150b820144362842d0b22234c660811f021a1584075827b04f20b6c61b8dc9084a25dc29d84930936362c046837105f216d469f8695057217340528b9d0fad01a62e080510d6500f6034803d006a1704028842d002a164460c8c3700e703ac4724069806a170402886b91af61adc21680bb13561a0c54984d7021e0b5462482db0ab22bf201ec0351af600d4216803d00d201ae16a810e80d31704071842d1a7e312416c82b9134212bc034876b0f521de43a7834707521a2c167829880d3005416d82b90b8201442b4842d0b222fb403488e501d609ec035811111a619bc2fc80730121044622087c4812328d45b78a5e80d3150c0bc84ee807b170402886d5007a02ec16a818505d900f62e086b91a7e312416c82b905b6268425784d70a860f242ad86ae806b10b401a803d184e0fd419d831c807b00d401e842d0236068c048847717aa01a41ab8dd107ae00546138591048e306429488c3050d01a603480db033d01a621681a3184e01a416b869f014e0444091c737023a048c4d141118da20bcc11a811080d3005412380ff184e164459e8d3b1a8634fc11a85b9057232dc00e8069023e1b444e683130242052449e84db0515068e65080b2823700f42e540a793e635fc08189108123151c5ea84811aae099201ec035184e10b46c08091002a10b42c880350aee15bc65b801d0046359c2e080a7184e36040d18357023600f2088c9cd0221046e121811b0ade)) (q (ReplayFast.packedGroup 6 0x26c10b8453042a226407a81551592007c68f845516e223bc1f1807b06662e940c78191130a056c4c540f589a202a406f8453042a22644af811516e211540bc88ee81bf008c08384d10152236c229821501be11545b888ef025e05e2054c085027a2dca04cc2cb0235008e268808512da008c0aa813d135202a42298214804713444b688e901ea03cc68f8113042e0704011809881eb134407a821501d226a41f18a028047008c0c8818f13d6056c4f141c180f6070204cc0d109a203a44d4896d013203d410a8ba50666070622a89fe82b707540ad8d131a8e171c32d40a9822a01041298c8d0bd21794054401f803e2f3a075cd490ac203aa0dfc8db121223a448a889b1219014e03a8052822f026c08b807f03e106f6225800e802332f40088b8683630104394894b0d5905e619983e302f106be04d8b5282fb08a40d88cfa82c305f42fe862c80cf030c0d386e90b7e1e1c03385c500822fb40b087830de61ab4387855309620b8c4bc4067835e019c3bf4163834e2bba033c0670b7e1e1a0b0c1f70de5019e255877d0b8a1e0c2a9853f00ce1fd4335863708be058439481630de50586166824302c1019e3c1855309561bcc10f821d04421c3c0338729059a090c56d865718ad019e29f855309ae058c25a85510cf2019c32880e506662a4c6d585d6837703cc5648d1b010a21bc1b841b9834e0d920dacb93019d05b6149816d124d033e2b380ce806b127424a8089006906be41b81a788921134223812683470fd41ee419f86e61cd20ccc3ed0121064e4df8117144106165ea8bdd068215ec5a3418380962c9a0bcc3ff017905de1998c2c82eb0f8c05e417381aa30520b8c33b07562e1a0a2cd6502890596005830313dd057e0d28ac682bb09bc1fb4149880e373a0a2c623083d04ae28482388237046c0284127801e115a092c92702b20e12090c041005a09046c7411d85ce304a08dc04115de00b2087c1b712fd03ee07d893512ae047449f40fb81f604640938a0281f728cc09989da8177187c05d87cd0f3902ee21c84330f2502360bc810e80e71b2c08d86cb0db210c421c86c0801f003c2e380fb024200b4020800f0856163403984cd05a2033411b85670482036c05d8c0d036e05146608c7703d901ce09280fb024200b4020800f085616342d280cd046e159c12083f5011a33240a28cc1138601cc14383d717422b4a092c5c5001d048600780fb0326010207dc00f0b7e03ec2e3800e81f7003c215875f001e10a43c385c50efa1ab41a4843901f610542e7869b0f0210e40d7411b8db2046a08fcb59041a0302087c793087a1de2007c449001d005600a81ca821b00540fc40eb802a08fa071c0151751036e00a896e81a7005428040cf802a1aa2065c015189d032600a81cc818f00545084049802a0122062c0151a69030600a8b0e8147005405140bb802a15b2055c01503a1029e00a887e814b005423d4091802a0c62046c01508d1022e00a87c680e7005413a406b802a2aea034c0151185017e00a8ca480b3005465b404f802a0812026c015197d012e00a83ee807f00541bf403d802a30c201bc0150e0500d600a8b9a804b005456e4021802a14e2007c00f084e008401280370f36170402687d30b321a0c55a8035007a1ac201ac7430a1a0bcc3894025804200d40128b2d007a1ada012c0350042003c5968025007b00b417a8236804b15942c4835f1022170c2e0803f0d4a1acc35a868b0d121a0c07e84ad0a7a1974327864d166e2ad420982a705b6135401e80250aaa08f41e88518808f03f4353403f8b321d3c3ea4035806a1e1201bcb2d004100d60108035006e170c07d82f30e7e1e0c3c0870f05ba14f46d6403781f600dc30b85cf0d1a346415c8bf10f0500de2b282e907321db201ac5c100431e14007842700421df2013c0cb181900860108787006a009c01b876d0cf60b0c39f4037818200dc3f3803f0d2a17345ec8bf10d46350c063403f8aa6374c355403781821f9c35a4027801e109c3be80350042172c3c3800f004e1a542e68bcb17b200dc29e8bf105720b0c01f87250d3e1d140b8850517b900fe00a85cd0d9e13a458d86f2806f03042e5804b0d69009e2e58027009603041de831b124a13a45c084c1069a159c01b81b900b2017c06280cb0456004c49d8cbb1a0900de5ba8b1c804f00541de831b124a13a4260834d0b262c6c2548d0d006e06fc0e087fd002609440238041078a03fc51c80ab08e6009c01440358f0e008400784270b9200d43568041046e033414b824105b600fc1254035809e01a401a8797009a0494075404d85861d0a01ac04d006a1d1a027c04f00d310e43be404f80d2013c163872d006a1cba034c55f048603fc02782b917c1013e02787971bbe1d3a027c5d11699013607d8abe809717c411b4047802a13a45c0834d0982164c2ca87dd03f60dfc02387fd11e6118c285403d9b4e0d62012c685007a35d427b80810c490086007842700a200942e5802100961e6c36a80a501f61e943c880150aa63734559848709ca13b438d8a77167e1dda025c77d009e1b4c39c86ae8043014435c87a90f4e012c0268683166e00843ce404d8d9e2fc437f874d1a860132027c0a70f05012e29e87d8804b003c21385c900961ea43cd87a100a20092025c5c900a21e1c3be80d30d5a00d607d80e2804b) (ReplayFast.packedGroup 6 0x4540e18965009a05cc2f785fb0012291c33e8a3f04be075c52b802314a10026654816d0106002c0044057800600ac1788034809b26f408289b08087000c0158035028232a4020814304a604541c3822710da20ec0ec825d1106008c4434035807e00c62c9859101f100ae0018857007e050c4d4814113b6010407f8115195200cc01589ed009a09c46818b93013100ae129828d004627ac0eb81d9124d008e06a807d03220a3a005ccc1007e0bc4641834d0106032427486468007000c01580230016276c02088e104ba27b4070826313c6063c474807704a60454147400b804600ac42b8003013203b4020800581fe0164067400380462f340158023184e26a447489db11c200d4129826304ba278c4f6800b000a00c40e381c5000627dc1058b5913fe063c03b80d510ae327c1998a0100860242018c1ff15350016005802b0046238401a825d13da098c4f1818f04a6276c42b8c27135223a401889ff000a2804048804313d6021c0ca81ff192d010e0c7807701aa071464f8003065627dc4fe8a0504160fb40b84031801600ac01188e1006a09744f6826313c6063c6138089000a280407881071409002e015802311c200d412e89ed04c6278c12988e913b6215c61389a901aa27940058a01012200c402189ff0726280c12c89fd07ce017405e404380860c9c195832f13fa27ec1f682fd196201fa021c18f00ee327a018c1571352063c4ed807701aa113c4ff804306560cbc4fe89fb07da0c7a005c9a913ca063c47489db00ee0354002805713fe02245ac81f310f6176c2e9832700ca002c018405782ae063c199804382c221440f98a9b13d5001647489db00ee26a406a8381000a27f41c989ff140609640858174806300c419089fc806b008c0588023012e00ac47489db00ee309c01a8bf9004500d612c8a031352276c06a8a0107c61a04242402b8046010c4708bb3005500be180830e8057010c69c87fb005e008c01a8493092a0184613815b0136035c0458201038e01e40c8802b1236017c22b80a70122108c02b83df07da096404a80b906562e8a02bc07312c500ae021802f0402071c0c880790046309c0ad808900ca002c0158057008a1b8404a402b8086008c3fd8c2702b600bc04480650056001c1008079038e035c04d88e101e202bc12c8263016e018c0bc408b8086008c3fd8035184e124c247809f0116115c0cc839a813f008c0218d3900c2309c0ad80d7013e359405d8962813f0e04021815b01361fec01780230b56017c4b18259072602541f384430171025651581031231022e1c98b5080c3010c01188e10082098c0bc802f0286056c04d8253022a018201ac0431a7223840178023006a0454020814304a6098c0ad817901360182031c18f0bd217b42f385dd0be62d1419380d307960d7c651814f11f1018606b80b700bb33fc2f74035806a010c3fd802f0046047c02e805f88ae16e4048405d805e010c3fd8035023e008c4b18457014e024420f856700e500d60218d3900861fec017805f006a33f4030805d0236050c22b880307e900d601a845680bf010c3fd802f0046024413e85610aca159c13f81c10086046c011815b01ae026c4708259016e17bc2fe8062806b0e54060803500bd018e07880b3081e02b4131800702f22b3c031407f81e23372021c02f00460214076814102a900be0118c270142027c01180df0ff608c40ad809b0086015c06c808b1a7200bc0b788f90bce17cc490814f00f201fc0ff80951235022e077825d032e187413080e28087027c05080df0ff6008c04885710086097407b4043813e028406f80230ff6056c1778043038e34e444d825317f1010e0ca81ff0c72076c05a808a805f008c04f80a101be34e4089815b013608c40b785e701ae05dc48d8089005e06540ff812a805f027c05080df00461fec0ad8d3901ae026c118816f0bda17a42ee8113005e040c2f381771236010c0bc85ef0c02071c03c8b3b19460114111835f145613d41b540438112098c41e8c51008201e40e181cf03c22e3c649804301a6017c514835f0679044e0c7819102f220f40e3410b866617b42f38b4502ee01fc47c40df8046021407681550082097406f809881eb149429783f681bf03b4042828502a9028601188e1010a03b4613838b04a6028404f80df03fe0492050c02311c2021440d8ac908a60acc0168113185e02845d7409f8046027c0e6808501ea2f6c085825715922ca4016410b839a02a414040df866e037c0df810b149e298207ac023039a03b4042809f04a6114c131825d0152055422a811501320f7c07a8a43136e292c51b89011492026c06b80bf031e062a07ac0f5147624344dd8a5b14b2061c04d868f017e062e2f3817681eb062c07a88db138e2714199807b119503d60c580f4816b02d40a341cd8046027c470825d1a72098c0bc818f04a6309c11880f502b5027e0118ab9013e03bc140409f80462ae40e687fb015e028404f81d10502032c63d41d18046027c0508007039a1fec4708ab90082019403184f10502032c1868bed1b5e08420e6c02301da072e042838a83830da45074179941a040c47f415b91b6040c4d840598a52016209ec591083e14a401e4113923a042c53540df81be236a083c34516b503d604d80d71939037e08589bc804713440548023010a037c468895f0216))) (q (q (ReplayFast.packedGroup 6 0x67c029845300da04fc03880d90136019c08a8aa9009d014e226813f028201c4079815308a601b4033801712ad013e31985e100ea0e2402983b7117a07cc0278a5503ea09c4526404f86be013c0d0850309fa0cd402b407192560e244e4406f803201d408a8c0f0bc618a41da84f500ba15f40378025803213d402e8569004a2a32037c01909ea01742be89ca80db006403381151512254c127838900ea178c31483b509ea01742be8a8a80cf09b40af809c800324d450089ff140601d41c4833301b20f8c532829d0002177c31d40058032050408a844d08a611542b4805d09ea026400283df126a28044ff8a0300ea0e24199805581b20ed431986310bd62dac02a4005828203cc226845308aa0ae400580990212302407a8067000a09aa033c25f124626744cd899f00ea0e242a6406180321a7a02fc2f50d59013600c879a808f101418d89d91b8100ce0db81b30369009e0138028805b054c451802787fa013200cc01900ce1cfc00c8027005e1df40d887868033018402f80c3008e135c019802d0d5a009c0d3812916821a64303865d0ef61ca400c873f09be1db420e852117da089438781c90de5017e0d38ade808f069c56f81a71aca00bc3c985c50f4e00cc01686ad01861de404683a9068e0e32019c02f0f0e00b4356802f0066110421f805f1a02011c046405f8ec236fc3ae4033834e2b7c0198c4b0ec100ce0168033008e1d7a019c0c309ae156c2d786990cba137c3b6402d8082009e2e28783004e069c08e802d0186029402f84d70372154c39f86f30efa0afc07e848d13a61d7c38782f10065019633388b2806703340a3803308a611540a8815305260fd453a833506ed018e0d38a02804f009c02fc02f0f0d009e35681b90186069c02f816300c2018c34a8619004e0ae403280a50e7e144c55386f680cb1d0455386f4804f069c061816300c606e42e2858d098a1be401340638aa62bfc5a0867105c210e439e874115461d0a013c5530482195c3a2878b019e02941e682ad004d01862e2878280bf069c577873f0d5a06e442086f280bb172c017c5bf0f0a0bcc2a7802f0d5a2cb42e0873f0f061c3c29e82c3114a1432017cb2d005a159417b82f519fa163c066823708a6054c1fa840b02fe00bc0c1837b0295016609781331255015e06289d6809f068411c404d8496012614982950051011e0388d01084e131c34b882715020c24191404386660092009c43708721de2005c041089a114c0aa80851a46007c65380131a3605340058a89145e297448f8a5512ae0394199819100de179c01a8ab9015e27044e4809702dd00d62268b7080170104226845300860554049806d1a46007c65380131a36002c0598d1f042a262c4778035032201240238073028a1ef450540498082113447784531aca02ec023c21507be0aa2005c0b30015010e02085bf089a348c00f8ca70166010a022c935026e26a2021cb2d008500d607280dd1339004e2268012805f14dc0ae401380820554049808500da348c00f8ca7053e346c00980eb15ae0d5409e858d0b261264251858f054605ac1d080731119004e02085c91a462dc42e280430542092459687e105b609c40178d3f15be359462580e70842107c0a282af05b20d741ed801302d212bc01a402f80822dc42e2804304921f841398b2d0b26348c2bf8c2b019601145c283df04e215a41c0802f042a23bc4c58917113235e41b7818906c2240a022c073073a0c14191404385aa05ac10b403586e61de45c485431641009e3cc86570f29001e003800d0ace009a019c0cd176a0102015c2f909e20a1c5c8820b192d009609781ae8047000c4a84021888a06f2005c0031411002600188571016002443681190041002622a880b117a04cc2c884a30932164c1d088b10712011c36140038016000c01f88bd0006002c01f80091126215c09a80218b22164c088400b813203340128009028e000c654800b008207640e980330106054404c80230056159c0108acd080a0604606402181fe340c1088b9309320082015c041004a023c04c40238a5614dc5b283fb07ee114401140258012000c6548cc1099e020c64181470082054434b809904822ed45948293159a0cd419f83f480470bf40b2400b801602a46138964801700240018ca9001600fc6368cf1070e06ec496400b800632a40048033028e01040b68241114602642b3840507ee303429780da8013000c6548cc1099e020c0158035022a01040a081430086015c641800b146626c4011816d12ca002401283b9072a02ac56a8926804b283c0b689b104820d342678de3004a2a645688ad5050d0096516809b146622a46ec839b07ce0cac11c80bf03d2285c2f6825f031202045a280d71435008e04d8cc1069a32a42678083183e074c0ec8049018e28340278a171a5e28b40c68a2b01020f9c022832b14622e9419f80d101ae250c1498a1a8017000c0158035008233040418ca906ca050c6a180570482320c1a68043162a03fc26781010016074c02480c7009e34bc0268059004609f4010802501220c040d1405991ea09c44c3404d8006015c6418ca91982133c021800b018e074c02781d90056040401a81410082050c6a1817b004634841f488dd12be062419580d5022d008e020825d0241002e0158105000600d40a08ca90082050c02b804304a6) (ReplayFast.packedGroup 5 0x54005802f034e003c691801f002a1f2c05480090d5a03fc120801b014a012c1ce801300321e7200dc0ff001e02a400486ad014609fc02c4015801e1134001801a801300c442d803b0b22163c29885250b26003c691801f002a007430780e901e601cc0158021001100562c980150a5e1ab468d8155010a00dc4008137105100ee00786ad0076225c42d8131025a203c054883e8077003c356803b026a04cc097882f0152201201dc00f0d5a212c09c813b105202a4400400f8d5a003c0d38822801f1ab401d8043001e03ea021c03b0d5a111c07d403b8d5a00ec61380430d5a00ec613800f04b1010e2238258807700fc0d384d0806f00dc07f81a904f601c2014c03b072232aa012c1a700370114356401988821dc200ac015004a0104356801b00322ae402b40258036069c4b2401b80320054536801900821ab4012801b001703a40054025803201040128849126200fc01480ed089a085a014c019004a072c498402580320104356812f001603a40768929105a00fc175401b826604dc4d140178d5a005c173873e802f006c00b804f035612c400d82a100be0b6c35684d700de01340148025069601842c5402980de013426b8029091a010a014c2a11a6600a4030806700c9013e027801b80be1ab403d82f10126135c16d801b095a0a8403082c10dcd024e178819a80f71ab40d382f105420184029807b14a1017602e8780800b00143c0408f99f61e02046c17d0f01022e0698780811308bc3c04087878a1e02041c4f507c902061e3878080ff17243c0407d89861e0203dc4f5046901e6284878080ef142c3c04047877e011a03ac06d0241016e178805a802f00bc00b405b805e01040288241046e2ac4594845300b606045c9867480e31264252821280df0104052805080db1f9c028405980b224d409a894880b304ec09989f6808b270402c804480ab13d402a4067835a0b7c27285b080bb0f0409340578246064c4f94019803205aa028c01900a1015600c805c80a7006416b404f80321bf2021c0190ed100a600c871a804b00643bb401780321ea200ac01905a9001600a8cfa800300640a0813f02a60454079844d08a6115400b8067000a24d450089a91406000403a838907c615a402e84f500a9005e0a980f3089a114c22a8a7f002e0c9c35081a50051005e2298455089a29fc09f89c513fe005c54240058032050409f8153022a03cc226845300ce01b4012806f1256255c04d80d900860f8c2b48005017201744a385ed09ea18d41d783b506be020403d89450cde2302012c453089a03cc0a9814100da019c09f8455033e057c0388025089a03cc0a984550282)) (q (ReplayFast.packedGroup 4 0x144000840500aa10240448453034e0104005808f04c61342005c4a5006500160178051000210142278453019a159c0208005001e2adc0248d0907050016004802f00da014c0288001080a01542048089089e114c03e8041048203fc0868499094601dc002800d005e0144004804100b621645c3825d00e900160668241004e021c1c14001801200bc036805300aa0144066804101ea001c005800500b6000402e8382800303342b3824101fe00f40168ab7008e0004641814a800b001c2b380cd07ee0f5408780f500fa090407f8005011e023424d8079024e00f40168ab7008e01ac000814a8017002401780510082090412d8d5f116a363a004c0090016114c223896480170104004864b00aa00bc0288041048200241358267033a0a5404080ff00b603341fa812701ea22d4000818280130104120802f00a2159c066800b0026001c07a8c2f00d2049c02e8d5f00123572009c02f00a2159c0488453088e0e1a005c00b00a9003e1fa80a707f5002e0178051019a010412080ff022a0a5c5f3814900ea357c5c3816702b2005c1404009805232ac01c808a8007069c00181a70d5a01140078d23003e03a46538009184e069c00586ad0266008a004c00f001203a46138d23003e329c01a4009804a003c004803f179a00d2005c063001e) (q (ReplayFast.packedGroup 1 0x159c06680530002101c03f829719ce37240038d5f1b1e069c19d8083002200b46c2818480030024017806d00a600040ef800480030024017806d00a6) (ReplayFast.packedGroup 0 0xc02080ff04820024017805100da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17728 : (runProg 6 (evenMask 217) (s17728,get4 s17728 0) p17728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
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
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h52 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u14 := (R (R (R (R (R Z4828 u32 32) u42 42) u78 78) u96 96) u106 106)
  have u51 := (R (R (R (R (R Z5612 u32 32) u42 42) u96 96) u106 106) u115 115)
  have u49 := (R u57 (R u53 (R u51 Z2518 51) 53) 57)
  have good : Claims4 f s17728 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6040 u77 77),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,(R (R Z7388 u46 46) u77 77),Z1163,Z1163⟩,(R Z2267 u48 48),Z3505⟩,⟨⟨(R u4 Z353 4),(R Z6478 u46 46),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1388 91),(R Z7834 u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2718,Z3868⟩,⟨⟨(R u14 Z653 14),(R Z6814 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,(R u65 Z1694 65),(R u128 Z2899 128),Z5134⟩,⟨⟨(R u91 Z954 91),(R Z7080 u52 52),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1977,Z3098,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6154 u46 46),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1198,(R Z7450 u111 111),Z1198,Z1198⟩,(R (R Z2345 u77 77) u111 111),Z3613⟩,⟨⟨(R u65 Z422 65),(R Z6618 u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,(R u117 Z2748 117),Z4935⟩,⟨⟨Z711,(R (R Z6879 u46 46) u52 52),Z711,Z711⟩,(R (R Z1814 u67 67) u115 115),(R u121 Z2933 121),(R (R Z5258 u42 42) u106 106)⟩,⟨⟨(R u68 Z1013 68),(R Z7173 u77 77),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2027 u111 111),(R u128 Z3197 128),(R (R Z5648 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z6226 u52 52),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7576 u52 52),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2421,Z3730⟩,⟨⟨Z523,(R Z6727 u46 46),Z523,Z523⟩,Z1509,(R u117 Z2782 117),Z5003⟩,⟨⟨Z739,(R Z6943 u111 111),Z739,Z739⟩,(R u68 Z1860 68),(R u57 Z2950 57),(R (R Z5512 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R Z7261 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 Z2064 112),(R u128 (R u112 Z3296 112) 128),Z5717⟩⟩,⟨⟨⟨Z327,Z6310,Z327,Z327⟩,⟨Z1330,(R Z7737 u46 46),Z1330,Z1330⟩,Z2599,Z3806⟩,⟨⟨(R u4 Z563 4),(R Z6768 u77 77),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1569,(R u53 (R u51 Z2819 51) 53),Z5028⟩,⟨⟨Z864,(R Z7053 u77 77),Z864,Z864⟩,Z1937,(R u121 (R u91 Z3029 91) 121),(R (R Z5589 u32 32) u96 96)⟩,⟨⟨Z1120,(R Z7309 u77 77),Z1120,Z1120⟩,Z2194,Z3385,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6086 u46 46),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,Z7399,Z1169,Z1169⟩,(R u112 Z2275 112),Z3540⟩,⟨⟨(R u68 Z367 68),(R Z6554 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1392 91),(R (R Z7843 u46 46) u111 111),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u53 Z2729 53),Z3876⟩,⟨⟨(R u14 Z658 14),(R Z6825 u46 46),(R u14 Z658 14),(R u14 Z658 14)⟩,Z1750,(R u128 Z2905 128),Z5233⟩,⟨⟨(R u4 Z976 4),Z7108,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1986,(R u57 (R u53 Z3122 53) 57),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6172 u77 77),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1212,(R Z7464 u46 46),Z1212,Z1212⟩,(R u112 Z2377 112),Z3651⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R Z6638 u46 46),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,Z1471,(R u117 Z2752 117),Z4977⟩,⟨⟨Z715,Z6907,Z715,Z715⟩,(R u4 Z1822 4),(R u121 Z2937 121),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7184 u46 46) u77 77),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2033,Z3209,(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z6256 u77 77),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7619 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u128 (R u112 Z2494 112) 128),Z3739⟩,⟨⟨Z532,Z6737,Z532,Z532⟩,(R u14 Z1520 14),(R u117 Z2786 117),Z5010⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z7005 u46 46),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,(R u53 Z1879 53),(R u121 Z2974 121),(R (R Z5518 u32 32) u96 96)⟩,⟨⟨Z1100,(R (R Z7287 u46 46) u111 111),Z1100,Z1100⟩,(R u112 Z2076 112),(R u128 (R u112 Z3307 112) 128),Z5730⟩⟩,⟨⟨⟨(R Z332 u67 67),Z6330,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1338,(R Z7757 u52 52),Z1338,Z1338⟩,Z2608,Z3827⟩,⟨⟨(R u68 Z577 68),(R (R Z6775 u46 46) u77 77),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u91 Z1592 91),(R u117 Z2835 117),(R (R Z5063 u42 42) u106 106)⟩,⟨⟨Z897,(R Z7062 u77 77),Z897,Z897⟩,Z1961,Z3052,(R (R Z5596 u32 32) u96 96)⟩,⟨⟨Z1124,(R Z7337 u77 77),Z1124,Z1124⟩,Z2215,Z3424,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6106 u77 77),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,Z7423,Z1177,Z1177⟩,(R Z2316 u46 46),Z3583⟩,⟨⟨(R u68 Z377 68),(R Z6586 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1419 u27 27) u32 32),(R u117 Z2738 117),Z3880⟩,⟨⟨(R u14 Z666 14),(R Z6845 u111 111),(R u14 Z666 14),(R u14 Z666 14)⟩,(R (R Z1763 u66 66) u106 106),(R u57 Z2918 57),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),Z7131,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2007,(R u121 (R u117 Z3148 117) 121),(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6202,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1224,(R Z7479 u46 46),Z1224,Z1224⟩,Z2413,Z3689⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6660 u46 46),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,Z1495,(R u53 Z2757 53),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z719,(R Z6922 u77 77),Z719,Z719⟩,(R u4 Z1833 4),(R u121 Z2941 121),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z7198 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2052 u48 48),(R Z3233 u64 64),(R (R Z5664 u42 42) u106 106)⟩⟩,⟨⟨⟨Z281,(R Z6270 u77 77),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z7648 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 Z2498 112),Z3775⟩,⟨⟨Z546,(R Z6744 u46 46),Z546,Z546⟩,Z1544,Z2805,(R (R Z5017 u42 42) u106 106)⟩,⟨⟨(R u112 Z791 112),(R Z7023 u46 46),(R u112 Z791 112),(R u112 Z791 112)⟩,(R u117 Z1905 117),(R u121 Z2981 121),Z5540⟩,⟨⟨Z1108,(R Z7296 u77 77),Z1108,Z1108⟩,(R u57 Z2100 57),Z3341,(R (R Z5760 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6342 u52 52),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1372 91),(R Z7806 u52 52),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u51 (R Z2639 u49 49) 51),Z3833⟩,⟨⟨(R u68 Z587 68),Z6782,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u91 Z1596 91),(R u117 Z2848 117),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z908,(R (R Z7066 u52 52) u77 77),Z908,Z908⟩,Z1968,(R u128 Z3084 128),(R (R Z5600 u32 32) u96 96)⟩,⟨⟨Z1128,(R (R Z7358 u46 46) u77 77),Z1128,Z1128⟩,Z2235,Z3430,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6138,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1181,Z7439,Z1181,Z1181⟩,Z2321,Z3591⟩,⟨⟨(R u1 Z389 1),Z6602,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1429 91),(R u117 Z2743 117),Z3884⟩,⟨⟨Z707,(R Z6865 u46 46),Z707,Z707⟩,(R Z1787 u3 3),(R u57 (R Z2929 u49 49) 57),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z7154 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2022,(R (R Z3181 u46 46) u64 64),(R (R Z5629 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6218 u46 46),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1233 u96 96),(R Z7510 u52 52),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2417,Z3721⟩,⟨⟨(R Z515 u3 3),(R Z6678 u111 111),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1500,(R u53 Z2762 53),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z724,Z6934,Z724,Z724⟩,(R u68 Z1853 68),(R u121 Z2945 121),(R (R Z5378 u42 42) u106 106)⟩,⟨⟨(R u117 Z1062 117),(R Z7234 u46 46),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2057,(R u128 Z3244 128),(R (R Z5671 u42 42) u106 106)⟩⟩,⟨⟨⟨Z317,(R (R Z6282 u77 77) u111 111),Z317,Z317⟩,⟨Z1319,(R Z7719 u46 46),Z1319,Z1319⟩,(R u121 (R u117 Z2538 117) 121),Z3784⟩,⟨⟨(R u4 Z555 4),Z6754,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2809 53),Z5021⟩,⟨⟨(R u65 Z840 65),Z7038,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1913 117),(R u57 (R u51 Z3010 51) 57),Z5565⟩,⟨⟨Z1116,(R Z7302 u77 77),Z1116,Z1116⟩,(R u121 Z2126 121),Z3357,(R (R Z5787 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z6394 u52 52),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1379 91),(R Z7823 u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2714 u115 115),Z3859⟩,⟨⟨(R u14 Z602 14),(R Z6789 u46 46),(R u14 Z602 14),(R u14 Z602 14)⟩,(R Z1603 u96 96),(R (R Z2881 u52 52) u64 64),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R Z915 u66 66),Z7076,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1973,(R u128 Z3091 128),(R (R Z5607 u32 32) u96 96)⟩,⟨⟨Z1157,(R (R Z7367 u77 77) u111 111),Z1157,Z1157⟩,(R Z2240 u111 111),Z3489,(R Z6014 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1164,(R (R (R Z7392 u46 46) u77 77) u111 111),Z1164,Z1164⟩,(R (R Z2268 u42 42) u48 48),Z3527⟩,⟨⟨(R u68 Z361 68),(R Z6480 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1389 91),(R Z7835 u52 52),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u53 Z2721 53),Z3873⟩,⟨⟨(R u14 Z654 14),(R Z6816 u52 52),(R u14 Z654 14),(R u14 Z654 14)⟩,(R u65 Z1698 65),(R u128 Z2900 128),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u115 115),Z7084,(R (R Z966 u67 67) u115 115),(R (R Z966 u67 67) u115 115)⟩,Z1978,Z3102,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6156 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1208 u32 32),(R Z7451 u52 52),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2346 u77 77),Z3620⟩,⟨⟨(R u65 Z427 65),(R Z6622 u52 52),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1450,(R u117 Z2749 117),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z712,(R Z6897 u46 46),Z712,Z712⟩,(R (R Z1815 u67 67) u115 115),(R u121 Z2934 121),(R (R Z5273 u42 42) u106 106)⟩,⟨⟨(R u68 Z1015 68),(R Z7178 u77 77),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2028 u111 111),(R u128 Z3199 128),(R (R Z5649 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z6234 u77 77),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1268 121),(R Z7584 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2426 u48 48),Z3733⟩,⟨⟨(R u91 Z525 91),(R Z6732 u77 77),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u14 Z1510 14),(R u117 Z2783 117),Z5004⟩,⟨⟨Z748,Z6976,Z748,Z748⟩,(R u68 Z1863 68),(R u57 Z2951 57),(R (R Z5513 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7262 u111 111),Z1076,Z1076⟩,(R u112 Z2065 112),(R u128 (R u112 Z3298 112) 128),Z5721⟩⟩,⟨⟨⟨(R Z328 u67 67),Z6318,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1331,(R Z7746 u52 52),Z1331,Z1331⟩,Z2600,Z3809⟩,⟨⟨(R u4 Z564 4),(R Z6769 u77 77),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1573,(R u53 Z2820 53),Z5035⟩,⟨⟨Z882,(R Z7056 u77 77),Z882,Z882⟩,(R Z1948 u46 46),(R u121 Z3037 121),(R (R Z5590 u32 32) u96 96)⟩,⟨⟨Z1121,(R (R Z7316 u46 46) u77 77),Z1121,Z1121⟩,Z2196,Z3390,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6088 u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z7400,Z1172,Z1172⟩,(R u112 Z2285 112),Z3550⟩,⟨⟨(R u68 Z371 68),(R Z6556 u46 46),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1393 91),(R (R Z7844 u46 46) u52 52),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u53 Z2735 53),Z3877⟩,⟨⟨(R u14 Z660 14),(R Z6826 u111 111),(R u14 Z660 14),(R u14 Z660 14)⟩,(R (R Z1760 u66 66) u106 106),Z2908,(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z7114 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1995,(R u57 (R u53 Z3123 53) 57),(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z6174,Z175,Z175⟩,⟨Z1215,(R Z7470 u46 46),Z1215,Z1215⟩,(R u112 Z2388 112),Z3675⟩,⟨⟨Z469,(R Z6642 u111 111),Z469,Z469⟩,Z1472,(R u53 Z2754 53),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z716,(R Z6913 u46 46),Z716,Z716⟩,(R u4 Z1825 4),(R u121 Z2938 121),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7185 u77 77) u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2040,Z3211,(R (R Z5653 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R Z6260 u77 77),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7623 u46 46),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u112 Z2495 112),Z3741⟩,⟨⟨(R u91 Z535 91),Z6738,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1531,(R u117 Z2787 117),Z5011⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z7006 u111 111),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,(R u53 Z1885 53),(R u121 Z2976 121),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1104,(R (R Z7288 u46 46) u52 52),Z1104,Z1104⟩,Z2079,(R u128 (R Z3312 u96 96) 128),Z5731⟩⟩,⟨⟨⟨(R Z333 u67 67),(R Z6334 u46 46),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1339,(R Z7759 u46 46),Z1339,Z1339⟩,Z2611,Z3828⟩,⟨⟨(R u68 Z580 68),(R (R Z6776 u77 77) u111 111),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1593,(R u117 Z2836 117),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z899,(R Z7063 u77 77),Z899,Z899⟩,Z1963,(R (R Z3073 u52 52) u64 64),(R (R Z5597 u32 32) u96 96)⟩,⟨⟨Z1125,(R (R Z7339 u46 46) u77 77),Z1125,Z1125⟩,Z2217,Z3425,(R Z5966 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6110,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1178,Z7424,Z1178,Z1178⟩,(R Z2318 u46 46),Z3585⟩,⟨⟨(R u68 Z378 68),(R Z6588 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u91 Z1422 91),(R u117 Z2740 117),Z3881⟩,⟨⟨(R u14 Z669 14),(R Z6846 u52 52),(R u14 Z669 14),(R u14 Z669 14)⟩,Z1765,(R u57 Z2921 57),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7133 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2010,(R u121 (R u117 Z3149 117) 121),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6206,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1229 u96 96),(R (R Z7483 u46 46) u111 111),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2414,Z3691⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R Z6662 u111 111),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R Z1496 u77 77),(R u53 Z2758 53),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z720,(R Z6923 u77 77),Z720,Z720⟩,(R u4 Z1836 4),(R u121 Z2942 121),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),(R Z7199 u111 111),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2054 u48 48),(R Z3234 u64 64),(R (R Z5666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z302 u3 3),(R Z6274 u77 77),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1288,(R Z7678 u46 46),Z1288,Z1288⟩,(R u128 (R u112 Z2499 112) 128),Z3776⟩,⟨⟨(R u4 Z548 4),(R Z6745 u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R Z1547 u78 78) u96 96),Z2806,(R (R Z5018 u42 42) u106 106)⟩,⟨⟨(R u112 Z793 112),(R Z7027 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,(R u117 Z1907 117),(R u57 Z3000 57),Z5541⟩,⟨⟨Z1110,(R Z7297 u77 77),Z1110,Z1110⟩,(R u121 Z2121 121),Z3351,(R (R Z5765 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6354,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1373 91),(R Z7810 u52 52),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2704,Z3837⟩,⟨⟨(R u68 Z589 68),Z6783,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u91 Z1597 91),(R Z2857 u115 115),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R Z911 u66 66),Z7070,(R Z911 u66 66),(R Z911 u66 66)⟩,Z1970,(R u128 Z3085 128),(R (R Z5604 u32 32) u96 96)⟩,⟨⟨Z1129,(R (R Z7359 u77 77) u111 111),Z1129,Z1129⟩,(R Z2236 u111 111),Z3469,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6142,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1182,(R Z7440 u46 46),Z1182,Z1182⟩,Z2326,Z3594⟩,⟨⟨(R u1 Z398 1),Z6606,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1430 91),(R u117 Z2744 117),Z3885⟩,⟨⟨Z708,(R Z6870 u46 46),Z708,Z708⟩,Z1796,(R u121 Z2930 121),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7159 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2024 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z5630 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6220 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1234 u96 96),(R Z7518 u46 46),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2418,Z3725⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z6690 u46 46) u111 111),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,(R u14 Z1506 14),(R u53 Z2763 53),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨Z725,Z6937,Z725,Z725⟩,(R u68 Z1854 68),Z2946,(R (R Z5509 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R Z7244 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u112 Z2058 112),(R u128 Z3246 128),Z5696⟩⟩,⟨⟨⟨Z321,(R (R Z6284 u77 77) u111 111),Z321,Z321⟩,⟨Z1325,(R Z7723 u46 46),Z1325,Z1325⟩,(R u121 (R u117 Z2550 117) 121),Z3787⟩,⟨⟨(R u4 Z557 4),(R Z6760 u46 46),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1553,(R u53 Z2810 53),Z5023⟩,⟨⟨(R u65 Z845 65),Z7043,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1914 117),(R u57 Z3011 57),Z5585⟩,⟨⟨Z1117,(R (R Z7303 u46 46) u77 77),Z1117,Z1117⟩,(R u121 Z2128 121),Z3359,Z5794⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6434 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1384 91),(R Z7824 u111 111),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2715 u115 115),Z3860⟩,⟨⟨(R u14 Z603 14),(R Z6790 u111 111),(R u14 Z603 14),(R u14 Z603 14)⟩,(R u1 Z1663 1),(R u128 Z2893 128),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z917,Z7077,Z917,Z917⟩,Z1974,(R u128 Z3095 128),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1158,(R (R Z7373 u46 46) u77 77),Z1158,Z1158⟩,(R Z2241 u111 111),Z3495,(R Z6016 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6068,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1165,(R (R (R Z7393 u46 46) u52 52) u77 77),Z1165,Z1165⟩,(R u112 Z2273 112),Z3528⟩,⟨⟨(R u68 Z365 68),(R Z6518 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1390 91),(R (R Z7837 u46 46) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u53 Z2724 53),Z3874⟩,⟨⟨(R u14 Z655 14),Z6819,(R u14 Z655 14),(R u14 Z655 14)⟩,(R u65 Z1700 65),(R u128 Z2903 128),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z970,(R Z7091 u46 46),Z970,Z970⟩,Z1982,(R u57 (R u53 Z3110 53) 57),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6158 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1209,(R Z7457 u46 46),Z1209,Z1209⟩,(R (R Z2347 u77 77) u111 111),Z3645⟩,⟨⟨(R u65 Z428 65),Z6630,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1469,(R u117 Z2750 117),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z713,(R Z6901 u77 77),Z713,Z713⟩,(R (R Z1817 u67 67) u115 115),(R u121 Z2935 121),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7179 u77 77),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2029 u111 111),(R u128 Z3200 128),(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,(R Z6246 u77 77),Z264,Z264⟩,⟨(R u121 Z1270 121),(R Z7586 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 Z2491 112),Z3735⟩,⟨⟨(R u91 Z529 91),Z6733,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u14 Z1517 14),(R u117 Z2784 117),Z5008⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z6978 u46 46),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,(R u68 Z1864 68),(R u57 Z2953 57),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7279 u46 46),Z1088,Z1088⟩,Z2066,(R u128 (R u112 Z3302 112) 128),Z5723⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6322,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1336,(R Z7750 u46 46),Z1336,Z1336⟩,Z2601,Z3823⟩,⟨⟨(R u4 Z566 4),(R Z6773 u77 77),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u91 Z1590 91),(R u53 Z2821 53),Z5052⟩,⟨⟨(R Z885 u2 2),(R Z7057 u77 77),(R Z885 u2 2),(R Z885 u2 2)⟩,Z1954,(R u121 (R u91 Z3038 91) 121),(R (R Z5594 u32 32) u96 96)⟩,⟨⟨Z1122,(R (R Z7328 u46 46) u77 77),Z1122,Z1122⟩,Z2198,Z3413,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6090 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1175,(R Z7407 u46 46),Z1175,Z1175⟩,(R u112 Z2287 112),Z3581⟩,⟨⟨(R u68 Z372 68),(R Z6560 u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R (R (R Z7849 u46 46) u52 52) u111 111),Z1394,Z1394⟩,(R u53 (R Z2736 u49 49) 53),Z3878⟩,⟨⟨(R u14 Z663 14),(R Z6835 u46 46),(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1761 u66 66),(R u57 Z2914 57),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),Z7123,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1998,(R u121 (R u117 Z3136 117) 121),(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6196,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1218,(R Z7475 u46 46),Z1218,Z1218⟩,(R (R Z2399 u78 78) u106 106),Z3683⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6654,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1473,(R u53 Z2755 53),(R (R (R (R Z4981 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z717,(R Z6914 u111 111),Z717,Z717⟩,(R u4 Z1827 4),(R u121 Z2939 121),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7186 u52 52) u77 77),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2046,Z3231,Z5654⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R Z6262 u77 77),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7627 u46 46) u111 111),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u128 (R u112 Z2496 112) 128),Z3756⟩,⟨⟨(R u91 Z538 91),Z6742,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1533,(R u117 Z2788 117),(R (R Z5012 u42 42) u106 106)⟩,⟨⟨Z758,Z7017,Z758,Z758⟩,(R u117 Z1900 117),(R u121 Z2977 121),(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1105,(R (R Z7290 u52 52) u111 111),Z1105,Z1105⟩,Z2083,Z3331,(R (R Z5753 u42 42) u106 106)⟩⟩,⟨⟨⟨Z334,(R Z6336 u46 46),Z334,Z334⟩,⟨(R u91 Z1368 91),(R (R Z7763 u46 46) u111 111),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R u51 (R Z2634 u49 49) 51) u52 52),Z3829⟩,⟨⟨(R u68 Z583 68),(R (R Z6777 u52 52) u77 77),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1594,(R u117 Z2846 117),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z901,(R (R Z7064 u46 46) u77 77),Z901,Z901⟩,Z1965,(R (R Z3074 u52 52) u64 64),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1126,(R (R Z7349 u46 46) u77 77),Z1126,Z1126⟩,Z2223,Z3427,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6122,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,Z7428,Z1179,Z1179⟩,(R Z2319 u46 46),Z3586⟩,⟨⟨(R u68 Z379 68),(R Z6590 u111 111),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u91 Z1423 91),(R u117 Z2741 117),Z3882⟩,⟨⟨Z705,(R Z6852 u46 46),Z705,Z705⟩,(R u51 Z1771 51),(R u57 Z2922 57),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z7135 u52 52),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2013,(R (R Z3179 u46 46) u64 64),(R (R Z5626 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6210,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1230 u96 96),(R (R Z7486 u52 52) u111 111),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2415,Z3692⟩,⟨⟨Z493,(R Z6666 u52 52),Z493,Z493⟩,(R Z1498 u77 77),(R u53 Z2760 53),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z721,(R (R Z6928 u46 46) u77 77),Z721,Z721⟩,(R u68 Z1848 68),(R u121 Z2943 121),Z5359⟩,⟨⟨(R u117 Z1058 117),(R Z7200 u52 52),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2055 u48 48),(R Z3235 u64 64),(R (R Z5668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z6278 u46 46) u77 77),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1290,(R (R Z7682 u46 46) u111 111),Z1290,Z1290⟩,(R u128 (R u112 Z2500 112) 128),Z3778⟩,⟨⟨(R u4 Z551 4),(R Z6746 u52 52),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1549 u78 78) u96 96),(R u53 (R u51 Z2807 51) 53),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7028 u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u117 Z1909 117),(R u57 (R u51 Z3001 51) 57),Z5557⟩,⟨⟨Z1113,(R Z7298 u77 77),Z1113,Z1113⟩,(R u121 Z2123 121),Z3353,(R (R Z5783 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6358,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1374 91),(R (R Z7812 u46 46) u111 111),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2705,Z3854⟩,⟨⟨(R u68 Z590 68),Z6787,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u91 Z1598 91),Z2859,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R Z913 u66 66),Z7071,(R Z913 u66 66),(R Z913 u66 66)⟩,Z1971,Z3087,(R (R Z5605 u32 32) u96 96)⟩,⟨⟨Z1135,(R (R Z7360 u52 52) u77 77),Z1135,Z1135⟩,(R Z2237 u111 111),Z3471,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6146,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,Z7447,Z1186,Z1186⟩,(R Z2342 u111 111),Z3595⟩,⟨⟨(R u65 Z415 65),Z6610,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1435,(R u117 Z2745 117),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z709,(R Z6874 u46 46),Z709,Z709⟩,Z1802,(R u121 Z2931 121),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z7163 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2025 u111 111),(R Z3183 u46 46),(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z6222 u111 111),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1235,(R Z7520 u52 52),Z1235,Z1235⟩,Z2419,Z3727⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R (R Z6692 u46 46) u111 111),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,Z1507,(R u117 Z2780 117),Z4999⟩,⟨⟨Z736,Z6940,Z736,Z736⟩,(R u68 Z1857 68),(R u57 Z2947 57),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R Z7253 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2059,(R Z3263 u111 111),(R (R Z5708 u42 42) u106 106)⟩⟩,⟨⟨⟨Z322,(R (R Z6286 u52 52) u77 77),Z322,Z322⟩,⟨Z1326,(R (R Z7727 u46 46) u111 111),Z1326,Z1326⟩,(R u121 (R u117 Z2551 117) 121),Z3789⟩,⟨⟨(R u4 Z560 4),(R Z6764 u77 77),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1567,(R u53 (R u51 Z2817 51) 53),Z5025⟩,⟨⟨(R u65 Z849 65),Z7046,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1917 117),(R u57 (R u51 Z3013 51) 57),(R (R Z5587 u32 32) u96 96)⟩,⟨⟨Z1118,(R (R Z7304 u77 77) u111 111),Z1118,Z1118⟩,(R Z2131 u106 106),Z3373,Z5795⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6450,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1385 91),(R (R Z7827 u46 46) u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2716 u115 115),Z3861⟩,⟨⟨(R u14 Z609 14),(R Z6791 u52 52),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u65 Z1689 65),(R u128 Z2894 128),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z7078 u46 46),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z1975,(R u128 Z3096 128),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1160,(R (R Z7379 u46 46) u77 77),Z1160,Z1160⟩,Z2242,Z3498,(R Z6018 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1166,(R (R (R Z7395 u52 52) u77 77) u111 111),Z1166,Z1166⟩,(R u112 Z2274 112),Z3531⟩,⟨⟨(R u68 Z366 68),(R Z6520 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1391 91),(R (R Z7838 u46 46) u52 52),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u53 Z2728 53),Z3875⟩,⟨⟨(R u14 Z657 14),Z6823,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1712,Z2904,(R (R Z5225 u42 42) u106 106)⟩,⟨⟨(R u4 Z973 4),(R Z7103 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1984,(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6162 u52 52),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1211,(R Z7458 u111 111),Z1211,Z1211⟩,(R u112 Z2376 112),Z3647⟩,⟨⟨(R Z436 u77 77),Z6634,(R Z436 u77 77),(R Z436 u77 77)⟩,Z1470,(R u117 Z2751 117),Z4968⟩,⟨⟨Z714,Z6902,Z714,Z714⟩,Z1818,(R u121 Z2936 121),(R (R Z5340 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z7181 u77 77),Z1023,Z1023⟩,Z2030,Z3203,(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R Z6254 u77 77),Z270,Z270⟩,⟨(R u121 Z1271 121),(R Z7593 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u128 (R u112 Z2492 112) 128),Z3738⟩,⟨⟨(R u91 Z531 91),Z6736,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u14 Z1519 14),(R u117 Z2785 117),Z5009⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z6997 u46 46),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,(R u53 Z1874 53),(R u57 Z2955 57),(R (R Z5517 u32 32) u96 96)⟩,⟨⟨Z1098,(R Z7283 u46 46),Z1098,Z1098⟩,(R u112 Z2073 112),(R u128 (R u112 Z3304 112) 128),Z5724⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6326,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1337,(R Z7755 u46 46),Z1337,Z1337⟩,Z2607,Z3826⟩,⟨⟨(R u68 Z574 68),(R Z6774 u77 77),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u91 Z1591 91),(R u53 Z2822 53),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z895,(R Z7058 u77 77),Z895,Z895⟩,Z1959,(R u121 (R u91 Z3041 91) 121),(R (R Z5595 u32 32) u96 96)⟩,⟨⟨Z1123,(R Z7333 u77 77),Z1123,Z1123⟩,Z2207,Z3422,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6092 u111 111),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,(R Z7419 u46 46),Z1176,Z1176⟩,(R Z2292 u106 106),Z3582⟩,⟨⟨(R u68 Z373 68),(R Z6562 u52 52),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1415 u27 27) u32 32),(R u117 Z2737 117),Z3879⟩,⟨⟨(R u14 Z664 14),(R Z6844 u46 46),(R u14 Z664 14),(R u14 Z664 14)⟩,(R (R Z1762 u66 66) u106 106),(R u57 Z2917 57),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z7124 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2004,(R u121 (R u117 Z3142 117) 121),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6200,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1221,(R Z7476 u111 111),Z1221,Z1221⟩,Z2412,Z3684⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z6658 u46 46),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1475,(R u53 Z2756 53),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z718,(R Z6917 u77 77),Z718,Z718⟩,(R u4 Z1831 4),(R u121 Z2940 121),(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R u53 Z1041 53),Z7192,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R Z2051 u48 48),(R Z3232 u64 64),(R (R Z5663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z6266 u77 77),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R u121 Z1279 121),(R Z7641 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u128 (R u112 Z2497 112) 128),Z3757⟩,⟨⟨(R Z541 u67 67),Z6743,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1535,(R u117 Z2789 117),(R (R Z5013 u42 42) u106 106)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z7018 u46 46),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,(R u117 Z1903 117),(R u121 Z2979 121),Z5533⟩,⟨⟨Z1107,(R Z7295 u77 77),Z1107,Z1107⟩,(R u57 Z2095 57),Z3337,(R (R Z5758 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6338 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1370 91),Z7797,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R (R u51 (R Z2635 u49 49) 51) u52 52),Z3830⟩,⟨⟨(R u68 Z586 68),Z6781,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1595,(R u117 Z2847 117),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z905,(R (R Z7065 u77 77) u111 111),Z905,Z905⟩,Z1966,(R u128 Z3083 128),(R (R Z5599 u32 32) u96 96)⟩,⟨⟨Z1127,(R Z7356 u77 77),Z1127,Z1127⟩,Z2230,Z3428,Z5982⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6130,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1180,(R Z7430 u46 46),Z1180,Z1180⟩,(R Z2320 u46 46),Z3589⟩,⟨⟨Z387,(R Z6592 u111 111),Z387,Z387⟩,(R u91 Z1424 91),(R u117 Z2742 117),Z3883⟩,⟨⟨Z706,(R Z6859 u46 46),Z706,Z706⟩,(R u51 Z1782 51),(R u57 Z2928 57),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z7148 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2016,(R Z3180 u64 64),(R (R Z5628 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6214,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1232 u96 96),(R Z7497 u46 46),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2416,Z3696⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z6674 u46 46),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R Z1499 u77 77),(R u53 Z2761 53),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z723,(R (R Z6929 u77 77) u111 111),Z723,Z723⟩,(R u68 Z1851 68),(R u121 Z2944 121),(R (R Z5376 u42 42) u106 106)⟩,⟨⟨(R u117 Z1059 117),(R Z7223 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2056 u48 48),Z3237,(R (R Z5670 u42 42) u106 106)⟩⟩,⟨⟨⟨Z316,(R (R Z6280 u46 46) u77 77),Z316,Z316⟩,⟨Z1317,(R Z7693 u46 46),Z1317,Z1317⟩,(R u112 (R Z2502 u111 111) 112),Z3780⟩,⟨⟨(R u4 Z554 4),Z6749,(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2808 53),(R (R Z5020 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z7031 u46 46) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1911 117),(R u57 Z3002 57),Z5558⟩,⟨⟨Z1114,(R Z7301 u77 77),Z1114,Z1114⟩,(R u121 Z2125 121),Z3355,(R (R Z5784 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6386 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1375 91),(R Z7819 u46 46),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2713 u115 115),Z3858⟩,⟨⟨(R u68 Z592 68),Z6788,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1599,(R (R Z2880 u52 52) u64 64),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R Z914 u66 66),Z7072,(R Z914 u66 66),(R Z914 u66 66)⟩,Z1972,(R u128 Z3089 128),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨Z1152,(R (R Z7366 u46 46) u77 77),Z1152,Z1152⟩,(R Z2238 u111 111),Z3472,Z6010⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6150,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1195,(R Z7449 u46 46),Z1195,Z1195⟩,(R (R Z2344 u77 77) u111 111),Z3596⟩,⟨⟨(R u65 Z421 65),(R Z6614 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1446 u96 96),(R u117 Z2747 117),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z710,(R (R Z6878 u46 46) u111 111),Z710,Z710⟩,(R Z1813 u67 67),(R u121 Z2932 121),(R (R Z5248 u42 42) u106 106)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7167 u46 46) u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2026,(R u128 Z3196 128),(R (R Z5647 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R Z6224 u111 111),Z228,Z228⟩,⟨(R u57 Z1242 57),(R Z7527 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2420,Z3729⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z6694 u46 46) u52 52),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R u14 Z1508 14),(R u117 Z2781 117),Z5000⟩,⟨⟨Z737,(R Z6942 u46 46),Z737,Z737⟩,(R u68 Z1859 68),(R u57 Z2948 57),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R Z7254 u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 Z2061 112),(R u128 (R u112 Z3293 112) 128),(R (R Z5715 u42 42) u106 106)⟩⟩,⟨⟨⟨Z323,Z6302,Z323,Z323⟩,⟨Z1328,(R (R Z7730 u52 52) u111 111),Z1328,Z1328⟩,(R (R Z2582 u49 49) u52 52),Z3801⟩,⟨⟨(R u4 Z561 4),(R Z6767 u77 77),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1568,(R u53 (R u51 Z2818 51) 53),Z5027⟩,⟨⟨Z859,(R Z7049 u46 46),Z859,Z859⟩,Z1924,(R u121 Z3028 121),(R (R (R (R Z5588 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1119,(R (R Z7305 u52 52) u77 77),Z1119,Z1119⟩,Z2189,Z3382,Z5806⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6470,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1386 91),(R Z7833 u46 46),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2717 u115 115),Z3866⟩,⟨⟨Z615,(R Z6802 u46 46),Z615,Z615⟩,(R u65 Z1692 65),(R u128 Z2896 128),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u91 Z948 91),(R Z7079 u111 111),(R u91 Z948 91),(R u91 Z948 91)⟩,Z1976,(R u128 Z3097 128),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨Z1161,(R (R Z7384 u46 46) u77 77),Z1161,Z1161⟩,(R (R Z2264 u42 42) u48 48),Z3503,(R Z6022 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17728 ok17728)
