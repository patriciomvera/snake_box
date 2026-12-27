import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304291885280) (lf 1022413883174158368) (lf 90117)) (node (lf 56628540137507) (lf 819749699107340332) (lf 1153049062854688862) (lf 56628540137507)) (node (lf 17114325175) (lf 138552290541646) (lf 17114325175) (lf 17114325175)) (node (lf 52232909938767) (lf 8265105217603160948794) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1253521) (lf 3260711) (lf 936852083230507068) (lf 1253521)) (node (lf 95119232770189) (lf 102263507779642) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 8043618180232095678508) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 981897975981359182) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3473749) (lf 7674737325460087685134) (lf 1204243)) (node (lf 1482805) (lf 1144031962157006934) (lf 1482805) (lf 1482805)) (node (lf 122609573945547) (lf 9371783757939645825076) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 1008926171352268890) (lf 1859787) (lf 1859787))) (node (node (lf 14698111123) (lf 3375485) (lf 1153035864822644772) (lf 14698111123)) (node (lf 8120639543) (lf 125355869110316) (lf 8120639543) (lf 8120639543)) (node (lf 5839151175) (lf 7896125297933001785398) (lf 5839151175) (lf 5839151175)) (node (lf 16443547829) (lf 1022431474018287628) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1138823) (lf 3260681) (lf 846766896543399972) (lf 1138823)) (node (lf 3825541159) (lf 94567060668460) (lf 3825541159) (lf 3825541159)) (node (lf 1441184869865881632) (lf 14362280022) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 140202699579599) (lf 9371954898024021098554) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403029131) (lf 3178809) (lf 140754334236734) (lf 10403029131)) (node (lf 11879669927) (lf 1026932874152804428) (lf 11879669927) (lf 11879669927)) (node (lf 15638077641) (lf 963864884029325356) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 117655261069396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3162463) (lf 1153025968144105492) (lf 14161240211)) (node (lf 134702859493557) (lf 123154228707424) (lf 134702859493557) (lf 134702859493557)) (node (lf 8781650092566125265038) (lf 1008905279020630068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 1026943867859796064) (lf 15906676941) (lf 15906676941))) (node (node (lf 12684894357) (lf 11543814188) (lf 1153025970023153712) (lf 12684894357)) (node (lf 34638710399003) (lf 12080513076) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 8043744286519220420662) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 140752723230734) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3227925) (lf 1022431475763118118) (lf 1155205)) (node (lf 15637815465) (lf 98964972896308) (lf 15637815465) (lf 15637815465)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 112158239785036) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11610988683) (lf 3547567) (lf 140754334498910) (lf 11610988683)) (node (lf 1071961176731336846) (lf 1008919575289135182) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14698504331) (lf 981879284283686956) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 126451891093588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782161559) (lf 3408231) (lf 1153018271965249562) (lf 118209782161559)) (node (lf 65425170178103) (lf 125353386246244) (lf 65425170178103) (lf 65425170178103)) (node (lf 101553901350691461298454544) (lf 981883682867068980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2089199) (lf 125352379547748) (lf 2089199) (lf 2089199))) (node (node (lf 1335331) (lf 13825515598) (lf 1153029269094957112) (lf 1335331)) (node (lf 9224227823600260169882) (lf 139650191573046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967241) (lf 9371954895824997842998) (lf 8120967241) (lf 8120967241)) (node (lf 208915598884972) (lf 1044959918052671508) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 598023) (lf 3211553) (lf 1022420481854636088) (lf 598023)) (node (lf 12550758539) (lf 100064618741814) (lf 12550758539) (lf 12550758539)) (node (lf 56630687948871) (lf 7600869300864496861228) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930430971941) (lf 1035940072535146572) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214731789) (lf 3440973) (lf 1153043559793541132) (lf 2214731789)) (node (lf 3557187619) (lf 8053751815) (lf 3557187619) (lf 3557187619)) (node (lf 114912724033677) (lf 7600878312461798129716) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 1008923971792142422) (lf 909411) (lf 909411))) (node (node (lf 270361) (lf 3482023) (lf 7674701306558673305632) (lf 270361)) (node (lf 105015642841239) (lf 138547391594616) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107619411) (lf 9298194940028278063156) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 127558583541864) (lf 2023669) (lf 2023669))) (node (node (lf 55528894341157) (lf 15436128358) (lf 1153035866567475262) (lf 55528894341157)) (node (lf 12685107373) (lf 119860458373196) (lf 12685107373) (lf 12685107373)) (node (lf 15101288653) (lf 8412634134196832010298) (lf 15101288653) (lf 15101288653)) (node (lf 14093884496544365527102) (lf 140752723296278) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 1022420480244023328) (lf 286727)) (node (lf 10847144912192706764806) (lf 927836090298646572) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228358177) (lf 15033172052) (lf 4228358177) (lf 4228358177)) (node (lf 12913153249393756520526) (lf 963872582892437562) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1646745) (lf 3375405) (lf 1044938474623098940) (lf 1646745)) (node (lf 103915728511117) (lf 1135009369000722437) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 9297996777246626889772) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127207) (lf 1008919574282502222) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812127763) (lf 3178841) (lf 8560226076996030562318) (lf 1812127763)) (node (lf 33538930286613) (lf 119855828041818) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609573945487) (lf 8265060178308352278580) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 1026940569324912730) (lf 1941613) (lf 1941613))) (node (node (lf 981886983751221386) (lf 3473789) (lf 1153029267886997542) (lf 981886983751221386)) (node (lf 66524279119913) (lf 138550008840236) (lf 66524279119913) (lf 66524279119913)) (node (lf 6376054807) (lf 918834387595395126) (lf 6376054807) (lf 6376054807)) (node (lf 8121147495) (lf 140754333827084) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1022425978070679588) (lf 1204363)) (node (lf 7046766629) (lf 1144008872412823596) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479630) (lf 9298185936127558189114) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 11476787339) (lf 3391803) (lf 1044959921273897028) (lf 11476787339)) (node (lf 11879637135) (lf 112159112429644) (lf 11879637135) (lf 11879637135)) (node (lf 6107537483) (lf 94565516869676) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 1035947767908483156) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3342687) (lf 1153012774138593302) (lf 46732801155093)) (node (lf 134702859460773) (lf 1135030259721961479) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843434573) (lf 98964100251700) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 1035951067114553440) (lf 15906480301) (lf 15906480301))) (node (node (lf 1548449) (lf 12080685108) (lf 1153035865627951152) (lf 1548449)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108003719927611542) (lf 963870383332311094) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295481) (lf 1022405086275698708) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1105927) (lf 3162391) (lf 140754334040102) (lf 1105927)) (node (lf 3959791659) (lf 1144013270325116980) (lf 3959791659) (lf 3959791659)) (node (lf 97926681115941660810297348) (lf 15435956326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 9298122895628379537484) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1171471) (lf 3195205) (lf 6789122472035066576908) (lf 1171471)) (node (lf 3288702993) (lf 1144027563506122759) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 8486511174787770613804) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659657) (lf 138546787516500) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7896026202252887867526) (lf 3211625) (lf 1153043560733065242) (lf 7896026202252887867526)) (node (lf 65425170161703) (lf 126452763590758) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085573265) (lf 8486511179185817124916) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 1144039658134372452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2886000675) (lf 688135) (lf 1153043562746331192) (lf 2886000675)) (node (lf 8389107771) (lf 117660227125306) (lf 8389107771) (lf 8389107771)) (node (lf 12691900407449786056728) (lf 1035927977370370102) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1711436586065690684) (lf 1022405086409916438) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 598033) (lf 3359011) (lf 1022425979412856888) (lf 598033)) (node (lf 24741897609229) (lf 1135007170716205110) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768226848774) (lf 9297969755648862617644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134550210374361710628) (lf 1144026463994773580) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5436088337) (lf 3359055) (lf 1153003977508569102) (lf 5436088337)) (node (lf 3959840803) (lf 139646433132549) (lf 3959840803) (lf 3959840803)) (node (lf 15906480325) (lf 819754095744565300) (lf 15906480325) (lf 15906480325)) (node (lf 811083) (lf 1026938370838528086) (lf 811083) (lf 811083))) (node (node (lf 12416393367) (lf 3424627) (lf 8191291205416773091360) (lf 12416393367)) (node (lf 135801968320663) (lf 1144052852743716988) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134467) (lf 1144013269855305780) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 1022401787203895308) (lf 2007219) (lf 2007219))) (node (node (lf 99517413499043) (lf 983045) (lf 1153030369411907652) (lf 99517413499043)) (node (lf 139100905971885) (lf 13691125836) (lf 139100905971885) (lf 139100905971885)) (node (lf 2072795) (lf 8043708259921224646714) (lf 2072795) (lf 2072795)) (node (lf 141304358953151) (lf 1022408385213284378) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 548875) (lf 3293443) (lf 1022431475360464928) (lf 548875)) (node (lf 12282290339) (lf 1008900880973791237) (lf 12282290339) (lf 12282290339)) (node (lf 4094107697) (lf 983124) (lf 4094107697) (lf 4094107697)) (node (lf 123710025195727) (lf 8412697184591615311930) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1006739467) (lf 3309873) (lf 140750105829436) (lf 1006739467)) (node (lf 130304812884133) (lf 1144016568860000314) (lf 130304812884133) (lf 130304812884133)) (node (lf 663625) (lf 7896125292435443646508) (lf 663625) (lf 663625)) (node (lf 108203214782563297027211302) (lf 1035941172046774350) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 3293529) (lf 1153049057485979662) (lf 10134659219)) (node (lf 11363464596172608782356) (lf 119855828107354) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609439694991) (lf 8043708256622689763380) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194605) (lf 1035947768579670106) (lf 7584194605) (lf 7584194605))) (node (node (lf 1319067) (lf 3383707) (lf 1153043561538371622) (lf 1319067)) (node (lf 101717107974313) (lf 112162266251316) (lf 101717107974313) (lf 101717107974313)) (node (lf 65427317907527) (lf 8412643139197063512118) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800663) (lf 1022407284896333838) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3326221) (lf 140752723410980) (lf 1597587)) (node (lf 11342766245) (lf 927840488210939956) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 138553095848026) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1144016568390123578) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 1044959921408114758) (lf 7453250302387237781643)) (node (lf 16040468623) (lf 1135019265209892940) (lf 16040468623) (lf 16040468623)) (node (lf 13893214411) (lf 8043744281021662281772) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 1135030259721961556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981059645284720644) (lf 3514795) (lf 1153025968278323222) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 1144037459110920199) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434513) (lf 8265105214304626065460) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 123153356292192) (lf 7584211023) (lf 7584211023))) (node (node (lf 1548429) (lf 12214902838) (lf 7231970454783723536440) (lf 1548429)) (node (lf 94905178115550791936065562) (lf 117659958689846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120885333) (lf 8265123229802647207990) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 1022418280415428628) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3293463) (lf 1022421580829409328) (lf 581639)) (node (lf 1417387) (lf 918834388467810358) (lf 1417387) (lf 1417387)) (node (lf 125907840344261) (lf 983152) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1008918474234003532) (lf 843875) (lf 843875))) (node (node (lf 13892722831) (lf 3342661) (lf 6936804511016068513804) (lf 13892722831)) (node (lf 7583703057) (lf 123154362794068) (lf 7583703057) (lf 7583703057)) (node (lf 12249124497688531386380) (lf 9371972904725949218860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1049465172316979368) (lf 8265123247394833252438) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677910037) (lf 3359083) (lf 1153018272367902752) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 1135033558995271782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322190992) (lf 9371954894725486215220) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 1135033558257041510) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11208532131) (lf 14362402902) (lf 1153029269363392572) (lf 11208532131)) (node (lf 4094074925) (lf 126456320278586) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002698) (lf 1135007169977909302) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249050813) (lf 1022418280549646358) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1187975) (lf 3195173) (lf 140752723574840) (lf 1187975)) (node (lf 33538124849165) (lf 918836587491065914) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486173379) (lf 8043600165833586163756) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644005) (lf 1008919572671791182) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456911) (lf 3178833) (lf 7674593210272011567118) (lf 11879456911)) (node (lf 12148170915) (lf 1008923973335646294) (lf 12148170915) (lf 12148170915)) (node (lf 52232238784583) (lf 7527109350565335220276) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 9371981935014948159574) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269787) (lf 3375481) (lf 1153049058693939232) (lf 1269787)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 981902380672499858) (lf 837769591886659638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 1022413881831981068) (lf 2056419) (lf 2056419))) (node (node (lf 125906229502117) (lf 16912449541) (lf 8560226107782356140102) (lf 125906229502117)) (node (lf 1564735) (lf 13825114190) (lf 1564735) (lf 1564735)) (node (lf 138553499271372) (lf 927843785873408058) (lf 138553499271372) (lf 138553499271372)) (node (lf 140203773386943) (lf 1022420479841370138) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 140754333990944) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 94566926385196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441185969646010416) (lf 123159664394326) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202833862863) (lf 8412724206189379584058) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 2885804043) (lf 3522869) (lf 1022431477373730878) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 963882479503720524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 918828889500385324) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 9372081009808703979598) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3440987) (lf 6936804515414115024916) (lf 10403111059)) (node (lf 101716973740197) (lf 1026943867054456837) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125297862) (lf 927840487338524724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 1144034160576168026) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684845197) (lf 3506559) (lf 1153022671488221232) (lf 12684845197)) (node (lf 833265998702641304) (lf 119858847760436) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122609976631447) (lf 1026920777310175286) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 1022421578547707918) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 106501) (lf 3260687) (lf 1022420480646676518) (lf 106501)) (node (lf 11879653541) (lf 981883683739484212) (lf 11879653541) (lf 11879653541)) (node (lf 46734412128323) (lf 15033303136) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821471) (lf 8486430127586663841868) (lf 17248821471) (lf 17248821471))) (node (node (lf 9887797105876965343236) (lf 3408193) (lf 140751447810128) (lf 9887797105876965343236)) (node (lf 855780697633505422) (lf 1144026464598868044) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893198019) (lf 9371909854331165917228) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 125352379449428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1237015) (lf 3457381) (lf 1153035863883120662) (lf 1237015)) (node (lf 9002857885867424645268) (lf 125353251962980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 8265123228703135580212) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 1035953266137808996) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509830161) (lf 12483338298) (lf 8560136028093227171896) (lf 6509830161)) (node (lf 9224227824150620029098) (lf 126456051843126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120967253) (lf 8412724203990356328502) (lf 8120967253) (lf 8120967253)) (node (lf 2089211) (lf 1022424877485293588) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3244315) (lf 1044959919931719728) (lf 1630343)) (node (lf 1400995) (lf 1008906381149601846) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 17046683768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 8486529206778466173004) (lf 1892579) (lf 1892579))) (node (node (lf 1140973581) (lf 3293511) (lf 1153025967607234572) (lf 1140973581)) (node (lf 97318323159184) (lf 126452763508820) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027432139) (lf 1144008871808794668) (lf 14027432139) (lf 14027432139)) (node (lf 909421) (lf 981902374564741206) (lf 909421) (lf 909421))) (node (node (lf 2214797333) (lf 3375473) (lf 8191183119025716002848) (lf 2214797333)) (node (lf 105015777091735) (lf 138547525812336) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 9298185932829023305780) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 1144052852273938544) (lf 811091) (lf 811091))) (node (node (lf 1351717) (lf 14630838362) (lf 1153035866433257532) (lf 1351717)) (node (lf 11658900734477227950124) (lf 139650460008506) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 104576584825607806998102042) (lf 7600977394952135344186) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826438225983) (lf 1022424877619511318) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1187973) (lf 3326245) (lf 1022421581634715708) (lf 1187973)) (node (lf 97318390292645) (lf 1008908577555300357) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 9371765739143089799212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 963883578008715342) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3342673) (lf 1153022669206519822) (lf 14026940557)) (node (lf 12282388627) (lf 117656804786262) (lf 12282388627) (lf 12282388627)) (node (lf 52232104501263) (lf 8264979113515059462196) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 9372081014206750490710) (lf 1941675) (lf 1941675))) (node (node (lf 1270064574753816586) (lf 3473785) (lf 7231952429390097743908) (lf 1270064574753816586)) (node (lf 3825655861) (lf 11543412780) (lf 3825655861) (lf 3825655861)) (node (lf 5704818709) (lf 837769594302578742) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 1022420478901846028) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113556504708) (lf 17046741118) (lf 1153049061244076102) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 125358150811726) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 102262635135034) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099197104318) (lf 1044959918455324698) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 286725) (lf 141304291885280) (lf 828750299010629664) (lf 286725)) (node (lf 10846928731713944436742) (lf 819749699241558060) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 139650796044470) (lf 139651802185806) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451415) (lf 8412679170193105797178) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1384593) (lf 3309863) (lf 1022431477239513148) (lf 1384593)) (node (lf 103915728511141) (lf 102263641997370) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 8264979109117012951084) (lf 4899528773) (lf 4899528773)) (node (lf 65428391796839) (lf 981897976518230094) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1543675923) (lf 3490133) (lf 8560181040999756775438) (lf 1543675923)) (node (lf 31339638579237) (lf 1008926172224684122) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300559) (lf 7600977391653600460852) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 9298167939321234718810) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 3391869) (lf 1153043561404153892) (lf 12550627467)) (node (lf 66524279136297) (lf 126455380754476) (lf 66524279136297) (lf 66524279136297)) (node (lf 5839151127) (lf 8043699250522946633782) (lf 5839151127) (lf 5839151127)) (node (lf 138554908639412) (lf 1022439170599796748) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1204359) (lf 3293449) (lf 1022420480512458788) (lf 1204359)) (node (lf 7046766631) (lf 1135001672419213317) (lf 7046766631) (lf 7046766631)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 8486529196882861523002) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 11476770955) (lf 3277113) (lf 1022425980218163268) (lf 11476770955)) (node (lf 12819243179) (lf 1026932871938015239) (lf 12819243179) (lf 12819243179)) (node (lf 1044949476249747652) (lf 981879282807242796) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870067985174806694) (lf 117655797940308) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3244383) (lf 1153043560330412052) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 123154362925152) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092016033906830) (lf 1026919677798547508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 1026943868396666976) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319061) (lf 11543085063) (lf 1153029268558086192) (lf 1319061)) (node (lf 33539064487963) (lf 12080578612) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568553951430) (lf 8265105215404137693238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 140754333843470) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1022439172344627238) (lf 1220741)) (node (lf 15637881001) (lf 98964972961844) (lf 15637881001) (lf 15637881001)) (node (lf 55531042086981) (lf 15301804132) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821457) (lf 1144026463994544204) (lf 17248821457) (lf 17248821457))) (node (node (lf 11611021453) (lf 3359043) (lf 140753059471464) (lf 11611021453)) (node (lf 1071961176328683662) (lf 1035941173053407310) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8043708269824413548682) (lf 981879284820557868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 1135033558256894036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782145171) (lf 3424615) (lf 1153022670011826202) (lf 118209782145171)) (node (lf 31339772698647) (lf 1135032458745249797) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461164236816) (lf 9298140896832749518900) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958095) (lf 1135032458745348196) (lf 1958095) (lf 1958095))) (node (node (lf 2617548835) (lf 13825531982) (lf 1153030368606601272) (lf 2617548835)) (node (lf 1548349) (lf 112162668904506) (lf 1548349) (lf 1548349)) (node (lf 8120967193) (lf 8486529194683838267446) (lf 8120967193) (lf 8120967193)) (node (lf 1711436586065690684) (lf 140752723279892) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 139269) (lf 3244321) (lf 846777893270290488) (lf 139269)) (node (lf 1417261) (lf 100064484589622) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 810742496564248620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 9371981929517390020684) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3457357) (lf 1153002877996924942) (lf 3288473613)) (node (lf 3557187603) (lf 9060679764) (lf 3557187603) (lf 3557187603)) (node (lf 15906513101) (lf 819754093865517108) (lf 15906513101) (lf 15906513101)) (node (lf 1007727) (lf 1008923972329013334) (lf 1007727) (lf 1007727))) (node (node (lf 466969) (lf 3506545) (lf 1153025968949411872) (lf 466969)) (node (lf 100617327796375) (lf 138547525812344) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107586627) (lf 9371981916323250487348) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 1022395190134030348) (lf 2056437) (lf 2056437))) (node (node (lf 88253503491431971867082756) (lf 15436144742) (lf 1153043563148984382) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 123158993305676) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386011) (lf 8486421110491804434490) (lf 16980386011) (lf 16980386011)) (node (lf 115457101795695841518534718) (lf 140754333909014) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 1022421579755667488) (lf 548871)) (node (lf 10847144912192639614982) (lf 94563637493765) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228325425) (lf 15301640276) (lf 4228325425) (lf 4228325425)) (node (lf 12913288357932669026390) (lf 9298122885732774887482) (lf 12913288357932669026390) (lf 12913288357932669026390))) (node (node (lf 1646761) (lf 3440941) (lf 1044959920737026108) (lf 1646761)) (node (lf 130304812916909) (lf 1135009369000722439) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416069) (lf 9371783753541599313964) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 9298167932724164952142) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570224147) (lf 3211609) (lf 1153035863346249742) (lf 5570224147)) (node (lf 31339638464533) (lf 119854821228549) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 918833287546896436) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 1026940569861783642) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797013) (lf 3506557) (lf 1153030367398641702) (lf 10805797013)) (node (lf 8120639529) (lf 139649520484396) (lf 8120639529) (lf 8120639529)) (node (lf 5839052823) (lf 7896134305132256542774) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 1022398488803180558) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335435) (lf 3244301) (lf 1022431475628900388) (lf 1335435)) (node (lf 3825606697) (lf 819754097153851444) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 9371972912422530613306) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3440955) (lf 140752723673156) (lf 13624270987)) (node (lf 16040468647) (lf 112159246647372) (lf 16040468647) (lf 16040468647)) (node (lf 6107553867) (lf 94566053740588) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 1135026961187029076) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 3408225) (lf 1153018271696814102) (lf 10182836929063844724740)) (node (lf 134702859460757) (lf 1135030260460388448) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535523155985) (lf 1135006070466052148) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1035951067651424352) (lf 1957999) (lf 1957999))) (node (node (lf 12684796045) (lf 12080021511) (lf 1153043562209460272) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 112162400469046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568553853078) (lf 963870383869182006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 1022407285298987028) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 122887) (lf 3211543) (lf 1022418282294476848) (lf 122887)) (node (lf 3959775267) (lf 1144013270459334708) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115943860034904068) (lf 15436021862) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564843680) (lf 981896876469731404) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1215980696489771014) (lf 3227973) (lf 1153009474932572172) (lf 1215980696489771014)) (node (lf 7583703085) (lf 1144027564110495822) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162573) (lf 1008900882047959084) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608659625) (lf 139646433362004) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 963870386017198214) (lf 3260777) (lf 1153012774809681952) (lf 963870386017198214)) (node (lf 93694038668630720082395158) (lf 126452897808486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322191048) (lf 1008905280094470196) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992432) (lf 9372081021903331885156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422871587) (lf 1106004) (lf 1153049060304551992) (lf 3422871587)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691900407449651839000) (lf 1035927977907241014) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 208915598770236) (lf 1022407285433204758) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 335897) (lf 3424547) (lf 1022431476971077688) (lf 335897)) (node (lf 33538393350181) (lf 1144014369836744758) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211393167559) (lf 9371756731943835041836) (lf 118211393167559) (lf 118211393167559)) (node (lf 13134568224772871192612) (lf 1144026463994839116) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5436219409) (lf 3408207) (lf 1153006176531857422) (lf 5436219409)) (node (lf 3959840787) (lf 139646903238740) (lf 3959840787) (lf 3959840787)) (node (lf 13758931085) (lf 819754096281436212) (lf 13758931085) (lf 13758931085)) (node (lf 811051) (lf 9298185951520720978006) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3473779) (lf 8560226086891635212320) (lf 10805780629)) (node (lf 7010591510958326464662) (lf 1144052852273938439) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1022405085738827788) (lf 2023651) (lf 2023651))) (node (node (lf 125905692565667) (lf 1089656) (lf 1153035866970128452) (lf 125905692565667)) (node (lf 16980091061) (lf 13691191372) (lf 16980091061) (lf 16980091061)) (node (lf 1843405) (lf 8265069188806141919290) (lf 1843405) (lf 1843405)) (node (lf 141304358887647) (lf 1022413882771505178) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 1022439171941974048) (lf 286739)) (node (lf 15503515811) (lf 1008900880973791239) (lf 15503515811) (lf 15503515811)) (node (lf 4094107681) (lf 16912449620) (lf 4094107681) (lf 4094107681)) (node (lf 140202833862875) (lf 8486484160886587736122) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1812045835) (lf 3375413) (lf 140754334220348) (lf 1812045835)) (node (lf 130303739076749) (lf 1144016568389681159) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 8043699245025388494892) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 113257751642190) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094675) (lf 3342681) (lf 6936714443421567451156) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 1135026961187028997) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 131406606491847) (lf 8265069185507607035956) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501029) (lf 1035947769116541018) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094669) (lf 3408255) (lf 6936804530807277813808) (lf 10403094669)) (node (lf 101717107974297) (lf 113261777895476) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641372183) (lf 927841586850152502) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 1022413881966198798) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3162383) (lf 1022413883576811558) (lf 1597603)) (node (lf 11879653543) (lf 98964972666932) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 139652607492186) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 1144016568390189114) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3309885) (lf 140752723689542) (lf 1155085)) (node (lf 12819193999) (lf 1135019265344110668) (lf 12819193999) (lf 12819193999)) (node (lf 13758980291) (lf 8265105209906579554348) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 1144037459110920276) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12147925139) (lf 3375461) (lf 7674737329858134196246) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 1144037459715145824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 8412679166894570913844) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 1135030259722092640) (lf 8523735143) (lf 8523735143))) (node (node (lf 846764701211852940) (lf 12214255623) (lf 7305757431078695960632) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 119858981978166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510272585) (lf 8412697182392592056374) (lf 6510272585) (lf 6510272585)) (node (lf 1007707) (lf 846758100450377748) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3326231) (lf 1022424879364341808) (lf 1171591)) (node (lf 11611234467) (lf 927841587856785462) (lf 11611234467) (lf 11611234467)) (node (lf 918844288368394372) (lf 16912449648) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 1008918474770874444) (lf 811075) (lf 811075))) (node (node (lf 13892706443) (lf 3162439) (lf 7231952416195958210572) (lf 13892706443)) (node (lf 11216124826914660876304) (lf 125353251864660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12249124496039062568972) (lf 9298194935630231552044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1049465172316979368) (lf 8412697199984778100822) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214797335) (lf 3391851) (lf 6936804522011184791584) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 1144040758115811430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229322158224) (lf 8486529193584326639668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 1144040757646000230) (lf 974947) (lf 974947))) (node (node (lf 12013838499) (lf 14630469637) (lf 1153030368875036732) (lf 12013838499)) (node (lf 8389107765) (lf 12483166266) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844703002650) (lf 1144014369366868022) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345131196) (lf 846759199962005526) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1253511) (lf 3227941) (lf 140749837393976) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 102263507550266) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023044291) (lf 8264961094718503436332) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 113257214541902) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940559) (lf 3211601) (lf 1153012773601722382) (lf 14026940559)) (node (lf 12148170899) (lf 1026938369496236039) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 7600896326860307644468) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 117655798153302) (lf 1958125) (lf 1958125))) (node (node (lf 50031738707987) (lf 3408249) (lf 6936768495413189017636) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 102266124582956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933445) (lf 8043618185729653817398) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 828739303894351884) (lf 2056371) (lf 2056371))) (node (node (lf 6641602578041397330052) (lf 16912523388) (lf 1153035867104346182) (lf 6641602578041397330052)) (node (lf 4228341815) (lf 117661569302606) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 963872580610719802) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1022424877887946778) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1022408385884373028) (lf 1138821)) (node (lf 1384489) (lf 94565516541959) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010400) (lf 125358687682646) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 122610245099727) (lf 8486511182484352008250) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2885902347) (lf 3359031) (lf 1044959920871243838) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 981896878013235276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 918828890037256236) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1008923970718318676) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 3473755) (lf 7231952420594004721684) (lf 12013723795)) (node (lf 99517816152213) (lf 1026943867054456839) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191291231262545068174) (lf 9298086853637220974644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 1144034160576233562) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269901) (lf 3539327) (lf 7674692308155511570480) (lf 1269901)) (node (lf 101717040758936) (lf 123157382692916) (lf 101717040758936) (lf 101717040758936)) (node (lf 118211661586583) (lf 1035927976699134006) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 1022424877082640398) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 172037) (lf 3326223) (lf 1022421580158320678) (lf 172037)) (node (lf 12416524453) (lf 1026919680013271092) (lf 12416524453) (lf 12416524453)) (node (lf 55530505150531) (lf 15033368672) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321377) (lf 927853681478058060) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017446539126980612) (lf 3440961) (lf 140752723771472) (lf 81000834017446539126980612)) (node (lf 1071961176731369638) (lf 113258758045774) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698537163) (lf 8265123224305089069100) (lf 14698537163) (lf 14698537163)) (node (lf 62129454227497) (lf 1135032458745249876) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256632912558071889926) (lf 3506533) (lf 8560289131788860375062) (lf 10256632912558071889926)) (node (lf 1499191) (lf 125353386180708) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 8412697181293080428596) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 1035953266674679908) (lf 16040911055) (lf 16040911055))) (node (node (lf 1297089471455625232) (lf 12482723847) (lf 1153024871048380472) (lf 1297089471455625232)) (node (lf 9224227824150620029082) (lf 12214730806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510256153) (lf 1008906379606097974) (lf 6510256153) (lf 6510256153)) (node (lf 2056411) (lf 1022425976996937748) (lf 2056411) (lf 2056411)))) (node (node (node (lf 139271) (lf 3277083) (lf 140752723509296) (lf 139271)) (node (lf 1532075) (lf 1026920779524898870) (lf 1532075) (lf 1532075)) (node (lf 1026932878649892996) (lf 139654889193596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1026932872743518284) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3342663) (lf 1153030365653811212) (lf 2214731791)) (node (lf 1466419) (lf 126452897726548) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 9372080991117006307372) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 9298140915524447191126) (lf 893027) (lf 893027))) (node (node (lf 3825410069) (lf 3408241) (lf 1153022670414479392) (lf 3825410069)) (node (lf 101717107859607) (lf 139646433361925) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 9371972909123995729972) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 1144052852273938552) (lf 811059) (lf 811059))) (node (node (lf 55528894275619) (lf 15033475168) (lf 1153043563014766652) (lf 55528894275619)) (node (lf 103916399665325) (lf 113263388508236) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967070931) (lf 7896125300132025040954) (lf 14967070931) (lf 14967070931)) (node (lf 14093884496544902529118) (lf 1022425977131155478) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253509) (lf 3162407) (lf 882808887701962812) (lf 1253509)) (node (lf 103915728511147) (lf 1008908580038639674) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 7527109346167288709164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 9298122896727891165262) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879587985) (lf 3375445) (lf 1153024868229808142) (lf 11879587985)) (node (lf 12550824099) (lf 117656804851798) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465414) (lf 8412553066105004310580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 8412724223781565628506) (lf 1958115) (lf 1958115))) (node (node (lf 1270064576834265106) (lf 3506553) (lf 1153022670682914852) (lf 1270064576834265106)) (node (lf 66524279136309) (lf 117659287601196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531270608053633044) (lf 9371783759039157452854) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056518695862450) (lf 1022421578413490188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526040113757855876) (lf 17046683655) (lf 8560289163674697580624) (lf 8412526040113757855876)) (node (lf 12819325111) (lf 126457662455886) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001999) (lf 1135009369000935482) (lf 53332690001999) (lf 53332690001999)) (node (lf 9408965512754617893054) (lf 140754333941786) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 17249059040) (lf 1022418281220735008) (lf 90119)) (node (lf 10847144904496058220550) (lf 837764097616855084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4228358201) (lf 14362001492) (lf 4228358201) (lf 4228358201)) (node (lf 69825364451407) (lf 8486466146488078221370) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1646737) (lf 3326247) (lf 999902478013808700) (lf 1646737)) (node (lf 97318390243469) (lf 102263507845178) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 8486340038001930223660) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616103) (lf 8412724217184495861838) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3539285) (lf 1153030365788028942) (lf 1812111379)) (node (lf 29140480991253) (lf 1008926172358901850) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609573945543) (lf 918833285667848244) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 9371954915616207143002) (lf 1663147) (lf 1663147))) (node (node (lf 14698111115) (lf 3416479) (lf 1153024869840420902) (lf 14698111115)) (node (lf 3825639449) (lf 11543642156) (lf 3825639449) (lf 3825639449)) (node (lf 6376054855) (lf 8265060179407863906358) (lf 6376054855) (lf 6376054855)) (node (lf 2023543) (lf 1044959917515800588) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3326217) (lf 1022421580024102948) (lf 1335431)) (node (lf 3288670245) (lf 1135001673158066220) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 1026922977138868282) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 13624254603) (lf 3326265) (lf 1022431477776384068) (lf 13624254603)) (node (lf 11879669903) (lf 1035940073407561804) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 1008900880974118956) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1135024762163740756) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3277151) (lf 1153009475603660822) (lf 1220629)) (node (lf 134702591025317) (lf 1135030259721961477) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 1035926877187506228) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 9298185957018279116896) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684894349) (lf 11543830572) (lf 1153030368069730352) (lf 12684894349)) (node (lf 33539064422427) (lf 138550545711156) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917328870719638) (lf 8412679167994082541622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 1022399588717477908) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1351813) (lf 3293461) (lf 1044959919260631078) (lf 1351813)) (node (lf 1400875) (lf 98964099989511) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 138553766936676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 8043744298613848326220) (lf 15101206689) (lf 15101206689))) (node (node (lf 13758734477) (lf 3490115) (lf 1152999579327774732) (lf 13758734477)) (node (lf 1450033) (lf 113258758340686) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9298140892434703007788) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 1144040757645852756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 819738705199775878) (lf 3457383) (lf 1153024869035114522) (lf 819738705199775878)) (node (lf 65424767508519) (lf 1144039658604183652) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573325) (lf 9371927873127721943092) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 1144039658134306916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885984291) (lf 688133) (lf 8191291218610912624696) (lf 2885984291)) (node (lf 4094124085) (lf 113262180548666) (lf 4094124085) (lf 4094124085)) (node (lf 12691792315561036808216) (lf 1026920778652483638) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 208915598884924) (lf 140754333892628) (lf 208915598884924) (lf 208915598884924)))) (node (node (node (lf 204817) (lf 3277089) (lf 1022421581366280248) (lf 204817)) (node (lf 26941055131685) (lf 100063611633671) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 8264952087519248678956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422340206660) (lf 112158240014412) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 5435957261) (lf 3490125) (lf 7305586271203111387150) (lf 5435957261)) (node (lf 3959873587) (lf 138547391594580) (lf 3959873587) (lf 3959873587)) (node (lf 14027432077) (lf 8043600170231632674868) (lf 14027432077) (lf 14027432077)) (node (lf 909387) (lf 9298167937122211463254) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3359091) (lf 1153029267484344352) (lf 10268893333)) (node (lf 105015642742935) (lf 139646903238776) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586579) (lf 98964100481076) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 1022398488668962828) (lf 2007267) (lf 2007267))) (node (node (lf 88255274378863047984037892) (lf 1089648) (lf 7674737355146901635140) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 125358016593996) (lf 16980091067) (lf 16980091067)) (node (lf 1843419) (lf 918836586618650682) (lf 1843419) (lf 1843419)) (node (lf 141304358953199) (lf 1022405086678351898) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 1022424878290599968) (lf 155659)) (node (lf 12282306727) (lf 94566926155820) (lf 12282306727) (lf 12282306727)) (node (lf 4228325409) (lf 15435874388) (lf 4228325409) (lf 4228325409)) (node (lf 12913288357932668993614) (lf 9371909862027747311674) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 7379454317793767374980) (lf 3457325) (lf 140750105632828) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1135009369739460666) (lf 130304007577741) (lf 130304007577741)) (node (lf 598085) (lf 7600977387255553949740) (lf 598085) (lf 598085)) (node (lf 108203214782563847118798918) (lf 9371954909019137376334) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422773267) (lf 3227993) (lf 8560289127390813863950) (lf 3422773267)) (node (lf 33538661720085) (lf 119855693889626) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439695047) (lf 9298077846437966217268) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389533805) (lf 9298185953719744233562) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805797005) (lf 3539325) (lf 8191291208715307974694) (lf 10805797005)) (node (lf 8120639513) (lf 100067638165556) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470535) (lf 8043708257722201391158) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 1022401787338113038) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3260685) (lf 1022439172210409508) (lf 1597579)) (node (lf 7046832169) (lf 837768495663366196) (lf 7046832169) (lf 7046832169)) (node (lf 14161584323) (lf 14630649946) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 9371981919621785370682) (lf 6510338129) (lf 6510338129))) (node (node (lf 11476885643) (lf 3473723) (lf 1022431477910601798) (lf 11476885643)) (node (lf 12819243151) (lf 112159112495180) (lf 12819243151) (lf 12819243151)) (node (lf 5302214667) (lf 1135001672419541036) (lf 5302214667) (lf 5302214667)) (node (lf 57731273498665) (lf 1035951066443415636) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981044251920580612) (lf 3473761) (lf 1153022669743390742) (lf 10182981044251920580612)) (node (lf 134702322458773) (lf 1144037459110920197) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192783) (lf 1144013269855010868) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 9298194964217533874272) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220749) (lf 12080701492) (lf 1153049059767681072) (lf 1220749)) (node (lf 94905178124558541550665754) (lf 113261912113206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 9298122883533751631926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264484920) (lf 1022408384810631188) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 188423) (lf 3227927) (lf 846773493613166640) (lf 188423)) (node (lf 3959775243) (lf 837769595174993974) (lf 3959775243) (lf 3959775243)) (node (lf 125907571876035) (lf 138553901154406) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 981896877006602316) (lf 1859683) (lf 1859683))) (node (node (lf 9961593089371192508422) (lf 3260741) (lf 1153011673955860492) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 117656804573268) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 139646433427540) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870385950048390) (lf 3309929) (lf 6936768493214165762080) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 126452897874022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 1008905280631341108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510795824) (lf 1135033558256975974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422904355) (lf 14362386518) (lf 7674701321951836094524) (lf 3422904355)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 9371981917422762115126) (lf 1794139) (lf 1794139)) (node (lf 17249050869) (lf 1022408384944848918) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 598057) (lf 3457315) (lf 1044959920468590648) (lf 598057)) (node (lf 26941055082509) (lf 1144014369366392839) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 7527091331768779194412) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 9372081008709192351820) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3457359) (lf 1153009475066789902) (lf 9731956877)) (node (lf 12282405043) (lf 139646433132551) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 9297978767246163886132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007659) (lf 1035945570093285462) (lf 1007659) (lf 1007659))) (node (node (lf 12416393365) (lf 3539315) (lf 1153035864554209312) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1144052852877934716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 7527109351664846848054) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1022407284762116108) (lf 2023635) (lf 2023635))) (node (node (lf 125906229436579) (lf 983047) (lf 1153049061109858372) (lf 125906229436579)) (node (lf 16980091053) (lf 138552156323916) (lf 16980091053) (lf 16980091053)) (node (lf 2072801) (lf 8412643141396086767674) (lf 2072801) (lf 2072801)) (node (lf 141304358887615) (lf 1022418280818081818) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 1044959918857977888) (lf 548883)) (node (lf 127005875298467) (lf 1026915281966759980) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094042145) (lf 17046683732) (lf 4094042145) (lf 4094042145)) (node (lf 123710025162959) (lf 981886980865081402) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 2885787659) (lf 3424565) (lf 1022424880303865918) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 927853682484691020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 860233) (lf 8265060173910305767468) (lf 860233) (lf 860233)) (node (lf 135805324288167) (lf 1135020364117442638) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013707411) (lf 3359067) (lf 1153012774004375572) (lf 12013707411)) (node (lf 11363464594523139899412) (lf 1135026961925505114) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122609439662223) (lf 8412643138097551884340) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 119854821408858) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684845205) (lf 3441023) (lf 7231952435987167510576) (lf 12684845205)) (node (lf 101717040857256) (lf 12080283700) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038389123694614) (lf 9371873831031705026614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 846754801915494414) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 1022418281623388198) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 98961684070407) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 125359358771296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 9372080998813587701818) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 42334217707533) (lf 3350935) (lf 1022439175163199568) (lf 42334217707533)) (node (lf 12819161231) (lf 1144026463994478597) (lf 12819161231) (lf 12819161231)) (node (lf 14698520779) (lf 963864886311043116) (lf 14698520779) (lf 14698520779)) (node (lf 66527500754985) (lf 1035953265466703956) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12147957909) (lf 3391845) (lf 8191246163922941165590) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 1035953267547095140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418185) (lf 963869284357554228) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 1144037459111116896) (lf 7449927759) (lf 7449927759))) (node (node (lf 1318945) (lf 12214919222) (lf 7674692312553558081592) (lf 1318945)) (node (lf 103916399648923) (lf 123157516910646) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967255) (lf 8486484158687564480566) (lf 8120967255) (lf 8120967255)) (node (lf 1007675) (lf 1022420479438716948) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3162395) (lf 1022425978875985968) (lf 1237127)) (node (lf 12550774955) (lf 100064484294710) (lf 12550774955) (lf 12550774955)) (node (lf 8412634141899923931268) (lf 17046683760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 9298167931624653324364) (lf 811043) (lf 811043))) (node (node (lf 927820697673220230) (lf 3227975) (lf 1153022669072302092) (lf 927820697673220230)) (node (lf 11879686313) (lf 125351037140999) (lf 11879686313) (lf 11879686313)) (node (lf 12249124497688531337228) (lf 9371981911925203976236) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108541313192) (lf 8486484176279750525014) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3825410071) (lf 3457387) (lf 7231952427191074488352) (lf 3825410071)) (node (lf 101717107957911) (lf 1144040757645852679) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 1026919678603984948) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 9372081023002843512934) (lf 974931) (lf 974931))) (node (node (lf 12013854883) (lf 14630821978) (lf 8191291220809935880252) (lf 12013854883)) (node (lf 8389107757) (lf 12483231802) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844702937114) (lf 1144014369366933558) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 1022420479572934678) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3260709) (lf 140754334187576) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 102263641767994) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023109831) (lf 8486322023603420708908) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705543946405) (lf 113257751412814) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805715085) (lf 3244369) (lf 1153018271159943182) (lf 10805715085)) (node (lf 12550856883) (lf 1026938371845161046) (lf 12550856883) (lf 12550856883)) (node (lf 61029271347279) (lf 837768492375031860) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941731) (lf 1135024762163953750) (lf 1941731) (lf 1941731))) (node (node (lf 50031738707979) (lf 3424633) (lf 1153018272636338212) (lf 50031738707979)) (node (lf 9076653868811560468630) (lf 112161729380396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704933397) (lf 8264979114614571089974) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 1022418279878557708) (lf 1859795) (lf 1859795))) (node (node (lf 8412490009117514285188) (lf 16912449543) (lf 8560289158177139441734) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 119860592590926) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034775) (lf 1026922976333430842) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106302) (lf 1022425977399590938) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1022413883442593828) (lf 1204357)) (node (lf 2751782949) (lf 94567060602924) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969645944864) (lf 126458199326806) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140202699612375) (lf 1008908578629353530) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5033385995) (lf 3408183) (lf 140750239850558) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 1008918475643289676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 9371864818334892130348) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1026938369496236116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3490139) (lf 1153022669609173012) (lf 14161207443)) (node (lf 103916265447589) (lf 1026943869403299936) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781587041621250719886) (lf 963869282075836468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 9372081016405773746266) (lf 7315497005) (lf 7315497005))) (node (node (lf 1548443) (lf 8926167047) (lf 8191201142220318539824) (lf 1548443)) (node (lf 101716906541208) (lf 125356405981236) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 100063611879478) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 1022431474152505358) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 303109) (lf 3178773) (lf 1022424878693253158) (lf 303109)) (node (lf 15637749925) (lf 1035926879268028468) (lf 15637749925) (lf 15637749925)) (node (lf 55531042021443) (lf 138553498501216) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345490641) (lf 9298086866831360507980) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887797121270128132100) (lf 3473729) (lf 1044959923018727518) (lf 9887797121270128132100)) (node (lf 1071953479747289230) (lf 963883579015348302) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 13893197963) (lf 8412697176895033917484) (lf 13893197963) (lf 13893197963)) (node (lf 66527500738633) (lf 1144039658134208596) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256777027746147745798) (lf 3539301) (lf 1153043560464629782) (lf 10256777027746147745798)) (node (lf 31339772796967) (lf 125353252028516) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192721) (lf 8486484157588052852788) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958119) (lf 9298194966416557129828) (lf 1958119) (lf 1958119))) (node (node (lf 15100813457) (lf 12483354682) (lf 7674701319752812838968) (lf 15100813457)) (node (lf 9224227824150619963546) (lf 12214796342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120868937) (lf 1008906380142968886) (lf 8120868937) (lf 8120868937)) (node (lf 2056379) (lf 1022431474555158548) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204807) (lf 3293467) (lf 140754334122032) (lf 204807)) (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1026932873280389196) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3375437) (lf 8191291194421656813580) (lf 3288473615)) (node (lf 3691421747) (lf 8926396500) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 6863008549512073887796) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 8412724221582542372950) (lf 893003) (lf 893003))) (node (node (lf 204821) (lf 3441009) (lf 7674692299359418548256) (lf 204821)) (node (lf 135802102669479) (lf 139646433361927) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933443) (lf 1035926877858742324) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 138001326563388) (lf 679987) (lf 679987))) (node (node (lf 29140078370853) (lf 15301910628) (lf 1153049060572987452) (lf 29140078370853)) (node (lf 12685107381) (lf 13690896460) (lf 12685107381) (lf 12685107381)) (node (lf 14967070875) (lf 8043699252721969889338) (lf 14967070875) (lf 14967070875)) (node (lf 14093884496544902529086) (lf 1022431474689376278) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384581) (lf 3211559) (lf 1022424880169648188) (lf 1384581)) (node (lf 97318390292621) (lf 1008908580172857402) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489772093574) (lf 837764094328520748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 8265123242996786741326) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027071633) (lf 3391829) (lf 1153025967741452302) (lf 14027071633)) (node (lf 12550824083) (lf 1135024762902249558) (lf 12550824083) (lf 12550824083)) (node (lf 100949364581849158054887438) (lf 8486340042399976734772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958091) (lf 8486511200076538052698) (lf 1958091) (lf 1958091))) (node (node (lf 1270064576834265098) (lf 3187075) (lf 7231970443788607258660) (lf 1270064576834265098)) (node (lf 3825655849) (lf 119858310889516) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 7600977392753112088630) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1022424876948422668) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368103) (lf 17046757502) (lf 1153043564356943952) (lf 1368103)) (node (lf 140200551866551) (lf 13825343566) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 1144016568389894202) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002337) (lf 1022407286104293408) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 155655) (lf 17249042656) (lf 846764697520144416) (lf 155655)) (node (lf 88859811120682653817520134) (lf 837764097751072812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358193) (lf 14630469716) (lf 4228358193) (lf 4228358193)) (node (lf 69825364418639) (lf 963872582355566650) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1384601) (lf 3244331) (lf 1022439173821022268) (lf 1384601)) (node (lf 130304007577765) (lf 102263642062906) (lf 130304007577765) (lf 130304007577765)) (node (lf 598087) (lf 837764096744439852) (lf 598087) (lf 598087)) (node (lf 65427989127239) (lf 1008919573745631310) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5570207763) (lf 3424599) (lf 8191291195521168441358) (lf 5570207763)) (node (lf 33538930286629) (lf 1035947770123173978) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858267791) (lf 8043699249423435006004) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 8486529214475047567450) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698373275) (lf 3441021) (lf 8191237165519779430438) (lf 14698373275)) (node (lf 8120639541) (lf 11543707692) (lf 8120639541) (lf 8120639541)) (node (lf 7986733143) (lf 8486421108292781178934) (lf 7986733143) (lf 7986733143)) (node (lf 8523817079) (lf 140752723214348) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597575) (lf 3178765) (lf 1022424878559035428) (lf 1597575)) (node (lf 3825541157) (lf 1144008872278605868) (lf 3825541157) (lf 3825541157)) (node (lf 97322144410151951708749891) (lf 123159932829786) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621479638) (lf 1026922977675739194) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 10403045515) (lf 3359035) (lf 1022439174357893188) (lf 10403045515)) (node (lf 12819243175) (lf 1035940073541779532) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 1035922479140995116) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 1026940568519524436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122323) (lf 3318163) (lf 8191102048734865047574) (lf 46732801122323)) (node (lf 134702591025301) (lf 1135030260326170720) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412365) (lf 98963563380788) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484269) (lf 9371972933313251541088) (lf 16980484269) (lf 16980484269))) (node (node (lf 1319053) (lf 12080021509) (lf 8560226095687728234544) (lf 1319053)) (node (lf 34638576115739) (lf 139650057355316) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568553951382) (lf 8486466144289054965814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147497) (lf 1022401787740766228) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1613957) (lf 3326229) (lf 140752723427366) (lf 1613957)) (node (lf 3020251171) (lf 1135006070465789957) (lf 3020251171) (lf 3020251171)) (node (lf 97926681079912863791333380) (lf 139653278580836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821409) (lf 8265105227498765598796) (lf 17248821409) (lf 17248821409))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 1153003977374351372) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 1135020364855738446) (lf 3288703017) (lf 3288703017)) (node (lf 44535388921869) (lf 8412724198492798189612) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 8053981268) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 963853893275631750) (lf 3178857) (lf 1153025968546758682) (lf 963853893275631750)) (node (lf 34638307581975) (lf 1144039658738401380) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573321) (lf 8412724202890844700724) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 1135032458745413732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422855203) (lf 1089620) (lf 1153035866164822072) (lf 3422855203)) (node (lf 4094124077) (lf 12482936890) (lf 4094124077) (lf 4094124077)) (node (lf 12691900401952093700120) (lf 9371972910223507357750) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1711436586065690684) (lf 1022401787874983958) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 335889) (lf 3326241) (lf 1022424879901212728) (lf 335889)) (node (lf 26941055131661) (lf 100064618807350) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 810742498980167724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206628) (lf 1135019264605814860) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 3288604689) (lf 3539277) (lf 7674521152677973508110) (lf 3288604689)) (node (lf 3691405347) (lf 138547525812308) (lf 3691405347) (lf 3691405347)) (node (lf 130306155323533) (lf 8264961099116549947444) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 9371954913417183887446) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 3391859) (lf 1153030366995988512) (lf 10805780631)) (node (lf 135802505322647) (lf 139646433427463) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698602707) (lf 1144013269855240244) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 1022399588180606988) (lf 2007251) (lf 2007251))) (node (node (lf 88255274414891845003001860) (lf 1106032) (lf 8560181070686570725444) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 126457528238156) (lf 12685058221) (lf 12685058221)) (node (lf 1794253) (lf 9371864826031473524794) (lf 1794253) (lf 1794253)) (node (lf 141304358953183) (lf 1022407285701640218) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 286731) (lf 3260675) (lf 1022425977802244128) (lf 286731)) (node (lf 15503532199) (lf 981879285827190828) (lf 15503532199) (lf 15503532199)) (node (lf 4228259873) (lf 917588) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195735) (lf 8265123232001670463546) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1138699) (lf 3260721) (lf 140752723607612) (lf 1138699)) (node (lf 103915460010125) (lf 1144016568389681157) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 918828887621337132) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1026933972792016974) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570256915) (lf 3277145) (lf 1153043559927758862) (lf 5570256915)) (node (lf 11363464596172608782372) (lf 119854821228551) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 113813078204559) (lf 9371864822732938641460) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194637) (lf 9371972930014716657754) (lf 7584194637) (lf 7584194637))) (node (node (lf 12684894363) (lf 3359103) (lf 1153035864956862502) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 102266661453876) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232641470487) (lf 8265069186607118663734) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800679) (lf 1022405085873045518) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1044959919126413348) (lf 1335443)) (node (lf 7046897705) (lf 918833288956182580) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 14630715482) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 1135009369001164858) (lf 6510338081) (lf 6510338081))) (node (node (lf 13624369291) (lf 3506491) (lf 1022439174492110918) (lf 13624369291)) (node (lf 16040583345) (lf 112159246712908) (lf 16040583345) (lf 16040583345)) (node (lf 6107521035) (lf 1144008871808499756) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642343) (lf 123153356161108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840614172431630340) (lf 3490145) (lf 1153024868766679062) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1144037459580928096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412305) (lf 8043744285419708792884) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523751535) (lf 9371981940512506298464) (lf 8523751535) (lf 8523751535))) (node (node (lf 1548437) (lf 12214255621) (lf 7010609525898806263864) (lf 1548437)) (node (lf 94905178124558541550600218) (lf 12214501430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510272597) (lf 9371909859828724056118) (lf 6510272597) (lf 6510272597)) (node (lf 1024123) (lf 1022413882368851988) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3277079) (lf 1022420481317765168) (lf 319495)) (node (lf 10994520700901422022666) (lf 837769595309211702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 125907840311491) (lf 139653412798566) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 8412724216084984234060) (lf 827491) (lf 827491))) (node (node (lf 1216014781417381894) (lf 3293509) (lf 1153018271025725452) (lf 1216014781417381894)) (node (lf 7583703081) (lf 119852807913477) (lf 7583703081) (lf 7583703081)) (node (lf 12249124497688531386436) (lf 9371954890327439704108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 128108541542568) (lf 1144052852273938516) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1253401) (lf 3342697) (lf 7674638256163890004000) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1135033558861054054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 9298167918430513791028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488242360368) (lf 1144040757645934694) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 1153025970828460092) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 125356808634426) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909905947) (lf 100063612108854) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249050861) (lf 1022413882503069718) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 79791760605869320014184452) (lf 3178789) (lf 140749837197368) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1144014369970962486) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211393151171) (lf 819749695819005996) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 963883575726997582) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805715087) (lf 3490127) (lf 1153011674090078222) (lf 10805715087)) (node (lf 12550840499) (lf 139647037456468) (lf 12550840499) (lf 12550840499)) (node (lf 1695823) (lf 9371765743541136310324) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 9298194958719975735382) (lf 614443) (lf 614443))) (node (node (lf 12416458905) (lf 3252619) (lf 1153043561135718432) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 98967589650476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 7600896327959819272246) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1022408384273760268) (lf 2023603) (lf 2023603))) (node (node (lf 99517413531813) (lf 1106040) (lf 8191291226307494019142) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 139651667968076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2072781) (lf 927843785336537146) (lf 2072781) (lf 2072781)) (node (lf 141304358756543) (lf 846761398985261082) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 140752723378208) (lf 548899)) (node (lf 15503646887) (lf 1035922481221517356) (lf 15503646887) (lf 15503646887)) (node (lf 3825606689) (lf 119861129461846) (lf 3825606689) (lf 3825606689)) (node (lf 140202833862871) (lf 981886981401952314) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812062219) (lf 3473717) (lf 1022425979815510078) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 112159246417996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 8486421102795223040044) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1144027563506401358) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 3391835) (lf 1153018271562596372) (lf 14161191059)) (node (lf 11363464596172608667668) (lf 1144034161180262490) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131406606491791) (lf 8486430114392524308532) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 1135026961187209306) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269909) (lf 3473791) (lf 7674674293757002055728) (lf 1269909)) (node (lf 101717040857240) (lf 117659824472116) (lf 101717040857240) (lf 101717040857240)) (node (lf 122609976631495) (lf 981884780365381686) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 1022420479036063758) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 3244303) (lf 846767996055027750) (lf 1089541)) (node (lf 15637749927) (lf 963869285229969460) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 8043708269816829296716) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887652990688889487364) (lf 3375425) (lf 1044959922079203408) (lf 9887652990688889487364)) (node (lf 16040583311) (lf 1144026463994478599) (lf 16040583311) (lf 16040583311)) (node (lf 13758980235) (lf 9298122878036193493036) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 125351842578516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 3424613) (lf 1153030366324899862) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 1035953267681312868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 9298122882434240004148) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 9372081019704308629600) (lf 8523735119) (lf 8523735119))) (node (node (lf 6509830169) (lf 12482723845) (lf 8191201146618365050936) (lf 6509830169)) (node (lf 105015911276699) (lf 125356540198966) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510256201) (lf 981884782378696758) (lf 6510256201) (lf 6510256201)) (node (lf 2072827) (lf 1022421578950361108) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3195163) (lf 1022431476434206768) (lf 1368199)) (node (lf 11611234443) (lf 963870384875814966) (lf 11611234443) (lf 11611234443)) (node (lf 1026930679425286276) (lf 16912449656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 9371954907919625748556) (lf 1876195) (lf 1876195))) (node (node (lf 1187857) (lf 3260743) (lf 1153024868095590412) (lf 1187857)) (node (lf 11879686289) (lf 125353386082388) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 1144008871808729132) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108407095464) (lf 981902374027870294) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 204823) (lf 3285391) (lf 7674674284960909033504) (lf 204823)) (node (lf 105015777091751) (lf 1144040758250029158) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 1026919679140855860) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 138546787582064) (lf 974899) (lf 974899))) (node (node (lf 8338730055520019054755) (lf 14630469639) (lf 8560226102284798001212) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696388194831515674) (lf 9372080996614564446262) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826975096895) (lf 1022421579084578838) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1646727) (lf 3309861) (lf 855787289937690684) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 981886982274367546) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7896134315035445444742) (lf 819749698234925100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 8043744299713359953998) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3260753) (lf 6936804512115580141582) (lf 11879456909)) (node (lf 12282388643) (lf 1035945571099918422) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784527) (lf 8043618184630142189620) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 1144031961552978006) (lf 1941707) (lf 1941707))) (node (node (lf 1270046982567772170) (lf 3449251) (lf 6936804524210208047140) (lf 1270046982567772170)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 8412553067204515938358) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 846753702403866636) (lf 1859763) (lf 1859763))) (node (node (lf 8412526037914533249156) (lf 16912539772) (lf 1153043563685855302) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 123159127523406) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034767) (lf 102262098264122) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099733975230) (lf 1022431474957811738) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1022418281489170468) (lf 1335429)) (node (lf 3288670247) (lf 94566926450732) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969377509408) (lf 14362214486) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 140202699612367) (lf 9298167921729048674362) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9597722763) (lf 3424567) (lf 140752723623998) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1008918475777507404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 9371873825534146887724) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1035945568885194836) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013756563) (lf 3539291) (lf 1153024868632461332) (lf 12013756563)) (node (lf 103916265447573) (lf 123152819290117) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125297806) (lf 981883680853753908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 8486529217773582450784) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805747853) (lf 11543085061) (lf 1153024870511509552) (lf 10805747853)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 1144014369366638646) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783927) (lf 1044959917650018318) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 565253) (lf 3195157) (lf 1022425978204897318) (lf 565253)) (node (lf 12416589993) (lf 1035926879402246196) (lf 12416589993) (lf 12416589993)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 1008918473160163404) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797121270329483268) (lf 3522881) (lf 140752723886174) (lf 9887797121270329483268)) (node (lf 1071961176731369614) (lf 1008919575154917454) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14698504387) (lf 8486484153190006341676) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 126451354222676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 84023517546404981246148614) (lf 3359079) (lf 1153049058022850582) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 125352379449351) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553310987325458780586000) (lf 981883682330198068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 9371981942711529554020) (lf 17114718415) (lf 17114718415))) (node (node (lf 123156108083344) (lf 13691314252) (lf 1153025970560024632) (lf 123156108083344)) (node (lf 9224218816401005428890) (lf 138550679928886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120868889) (lf 9298167919530025418806) (lf 8120868889) (lf 8120868889)) (node (lf 2072701) (lf 1022439171136667668) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335879) (lf 3178785) (lf 846777891659677752) (lf 335879)) (node (lf 12550758563) (lf 100064484524086) (lf 12550758563) (lf 12550758563)) (node (lf 56630151012419) (lf 7527082324569524437036) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876069) (lf 1035940071998275660) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 3391821) (lf 1153035863212032012) (lf 5435957263)) (node (lf 3959857203) (lf 8926462036) (lf 3959857203) (lf 3959857203)) (node (lf 14027432133) (lf 7527091336166825705524) (lf 14027432133) (lf 14027432133)) (node (lf 892971) (lf 8486511197877514797142) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3457393) (lf 1153024869437767712) (lf 3825475609)) (node (lf 135802102669463) (lf 139647037456496) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933395) (lf 1035926878395613236) (lf 5704933395) (lf 5704933395)) (node (lf 13651140118577370775602) (lf 124807724097604) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 55528894308389) (lf 15301927012) (lf 8560226103384309628990) (lf 55528894308389)) (node (lf 139100906021045) (lf 117661435084876) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956382669815962) (lf 8265060181606887161914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 1044959918186889238) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1646725) (lf 3227943) (lf 891816086956720188) (lf 1646725)) (node (lf 103915460059301) (lf 1026922978548154426) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489704943750) (lf 7896044227642150830124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 8412697195586731589710) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 3424597) (lf 1153029266276384782) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 1144031961552699399) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 9297996781644673400884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 1008926170815397978) (lf 1958059) (lf 1958059))) (node (node (lf 12550627475) (lf 3219847) (lf 1153024869706203172) (lf 12550627475)) (node (lf 3825655833) (lf 123156845821996) (lf 3825655833) (lf 3825655833)) (node (lf 6376054867) (lf 918834385179476022) (lf 6376054867) (lf 6376054867)) (node (lf 16980549813) (lf 1022425976460066828) (lf 16980549813) (lf 16980549813))) (node (node (lf 56627600613411) (lf 810742499852582956) (lf 1153049061915164752) (lf 56627600613411)) (node (lf 17114325179) (lf 13825409102) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 8043744288718243676218) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249059068) (lf 1022408385615937568) (lf 17249059068) (lf 17249059068)))))))
set_option maxRecDepth 524288 in
private def p39981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4db60f09022a6d70874822534ba69601ba9b4c06f269602fa9b3d22f116d4d9694284cea6c7258449c40cf8096033a9b0c7330d19207e4b7881f00dd219e47c81bb116a219a9afc54126674ccc037533580de4cd40f1535d8e26193c19a833303b20f0c33387c326b724dc4bb8986a6b305a40465357921221264be8848a67b05bc99e4967930a259c3af53558af22086410806ea6a706ec9a0d34110994d3e9a7812d26a3242c41fc97f107d4d3e24685caa69b01bc05b934ba67e2072414c103027905ee0bd8828a693014c02b82bca68f0d3c4ca889f92ee227a4b4c97712d21d7a486c96f12194d1642f883392fa20ca9a1c1bb121a4d064b78862a67f25fc414533d81f6023299dc0fd011933ee1e983c919f54ce6414897f10954cde03781e5266b21c440e4821904204b44ab8842a4ef01bc93b890ea667207c4b788f4a663014c161487392de21ca906d20d08314b5e96b920ea65f0dd41b6811902d2051a996c22503c54cae07e81bf0112154a909c3e124254ca617e82fb09654b1e3dc8741258d22c645888c1123d4c9e3dc879b0e721fd2992c7b507f224ba3f0c7b30bf21f82991c0fb037d4be697c87f4920f25dc48348ef926223ba990c8c1116125164b08944a5131ed41fc92888fc30fd43f0498f931e229c3eec7b10fba1d5c1d5531fa45e260298ec74b058a0aea98dc7b507e64a2298cc5610bea174298bc0ff0aaa022c16c53158f7a1f4c3b483b8a627261449548e9932223a2988c78f0e661f6a987c21705794c3607880d4a617118434653098a6e18d2983c6cf260b08fc1ce5303893e023242ac97d10a94c0643292ffa4ee01ba97ec7bd07fe1fe297dc6970da5206640c8888a5f31dbc1dc49558e5e1f6a378c9550de14bde3ce87f2a5eb1ebc3c887de896f1ef43bc82fb05fa12dc2ef48139026260a979c5290e994a763d9871925394bc640c92ef93021f0a976c25b0e0d4bae0b892e6a5d312cc38352e78f7a096c1ff87410ff61dbc1e052e58f7a096c1ff874107721dbc3fd52e384b60f84970c729018a0a6a48ac99112294b7e3d887e0a5bb11d490352db8e6e1f8296cc983130a22e2497c7930fbd245e3d7898f132620644098981122e4b6240ac815125d4b662ea92d78dba1f0296ac119029916ae48a881912b21d322d2c5ab0eda1692969c4bd097200d2968c7b10f824b3e94792caa59b11d43d086a3056a148a965c7b10f1e1ccc3ee46918ca21a42964c6590e7611d43d086a2a53f12c494f47cb8e321f2a963c3ff0fe94b1620087f4a58708dc118867892a320644a886f0a5831bc44c0899112a1247640a891ca57f1c6495ec6050f621f044c08819122a263c4a952bb930a245a95cc4c1096f12fc01a44b3896e12cc01a52b78a52134295ac7db0aa3154448b52b3815e10cc0908034a5631ca41f0928aa55f0b2c3a552ad8d4e1a3a955c94313294aa632d865d00694a9e4c488e392c2238a952c74b2547260c4c2895aa543482c4ac529f8e52496294ec98f103226043e0529b8e5e4a663d887dca52f0b2c3a652958cae1df438f8678a527195c3919258a523031414c528fa502263a4a1c97712850e5e1cb86f0a51b1bc448d896112a94a2e062829ca5130b941d547db8f621f6a943c5d109a24a1648a899111b94a0e48a92819322260293fc73d043149f60888136a4f71cf491d527980de228c93bc957104149d617c877b023a0dba939c42908f149c6022823103a207da19cc03f02ba15e4098432f865e1da419c417d907e05ee4bf8860822f05f4006817a822b045c08a877aa4df0bbc1dc526d828a1e940a3526b85da0dba903c7a3240d49a63b787790b45499e021816d0119499634b849b249d498e0e881f503e61e04199526183a207d292fd2590e0e1eec0c4525d846608c414b450d8a1a10bc23b525b8a1a481292cc7bd04aa1c1a92bc4b10e0d492e128924a80030044000857908890a4e020829309ce031a927c057249d495602b82350119494e3a08402a4a3094439484b50e0d493e10c803308f5493624c85050aa5492e39e82bca493016424d808ca48f0a2416c52458cb21ee43cd877aa487062c0c78336a483128436a487192fe21c291dc231247548fe007800103c61c5c0f3523d82de06fa91dc05703a2086291cc011000a000491bc06f08c6206c469c97d11a548d63db871f0efa1f4a919c4a101191f2691987c913022064453896507561bac3af52338db61b7c3af83ab12d225dc45552318e86148a917c991114d154640989928a97152c0428550a45b149c25384d0a41348242ef521b8c9e1c5c90d522b86f2106a914c2ef066d19de32b8676a44f21344b78836a44b1e943bd49538f621cdc25587db0eaa174245fc7bb12a5205e40b88bea4471eec2b3861b0976177a90ec71b07ae1f0a90cc7b1244522a63d8921d1032260490c88a91026264c911c7e10db21f0a910c993243f2614454521d8f62229c4c783ad0eae1f7a90dc1e10cd548661d786df0f85485e24f86d4a42b1ec448a89171032204c4c089930f821b643ed521384aa0ef2908c83312fa23c24a9c4bb0ace177a1cbc98512a50e561cb80870729483e3d9855b0ba1483645b920b9322263a3e3c71b07aa1f1a904c56d0ade00d2903c6590e7a085c3515205885e11fa901c79f0ff51b3e040808705b11b36366808b0d9d) (ReplayFast.packedGroup 6 0x1c7c9de53e5902625ca9f1c11927c305a40a253df84861b429eec6a90f594f6e12a83bea7b3090c36a53d787ba0efa9eac81d1106080a9e9c223103d4f4612d83b8a79f4f1c2ea53cd8d524b5e38a92d6a79707c419853c993264aec94053c7a5061f0a9e2c71b0f8525de95d881312ed4f0e4058834a78304fc9dfc849101d4ef63be8676a777029c98653b9814e03529dbc545096214629dac4a912994ece3a092f6a7631d043fc53af8e321f029b0c71926c24eb694187c0a7331cfc97b5369848202329b0c56126bb12a42e8533d8e7e18643f9532f847207ea996c2410da14c6625585d0a62700c40a2530b8232051297cc5a50b4615ac0a252d788861992966c2410da94b1639f87f28a371bf428d528b885211ea943c809101d4a06254920ea4c71cec966524780724da2904c7af26b926463d99286930b08ec1cc497f8f5e1f224bed313265d25de3d792d692eb1eec904496f808a498a4b6c795261525ae3dc92f892a718144a949658ca24e624b0c7b9258920a6026882892bf19449b04957847e4cf24a7c7b1250125363d99318929700f499647c78f5e1f1a49fc729251524be3d8892e80031234000493781ee491a1d7c7b5075d19963278664825700ec095468d8ca21a320f2c03d03c9079e01e81e683c700f40f14447807e111a222c03f0889112601f8448817700e405d40bd807202f205bc039016d02e601c80b8817f00e405f413f809a04fa09ec04d027904ee026813a825f00ec09740cb8096032a066c04b019908160278204840f013c1034203809e080a105c04f041504c601d8130889700fc2254209809e0822096c03b02591196028846488cf0144233446380a2118a234c05108d11f7e3d887de8d1f194434748df930a237a47ec98511f924d64c2893490d726444354869932221a2411c991104524c64c8893e9137264444d401992ae0062466c957119922064ab888090eb255c43a482d92ae20b247bc9571295223e4ab888e9073255c41c48d792ae23da46ac95711ad20364b7880c919725bc465487f92de21fa426c96f109921064b78840918325bc46a489991822262213c931084d240e498890291cb24c447246f192c21bc20e7c961039d24a64b0895e904b25dc412492792ee25d244ac977112923fe4bb88fe924325dc49b48b5916a24a2468c8b511a1244e45a894e91f322d448948db916a23e2464c8b511b52316493894c9167249c4594891924e2242441c927110521de4938876901725fc40548c392fe232242bc97f10ad20264be8808910f25f4490487b92fa21ea3afc96d0ebd21b64b5875e90d725943af4427918a109a434c8c3084d093e443824e839f21b40e7482590d6073a411c869039d01be412806e903b208c037481b903a01ba407c81b00dd006640780189023204400c480d901a0062405c80b00314eae221871509a602cc14e81d90cd54ab6396865125594b6e3d892da87571ed41d543b38f6a0eca1d6c7b507590ec63da83b08f831ebc3e047e38f621f8a2eac7b30ba917663d985d88ba31ecc2e845d38f66174a2ebc7b30bad199e32786668cd3193c334466b8c9e19aa055c05301554c36029930ca4271ef490952fd8e824bf297bc7b925ed49b602a926ca4ff015c93f52c38cae4b0a93ec04324f949ce02c9272a5ab015496a526f8f7a49ba92dc05924b5143602c850ca4c308c49305265846e4992149c0f90525490612192408433015c10c447b80b211ea23fc05908fd11e602c847888ef016423b447d80b211f2902c05924091fde3dc87f68feb1ee43fa47f98f721fe23f9c7b90fe51fee3dc87faa4071ee490141f5808a07d21e0c7bd0781177e3dd85de83af19740eb44358cb610d2351c6590d45051e02a8146829301540a4414d80aa05320a5c0550295035602980d4818f01040634137808604da0a2c055028919e632b86788cfb195c33e46a18cb21a8234fc6590d3d1a7632c869c8d37196434d41f3808a07ca0fdc04503f507de02281f683f301140fc4455808e1152229c04708a51166023845888af011c22b445b808e116a1dcc7bd07710eee3de83ba877b1ef41de43bf8f7a0efa90ec7af243919ee32b867a8cff195c33f47d38f6e1f4a9cbc053272d4e2e022938aa19b09bc13590cc9013202400c53a988f6196c218877aa74f1dec091939ea74b1c0c130825f0ef64e8e2b4856b00694e868af863323b14e7e381939ea3d3057401f91e8a73f1c0405892a8a73b457c8dd8417233d4e6e21984c3005215c29ccc7330d1d4e5e0798503015702ac06a539585460a841b653938e2e0784139539180b216929c7c64f0ca23cf29c6c4a70a4e13fa8f6d1c9082e45ba8c4d18923d94e2e03a802503ed4c4e02a805706e94bc63d792f0931f482c4994983a626260a453c7af131d206640c88a6a5df1c4c3d792eea7131c4c3e1c7af0f854e1e44b888d92c222329c2c3f714014e0e255920ea703010c0228fb520460c2c830537f87ee4d3a3e2c7af0f8909ee13d8706a503158430185d2931f1f0c940898e91db2584476537d8c061f6a978d2f1114d4d3e3d792cf0f8547a62bc934ea313462434591e8a6f307849bc537b85be0c3a17fc2ff0ef54de638b864f07a20b741bc866726ef0c3c49cc93912c2225a9bac249078e4c6a9b9c93712ee222a9b8c893061d4dbe16e83790699)) (q (ReplayFast.packedGroup 6 0x45b28a5c0f7202e50343dc87410ff20a9c151914b2aa21554250849922e2459c34585851839432e29e951f0372454486580d92ade43b2a8fc53d2766547cab7862f219643b4ab9915b0122033441b8835109a21fc99f80bb04c61b3c4b0874102961fe489282a702aa452c11083430276004c1015573812208fc0668835267e02ec13186cf2ae325841cd556f8e820ab43fc551f8a7a4cae3179150a3ff559c096453da6564ecca06862b0a7a25840d4951f037e48f4044808702ce1b548ff862d238e44e4aafc7ab0b123082a8fc085010603ec36a943923fe557c3a391d90822471a29ed32b0c5614f413182cb2ad646aa29ed1fd0a6e069c31591fd21c214b429e80bf1056209c0d481a30322210441991db22464524a8f815d020a443c09580ef061248f48e4556d893611f28ffc62d23fd55ae07d95698d9e06faaafd1ab0c5a46a2995d3b3281a1ee431580fd26561cfc962876b037e022404385550962558cab482d92abd55a61659565aaca16e42da8ca0aacb32ac2d78cb4aac71ca4a3a555f898a137c8d1955f2ac6123422295652acf234442355658346064488b914102ba54daab1c5790346445aab0c6a71dd9557e211842508f64692995c62b26554cde45b841a8d6300f435886a7266d557643881e4aab706b414e52a58e1a4a92aacc489103d555e91592d92aab1c341e987c2aaa71e8c39e82170d39554626d84e70e0d0dce113803d009a055497f436b86e61dbc1b5554f82ba040c2c5813eaa9b21ec10254fb81da53eaaa5c26303e9047e08f877aaa93040c09641d383a607daaa3c6730dad5516095800d016d550e1af83550ef555061b1877aaa7f21dc417553d905602daa9dc67308ad54e626f8452aa6f041409655358a0a167423b5533909654c641f812caa5f003405c552d820654ae096883d109220a2a94c1e7040e549e43d886eaa4b21dc422551b8122546aa91d33f1069548609594cb0279547e04880ccaa370334a8d8834aa3b04240bc813d109a2162a8dd33f0171546604980b702f221544135517813e03b406a47dda41648bc3ee55158eee1dac1b855138f6a544437888ad132e1f72a88c7530eb6543e94c92210755543612a93db07c20bbc17d829b053a542e11c81f6a54b4a943e054c9a5a65322a84c23b03e9541e16e8379061d541607d923caa07054ca778109106e213409e5303808e4c0aa80c4910c6603a49af54ff8ce6116a67fccff078e31a2a7ec3d1078a3222a7dc09f018d53e649387aca9ef320c1ea8e1ea9eb1b6494c54f385ca25faa78c757075553be04b80cca9db124485b54eb82da0cdaa74c8771039539e1ac814aa9cb3cd43548f26a9c70d64a70c16907354aae3c792cb2556257aa6fc08907354a2e24b928aa9bb249c4ca54db85461c1aa6cc1c303c5535e14281f4a9ab3f04186902e98bb0f541e483d318b9534622e8594a94b0954a6894a4a44b1ef417a9224a9a709541de54d18ed20efaa5ac2f52969533e0b3814aa99b04aca65c83f1095532639d8706a98f225418854c58efe0f7c17787d30df20efaa61c2dd2891518e1ff9462a983096ca3354bf84524bfaa5ec3ff04b64b1c3b783c087770bd41fe83baa9771c54a3654b9905a210aa5bc2df078a0eb2a5ac3fb2967096c1e054b18952134aa54d2ff295152be6a58f2103c2332aa56c7870fbd52ae0b883be92d70ffc4b554a9921e171aa53d4a71d4216e477954a78b6a16bc76353a5a74a0ee2a52c72707c61f4aa51c2f507f65152a50c21706e9527e08c8146a93b1d5437285d0a9370de4a4cc2dd069d515612d9454a92f09541f083b8a92b26644c592df0db21f02a49c79f07fa1fd2a48c6ff0781523e39387d2a91b1e1ca30548b83b2199aa44c73b0f4211d434d548783c2199aa42c2dd12d1520e3bf87d292c31e7c3a08960a9031e244b4547f8dbe1f0aa3ec251053551ee12882bea8f3195ca3bc7810ef551d61288706a8e7078418754718ab6174aa37c74107fe1feaa36c4430cd551ae0f88336a8d30f74177941ca8cf0f74937544787ba511aa32c2ef274a49ba915c3d32455518e12d92c712d61dbc0ce83c0a7971e049e554618f824a3c3ef545fa74a0efaa2ec7a10ef5516e2a284b128231ceca0854598f0219daa2bc6e90ba151561e0819d0771514e04f8034a8a31e84351544f82ca0512a26c1f10cf1512e3d0869ca89319443cb8968a88f0bbc1dd544590d62602a21c7050535510617283aca87f22643af543d896218924b5c74104b625aaa1dc6e10fb550e60b7839aa86f07c449f543581021552a19c2ef066550c63ce87faa7b70f849ed429185221c1aa17c167028950b641f881aa85707c4391867ea8534ebc9419280a84f1b743e05425878e09241d754238e861c1aa10c9271155507e177877aa83b096c1df541b9326506640987c0a82f1c4c3e0541584aa49baa09c55b2815504623a8518a81f10b4229540d8f361ce43f95215a42a174436e86e50f824a3c3ed540b92ee48542e889930dca1f6aa04c91d0ba5501e94787c2a80b1cf434d540383a607caa00c90313154ffe2148476a7fb1f0c9fdd31f07594fe64718900a7ef1ce43cd86a30d364fd611b86d6a7e745b48b384f321d94fc695d85d0a7df117428c53ed888a234403753eb87ca100a9f4c93112e1114639084510ced4f9e1bb8330a77b) (q (ReplayFast.packedGroup 6 0x15f4005800700ba0184180877f025e210c42388cd11f211142e284c50c5618bc31690ed221617c407e854d032222fa193d0fd00a24414218804f21e649f419683270f0243bc87c924f21fe2cfc888928b846e4bea59fc7ab0cc62cfa927c42908ad43f602891050d321674887857d0862013c879846d0936126424b923b2222442c87f90ef0c5a198c56a857921c649f40d187810c962c6a56ac00b00ba01842e28449148b23344874699809e43cc028910524ca444434c80890116125c0a490ff0222438c2bc8ae10f560e6c87c469980a2441402790f324ca44440a6843100620444871867d0f02115c87f857915c22b543d5866321f20c94877467d8862013c879956f21f21eac5708a450af20c2c87f90ef0cea115a218c43121da059c02790f300a244147d18fa10cfa43f434c9585028943f602790f300a244147d18fa1285e00c4017811b04321684045847a8cfb10c48768167009e43cc02891051f463e841b2836906c60d6c93a85a1028d10c602790f300a244147d18fa1249e1684218867d06ca0d6c87e840d21f119f602891051f42493c7d1804f21e61a642d0867d251643e22d0c59b0b421dea927c04f21e6493c1b1928b29c243e2945c417081a43d415390fca49f08cc11a90f5082e43e2579c861107e04aa33ec1692ade0524179811d0ef510c602790f300a244147d18fa1251643fc218923b24ca43bc33e91110cc62b5457985b1167d10c6218836506d20d6c93a814688630224043847b249e10c41b49540ac2f08d410c526da4da55040a2527d82ca49f2b0ac1d103e5584e3b787690cee10a4a02425f85f6097c1dc56118cfe08f433b560f8e42113c33f560d8e520a7225bc779096d0986382825f04c225d2b05c3fd2405582622195c2a817156c302940aac0f1e4c94c5605847607eab01c02f03ed58061ef9482a42b1e442b09214abff501c3ed496d8ca225b2afec167028d57ee94185d6abf31f049419318abef1f1c95192aeabeb0b743cc886aabe718743fd55f188ba149428c55ef82d2052aaf6c931130157ae4c489290e9112de2ef84c1096d57a62b385a2abcf11d43d085a2a6fb1e449be55e58e460a6aaf1d32113364a62acec717070e0784ace55e187ee4a62aefc6a70e5a4abaaeec2f3022a0cdaaedd2990dce0eaaaecc89512d215d418855d7a55e57563d695d3924e2572ae8c2cb04e54dee1c3937aab9f0bd41dc52af8e224aba1d4c6eb0752259aae6c6f110d9572e30c940ca87f541c16e943eab93503c22984290b45571e9b1891aab8b570426955c38cca133cae0c8e5127556fe30987f2ab7b127c22d55bb85ba21aaadcc72f07ea544aadbc5a7113e04e41a755b587020fcc9ba9367a6ce1062ad9c2ed0ef556c64728962ab5f0b2c20c55ad8e5e1c3c29b8748ab5709241d555a98d4a0b143a555a78e5e1e1c35b958925314f9e4cb899526c6249c33387ad03b24f9aac5c2c52b1556963b78330ab1f563c4cb55a38c1e168aad0c93512b553e6a7c8994ab3f1adcacec6672b321eb2acdc6b70cc9566649a8972a9174d8ca45559781fa06faacad20b2531564e1798133066556463538664ab1f24a43a5543784aa50daac6c3cd0f85562e0ec8296a89b1c8ca2654658f7a5192ac4d2a10e91561e18581e2ab0b047408d877aab0712c43a19562ab03118c41dc8c9107555fe39e82baaafb53a4407557b8af255e6081812e90cf03a4433853eaaef0bec12f83beaaeb120c212812d2ace1112ab9c68b040955c643181baaadf05a411a835b0731557e345820508d22324442525788ae114c3909256a9d3212409d54db80720394407532b81c200e40268103104148de0b780ef260548061918136a3db1e0433f51839192214a89ec579084a1112290c125061615e419a8d228a37146c290494b8e721fea29ec81d11220b4a23ec53d08fa252c044808b227a46acab891eca27b252c045808908fa4ecc4b0874107361fe40a591c9054e44f48c88343176245c62da8bbc929714f423e916f1296459e31991fc929711f485f87b90c56252c8d5914b01fe154c39f84b10ff2138ca6d46b18446013c01e81c30d62081443d886f101e1ae40f2494b8a7a11f48b781b9036e4ecca0682cf059647b420a93d923b648044b0839506020c748c1803d22ce464411a924f043247dc0e08051091253a44a55167809e070c4a586b122cb55344375125888a432e468883088fb14f4317951f276611f44b0853d0c5e405c86582cb281a1ee43a09167010602048b286d5029644948b851678c56154c2aa84b12ac655928b2c08301020e6caaf50cb8a7a432c317951ea1971204045808908fa0b44167853d0932127486589610736557c20b916722ca4cac0b18051084a00fc91b555f8c5e456a995c58522cd45b604594dea19711f416593b30c5613bc2fd85f70a961ee43a087f3182e2dec3b5925088fb4ecca0690cb0bf614b423e8089011625845d88c21073630741c086af238e12848e5447da19613bc9d9940d0c5611f48b6855301fe03cc8d284f921e945b6865852d235247cc27c956f2215432e86585370a7a4ecc4b0932b0112022c1cd814b22da1284317917122b64496aaf9124a657432c29b84c50a7a18ac995914b22db18bc8b6514b81fe1552865c53d2766432c317914aaaa313942aa514b8c5645448a5951f8c5a) (ReplayFast.packedGroup 6 0x40e4154939e9e471c9c1f687031aae0a747e3966f0eca1f4c2f785e90bda08e42d583230cae196c22c8f230826419a791c40904c60fb47e386590cae1c9c3b287d30d9a1c0c6ab829d047259bc2f785e90bda16ac0cb83231e463ce6209906c9e4700fc32b86591cbe123c2098f751fda41940708093054e02dc81a882b009e088c40f81b71e423c7c3578f228b570c0432c86570d9a06d432d84590eee1d9413181b32caa0ccc0b885ab100a58b479c8f7d091e10247bd82a71e82036c1568f629e73201432b865b08b2595479c8fb91f7e10247db4fbf891e038440294e3054e1fbc7d28fad1f7e01340a98223103e218c7ccc62f03753ce60708171058a195c32d84590cb205647cc882b267e2104095800702061024b1e8e5f091e133479c881aac7b4254a718fd89f3305640708171058a195c32d8459017e02dc0478005001a0244095884308123e64b1e9679855a3e6ab1ec6570cb2397c24784cd25fe3ce635a86c31e713e663b586fb0ff63e6484a84c9261a142484c562d8ed61bec7c290a91f820384b1680bf016e132404890b71f3e152c28482ad0ff558b60ac882b108204ac08184091fbe538c84d4f419eca3dbc0ac804f04464bfc421812b0812040c7bd94e31ecd16ae32c86570d9a422c7da8f790cae196c22c907d058a196472f84cd0b563c7c2dc8eb48b57195c32d845920fa397c357962d0b723ada266ce5f0cae1964b1e8f3b1e1639747a085770e5a12a42eb84c9099a16aab32c9291235397e32c8e5f2c7a110c73296618d4e398272fc6b70d52397c2218ebe9aaf196432b87270eca0fb47e386cd0bde196c22c87032cea1ddc0cd80c1035a0a1419b966126d6355cb348413211641f46aa86632045355632b86591aa9355e32b865920c241b480f90fd061a35566a98d570d5e3552b30cfb50eca1ddc19b936b08263ec29b5c7750eee08fc1ce807302d2048c9545355acc242a424590b6a0a359949b5902ea0670c34a6c4fc78cae1c9c3b283ed0bde196c22c87032cea1bec3ba87770cb20a6c14b819b018206b4b3f8fc72c3e08f419986d300ee0224954839b02460d6415d4fc7acf259f4819816120a241b47e0823b1f8d414682884151f5d4146b2a8fc700ea08ec954904b20ce40d408093549f8f1dd43bb86570cba1d940fb83010666414409192a900e65a0408281031f8d5a06095883d109210541cd8fcf067604ea828c4150812538c828567f8e0659d43ba87770cae196432e876500ae497410c927125520ccc1ad8122acfb595432c865d2116413c8308ff11f6a41f411680e7047626740ac8105091e0c04095884325fe013c02690391faa59ee1ad8218acf359543bb86570cba1d941bb815f066607dc9c5927104364aa408084132116413c7da907d20724d56073848f009e4d52b3bc843025959d60228041053959ce0709671812602dab37c6570cba542ab36c0eb01ba3e72ab0c6570cb23bccab08ee89acb35946af566b8686338ab34d6691f6a0c1c7d5566986120c2c81156678c66420aa75c39529d60e6ab32c2290446406ab31c03f007a409ab30c493091e429299ac1c326695376a6e92caacbf05749a5565bacb6206ab2ec0e101d23e02aa2c83f2a89596e41f8130acb313ac22c56579d3a3a8ab2ac03b007e3ee2b1fc76b0eea168c37d87010a323ea4808900f2c3658fc809565386462672b28c633216d593e3a3853ca06740cc82c821f208940ce116822320655936b2590130c5a4042b25c6330c5e42d2b24c6331f79591e427813cac8b3eec2c58fa4ac87020c040839cac830224045839cab4f1c2cad3563f89e21614737563d8cae19647638eb99d721a9c760563b82ae1624b1cc13d26ae17126b2c6a71ac958de06c92feac6b038404980b702f705ec0dd5633890a206ab18c38119cd58be32b865904861b4c044839c933b195c32e899c9e5358b478f86b71e5158b635486af1e4158ae9178892ac5341ac83384c91ee9589e331900c9fb7054c09e4e9f80a201347ed4e9d8cae196474f86a91d3958963b587750cb2196c2d485a70a0a11e2b11d0c30f5641c2b10c7ef1009587e32b865d047a07dab0ec5792155586e2bc900cac331424a8b556f8cae196c22b5551a17618cc80b554186863f2234cc0430d3153868178fc1061641b2a26c49d01f213842aa52fb8cae196475e928b9d961a9c7625277a0da105c82c50fda03e198c8334b3f81f25542570c0f90a992b5643d880e933b08ec0fb48bfa00a3ff41858fa88d33044c05092a88cfb128407f8552830b06140c080348cdf1cbc3c3929888631e04a26405d809a0174874432da4ee1712193c8d5121d0186391867680bb013c8798051220a10c402e835b21f201843c0832d0936125c888832721fd0cb63c0804f21e60144882924f21fe4a2c88883278f562cfc57090ef0af20cb48714061a4fa438c02790f300ba0d6c87c843100a24414193857921fe125c0304327809e43cc51a830b21de49c433891110f562b82030d27d21c610c4028910508520184927405d8862014488290fd064e438c02e90ff0852493c3c080618cde19f4888405d864e438c87e8051220a1a642ce910f0afa10c402790f30af2267402e8a3500c22b5432f927121de0c2cab790f880c30154317862d21da442c0b380fd011a495411890f9061643ba02ec579221e)))) (q (q (ReplayFast.packedGroup 6 0xa5a270c04701f21384046802708a95c3607c970ca467090491940ad815e02b4383574d89c25b42ba5c2f100695d2601981f4aa7310a4a9c57478a125d16079854cae871c6425484cea677059c99d541f8f7a507aadac3c72b695d069ed92592e7f060c0bf92a8ae7b129c267573b85961f1cb9cd2a30e995cde24c847885833094601860118650ae616086ff05715cd6328872d12a15cce6ea92071ea538b66bd92071c595cc612d83bcae5f2fdcb96c6170c322fcab95c1eb03ad5ca64c49727a6c619aab92c2f527a156463859590ae4703bc9dc57218e1a5632b8fc257016145ce0f09172ae3b05e4b8dc8551079355e0818d56aa930544aa457198b3a051a479d6bd09e223cab8bc16906b20512b8ad2ff121e1722b89c4532da210ac28c5257a7fe10a492b5711a67e5b2ab87c7ab061634d2b86c4e1018d5c2e40f88370195557e06a84ef2abd048641b9684823f048408f57098122036405c57078386080a232c46509de545ab5ac0972d695bde049803901d2054c026880f10365bdc4248855267e04ec09e817902ee59cc05c856126ea22c49ae570586b60e6a0bdc17b01715c0e43081baae0312642838476adff1454a8b56fd919201bab7dc031093a138422956f9898a02e2b7bc0e90c625bd602696f3a5fe21940dd429f81e60a7ab78c5032a2d5bbe41580b92ddb131422956eb812603949a596ccadd3094414b429f8a0e035214ac2950df20a7ab73c13f2dcb460c23356e38f461b4aa98c5c72a62242ab70c6730da55b7e2a9919aa4ff086493f869aadbb1a5c10c4af395e606eab6dc49f08ad5b6624d847a80c307cc03081f6adaf234c233857d02955b5604880caa8ef0bb4a3b56d38062108c0a3857d08c55b46214849708a55b3e270854cad9b039426480b8ad97024c05c56c582b25b12b5fc79d0c425ac2479c8f511e6230499f96bf2d931214231535382a64d4c09e5533848602326abc1512a66355ab63c09101b203321b3d585028d0d861b083670ef55b16081817cad8708f49245227a44e53ba4fec9fd13f202323fcc73f0ff15b06121839cad7f004405c555980a2556200dc01b00420232192c32506321deab5ec48509e214faaa2d33f2a895aee2158454814b0564a9b40a38146029438356b98ce61152b5bc4f7019954ee24f953aac2b08c4b0a56b589e60332410c03b10415ace01d815d09222082285c4250d161192281c5030a161c1ab58c73f0ff55abe3a18518ad5b1884a3747dd87ea09243ee53998c424e62b55c79307ee0de49069298ad5310b422c56a78be2067491a42b1854a0ac438356a58b1604f2a9fc0bd2a7e5362b51c105061604aab50c26d0175551e24f9546ad3f19c4938569d8386013c9ea569b9106081ab4cc03303ed5a5e01e8157009a1254a5f5351825a4d442e256958b3204740a356938a2202aab48c51508ed5a3e10e81c303cd5a36121823b0cf15a2e28a93b8aa5b0544a96417d837605f40965689892e14549ff523381fe48cab43c03f091a4bfaa9cc49d2a715a1604b80caad071dfc3be81f6ad0355842069078acfb162c7ef5669a4ba0a9c1b78218ac5b58b4827841720c158f63198f80ac5b104c20a904aaac3104c2049064aa07029c95454d5a9aa422a9b5c0db2a05404e3198ff68b571c0c2d54fbf80aa015ca8a4ad795ae3efa7e3cdc107e638827dfcbd907e62f0256bc3f507ee2ea2459d669203e41841868fb0905f036c7ce45ab853a59bc14d44cd8e8e404219cc15d1f51012639383ed0ed61dd438186570cb2196c13185ef0bda116402485ab105e403419c8197035a3f9414e829b1ed61b34b37809307b2405419180b72022401406c914b0a963e3c24c8509201e404c2d187ab0b0a558219cc04907da20bc80487270bd217bc7d484cd06720c0418683091ffa267480244cd8cae196c22c900d0e0619640b8819b05363dac16286cd202a397c266961b1d6e21163578eb487b3132407280be8673012441786570cb20ce43669014867320bc1f681b30182012432b87270bde196c22c87032cea1efc7f28fa9201a40243ba87770cae1d94131961b0672211445983d90742402c56b92a902463efc7fe83370cc6348a7dfc285200210448028f418476538a56bc6570cb22b8c56b86a915b520be393876507da17b43818777034e068c14e829b2cde03ec91e83328b57012439383ed0bda17bc381882b108220bc7a0829d053659bc7df81910b553efe18086570cb611647f281971f520574b0d81309e83066c0d38fe4905f20ac42080490e4e0fb43df8f41034e03040d690091f52041441790051f6f0c240ad812a905f05c43819675105e26749b58296905f3ea40829009105e22cc41588410eee1d941318301066e07bc1ec812b0742054480594e31f913d067a0817100921c9c1f685ed0e060a6c7b585abaa0a16aa7a0c1710e4e0fb42f6870301660a7414d966f0b560c8ca8281b29e4705446abc103027516ae393870307da0a6c14e966f0cb2195c3b286cd0eee01242f7865b08b259d4199959303464014804900d202a101480586570cb20ab472f939f166e2d043578b3a8093195c393876507da17bc32d84590bda17a438196750fa619641318fc70d9a355c14e82392cde16ac0cb832302663c8c8458ff120fa3de4830803f091e0384b39815f045e20ac40f804f0092) (q (ReplayFast.packedGroup 6 0x50fac1fc0f7018d60f60c9829cb05f1c7437857fdb05e5ff2c1dc1192e2d10ae21584c2b0730bd4a4b583798ae60d62d88c22b067315c1c08bbeb0630f6ca0a582fb05e18e40ce92e4a5e71cc4979582f8c724b9ac16c08301020e6ac15c6af0e9560a62a2851e896f0ffcb98426184c212dc1df5827974a0e1c62b4f5798a60b2c5c44f439eae3d0c3548f4c9ea31adc7a854b387fe52cac0cc4433032608e2ad9822b04b4d8c47193aaab3f1c2cacf58238952175ac10c091016e548cb63581fa23215e48d8581d8e161adc90095a10e95606e4358932b033571c3355817ae2e051409a8332b02b10ac383581388561162c08c23f0735603e38586b70ab6110c25486652b8e175ac06c1e1188d602e0f68034ae4b0fecb92580985962e2ac03d7cf2fce114ac02c42b08a5600e39085d7094a1c1ac00cc59070e2e9abffc6a503b219e2bf9d7f31ad20de46ea57fd8bda316abfdc05908e600d28b9c3d122e55fe63538f54aaff085cabf57f784820b62a50c7a329415fd63578f3eafe70e1c1c08ceeafe3156c2eb57efada219dc24d9610afdb03fc16c46cb8d9608e433c4571886615c2bf5c2bb261a0b0a961d2c304315fa6023825b0f7a1c1c215845326524cc602b9330ac23584436a8676afcf5f3c045849f03e619e2bf2d5cf0dfe480abf1c7890e5a1abc34793e90f595f863888274aba74abcae99784afbf25ccbeec7b30ab6259a676d7850f5a0e1c67657d984aa1c8c4a5874128de1d84bec82bb24764b0cbedc679242e19fabecc723050619e433f92cd893e4b32bebc39b06695f5616197d381e20b62be8c261096e0f02be7c67f2c2207cabe6c3f72c0d4fc69be85610c064fc44c9548b8d6e1c2cac7866f058a265ca458296ab4b1d84ad25799842e5e641ba836d006205a40a357cb842e1e8caa9836d0d4a0ddc3d64d719ae20fd41f98d9e9ae337f41fb8d70ab531cf415d95a90d3949be12d926eaf9304440a357c78c2e4ecabe2c793241648bc94c86e72635075e12c821103ad0ebe9c48981245e482c38993fd075e1d5c3739298af871e1c3c98d9caf831c4c33357bf8d6e5e1295cc77905e64ae42ef57bd8f0e22e445b8813241653d43e157bb88360d2c1a6879926a55e163c69784af73011403e804300f60e6c19757b7a9d60cc2bdac1e903ad5ece17793daaf63563c3c384112f595ebe12a8296af5b1adcbd5d4f90cdd5ea6b2097a784861b5aac7c72f0e1619bc35b958eaf4b0f140f097952c564deabd1c3c50e165e7440c9794af431cbc1e882cb2d555e7ea4986ff2f1546be1bc83f3235d5e760f082492ba15d3e128872d0d4e4ab4333874b03fa0764162974f05754c7639e9553042e1a9498e579b87921f0c4c0922f07ea1e4c98d86e7280d5e064c086e72f015e669039553093611dab06c6b72f21542e394960d2a160a6a9e7c4a9279d5e5e2f987f2abab57543a553158e4e095498a5407a80e4a62bcac2df079656aabc9c01910b605e2422c6b710895e461bd878d0f59532632c94c8a8bf1ef4a2f53a58f7a4e92931c65924c5506e386941aaf0f1c34bc348f381ca23ca92bc49724ad54c60ae9530aa7f0874a9f567f8dea59fa0bec15902f954060b09500a75301649d4499189522642af1c7932bc5583e1f3960e948b121c52250cb8916432abadc4952eb55cee386973a8fbb0f1c3ee535382124d4ab7bc7872bfd4cae08496f68ddb054c99543a98dda0ea2a88c6e12a2125be118896eaf1b0b94bc656078e5e581abb7c4872edd5d560ad975489c31274270533b80aa4ceab51c15b2d455ad606f96b4ad43038cb50450b891e142aa3bc65728ed5a960ab96a4a0670874819568186ee5a02bc7c15902595dee06c951aa46f090c91b513d890e44f2abdc1572af555ce1119572ab0f089cac3543787ba50da9eec78927b921a63298868904b195441241cf8caa073a411c6551045109e3298426aebb03dcbbd56e1847a5b82b6ec23d2eb9551e11e9546ad73127cb5c56ad846e5b72acdc79d2d59536610e94d8a4031c2cacd45ab8dea16aa4b6c16d24011cd639a896caa6b1264a9a54a587c65292a6bc23929ad539e0b494e692cb1e3c4b2482982a220a24afc78f12bd24de11f893680bb012c02e524f892e493a4a5c79b129550ae3c0942aa7ff125c9ff5273892e49ca930c04524c1578e1fc95e325115e3612483f907555e2e1fe95cea837506cb03574b85e65d2abc4c4b3265205fc1df5787a80e581abc2c3810f595e0e3c5896889bb558c26e8298a6a305749a85781a45e0eaab07c78103e224fcb07825704a600d41798133066d520e1f49482916322c41d8577f8aa21f8aa87c6d90dbe543abbec7a30d451a7e39e869eaef708e414282d8aef308e40f9577789425dd612086d6948b055c212858b089229142e3577392ce22741a65771892203ac40756e1893e5b82865c0e50992112c86580be864f1614316976f064e1712bb7c58509e2118abb6c7a10d415dae0268157103d51660f9945903e95da611186632ecf070c0f2576580da019c05f90cb088d5d8e231801101995d86079850927715d7e3a1851ca9ff127ca7f575d8ce607dabadc22f2eb3058c40f56b7807e232c40f800b0889484606c809109ee18c4b5b92110a7d5d5e37f87050a455d561858130aea74cfcb845751804e114aba7c6f30dfe) (ReplayFast.packedGroup 6 0x31ec3c68f570e1a627c3e08987131a249c40b85b11c725e1436086c30b7e2b54c5695af0bca324a56ac70d0f82263440b8987113e26244718ad507e2252c3a085e50ff61e7476a4cbf8bca32fa56ac70d0c564b941e184d588361064168874709aa5bd4173c34f06a20b9c0278ad5040962b61f8894b17cd62ae3ce946eafb30ffcbec58a78a7203843a686e509a1628e1e192e4b13b191c321916889ab00fc01c84d4b02b2494491981525fd4d169a281bab02b5dac0278350afcb217c0dd417b812603840bd4c7598ea582e3cd946ea923533409d4e23820a04aa67ece23086233f2579c10502b22bca7b9c03b007e15ea71cc6af0f121eb263dc5eb18f523c6306888711e135f63dc8d771923195cc24942b0e461d04128981498f73d5c7b997e518f635f46488ba917861c343e089811b0324549408cdf8be6480a648c1711eae1c343e08981122a324466f879f05ea0ff4c2983c10dfe582c2f9938317b5337e38687c1131a205c4c08915131224a42ad8cdf18da1cc498c8d81255e17cc4a586af1b0d32460b88f570e1a32443e04dd985ea0ff4a48960a9b030fc4ad78387171935f67b997e518f61c343e0898d102e261c49387bf06760e04bc283950b621abc6be8c5d07de629c31c91b69afb16c40b88d7d25ce185c5ef4d7d8e1a1f040b88c919302245494085f325cd31ee38687c1131a205c4c08915131224a42ad862b3046175c2e986e5095617cc6488cdf0f3e38e46788c7b1bb20e1cc2983f12b5d337e4c6881719be31b46be83870b6256bc6c083f12d7d38e61fe879f1296614c64698ad1c715f967b9870d0f82260448a862b2fca62acc4e98a2b15b1abc95758ab8e1a1f044c68817130224544c389270ab60e04bc285b10d5e6274c539281270617443728c90b14f1d042f98b732b5e62861f8894b0ff61e74702589d82e20bbca5955af87aa56babf2c70d0f82260448a855b3046175c2e986e5095617cc64897e5240635b2bf2c3dd25c9325e1fe97e49923263440b8987124e0e04bc285b10d4a1b0435785bf19220f54165973b10ce1082648cc8d1922522464b4f738e1a1f044c0891504c66274c5098a71ee6628ec518ba89ee71c343e08987124e156c19d97bf2f0a0e543618f73171d62a630b894aa0070fc44a54f73870222543d783d3290a417ca838655036207943238f7310e6400c4159672b14f05c4c52c3ff2425628638687c1130224544c3855b0f5e608c2eb85d30dd217cc901989f19e252146b6589f87c24b92c4ec70d0f82260448a8987124e26249b187b907ce1d041289851313a05c4bd998a1313e628e90185f30c324a049c18dd8b1435efc5e7589f9ada61dc6bb589d8ab6608c2e985f325ca480c6f097bf1ad94b3632892cc9023220c408589b85ee075a17fc03100660bfac4cc5292e79625e3cc8968b12b15eca588125016606cac49c4430c9e12a4387936311c61bc496b8745099d624638b8664a8434dd4a109784b11f0fcca2055c1ab8252c2c46c8870c19621e1c0878d05ca0fcc9ba88ab115e48bc44f891d116e0d3c2d898873045622e4b7832eb113159c3bd5887a6a6106a7abcf57310b17b43ff588385f200d2c40c249078a09cc9c3937a8d431e8c350587f8e16193c3da93630de24804125824d088210f4943587d8e62618ac3dc6ef076161e63a184bb0e0d61de2219200b0eb0f149bd5873842e0db2c38c7a3042e0dc2aebc7892bad61be21b81250af561b60749352b0d7022404386d6ab8b110cae29200b0d31c440f086b72b3e199c3ab9376b0cf1c2c35b8748b0c714a43a458618e621adc38584430a524804ad0d5a10e91617e12892e0a42f0bb4a15843130964f2cb4687a3242d22c64589822a6cf0f1c9b39794b0bb617c45585d70dd225a2c1bc6cf302160d6c2f9822a35f0f148d755d38e5a1abcae952cd8f2a25a226ed42b08624b3426e583383fa0ddc1b657fd8ca21e24bee57b585e25ed295bc7390f361a727abc7fd2ffa60cc95b8c571eae480cc13c61730694ade3fe8c5704c61ff45eb8c5313e227d4c138ba505be0f14c1b8bbf07e66174c31841b02e2616c45588e107561b7c377824b049a50fc2ad85590abe15746188c23101a1784911882b17da3004b3992b6b0b70fcc1e2985d08320b4416f9860a87f0fcc1e2985d08320b44c31878d05be1ed437583a90ebe50fc44e89731132616ac32c1290621618e1e282df07e66174a20841911560b44c30c895113e249c9bd985b862204a4c2d585f8f6a246448f896926421bac1d9585d8f1a0f1416f83870f6a22ec45c95d9243e1bac98d585b8f1a5e14358936eb0671ff4bfe983318ae1ff4c1b87fd1eaf2f5c7ab8bbeb0671ff4c198c56b0b3583cc2858578d76124c29c815d2e2960ce12887410ffa1ee41f38c5313e627dcc1b8bbf30661e34c2b893f2c1e0764acf8c44b0af2fb4c28984f1889615625585d6b0a71864b5857b584a65ed2c14c4b13051137612898510e52094432b942b03e21372c28c6570e4650acc0a9848ab6b0b2cada4f579eae56d45c45837a406185cc1b584f88865efcacc9200a4071d042009202b09b07f434e44c7898e1d32c23d1ed308e19e2c25d42b086251dc2169846b09350ac2189847893e114ac22cbd7078e2e22a35c78128d56076221981cb087134c1368418a90b1e34a425841a0be))) (q (ReplayFast.packedGroup 6 0x3776396982a9b870e043c682e507e6623c2d8841b08320d3c16893529247360c7ab84d512460fcc6e18db59b6a184c5d94db58e8236d43fd4dc387e60f2438687c3130224546e18ddb8be618649c18bac9b87370c64b4dd988164a926e1c3f31b6b1e746d3c5b11761248e6c18f5709aa0f2438687c31246361c6da86170c26369a6dac74107921c343e18d870ff61e742f28da78b623682491cd831eae13541e4870d0f86263440b8981245e24544c3889513124d8c2ad8ceb0f721d041288923270617cc30087fb0f3a2ec26c1cf5709aa360c1e4870d0f860fc43158da71b0e17945d94da787e20f242ad8ceb0e1a1f0c4c0922f131a205c4c388ff131222345b889b304920b2ca128cbf2fc25e5420e838b071a03840dd8af310ca5a1c2bd4d839eae13546c185e507921c343e183f11766361e4c0922f130e227c1c0878d05ca623c98d85b1069e09342df951c9b071fb43dc8f5707920fc42ad8ceb0e1a1f0c4c388ff1ee6260448a922f04c6263440b889513124d8c31582511366248c39884ab18e205cc6c18b8d070e0b7c9bd841b08320eac18882cf05a2092c0ac81bb30fe55744304d83936a26c4c2c85eb176e61845d54923936a26c4131862b0bd62eacc3b9281176e61645c6838705be4dec2d8841907561834167824b124621cc0f24ceb8f1a53ca26ac4d518a213546758bd29afb0f4c6b6c59519ef261c3e24ceb89aa31ec658c79d0c2e51ba63dc5b1183d31d61e987c498e3156cc2a45958f1a16523f5c7190fcf12a4268459585ba576226acf5709aa16545ea479585961bbc37284af2fc24abc3a680b909264d2a2cac5e50b29182e9018cea8ba7061cbd945958c160ddc38687e707fe1f044c48987130224a448389150fd6174c6db879f05ea480c1b7836d30a617cc30b8139042e3a0c76c8f1308c215643ca85948ba7156c2e9894b25ce480c0b88c71304636222e9c55b0be618649c185d31b2605c4a5a47eb86f232c23f3c60b07fe31d41bc98311745182e2f28c2f0e1a156c3e08989130224a448a87eb19ee182c3f38d6d122a252c9018c718f7231dc6e595df0e82096ca3792e71b8a1dac0b898028fcf0fc41fe8cbf18ed182e38687c11302245463d87e718e2182c6c44c718fce156c6384cf78e1a1f044c0891518f633dc6b6c5f30c32357e9c18bfe99ef1c343e089870ab61ebc4a58cb105ba51246254cb184b6519c5d14c7b87e232fc5c347eb8fd60ffc63ad839177931c63cf8dd930a605c4c1185d7095638ea3f5c6390fd6095438687c1130e225463883d32a0e07649584c718e1a1f044c3855b0f5e0ffcc18894b1abe512416d94968fd71c343e08981122a627c3f3c5f30c324a049c18e3a8c174bacc1144d59eae31ec26a83810c161f9c2f08d732406185c2d88dfe8fcf182c1c083870e1a1fac3f389890f8e31d430b861319611f9e30585e1128a0ddc1c383810fd6361c3f787e70c32185c63882f506da07f466e97990b623b5266ec72d0d5e1e243474c71a98233923f5c5e107fe60c4c1c8ce48c171794386860b06ee0e1c1c087eb0f8226244948cf71ae60bb43cf8c710fde185c1b68da7042e384a638d2031ae51fae38687eb0c2631c44c487c098e34d8c9018d6d19ba61dc6be47eb8e1a1ee46ee8cf71ae61e7c3e0984b131238449b198768c171c3430587c113121794494838106ee1c346c387ef0fce1fac30c861718e20bd41b7825b296a527c04086cf27720afa638cd8318e2363416592f29b4f1cb435792af196316c46584d879252361c1ff894b240636d26c3c72d0d5e4abc9018c708c1717943054c8185de0f6c9e54ad58f3a57a2305c70d0f8226244948945070e182c1ff86393062252c69e460b84aa1c3439686af0f121a3c3a581fd058a1d041ff82ba89ab31ec7ab84d515aa182c2f08c810f8e32fc4c383f1124e16c471c8dff3152384a305cad50bc2182c6b98cfd8c72480a305c60b0f1a50642d88e392f7e5e1435296f5130e227c2f08e132006384c39c98ae992f1d043fd4ad5b15a2b5263ac7c30f8e325a56ac5e115aa261c49385b11c72582c63a4cbf8f8e4b64ad74c75b1563b5256ac70d31461f0a26acc7b1eae135456a863924062ea256ad8ad0e1a2b543e08987131a249c40b85b11c7231d41f8894b240662ac6d34c75ab5e31d41fe894b197d325e1e18c970bca31c256ac70d0f82261c4938e3915aa480cb058d8695ab1c343e0898926c661dc4c389271c72582c56a4c858e4619ea56acad505ea0ff4a4b4ad59b865f6497244d598f62b5426a860b8c262f2a26ac78d1eae1c3426a87c1130e263444f8927102e16c471c97850d4a182c1f8894b1c0a31fe3a094308c1756bc6408c7f190a1e742b387390d3a169c0fe813906a113563c68f570e1a50642d88e392f7e5e1435287c1130e227c26a8ddb1bc637843ce873912961a7421883f103fa4dbc67844d59c7216c43a098a11eae1c343e08987113e1e34bc285b12f7e38e44c688171312238c2df86c30d8218ac26a8f570e1a1f044c3889f0d4a1d044c6881711fe262449488e30c560f4c67e879b0d3a07f41a683510eba01347b9860b083e629cb79460b8c560b443a38415302a182cc4e58af9bfe384c708879d0d3a10c40fe936f19ed5066386941912e52b5663d8ad5315b185c30985b1182d5bd638687c095ab) (q (ReplayFast.packedGroup 6 0x34240f6c3ff24dd07762dc880707ca19dc0ee877d0e3e07b465d8db11dfe1c44165878d07022c6445e88bb1252249c97985b11c721eb473e8ed12aae3bf258cceff19760b2c20c83f124de226a0f6c8070e3e1df432b83e5163236ec5918b210f1a0e0458d8895124e16c43d68ee10d4a1e7433c81d92a0e352c177941f03da517c0c193a29637246494085f325c92c6640383e50e3e1df42d891191137195c3a083ff04be5154be797e72fd1077633b9481100e0f943d9855b0b6207746dd8ee10f1a0e0444d8395295e61046a5489b8f3a2c8459183e50efe0ffca3241dd8b62156c3d9889b072a57a40ee8c731b7261a467341dda0be1c3c3c6984f16362c646638d4705961654c2088bb11c225740ee8421314e3d5a33bc80707ca3c8432b877d0e3e16c4664867719762c0c5828ed107a21e746488d389993195c6658b2316423b841e8879d1a963246a0f82ef0ad2517cc23818303da4e8a33bc8070e3e1df41f291192bd232443c6867712e64aecc11928102e217ccabb98072f9e10b4b688cc91a620f446594cc98f3a168a33bce390f5a1a9433c86772c2a5b4466483d11a625db46a44cc999665db46645119976a0e0440383e505de1c7c3be878d29660bbcbdc865702e205fc0c18197304650cc91489192d1a07b4493839b1c721eb403986a5006a19dc216941f248a1e7476f4f21900e0f942d8911919963bfc5918f2116423b8438e83d108861e746a5877f05de517c0b898233032246c13888e32961446688c889b2b5d4466648984f198e0f446a34c9198e60f44673489b8efe0bbcbdc889b163a3b743ce83ff2749226ec27980f14b2368c0b8879d28bd1fb644d87ed29e532063dc8c908fdb16e45f185b91872309c40383ed04aa5e2ca868c810fda0e54c52819122a6065c88c81590e4e16f42d8870f04c605c40c8819b032e608c8a9829d05364344c0f891b058a00e407095472da224a497991b923661b0c91c95592a791fb612a87b9282a1fb4c284c8186ee3204af455af9df6613c6d8550d900e0fb412a978b2b5e57a41ca80490e4e54340cb981f0e82604c92c550da42654343f681ad24b2604cc0f55e9870e58c2ad7c8072b530fb41ff9414aabb17dc9c155578d4a52226c0ce0f1c3a3864c3b8d811265226e44d94f38b722f32984c295035a0cba961cd75309e386244dd8a5100e1f341f6872704aa59d4bc580490f7205c40bf818303360a6c14e82390e82627c1ff82d70e0e17ccb49983128aa097c16182db03a607f402b92c3006a584c352889b0b722ed244dc78d07025e144b9897112f64aec44d881528e20d346138c2d17c2102498454819df636c4c278efea86307ac0eb5419830e51a29ebc7c70f963272408c81104054dee0a1856b0245378e1f98de2a6df1eac96b53018ca252028f6c1f123da61bca3552eb87920fcc67552d980b24e8c2d08122a59b05a49824f578b7a3d5a95cc0b515e50d46073878d0b621eb49a98495045a16fc1a881bb009e4c0293cd7850836106424a80e7045a3d5e2df96f289ab3d5c3df84d50ffd1f261e487af07e60b943cc87c89abf357c801c7010ef531fe1728c7e9b8b1254b8a4db587ba5c92668c43f19a1357e17892b899a314d42674c978dd61d6c1d54c7f8ab24b6263bd507083207641628298961f084cad44b0b85de4f5a532ccd10d4e3352305c3e12bc91376221989489ab3d5c26a84dd0c1631441e48a650c2630b46da87c494cb480c1f98bba8c17182c628488fa63e1f1a305c6390c16480c4474923894e1bc2447c3c90f8a378c5dd479585a6223c427460ba4060f242ad8ceb177513767ab84d507921c343e18981124613741f9860b0be618643098795185d182e9018bbc89bb0f2438687c3131224a44a28981130e1ebc26e833b0c1617cc3f786190c2e184c3ca8b0f16163b6474185590e6229946618251263a3c4c966873505be1a943538d4108623c2a532c3c90e1a1f0c4c68817130248bc4c48929111a09241658cbf2fc25e54139973b255e1074113815f01ca400a3cac9151abd182e90184dd87921c343e18981245e24544c384dd0be6185c3098bbd07921ebc172931b0dd61bbc9078ed90ab2625a26ed27909ba2ef41e48c970ab2179463f8ed889bb252c1e4870d0f8626244948981131a205c4c388ff128a22349b187b90f5e156c7b98c9714ca372c3a0872d0ff61e144bf82df0c16137463b8249059632fcbf082732e765cd420e822702be0394254879489bb372c26e83e72e9e371264bc2e512fe1e1464b5279a4f24b9e2f28c2ea5b31e644bf52b186f20c4293cc7ed07921c343e18989130248bc4c68817130e227c44a88ff11c64d8c3d7862b0ab62ef41729375311e4c6ca24897f170e0914125879924f24ac45d1527993d627b44f7855b1ee61ee431585eb30b22fac93c8c42a563555c1bc831102b2106416782d12f7606ec102888110c949e622192d72e86615c2bd5003871e124c93c4ed583b209ca709c573240138160ec82c5048a0a5a6f1c3c91b0d376e35295529b6b17cc4c08915130e1ebc2ad9471270617441d3972d0dd25e0a491ccfd1245360e02b80590d45248e31584d51eae0f2438687c3130e227c4c0922f131a205c6e189151b06248c6da8ddb0c560f2438687c3130e227c4c0922f131a205c6e189891252252c5b88bb90596) (ReplayFast.packedGroup 6 0x36047234d7d8efe52bcaf4839503ba46ec1e28b9a99ef28445f14a9d923a4a023afcced03ba48d4508875f1bbe38746c08f208ebf07743e9872712c2284491a8cbb153a1d7c1e3911919951d7e17283f30f1a156c3da908d192e1d7c44e88b92642370c9ba8cca953b2a746dd4cbb9b6232ecada8efe99db28442f84b2d847e50e2594cbe3088630d258fd60b29ed284e40291ba942317bc2f38a111b6a2cb458f8cf707ee36d45088b1f19ee57a477d8801072a5e0c06290d500725f6497182c5165a1e1c83790731afa2ca47818d4f0ab60b746649773116e25c420f8ced01c2284a6beca11163e5e0c59687871b6a57a477d8801072a41d483883d31a72502cac18d1299ef339c1e98dbe963f36d45968b1f165f0fdc5da4b1f9b6a2844af483951df620048dd97d907c22cb43c3906f20e62c7c5978c651ada3332597ca11165a2cbc6a797a11e652cbe6da8a11072a57a477d880120de32fc6be4b1f87c22c7c6394b2d9b6a28441ca95e91df6200483790731aa2370479b8f050f1a0b741e9855b12d233da591c3f330a52c7e6df98351b7528462f78a1094f718149c14a11965a2cbc1fb8a7b1b6a0f74bdc8a1116fe4b8ca1b9457058a2c8cac78b1c942328441ea8c3c9427088c7ab4a119b6a29ec1ee97b91df62004597838123762844971945700e66042508cb2d165e0fdc58f8ccd1426284493c4b1f965e0e0453d83dd165a3bec40091bb07ee473c1778db5283a05fcc1b9717233e44bc165804d1e662c7c93c4b2f9b6a2ed2596cefb1b6a37045978b2d16662cc453d83dd0bde3cdca2b8ccf07aa49e41f8926ea8af1ca4c1892e3055e07a293cc3810f8a261c4c68927102e49e2595c73725312c9e4b492bb28ad2c963d8980294f7179c53d4b03aa1e5e6a53dcb030bde61546da8b251aea29f453d8e1f07ee2c9c1ea8c832c1e3864bd88e1c964f1f144c0920b2f9a3872592c55b0bde615c9758b251652602c2f783f50786582c2f78b271656583c792872904a2522c799580b85ca0e041fa87870f625444be29773116e106420d821f3015615e1fa8db51b7e0f243e28981241619bc6dd4b03b0aa383c1fa85ef1b6a2c0c78158559df6388477d8db51b820fcc2f78f3707924bacc29cd870f8961463889296992f1ed490f8c96b08f180ca095841979a57645cd4ee1830e52d2659cee11dca32ccc1ac72f2d1960ae77287c719655f665e697d91871607e397870d280d5656aca8980b01f5db45e6580b81ce3d5aaecc3f50f0e1ec41c382df078a5444aec97e991565fa2c01d5110ebe25a499097e9932a576abf3d2cb2ffa264aa88c6eb2a215f7ebca8cce9b6b17bc77d8c391b6a5f7ca518bccafbf5e2c61e976d0e1a5eec61f4db5987236d4beccefb2eda30fc61e87870e5e1c341e49406af771e1cbccc72f280d5e2e1e483c51a9d5e0ebc18d4f07a23332bc1c3d307aa3192bb6c3f5187d5d3e61f8c270c0a2fdab97d1d10af2447ab46c71b07aa501a6dacdb5179958c624f956eac27169c2d2856908f1582e1e483c71999575e3dc874125d956be4038960a88f061ca2355478f3a18743fb52518f721d0492854f38c3e4b1277dc5e70faa077477d954729e656bcaeb896b07ca30f2aebc5ef1c3d56beaf483950faa07748378d7d0e1a57a41ca906f2b5e1f044c3855b0f5e57165cd9485176956ee67c94851ae956be3d795e91b6234e43c682dd2aaa0f4cacdd5d9130d35f63d795e91a9635f46dd55479df6507c5e654f38faa52be0ee89609df717bc77d8c3c96070f24a798b029df71f540ee8961295d2c1630e92f696072c0c58287c7271232ecb078efaaa7b1e745e6959b28de2fdc2f99382992f325c4b3550d8b6232caa79cd871b6152be6138bb525d7156c97554918b623062a3ad79528cb16c4698545f8b623802a1fc5590f9150ce5fb86211831507e17783dd1a9107a61f382ef04aa5d0449f81e92f11505624e845a86a3106c1a88418a77f1f04a0b87191c9d4e966df83c91ae94de670f94171c314b0e3dc87410fda0f8c9948d48a48b040c0a89490a42f4efc09e41ed87be07b28dcc72d0d5e575a8d9c7b50f1a0fcc172985d311d446664a8c73309e331a790d2c31bbd077626a88070bde077277ec3e52e49226e1c3889a9da30f9473ec2552f15391e67c8e191aea583416e864f0f1a5f7a6c2ccc912e135261ff93d099931e34add41dd89aa07742dc8be299230bb409a83930665320639c869a8fdb1c9c024947483bb13540ee85b9187107762dc84d5184e1fb438784d503ba2a742d89203080217cc940891b12522dfc16592f32e5e5afc60c4b218efa2c6638f867e953b2ed4ada8b7e8fdb16e426a8c2709aa201c1f6872703ba1ee43f68a9d0efa485c2d8855b0e1e1ed45cd8c1905be094490184010be618849408bf712362464398892926024c7461b4a9d84c616c461a84a90e1e2c623f6c263153a32045da855b2bd21fb45cd985b11552c6e2ad98349633110cc3b980f30c25714499893b122a239494084cf0c1a14e4492882d2ce12a765da984f18691fb6af48bb517360fcc17283c5287e0eaa0eec5b90fda2f3440383e52e4a077233bc047008a19fa0eec80703ba16e433b489b87a261a233bc3e5153a2a7c7288c951b0a19dc727877d0e3e16c4723879d1136195c64848bdb016611a33bc6b726f2))))) (q (q (q (ReplayFast.packedGroup 6 0x37049eb8e471aa1075e2ed819d03ad0cae6c7979b1bd5075e5da81810bb60f742018801301e451c18081a9035e06c48b191211b7243620c0c5db0ebe075c5da85db07ba603c0c08cb306532ed461f41818bb61d7c0c081d79dc20fba0c0c7a50ebe159c5da85db0f760f741769477163e380438084bb097e13043bd8329065606040eb432b8bb61d7c3dd82ed0f4a159c58f8e010e021dec194832b098212fc25d947707ba2ed459481d79422603c61e93bf157e2604667920b03ad2afec0787c71302482c61f81d78f0e4a6439b8abf1582075c01a4b1f8ebe159c3dd87a528ee176c1ee8bb50be6186cc0785db0786284464a8ceb199a395458f8e1e999b28443e3871b131226044c6936311c6482c40b94ad0832395c7938e8d088619ac2538e86992b32546668ccf0e325232675ca1119d61f1c9bc8e55163f3cdc74582490e3a2c7a675ca11131226049b1920b295a395c9b78f26976b1d7c5da81870bb60f946754db981c22bca675c3ff29661d043b788070fe92ed65da875f1c1e176a5dac5db1b723b7ca2f85db07d60f0c60c8559176a0fcc6758c3c917b19dc45e4edf87d63b763af861d100e4eca743c26d09a53a1624e85189b731d7c2ed8db91c1f17a41f74e01833a177a6f1c8070fed36e62ed83eb2b5d36063af8d7d8c3a480a594c1430245176e53c85db0ebe2ca4a0c97829a63159c30e85de965335f42ed875f16522004a0c83952bd246ea594cb291afa36041ca95e920be418c2d88da33056391c6984d81a83e176a594c5db0ebe061cabb8d7d1422159c30e85df0dee1c1425f83bf16161da41ca95e9300e604c59491b09afb5c942ed4ccb830e488a2edca790bb5320e0228043066d2c7e39b84a72a25176e2ed87870ebe284458f8ccb1bbe320c70f871d275e2604905945f0ace35f46ba83f726fe24bcb468e1b0be6579c39b8dea9afb176c58f8ccb28be28446ef8e1f275e26049058c830e3a1e1c6c0866f1b71332e2ed87d510022c7c3af8a1107ea57648e78cb308061e1c58f8d7d192a333466587192f3135f65f1871d1af932ce3c385b1196535f63c387bb0ace1e946dc872f0596563cb468d7d28ee353a6dccf332d1a4d3c39b8c4925ba3a1a6becf252d1a4d3c39b8f1f25ba3a122edc5db14f317a43af45db8ebe176c53c83f119ce383c7e34cf78e823b52673d45f07e62ed2639c61f2d6129e62ed8cf70ebe173453c8e211e6e37046f193ae94f32c7c3af87bb18e629e470f8d750f5e4ebc3c68381130e26342d885bf0b7a227c49388171c025e1420d84190f3a159c30e822d01ce169c09c834f05ce1d743ad82db0d5256eca3c8e1898e71ed46be83952bd2417c6398ccd1a9e36fcbca8595115531ce3af85cd275e378c4c08ce718e6361e91797949afb35f43af85cd0b62368c6c3982a9afb1d7c3ce85670c3a35f46668dbf04921e341c082e5263656dc4554d7d8ebe1eec2e68719275e378c4c4898713022634639936311c648bc40b8249284a0eac0b882db0bbe1294380877b0f0236e42218d7d308651b276ac79d2be5383e40395469afb24849b745db8bb633b4bb68e2099db1d7c901861d2921176e67b875f19da4ebc4c0922f0bb635f470784012fbe3882707cb1f0ebe473c40092030c3a517ca3a950c9afb354467c8c6524061874a3a45db99ee1d7c58f8ced275e26049178987124e35f42d885db0f5a1d5c70784011c4256ac6674e0f900e473a2edc7bb0d4a554c2ed84011dce3cbc2b387a528ee53922edc7bb239e20043cf92030c3a176c76f947727ba3b726bec2ed19ee1d7c58f8ced275e262444693630e320ddc70784011c42333c400824926de3c9c3c0833303464e741628d7c9c1f0bb48e788010f3e480c1b6926b0c3a622c6d8c1652f9133b679b92030c3a284e2d88ee48ebf1d7c6768a1307c63b547818db119ee3c840b898231236238c393825509524d8c9d58bb507ee24744cc891911fe156c70787870f624a6437095c49c1f0bbc7074f219b6233b4509875f07c61f54790880524693c8667b8ed529013c0e5098ced0ebe36c43ea8805294930de1a781390b4d284e676875f07ca36c461b8ed52bd20e543ea8b7f17360f445094ed599da1d7c1f297250ebd30de6138ced1b621e1c3ea875f14220bbc1ef877f1e063b540b88197066648a45da8be304760fdc7909823073617cc301974f123a05a460c89990b4a4b2c23a8c369e434f243ef4f038ebe33b477dc3df2e493b56a34875e9b6336c43af83e519d9391e2ca89869b6330fc6d8875e9b77156c3d98987130225a448a82db2956608a6d8c1dd12d536063ea980e998f4ad4940475f8ebe2f324c7c72323d91d7e3af98411b021d7c6768cf72bb20fd46dd8db1246a263c3e9877f18ca351c128948b1a95263e3938ccb198e19bc4c798769c1f47b461a4dbb8ebe309c67b84a904920f1c38e95b9187136d62218d469b631d7c3ea88049afb3b541984cbb879230f23afc75f187d0d4617283f307021e3464b889d117225cc1a8475f83ba1d7c70787b30ab636c467c838712c20e5483785b12b76380448c953c8ebf1d7c67681dd1b62258465d8cf72bd20e541e1819d035206bc0d88d7c99770fb465d4db18ebe36061f58cec9afb450c8ad911d21aa03840ac9635310e2ed23afcced03ba284491a875f0efe35f47078ddf1c3a) (q (ReplayFast.packedGroup 6 0x3a86a16812e9ce717e49ae47358d5e1cd2692c1c322ca079a45bc78d07f20b9459297e9124e227c1c097c52f0a0d3c1a688b70b6a088c085841908363f6c07387949627039c196457f87860fe4172878d2fd2249c44f88951a4a0decbc88311061e2c4c1a7834d0446070c2da857f1052214469ec88310ee08149ee81e49a4b0f0c3c683f905ca2c94bf48927113e165469283e90afe32a41c09785069e0d3471c86a50b0607f46538fc7194115fe1e1878d07f20b9459285570b2a0924bc695e326421cbc399873713363afc73993250be615fcaf38ea09a4b1e3469383812f0a0d3c1a68e390d4a160c0fe8b439a4a3f1c68e4b1387861e341fc82e5164a5fa4493889f112a16541bd979106220d3c08184950b064d422cac3c307f21e3417291190b2a0e04be28b252fd222dc2ad889f083610641a7834d043e039c2dc804d1a5e2c4c7ab4a47807a291c3358431168534be2dc85e38bca06022cac3c307f21e3417285e307025f1459297e90b2a25c42ad8559113e5e141a686a503fa0fac69f8d2f1c723f1c69e45e38bc649e62dc8180a45311d42d6512188ea514288cc78d16070b941fc8b02a0c7094415e4fc78f421cf434e4eeb88623baa13cc279050e1c1a79bc74b2ee21d22799c72f0e6e2ff2797c45d09f53c9e30a945a9e4b2f14a448bd09e430954af2414982ca05221d1c813165e0e8c3e248bd8f0222f267cc64f19f13c7ea8794069e07156c6e04ee78e861fb270ec6591c393b9694794169caf008c72b4edfa5e20eaa6e0cdc10db61b84aca87c09dbb1cbcbc34e8d8e721e6cc264e8b912a0c3a743d7fb0d45395e03981369cab08fc9334e518c9e5114a0b443588de10d2727d4c7130d391ebfe89731c71387e49498629c3b159ca2e459586f60fe417287870f6a5fa4a8885949c375bf4b644b0f9a2619ba12cc259161d386690f881328fe0eaa709c72f2835383e2b3861b2bcd2b5630e8ad49bd74c9459389950dc225a26efc4a7305d37063d7896712d2264c4c38c949b7f1abc3464db98f0e25526d1c72f26f92c9e3d987db132a2c9c4c94d8f88ea16926c0c6590d9a430a6bad3732725354616f83149a9f0b7c12481e1076258ac18a43038d6e1c2c3c38997132a344c9b189270cce0c0c3d64d4b92d224642e84d138c9e1e1c3d88997132a4d8c67cce1312d133b60a1803499d748bc4994ce78efe0fac3e94ccdb06638e265dc6ff053532ce16f8b24992b53d43e04bb5a41648bcaed49658d522592348c7330d212dfe3018c18965f4aec40994272fe12afe9d6938294f31adc78f4a13879e4f12508c70b0de11d7e07780d486571d9432b9261066106063af85e9157e284c195818110022cbc1ca95e90b620f8450891bb14f20f4c7724a1186562cbcaf48abf10020e5450981810ebe28440c383e1244646ec2a591c70bb60f4c72a8e8b0a523cca2edc5db1a112cbe0c08a130ebe0bd40c393da957f060450982550ebe061c1f083ff0779284e509949094f30caca324a1394f2284c5978e210f620cac67c8abf1aea0b743c68395070e28446ef8e1f10020f4c9d7906f2b352cbe3af85e90ebe18743ce832b142633e455f8d7505ba1e341c38a111bbe159c70f8de3275e0fc4adb8986957f0cac5098cf9070e28446ef875f03021eec1288d7d157e4ebc70f8727009261e46f58b2f100a387491a98611c312cbe509875f030228446ef8d7d065633e41c38abf275e0fb470f4abf9c421e1c4c38981124e482c3d686a52aa6386cc0792ca94271d7c2f48abf142632cc19595e9072a200420191be96530374b424abf8ebe17a476e4a138ebe0cac50985e92f15284e6c0980f14f2284a17bc2f73105284e6c08a1306562afcaec8c3e957f353c6a88d4b0e325eea509c32b1422395caec8d088ba71f448da432b8ebe17a40c0875f0ba62dfc5098b2f157e2dfc9d2878d14222ca45da8e1f1c424ebc38c83f7130e260496889272416386cbc292990d4a1cdca44832a976b32ec5bf4b2f96fe2cbc509d45f0792284a5bfcabf16fe20040c083e7192a35d471083f7176932565bf8abf192a32ce1fa8fc6992b2afc0c083e716fe20045dac403239d2dfe55f8b2f28be1d7c2e68ce70b623b94c298da2965f2afc3af880706512afe3af85e903021d7c2e98abe91530fd44544abf99da06043af87bb14222dfc5da8cb3157e2cbc70f8f3707ea3252659c3e705da612c9e5942b086261243d18391089a1b525dacced301e1d7c3dd87a50ace51dc5bf8c35176a0f2479b8c95af623cca5dace1d2f6238825bfd49103020f9c676875f0f76159c3d2947714222dfc3d2875f0ace2004c0791cf186a110c8e896d12b7a16a41ac8b1e96ff395c7278e551bbe1e1c38983f5280e1cbc7284b2f8792517a594cddf0792395258fd1dd0f5646ea55fce1907923c9225fc705097e1304b3a80348cf31df433c45db9a9614a46894329aa8e494c58241d78fba22220c0c3290bb606041f583e5308106065da85db07861d7c400818103ae0fbc1ca95e9030e16c48379073157e36fc6a78f371dca0fdc3c68595244626545958e8a957f2ed40c081d7072a2004af4907320de1d7c2ed83ef030e450c2d88abf165e1e1caf485db07861d7cbde841b0832039c9a98b7f163e488ca484b1f8f8e5a344c38737113e344ca4c8d8e957f57a42ed83c31422) (ReplayFast.packedGroup 6 0x20c36b43138d520c4c9ee4c818e2e521c0f0937698d31c5c35494872b324f725a1c15910412c8e1e28d2c96371c544554b138f363202567c6170f3a291e3f992530fed0206044808094474fe426946778e3e19da505c6b70dd522ae22188aa91fb262447188aa8c1f183c2b395e6916f202479b48ab8a4e5cf2040c0810a9d1bae398852d0e911b6e3968748874b31343578c5286a7133c1a8c5250c950d3e0a881032a41018e93c86db00c62c8c375810f09aa1b6c1d286130bc25034172878d07e616c4100835111560d3c90f8c9728820eac2ab81710dbe1b9c2ef86fd160a0d4c73d8eef1c9225e43578e1e869f50344b9834f06a522ae1cf833b06523bd2375c6db00c60fcc100985318611b6e19d839f0f6a0b9410083a5021e13541e486db0c2650343c6832906a625cc30986eb12ce156461146eb8ca21baa36dc3c904021b6c61883c9074a08041c082e51c8e609c08784d5074a0804375d40d18991b6e1e4820118a50e961d29278889b1c3c97943a58bca49e410083f3021e0b9431583a51e3a3c641e487c51c32260444e88b9245e370a1d2c2010ffe0d441f98381021e1e3417287b506764bac2ad80631eb23a641e283c70e6212ac2f58d6b19b639b458d98610e1e14a41d28f4b2b9a6124a15906f21721134c16854e8cf31cc42969866869f50341c0878d113a22e41a7841b027206d4325879d0b4a1264b09462387da46ea031c5b90ab60fcc1c0878d05ca018a1a8d2790bca0d422c7c3c927f61f121a8c35104020fcc2c783c930a5163e08784d51e3a4e642d88eda86a318ac1f983810f1a0b942ad83510ab64bac08784d504020e043c682e50676163c9cc86192b964b141a9876f12e6487c47e97dd2ffa4dd49c7906f19a61c8c8f683948b1f4bac087820118b50d4e2d897851dea1abc77743518786018e64b91b3113a22e41a8834f083616c40319352821f043c2f6835287671e84914410f8cf2188c0c08deb07660d4c1fc810f0cde1f5440295d90b1e4de469f4679821e188c0c08deb07660fe43c692990e6e19bc740462387f2043c3378c0e8b1f0e041d983f9021e4b2c992866f0f1a0b947888cc126ea0f1ca1088ab164a1a9444f9489069e163c76b43b38bd20d4e1d9862306a60fe43c6810f25321cdc39586e125964c9433783811d2a0fe417287b51e2e3d342ad86032ee6448477a46238bca49e41a9c3b318250c4eacc937c821f0c4c08782018b7217b40c0410f862617b418985ef132a227c1fc82e50f1a0e041a681fd069e264c90f9375021e0d4c95d89270bd2328c5058ca5191e39cc2fc84a90baa4ed42b2856302ea3284bc286a502ae04f47e3884b0402329a087c10f06261c9c67387d50aff17b4402410f932a249c44f899307f21e34172857f07025e141a686a503fa188c08795d92fce5f742d8864f1a663f1c6a9410f8c4626544939785113e0fe4172878d07020d3411181fd069e055c24a86a506260d4c4cd88171326487c44a85ed021e348c69093dd0b6a2d0a087c3c5296e106420d8b250622043c07388208c47265449397850d4a0b941c083130e4e225433c85ed03b2188c93c8b948aff2654493857f0db61bacaec8d3b2f7e34fa375c995124e5e1444f83f905ca1e341c0834d04460d3c0ab849504c60d4c4cd88171d4e347c56783c51d56106420d88b716251b6e2bf8995124e5e14352838106261c9c44a82e50cf217b40ec86231a3e16e469c4623878a0c3a2bfc5e906270c4c1d9c3c922310c4e4c9921f05ca33141d9831326ea15fc2d88c128aff265449389930f1a32dc75297dd2f0a193c3528eea8627265444f83f90f1a0b941c0834f062616c47558d2a86270ecc69b95d90625115621484548627264c95d8cc50766487c9ba857f062634da2bfc38106760e542e6857f0faa18ac2fc8801239241d483891bb0c460f1469b8c69276a560c68643b3998a0b943c683f9132a227c1a98993243e249c4cb93630afa0e049ba834f1a7a0c046a197dd2f0a1bac36d86530caa1a942df83b302ea05cc09e884b101600fc5238a229a8732b4bc286a508623aecbdf8ec89a7b265444f83f905ca1e341c0834d03fa33144938d3d2fce5764bc293ab1ac134f669e857d062634aa69eccc51326487c4ca8927113e0fe43c682e51bd6350c1c09375069a32b40fe97850d4a0e042188fc728364f7476143139326487c4ca8927113e22541fc878d05ca0decbca9791069e0d3424a822302ae1714488890b107e552469e83129a871f54315880107f20e7c6a14eab87f21e3417283c50b062c926a1c33b08064dba662c993243e26544938eb126ea331475595d92f0a350c35284311e1a5efc78b4eb1a84a17940c08eb0a84b16e4609541b8b723aea9ebc5ff18014dbe19d936ea79714b43a653c98a6e1c3c3a64ddf8e6e377a9e2c5f30c694efea448c1a992b25cc4b88813241632529d9c1572c710d4e027804d06a5248e38c8922a7571a947e342018402202a6f5c78d1bd521e647c8878a74b1ed412487110de137ae17287b50bf2156c6f545358a6a14e41964ea79d4e583468f4d038a6e340a96dc5ff25b53b9e3db8ee6a24307f4890537fa7921f8a9bec7150ccd4de63939482a6df0e541c091bea5e31d0ca3d4d3d838634f295ac381069d165620182ba8aff0f0c2bf85952232304a8b2c7050579))) (q (ReplayFast.packedGroup 6 0xfd4a608df89e1f09a47698ec71e0e367439783a30e2617ac72084a925a24fc476092dd1d453c1e1fb8e129e03193c1e793a513124e22769c26907461dfc62b8713257a2ffa73fc72f25bd09a662c826917fe30443bf87611b4a4cf49cc8e65987616bc6104e5392c22ef2134c2691ca6179c6174e53982222ac62c874111d30e8c389877f0ec23694bcb8abe91571dfc62b42698efe315c1348c108d774a9cc4c426993d21aec62c83a30f021dfc3b082690c5617c4a0b898911c64d8c315871329e6152c5f584430a6e4b5c45591eb0d4a1a9c9278b131d2109a635d826907461c4c62c87611cfe3c0472994f308863a24c4c87310a52129c47088dd124223a496b86a50d4e39947954e7f98b21d8499e86bb04d20e8c38985e51d0639343988529094e110cb9e88e111ba248447492d70d4a1a9c7898e65a81a2c4c2f98f2e8d7709a41d1871318b21d847328f150d76262447189e929e63a4c45589ed8bca3cc24f4c77f1b491aeea0b83a284d331442ad83a30e261ebc4f689e917d6110c78494171312261c9b188e3312623fca5d92d72e8652c404d857b0d761ae429c82692cbe02da43cc98711fe262447193630ab61c4c3d78443312652ec96b94b10af6071435d86b904d205740f188790b91384635386da9c0717dc2ad87132bf137b62ad85f72bf113762ad84dc97cb187c5f24de18f262c0a1d1c7810746310a6d2c4d5100d32f64c38927131225143c487690ec21a3cc1987ac87471e0460583a324f12f9625d85de87473c643c083a3275e2f921d9c3fb2e4a0c8478343a38f023c641d18f3f197a0ecc7878d918ece579a1d9c7811e323cfc3c383b328162fe21d9cf3f07662604905825b0f0e364439b929907e2519a6c8c781283239fa65ec9812416261c49387870ed217cca0985b10fb61f7c39b83f12f9632f41fb8d90997b18543088ed287670e8c79f87870f021da41d985f3197a261c4c089270b62482c3ed87df0e6e0fc4be58da50c2a37b265ecf3f0f0e3c641d985f328261e049d78cbd1bc217847084cbd9e323cfc3c38cbc87670e8c79f87871e321e0470183b3179e32f61fa83c90f861b6494c878119790ece39e87870ed2261c4c0892724165f2c2d883f125321cdc1d9511982e23c2279fc3a3223216e40c08f3f09aa5032890c49b047a1b5a79fc5b90302446430b87811e1f16c460d4e038f0244e26f6cded00c636426d2ce0300c636921d9c7670ec244e460d8bf908ea0ecc1b286a29e13608c94193ae9e0f1da43b0987297cb17ac5f24ebf80a2013c3484db388221d2a585c7690ece0f740c383bf0e0a177a1d1c3a30b7206045858db309aa25826d9c3a322312c2e58583a30f0236cca608ebe9b670e8c2dc81810ec21d0426a87f496170e8c2dc81811e321e045858db31d7e13545678f0700c616c47014f078b6236926d9c7810802311a585c3fb07fe371c79f838104b650645858f0f02e22cbc4b98e391e890e8e78c878107460fc489083fb04b6506458581711b662cbc8d94db39e0e36cc9658381132a249c71c8f08a2430fc43c08c41259632f64c98bcf10263c641e487c51e310e8e2dc818122420e8c3c094c1179d0e8e3c083a322863c644c9881314261f543c0877f239232f41f387ff0792473a8e4c5e71e32264c40993af0f022f928a1d2cb0bca3c1a1d1c7871e321e047819143074646ce4c992cb1881450e78c878118822f3c96898310e362e02890d4c1224144e65e78063176d44863c083f5179d44663c08c46a0e70fd47e3c3c925323d3694787c49e8f1c3466e95ed0f813c7639b86050fb5253e301977f129d3c663bf878118893c5e3c394f91b713afe6e380631c553ae675b8ec70d523afa422c8451d713c4635b8c109e1b1dfc6094ef98d5e1a9c7a34ef584d2134a181c3031b713bbe94095c729753bae38c8755275a4d7276dd29d292a1f7c48e87551ce53b5e07d82d88313029c0c44ec989e644e2761c4a12a653aee1c387ac9d6317f43c889549d571e1c3ed4ea78bf2504a4b3c2dd12cd3a963c995e09d43087499a4e9983764d047914e95a22e15e48d14e8b912a249ca8397ff2f2139ee61b8d2c9c8f05740828ea0825f210c0974d6d81ee0b626a2d2d708865702687c4d5030130de6878c371ac20f945ec4d0f9b7630dc1e1833b072a0e046b08c5b0f5e41bc6878d6d1a01343e1c0906f0f5e0f0c6b683e1070231ac2dc8181033a06c40d781a90bd6450c86a911d22b64ae468743538af20d4a61bd279040236ec19d8395070235843c69073237641bc6a282dd07a60f4471a8cdb0bca3c742ad97dd290a227448c85b11df230dc2f58e6c986f608c94081710be64f6c909876f0ef20fc461b4dbb89aa20026a2c2011ad63584680833b072a0e043c685b9030213542f291bb20de35141ea8c6b04aa17ac6878dbb275d0c9e24383269c3f006442d81769c3b3a2c4c34e1984b6508a6f5c5610c024c626e1d7c126b6505a6a1c3c91a85223e44793749b0312a43784d61821e018c60a4d538ac21f226a1d21f102651fc98d4d3d87925efc9f293889a4b08746924d398cae3602195c777065534deb9694329a671eecc3c4d1f8bf24852669c7bb1c391a463c786908fdb1edc3f64cc58e2e521a660c3e3262932de0299236994f013cabe452186ee1482652c2232abd325e01e969c991f) (q (ReplayFast.packedGroup 6 0xc04a0b8989130e2604905929912460fc41fb8bc3175647241d98be68c1316e4304497988861e1c39786b7240260744999363241625e494c840b0f592a2633485b104d1248e47193630e26193c22184a712464b5ca5d84d3038a3b8c35f809503c621cc127496595124b2c4cb9363279a16c42dc896517bd2a262d88c1c92cb17840c0493596162f42408c2e90be609a41d186a910210c861d182690642505c4c0920b1b6624d49658c4904d20c841d18a891b660ba43018c1f074609a454483211b660ba430285f31b222ff249ac2690f0e0c841d19417130e249c4b2876907e25f2c1d182690642505c4c3896507e247246d98c48864309a41748a890c0618144b285f307461dfc3b48761180227dc61192dd189a1aa440883f107ea2f5cb92832124d60db40fe820d126920463b3876110212a263bf8c3107462a241344d8d9b1a043c6f4496584d20e8c3bf896518622a266d98c2c92cb09a41d1877f12ca2efc6d98bba92cb09a417486030c0a17cc1d1877f12ca30046118d91189a1aa471e496587ee0e8c1348381021e19a41748605282e2a244c086e5122a5fc40b8896528d22f124b2c3a30cd209a4a0b8981122a2a2437297f102e21e1c38992d12f5a0ba42fc81810c06307c8a1946917a124d61d1866904d225944a08935279a204c17485f90302180c30285f30efe1d9c3b09417180227cc5f68c230e8660a40a085a301a211ac0464e6787920fd49a74e4987920fd4a034e3d87ee5374bc24db38e261adca0b8d138e5e1e1c4c48987130224a4493920b0e961eb4205866e95174d6c9d74609a75e26049058987113e2624471878707ee0e0494c85b10b7e1b9439b84cf09a61824072981495131e1c7729298916f1adcc314811a55611742d14781980e180c60246698efe304c134878707461c4c33483c907ea2044a0346698f0219a4408c72f181d1e0613482e907460fc43ec83f7178e2ebc79797250d520f0c65e93888cd30e8c38982690f0e501cbd88c0e8c1f24a46d9427384ee038c13945518d7e089cbe0438d81d6039413a42eb8aa23c72174cf2b05d6156c1c682e904d20e8c3bf860f15162a247178db90e161cbc35b8d131e2e265c4c985bf26c624a495d92010cce51c42e8843d044e071c04e810d116d183e3078f2b05d6264c95d85d928e1183e1c682690f0e1dfc3ef9311189a1dfc1fb83b3177d178e1f894c08bb305c4a3442eb871a1dfc1758c30871b0e8c134838d0f0e1c4c174946107e20fdca608ba88a633b94988438d84d23c6479581810bca0e3222fc46f0a310e36134878707461c4ca30838d1e5609a43c3941307e230ac98891c913290e361758f2b04d21e1ca0982e907662f2a175c2691e32178c79542e984d21e1c1d18f3f1e1e09a4087877f177e0bac13487871e561dfc78c818122720ba490385b112420e8caa986a50f02493c10b8681124e0fd408783010ed252b43d6899306ee0e2c95d9871184616741c686693122461c104952729b10e362b98c3123661742175c2690f0e3cac3bf8f19030244e417492070b6224841d195530d4a4b5c10b892707ea043c3b487ad06ee0e2c1c685bd30e20bac2f08e4885d71a943ea860f0bc2167471e8e670e16569c29887ff0cce325c8c842e9a3d609a479587670efe3c640c09139124e1e1c1d186a9128625949ee82210e661a3422e85b11d7e0fd43ef89932576043c3b091ed1846168c30a89f1186230042ad97e70956117c2ec82eb05d205d440851ed88ba1dfc61187670ec2568a8f5c77f18994726493894304d20e8c3b4876112ca60cc9ee51b3a50212ac5f68f271801450e30a8d90a2730fd44ca94ac9e7f09a41d1877f07920fd4bd88c529e631dfc5f64f2b84d21e1c1d18f0d1e560f24787d3891302482c7874f2b978e1dfc60982690f0e0e8c389941728c22604905931107ee3cba78cc2690f0e0e8c78c838107ee5eb42dc8c0e9e333cac1d18ee51e3209a498885b9178e3cbe5d783b318193cae134877f28493c6613483a30efe3c644c98813284a0f249c44f1984d21e1c787c3f50fbd24be1fb892e9deb0fd47494ef3a51e4b7a6efc8e3094e3bd46ef4ee38dde3bd2763c3f725962f42757d20f123a5252753c60517fd3a4e96f87df0dce53c2744c1870bbd27b604288ab811206fa43cc55b088615ea3f0c10302a2533235dc4432b8252ea134cc110fc230bc2f38c5111560e8c38989ed0f8226249b1826910f217f435d8bff074630845f58e0f25ae373e3538c4a93db179461d46bb84d221e42ff88ab13da0e8c35d85e717d521e63bf8c570746505c1348c510e5e260490587db0f264b7c1349311177a0fd478746bb8e16110c35d93ae8fc309a41d1887911561c4c3f08ec71e623c5475392bd1de61e4c3c78e931b9e36f696e8c488fc309a443c87e10bf230ea3f0c7e104d221e445583a30e263abc68f8ea3282e4af44c08e752416255498897c325ba3b023f0c26910f222ac1d187131e2a2afca0987930f1e1f847448ee31b7a4b7479547e1915609a439789771326504c3c787930fc22ef4787cbd50766312a769c70b088612a4940853726c921e63bf8c5704d218ac1d183011e1e505c78a8ed318a221e45f54ed39e323b4c62883a3282e3c9c4c489290eca1d8cac18c4b2bbe2e1a78cc2691e1e308478ac791308d3c3e1348f0f07e2) (ReplayFast.packedGroup 6 0x15b42b786f704c929b62ad89689423193c5084a0b8c9e1c4c96093888eb71d643a9875b12fd27a632c86570da525969d7935b2975229e12483cf07ea229a49ac70d0f85247e48e8999123e4c8477a439984860e62474c23d03e922f611a94ea916f071419b8333047650e23bfc0a100691a3e3dd98888cd30f1c1d545518eba1d541e484c187ea11bea878f1f2f021f0a1d9d2791e6a16bc77b43a3838a011402183348653071403e8045008601ecbeb42698aa22f22132c4c1096a22f20e2c269038a16c4132432180c62efa174cbb32aba2eb20e2c2e907660c8413281c504d21d841948da9258e018c703432984d2099433481810652018c5dd4329838a4e64132826907461dfc3b092c7065211bc6f78e031c2919a6be381c485d3099417489e88aa3018c5d844ad9796018c5d9446f9ba2018c71743b3876609a41908265038a0ba43bf87611b4a11bcbe3927888df36b496380631c150ece23785e504d2071413283b30efe0ba46d2846f06421d84be38da1258e018c6ff446f8efe0ba41328da5076609a41d186b70e160c840e287610302505c4c489871252249c50597850e822ecca798b051b150ece13282e90efe36941d18265282e261c49382690d6e5e1493c832104ca07141748761267a1d04be388e91b150e360278ea0864309a4132832103020ba426a896103890c8613485b904cb303c1c6826904ca07143bf85b506423c34134838d07461adc3899417131224a43758bf086430c84602438d84ca3022190c807273109961d18f0d06420e346fb8265282d0e3678683a30e260f243e18c0f04cb261c4938989125209a478683b307461c4c0e282652f7e11bc2f38613071911be1348f0d131224a41d186b70e260ecc398874b058a261c49397bf255e11bc0e28d97194610041288cbd2afe3aa2237c2691e1a0ecc27783a30e261ebc19081c50c9e12ac3a08bc707921f0c4c4898726c624a44938c0f0d6e1cc478082650e965efcbe086f116f22f741628baf03b2091439482990802545c15f441d8e524a421d9c321178e3c340e2826907462fc430c9203181e34f45d7438da40635fa190d41f038909d61bb93dc84cb1cc445b41c585d2071460a41c7893611e20e2c2e90efe316c1d1941705d23154134868f064216c40e292790e620ba40e38c031e4e313a0e3c2e9184907161348989125219a41d18713038e1bac0c0874b0e9203ac9b197c1044a0c843328441007a26043d782e90c9e0c042df89fb103a21dc0e289510956178461941c5844a09940e281e2838f09a40e3878d0d1e19a42d8898912524d8c1d185bf04ea1c4c3a5874901d65f041128665088200f4408881f11ea16e429f427585d22d5457f8a6d25ba2b220e3c68f06420e8c389866913124d8c332843d08825f0401e8269130e249c2d88929130220443d782e90c9e0c043d685b924f216fc2b985511ca2071c1d98275254a1d24075846f083a14fc1c688f515fe207a237d7c1038e154401e8007103a21dc95781e2871b14fc1c688f51e4e2d5440f441d8b7e1ebc4fd874901d600f479b881d101221dc25681e304ca25421c6c53f15924cca13ac987124e19a4134978513124d8c4468929131a205c1d187130cd21994220868f04d2261c49387ad0b7e1ebc2b98e510dce09d41bb857924f20c84be081d90b620ba41d98731071a36546d78f271b990e36174877f0ed20e347789871042e36c43ff9114871b1cc439582e918060ba43b3876125ba12c430a854516ae2d4c28c851f0b4e626c23780d319d909d61d186692f82071c134855106ee00f438982e906021da43b0804f03fa0cf4103887d10f621c440794d907aa0b2413a838d01c21d4420e8dd307e20db2347c2e90d1e1cb462a468f8f5e0e8c1348987124e19a44c493630e261e2433285731ca216fc9ee844112522514174868f067a24d43a48c54926b09a43c48669131225143478987124e0e8c9b193dd0aa25f041748c9701d64a9462a432187461c4c334898926c6199422097c1130e249c494894510221ebc17482691cd20c8473187890e5a4ab49ee8cf90e961d2419e821d0b7e03ac64b4923836213b2408ca8b25ad19a613483a30d6e0ece1748c5486430c841748bee86432f741908f3107660e8c3898269240617cc55f85b117b618845ef4321864209a45e1806317550ece13483b324f118262d88bde87671ce417482690ec20ecc39c83af0b6239121d9c4d52b7d0c863bf8bed05d20c845f743af8c2e13543f9432187fe2f74a2383a30e2609a44a585f30b622f7c5f096bf157e2f6a174c32105d217cc3bf83af07662c2c5eb43b3875e09a4190866905d21e1c1d1877f021e0fd45df8811076630049eb873703024a642f0899717da4d8c30443b387ea0ecc408c3af04d20c8433483a30efe3134408896487670ba42f987670efe0ebcaf38a8918450ebe13483210cd20ba42f9878707461d9c38983b3021e0fd41e48e49269e0ebc9c4873702e226242ef9363096a12ec5ed8bfb175a18266ed92d6876709a433483210766178493c43b384d20e8c17485f30cd20c84491941713124d8c38985cd1b22110c9e692d729761a9435e86bf007a18242d8893505d217cc3b383b32aa6579c5d643b397620ecc5e44d9186420ba42f98b0b1785248e174832104d219a42ff81810bc21cdc3c387b10746)))) (q (q (ReplayFast.packedGroup 6 0x1ddc1d187650666044c954820d0cb20cc491d80a7041a1bec381973f25e7100c16152eb96a63f52962c37903c2407a7eacfd5068640e2960cebf20b14ab695690aca5574aac8074b45968a08348b6956ea5731254a7652ada16e1a2c82052ab9ffe1a2c80a52a7898a11625abcb572185494e3899729282d47be813968f20793eae32c865d2c2d3d16851866320513bc652483d5079247ba727c5791f55356e7be85791ec92d5e823868b21652d1632e86571de208ec0fa804924a62d143ff90c2968b197432b8ef1047607d4024899d063a011432c8f451c9e356c84783c9168a1a9c5ab8f4917a1356e32b86591ab53d1632b86591e9e3d143548c509de33bc42bf87ff1de14a4611f97eca507586c7d4526ba18642ac33190309e1f3c3c80a4ef1a4a6195c86190ab2062198c7788f449d573d147558d669e931c0c3bb8f48a4a7196410682430cae537c3694ceb998a33acbca52378486358a914c24113d13afe32b865d1d7d485620a907ca403195c62351fd878a38d28fbc3d30792340234cc0410e061ddc34c83bf23d6030409992a8a3df1bec38087770dea3404525974118d547b67bc907d0992420a8f5c3c907aa322a8e4c6570cb617ac22c51b3855a0dd28c8d61d1f8546367b5900104da3ff2514ca29144e5cfa7f6cfeb1fda105c7f25187835e3c028a1c3872c5144e662e8cdb078e38d288ac083010e06fa887c2270456407280dd01b0cc640f2801d73f07813efe1eb936c9e9733643548cd4968f1274ab74b458cae2d1c5a286fb0e021ddc37a83c92e8238aa7a4d73f077d3cd63b5877706de0a9ca8a4f0fac4e3ff2731d6672011356ebfc8f4a846342b485184c91efd083679a8e630cae3c3c26a8ebd1e92398c79a8f0f0ffe012426a8d5b041a0ddc32c870b04623b1439687892ba93d267318f351e1e13547664f3f85be0f341874f3785be21aa79ac8051e5d3cc67d7857920a53cbe32b86590d9a3cae78b8e62841b195c32c86cd04193c9e818905b04da3e1a78fd03120e20c2c7e14f1d8cae196404280830da1071e32c865b038d0836731820d1e1f34e46adc6591e1d08c61658cae841b398c118820d0afe356a78cd27720293c5e32c90c31e1f3bc435b86a71ea53bc632b86591de1356e32b86590ffe430c8188d5b2156198c778d7f51e91356eab7849d010a022c85d82d914cb1d1c82d42318cb201243ff8e452185083619d876b0eee1dc432b86590cba1d9411881f724e207e40458371009208340a193a90ffe2992106c65d0cae08c40fc80451f7e4aa406080451f7e4aa432e8657046207e4024927103ee022cb37833b0cb2196c106939f0ffe034c23c8a65a18641c482390b31ab60e1c3459732841b029c1064231808a3efc3bb86570cba1d945328333046208e4a6b81f500923bc40888f0d273e062c3ff8eb29de31dac38187770dea196432e8ef09e1b1dac3bb82ad05520db276ac111273d08c63bb876514ca0ccc38186570dea197411881f50536067c78042318eee1d9453283332b263244022876b011601d4041823106e23b54780d62d2012401420890009dab4aa432c865b0316067c9cf81bf028e034c23c8ed50ed61dd432085a29dab423c838841120b5299673186570cb23b5477183e72186416c1658a649dc7195c32e82831d7f08e40fa44cda02a13348004eb3a11e3aa68388413202d398e7318d671d5238c432b8f450cb23d3c37a8c510d523afc2bf96009d57078466b4e639d5238c47318eab0602195c7a2865d0092335c0fc83d103c20f948114e639ca2398a754c6570cb23aa43668e629d533acc7548ee31d553bc6b3495149dc70c0432b8f450cba012466b81f903c2407c1c38c509d67359c7598e511cc60fac7554ed587d61ffa731c6571e8a19647318f4e9d57200c26a8eca9d533aa432b8f450cb23d3c7558ee31da93b96006978e9dc7195c7a286591e9e31443548ebf00920fac9834ed58cae3d1432c8f4f1d661b3462886a90cae3d1438186f51daa26746b3902f03c2335c76fc1b105313b561f58ebf8ffe34e2759cea90cae3d1432c8f4f1d57314435486cd21153aa61e383c919ae01247ac4e898232540a731cc510d52430a728c6570cb21b32727c80309aa4bea106c6fb0e06083415e4e2f9c5e30ea6b1c4a113d1356e6b48d5b0d52358a3fbc6170fed391662c8c551c7b1abc6274e2f83023aca705c70d2579380e0c08c3a9bef127cb894dd19c9e1f0a6d7c3c90f8536b638c86af2bd64eba6afc7610ece357a6d4d10b09f247ca6d0d1fd23ee13cc8874d97a3de463434586d523f536563ce85671abd364639f84b10a45362e9888bd09aff1cdc7554d138e721e6c6c1460f8e1a1cbc3c38d130c1e101420395d48c1f344c386872f0f0e19bcbd5860f132d344e3868d130f8534f602296c299f300c423b4aff97a62bfc67c85e51a79357e02a80590b5934f662a8c390bfe332c5fe4cf995fe31542f28ced983e17f461c4cbda786033257fcbd307fe2f4c65e818715fd32f665e8ced0bca30e2676c5fb183d32f65fe85f32d6212ec3b68e88994713546074c97882a103c8e74b538222513a585cc2f0bf23162582c18724252bfe69886fd1da92b260b4949e951717fc5ff4a89893211ea2efc2df1dbd15be3dd90030bbd15b60e287bb0ace18743ce8d5f1a61085610a977c84cb) (q (ReplayFast.packedGroup 6 0x1d9419a815b2caa08840fe804f1ebe19340d083812156008c40d881f101e01bc750887111ea21ec47c826323de08145b4871721521a2c35390a30d56126485286330b9654046a697150a86156426a8ddf10d91aae32c865b08f615f42ce90a70c5e5c52011c6570cb2120424a932d2151000e1bb88a105120d0c7ec8fb9204e0c2c0e1815b2caa08840fe804f1e2e0074011810102ce371c095883d108621ec43a820523de068400192ff24661aac85448a18eee1d9477183332cdd0a267dc815b2caa08840fe804f204e070c185820310fa21ec43888a123de0e3c0d08e51101e1af4854400381f6068414480029b8f39443d590a886ff1204914935480074294110804f071e2284451887b0406000c0e192ff204e4d54242804504724924851428981f60884027834306fe3c5c7ec801d004604040888fb92caa04ac42192ff09024da49aa41a1844201a40328dc9204e070c77890531e3a0684806887b14de080c7ec833b07023c5c0b3811102324c8c7dc8ff30c56052c2be96a3108e23e42e441a190de372481381a11f36036406f8f7d214a0a246e34f1786760d0ca178fd89b8f3c7480680d721561924ab4428984c60a24a6c830720f9068678e900d10de371c4508dc9204e019411082ad212a0cfc202838f20fa0c2c0d08fb89b8f372481383871b8e53647ec82c920a63c5c8068f1d881a036cb3c90949e2f0ddc0b386572646069c7be80e5214a5ddc32496229b9337248298ef181ce038c208900d1efa3b7e0d2907c9b930ddc3bb86570cba1d9477194d72cde41f47be83330826039480690ab214a05ac32493229b8f0ddc0fe81392a2a0e041c38221204e47bc0e194d904060b24441905310a2371c8068dc9214a03946e6c1a71ef9372632b86592eee42a435486b71b91371e20980e120fa3c8c7be81ab1f71367e0ac812a9ad33afc13180b69a033eac76a906716bf105c8294b4584e25362537c2210686080a524c0db01ce3e4a514d5612d024182513c6a90d4e31422cacfcf02223eba09bc1370ffe3cba195c74b254624d2106c3f317b104de024859506560fac5d3865d0092195c0fc8595144e1c0c3bb813707e20f041068b4524024b145144a27841a2d1432b8e2b258a322a195c20d026e0fc45a287030eee195c32e83b91c56322c19581f9258a3402195c6fb0e061ddc3b2832b06623afc15d4595826e0fcc106cf2f0b2a200410684d51b3d16562ca804916d2289c2ca80491d7e083463c81370cae371c5a2906d205e10140f08ef12115289e10686591b9a195c6b48dc68b2b083432c8dcd0cae371c09b8b450b2a35a4836840b20b1165609b83f1041a1bec3818699057504de1068659026e373432b8dc70b2a1a9451383c31492375c3899389131224a453782c516be374a6bdcfb1082e3eba537c7030dea083432b81371b8e29246eb85950d4a289c1e1938913124d8cbe081d91dbe083432b81371b8e29246eb85950d4a289c1e1938913124d8cbe081d9168a1ddc3b28c7916d2331467783350342461a524c595009204dc1068c79144e1a9432c8dcd0cae371c6ea87892b3a3bc2513c595041a04dc53786571b8e2d143bb865d0eca29246eb804918f223a41988cef144e4db2524c6a5041a19646e686571b8e370c0ec8a49058a374c39692a48b2b083432c81371b9a195c6e385951ad31aa46ea4595841a04dc32b8dc71ad2375c0248c791af6165481781e11de30fac67745958092195c32e8ee303f20f7c2ca4d7b968a41b4106813714de1ddc3b2908b144e104496083309ad3083409b86571b8e35a41e1938913124d8cbe081d9035e083432b8dc7168a1ddc3b294e1241233ba6b4c20d026e29ac537908b07923d246bd4a49841a195c6e38b450e061ddc37a8765052e0cc463c8fbf19dd04de524820d1ad23b5409b8ee3168a1ddc3b29071208e5fcc1a1833516a63f8276ac6590cba08cc10c4dbba62a4012524ca490ffd35a61068ed51b76100c09b8d6907ba2e9a76aca490d4a3b522cac7030df6196491d85949ad335a45248ed58ffe3caa6b4cd690602587c09b8b450cae0f841bc901f301a2e2a73dc0430cba196c0538113006936ee37d870305761a6484d4d6986f22d14106840320c9292609b83eb168a29248328137041a4faa635ce7b1ad12da678e97f694930834bf946998cb2197411b8218826f04dc83c8b4520c21a645b48a4927023d22524c20d168a31ac830869914923d22635c77720c219643b28331066648ec9754b69841a100a525c7770cae19743b283a306620ccca6b8ed48d33015402b8fd4826f2d1432b869916d2008c039938b149604dc4594b698d32289e5b48049144e292463583c71e923402513c3d1078a289c7a48c8a96d336ec5b48d6b078a3d2471a4dbb87a63bc25afc72d0e951a6610686590eca2d143bb833124761bec38186570cba1a6403b807500a607d415e8049265a2d7c3ff8f168d332d143bb876506660e8c38186f525f60efc7eb87bf079247ac34c829b2b264e7c6fe82ad1b76427a7ebc7770e064bec1df820d0cb21d945a2833124761bec7eb8e3500923afc2ca4fd7a5f62d143bb876506660cc41e38fd700923afc0d18f009faf2d143bb83a30eca564c954820d0cb20cc491d83330e061bd466d80c1273e0a6c1568b5320ca40ec1a18fd6a62b55047ff52fb968a) (ReplayFast.packedGroup 6 0x3c83380fd034a000c81e8ed51e6a059c05081be834b372481386d11fe60414007906702b6358c0958843105a414c0d28f7d04da35a20d2d053001e419c0d28dc69b931b447f98105001e419c0ad8d630256210c41681250cae197445081f920a6098c6b48f7d051e371e208907c9ad3024c07180b69ac71b447f9800f20ce071c0ad81250076195c32e830b0612409c83e88a12c3e07e4938828f20a642a4131903d1efa038c02796711056125440f46d18da2064480646d1801e419c2068417212a414c15380032079071e32b8659043608bc85484a10da1033e38a95c2801f003c067900d038e414c0ce921496d313bc2314345833a41f2144c22d2ab1068604880b681ab0a641f740cf8322071a050c6492155003e0e381a1107e195c32e800f1efa010405094d70332409c83e830d031a40340ac812b0202040c95480551fb1003e06781a1267e03540078f9b01220a2405b400f81aa003c06792372152071c0d0883f00a63724053902704522da480681590256040408192a91fb201ec24a814505520cec1a2903c96d31ddc3b2816f24864c1206ac00f019e03fc0e381a1107e1dac3ba806501c20364095900d1f360404081816f2ec2029c7ec80d5028e141c2d1400f838e0c044ce9027061a41f400780e1031e4032007c301133a409c0679237215208a40e381a1267e2da405b800d01223e6cbb090a7260a003c0d0883f0076053c0b4816f025a12547ec900d0c5e16247ab971496d3033c144c2632521071e0e381a11fe6041441f853c838f068499f8ff3038e3df45b4828920a52da60718d692ce10a26144900d060205bc98242899fe6071c7be80cf03424cfcb3982631ad24a4482941c79fe6041400780cf034220fc5b4900d02b204ac180899d204e0a240e38229246e42a2144c0cf246e0a22007c04f001e3eac81e4b6982ba3b7c08281a1107e04ac180830d133a409a29ec15d0255071e7f98105034220fc806815902560c044ce9027061a41f40e3893720a5071e80681591fe600ec073881f106e373401d900d02b2039c40f8863019e58647cc90a6819f00ec067903d009e1aac5b49053043e371c8068159214a358c0e3881f106e14f420a82631ad241f47be87010dea248c0cc94fb1fe63736b428f9a9b8f2da482981a10d564cfc6e68d692ce206447f94d698cae1974131826d2a12409a5b4c1a110e2033c81e86ab267e371c7cd8f1d1efa02446b4900d016e098c75f8b69204d35a66e38f9b1e3a3df404881a1019e40f4355804f038e429499f803b02b235a48139709043a207c4318837019a149c0dd4f1d9b8e3e6c067903d0d56013c0e3803b0cae1974a6b9027043a3c740cc8ff3012e069480681592e153c7632e865729ae409c0d0883f20fa0c340cd81a71fe640346cfc1051b3d3c5e186812a9b8f033c81e86ab1b92071c6e3900d02b2409c10e82ad212a0d1419d83471fb2377e0b498109b93014c11f81a1267e195c32e8045133a07d4a6b830104c63df4aa2967102a23fcc7448fd89b8f068443880cf207a409c0d38f7d16d306a483e827120651aae85280e501d23df40d3900c819f071c85280cf01d6037c82982a91f35071e2408dc6819f033c7d5835b1fb20544007833b00764bfc4278f22819f195c32e86ab109e20e45b4905305523e6cb6a80cf1efa13bc27994d72146409c0e3822921512da67d58357212a195c112902724e20c74203907c965b0cec79141a190960684355c6ab1f550686425803b207a013c0d08b691fb205446e48ddf10363c5c59690a49e2f2da47ec81031e3a212c24c8f16965b03ac0749053165a403278ecb691fb2212c081876b0eee1dc432c87652c4a4ea478bd6a52145377e7ec86590cb612046e3923721521224851847b0afa20a26e3c6570cb2377a5b4cdc716d2414a778c8351d430364b6a4dc782d2068481e804f00761bec38186590cb60b1410f82bd029605140148ea11b8e021406880ef01e611e480690a521460564b194dc7834205a438186fb058a0af40a5814500523a8481e821f009e00ec32b86591de240340ac881b0902371a778c16903421c0c37d82c5057a051401480d502963a8481e821f009e00ec3b581bf0c2a4be40ae8507103612448524ea18ed6035c07580d5214a142428392f89bbf4f7c9aa4d638cae19643a386cd21512da60b49811034340f443e876b0df6195c32e833b03420d645b487fb2156394485482230406070c813823b03ea01243ff4d4d81ca206a5b4c15d06b2425419d887d0076195c32e8dc916d242a424a80230406070c8138045133a08ec0fa831d306241f46a68f9b01ba03646ef4d4d80aa196432d8e891fe60e845e8868b214614542ce847e96d335340b480550676013c43e8b690486195c32e8045011a358c24090a5103603940758ddf9efa535c8294dc9844639448544d4d8cae19640428dc9044635326e4c0d7010a013c32b86591036371e24a8d4da7be42a25b4d707204d068619d884b03411aae1ad833b03433c8c7ec4023809e088c40d400f809e013481e835b1fb1000e0b181a10006008c110804f0cae19741a28ebf29ae098c7be80391036203c99f887b0406003c05b4345809e409cb3181c327a9000e001833b06862d4c7ec4289892a42a2001c003201a0ddc450828906863f641a2833d1f72409c18581c30eee))) (q (ReplayFast.packedGroup 6 0x3ffc029865d0cb6029c74480351f920404653cca714370d1c156900a899b404468d8f6b01ca3ea480a84930d563ff4114803d00a6011c38186f5099a463414c8a1b1aca3a247e481510cae196c95392469acb286c7b58fa91fca597cb384199a0163ff41548fff02023ea43ba87771f92048c1a3819929d2402441e8f169a37196c32b96588da3401480a87ab0da11aae80a86ab200a08bc5a390110926195c32e865b02c61eac36894d71d7e3dac1318459249e0394262900f00a2491a368c4cd18a11aae80a8b472022195c32e865b04762674b2981f506020c747d4815d2cb200ec13184930e061bd47b5829b01ca551401182a91ffd03260079017000658c400180c91f421aac31d86d098c319646b28d548da303bc455956e8d57472486186ab0efd03265a38002801f000c32c80c909de49cc630956f093a003c368863b0006345e4f6956e99e713bc2ff974e98c319642779273201e13cc68d40c98006195c67980c9249e403a064c003168e000c32b865b2db6069c59490b116be345424987010df6032428e80df18c1345632b924f215933ce0018cf31a36068cb188b47216e122422e86fb01921c0c7de8dc91a2a345c1618ed506760d6c7ee954f10964cfc6e34d1781921bec38182be9a2b4264380845d0df6032428e906b1a2a102c82b4d15a0d63ef485b87770cae19643b288a120560cd41858d171a2a1aa468c4dc99f7a1c0437d80c90a3a1ddc32c87651b920a9c9568dcd20d6228481583350616345a6e6c0fb0cae196c22c85eb2479372601d90b70096032482b966d045a057440f882b1b8f195c32d8459098a13acb848f809ad3059c0df4d63890e5d6268dcb47202134061ad8faa99e7000c67980df0cae196c22c84c509d6546c7b54cf380061c0422e86fb0192149428e848501be195c32d81a708b231860c881a90346195c32d84c50bd617bcab796db0112022c6798c612ef63d92679c70326464b82630c03b0096195c32e81f518c23fc47bc908b2046025c05c815d04524d2a630c7650eee0cdc38183bf18c20c34bbd8f6c98c333cc68d83cf18c12d7e32b865b08b129968618a6521752ca632b924e8c83190485d46d1a16a13cc85746aba17618b485f464982ce527a0e3c05502321b42007c4f709f242b2004d523016d000e0018fb9034640340b080031f72068c80681ad1efa065c7f981af20fa0024b39933f10c20384007862b0375003e0018fb90cb2003c355857d0c920594088859d214601442438197035e068c0d68ff320fa40347be8161007203840049673028a20ac486881f000e18cc85281c720ce594c1ad924120a12a26070935293d31dac3ba805500b216a2413c07500ee27a23bfc47b18751aae0018fb91b6219267ec80031f72065c0d18ff30c92403234cc05328a519260a9810900063ee40d781ad20fa3df404980092ce620ac413884d10e6215409d817706760f142098d0120ce40f4b2994d9204d11ee32b86591e51078e08892a8801f003c85380031f7218bc0f1400f80063ee40cb81af034606b47f9907d201a3df40b0800e88f3014c73d43458cb2196c54441e383464032050d33f2ce1003eb1a800984c609c413790271d7e414a003c5c524f21722001c003001e419c092822b044e414c450902680070284007906702b6000c7ec810300123df40f1812b0d56001a0f1c00f20ce195c32e830106160c24813907d051e07e2004c0031fb2040c02680a1214a003c833815b024a00ec32b865d01ca001c09583010616409c450961f03f2414c854935508f1001e081804d214a003c833815b0076196432d883d1086212497f848126aa1214851847b0afa04fc19d83430d3240f2001c0a1214a003c833815b0076015424880091086000c0038f9b0096206c4388649204e0c2cb51812b1fe6040400981e30da23df413883448da3197432d80410efd192605090a500061244007906702b6001c7cd8009108604943bb87650c920c04199812b020a06747f94649801e049445090530096419c0ad803b0cae1974b0f81f9215211e6131964e800f028485280030012210c2488055001e419c0ad803b0cae197423c9053000e409c0228e891fe604140958301061249c4b0f81f920fa40f48548263051e008c7be933f1ad1001e004884308f2414c05090a50006124402a800f20ce056c01d830b2d4604ac7f9800700263a2440d804110e23df413681e288f30154007906702b60494450902706165a8c0958ff302023a2403d8f0d0289000e007906701d6037c8298f9b000611e2004c0a10d56002223cc2a92079002605090a50922003c833815b00764bfc028804f0096428c81e8f9b0012126c85482a90f56414c3a38c50801300ec05090a50922003c833815b25fe012c7cd8051214600240028875105a235c09286590cb611e42778515214e18b42a086492b0e02dc8138f7d1142069c0d88f008c93012c7cd804f207a0b2c15490528143003c833815b024a1ddc3b286d11fe604140508301066a04ac450883d20a620cc3248b291f35192600781250eee1d9405083351142414c19990670cae19740798417201a42ac32481bf07ce021c0fa40a1801e419c050900d16be0284806800f20ce371c6b18f9a9b8f103415690949ac7028480686d11fe60414007906702b6358c095883d1066069606d96848143) (q (ReplayFast.packedGroup 6 0x2f4444183f90411214628385090ed61dd432b8c290c06168c60d4595824a0aa400186570cb2410c81690af217a198c3458c40868f12849144205884a118a0e3c125013e014c02092a90eea1ddc09c8123055a071c0808125055201947ed813b0afa0d1410283472d4a425a102c1012d4a40fa0e3c125055a06ac02982a90cba195ca6b806710a2220c0e382052076102481c42058cba195ca6b804100ce035c1a38343204a41940e1823f246e05b4102808d213612643459096838f220c0e38409204a5c1c81d41c7a0725c1c811412581ce03a43ba87771492373482b8053013e010495481250272066c0d68122824b071c092905b0c863022092c0530082027c9548595024a000c21b8f30838f3f3cb0c81c70eee1d943b587750ade18ac27294fb009217c2594d33f107e3b9405c4a4b81c2029423dd4b92d950ad6082817c80d7121497f400f89124bfa001c0032c62003c23d806b0452086c0018b47036a195c32e82b50c565544319902b03ea012440342b5800647243bf406b949611ec035806704360ad40018b47001e195c32e96511f822ca44ce81f50602098c5af8f852a8a5c0a5afca4b1f82003c15a847b00062d1cb288b29133a0c7484586570cba535c20a9058965301ac033800f20a23eac19d835b1d323f7a525c47b056a000c5a3800f0cae594c9279051032e3eac1ad8a4b2ca22d7a525d65320a23eac1ad8067043608a473d8f0d1f963f9c319935288f7003c23d81b9001e11ec15a8003168e4ae46b28d5d1652058432b865b149600ec40d806f267e20fc464845900062d1c6b2800f0c6642b4b25862b02c2011c3b58775098a13ac7c08d1501725c242ee800d00223e74bc780531d1216bc2d48b690c49292e007847b0c660ad40018b47257235946ae816106ee195c32d965908b23bb474f8f81098a150eb88881a88f7000c32b865b254e000c5a3800f0cae196c68d8003168e4ae415a8b291aca3b7c6ae800f02c20ddc78e8a4b1d3e11ec40d806f267e236cb6585431f76065c7fa4543968e3c8cb29956f1dda065c042808b0a8613cc7f38f8d0e8e3fac16c82a904c61ac47f44f2389de3ef47d3854309e61d1c7c593bb1f5d11ee6ae800f02c20ddc74f806f11b623e4489847a9e3b000c5a392b9056a35946ae800f02c200ec40f88631e3911ee007816100062d1c32c8f811efe150cb5e84f30e8e3e0c7b18f871ee218e4078823f05b20aa4003847b04c601247b784610d621b1c9298f2c9e3b06ec0074edf9aba003c0b0837700062d1c02386570cb655bc22c807709d6597474f881b00de4cfc46d853f215a3e04b658ff701725c2491c8f9d0b163a247ee4e9f807600f401c8edf1ec935766ae8d011d3d346eb2c965c9653000c32b924f001e000c5a390b701d259440b092b9216201445258f8500725bca525cd1b00050ad600186570cb6292c15a8b292cb23e126e3c10510412ca60018a4b056a003c5a386570cb611642758f811eea1eac31985eb1875292e3b587030eee195c37a86590cba086c594822d045e08a4111904b203e40d40fb81f51dc6228402b82a9149659a2594c21b0cae196432e906d045608841139059208a40bc02b8219055207dc77188a11e6a292e0cb8a4a856b003c0b08003168e4ae415a800f01c2000c32b865b2ade11649278085011613148588051248e49dc13182d8856b000c5a38dc720d60ad400780e10072058495c8b2920d20144aac88f50cae196cab78459010a022c26292470a86098c16582d920953bb67de81971fed371e15a80030f56472461d42b5801e000c5a396511e3a5924b25862b01c200e43b581612572011c3ba86590c6641ac3d5822f1a2a17746b290ad00a2556440d806f105620fc47c8f230b5e371cab78f9d00ee022c74482b50b524ab47764f238df61c04aa485c71fba15f402a8e890a3a18926b2cb29000534560078003168e03848098d15012600e432b865b2ab220ac6b24f1d801e038401c816100062d1c32b865b08b2493c26281972026024c05c882b1e3a556431990ac9e3b18cc73d4f1784864c0a786c6590cba594c82890290432162c1ad8fca9dbf3db4b298f749cf708bc114906b2ca640aa59bc6570cb21adc3578b3683c701540f14dcd81ce03847b84d5d80a2013c81f4d559c06302268bd3452d0920be074882e994f30ec0c08d2098c30ab45144b5f9ff242dc7ef86d130d90ad63b587770cb2197410c82b506dd1b46b3e90b08d571f4440340c98cb235546308a270d6e3572007c00f0192000c3238d16899b04249d9400f801e000c32b865b1f1e5b6c5a390150d563ff4114803d00a6011c32c865d2022124c2668b5f20021b440758ca710e65dac7e481112552027c8c68dcd046a59ea6e6cfff29b23726180927c994f11e47f2882b0cae196cb2c84591ed6131404996a096bf404432b865b16be0394b2c8f6a96bf1aac7fe82a91ffe133423c90152022124c114803d00a6011c32e865b16be3dac04f8035020204447e48157194d2d7e7ff804f1fca405480884931ffa08a401e86570cb6024c5af881b267e3596b7c845896bf3f940498fff02c6055c8028fc916be131493e8301063e54fc1389008899b405480884931f52346c7b580e5099a05743558ffd05523ffc0279015045200f402386570cb6206c99f8d651fca4a9cb654d658552) (ReplayFast.packedGroup 6 0x16363be867684eb16541e183f50b1a09d2326c3eb0b2919061f685ac8a4311e4046852113a916560e282ed1905148629083fb07e211e404685f32406165430289b908aa27043d292dd13c21e3c39989c70ab63f1c4f987b704ea0f0c1e389a10b5b0944393967484eb1e3c9658b25132a0b6c16f8927135251dc1d189eb04ea27722cac5f3240627e2290c479011a17cc90189f908f202344ea855707f60fc42f992030c0a26e422a89c125ba27843c7858d0a4226a22c6c77907460ddc4f592cb132a249c71c89e48a430f1465944798be6480c23c89fc8a17015c02987050dfa0b0a23cc4790a16274430389c28a17016402a85f30f4a16b42b389c30c0a276223cc059240e015c02980550be61d0c91884bb09625d5c9a486f705860b141f884790f4a16b46af940f2c22279c4f7958f13bd11e64e8860313b111564fe89d50c0627321a2c0f306890e9e24b8454868b1264283854e838f00e402596368333561ca9296a2824b1e7c99e4117a3ba5ea48dd40658e2a5822009c05b002601940d38fc8813b1e1c64a87ac80cf141404e4065802606b4009811700ce069c02d806500063ea47c785790206037c0969011107a071c1a288492d4a403a033c65d0026195ca6b805b00ca1dd43bb8067024606341568198822f1dd4009805b0eee045c80080dd1f1e019c0cd8122822f069c00940678082197432d86988027016c0328003086e1c0c37a812501c6142c0e38345002641548008fcf0b16068c0d48faf1e620a6c0819575016a3282009c3a7024a036402d80d7022e004c19d8ed5247a3f247c78a1b1ffd004e08b83a7024a036402d80d700260aa491e8f8e8027045c2858347038e0d141d3805b00ca01a403380d7000611e491e8fff2556403c212858b08ce5b9c46c80132d3511e608b83a700b6035c91e8fc8822f142c1a381c7068a0e9c02d8f351daa11e408b858d2009045e79a8ed5068e071c1a285210346045a2c6c659202a4aac3d58dca8a43068c45044799e6a3b546dd84792645071e3b58775038e16a223ccf351daa0d1c044816b2c4a22841a281170b1a000c3bb86570eca3f7c7d28fcb1fa211e4290458d8b1a1654822834320d9165632b84791815163600186571c9e15e493c8fc12c8a198c77441178b1a1ddc3b283350cae19646cc8d9b19c6045ca70458d800615e493c96451b55142e1d3812501c60364072805b01ae000c3bb876520223f747ce90570552410491e906b1e6a0d0c0df816b1f7a228419a857920560c2c6714479800610dc331901b21fa0d0c7e543a7824a039402d876b0eea0e9c2d485a70c2a02743209010874f016c1d386450c86405a1d3c4790c56049406c80e500b6000c21b86fb0e021bd427690111fba3e7431d90b50a3201a406b83a727723fda23cc62b024a03640728069000610dc38086f50cb2196c1a296d908fe13b47ee8f9d216e145485a8589074e3fdc23c8fbd0af2595a1d3c5890006195c08493b31836110c5ef41c789325892092c05b1ed6068c0928f7f0cb2196c0e38f83074e0d14285847e874f000c21b8d5b1eca0e9c7b3450b8a2a3e0406f8f62874f15f408180652a55071e0928f7f1ece01a43b587750be6169c7b28103000610dc32c865b2db23e146ad85890a1504967b38125038e164c7b28003086e356ca9641c7824a016c7b58f83074e3d8c2c68f8101d63dc41548f6f0b2a18ec0e345959eca3d9c00184370eee1d940b788a11eea3cd46ad8f6d066a0c2cb3541c780b6071c7b5458d9f06016c7b583a71ec6049403280690b1a13147b38f650206000c21b8d5b2ae9163631f8f671eca040c22e8003086e1dac3ba97470942356c2d48f850b16142e74e9530874f3e0c0928f6700b63dac06b80df01ba3e047b8863f0b1606fc1a38f851eca1ddc3b2808902de58944508f75066a5c3c7b641c781ae06fa092c05b03463daa02dc0690006038406d812500b659747b1834705523e147b781c71efe109434583a71ece142c7b481090b1a119c8c18fda8b1b071c2c58f7e8a17000c0e38f7f084a11e4bb08f651f06164c231d6e510510e9e070805b024a59741a38f8501b63d8c1548f6f038e3dfc345846300a63a241d344638006195c32c804508c62cd21d3c05b01c2049406d8f6305523dbcb2e83471f0a071c7bf868b0e061ddc32c8f69074e3de41df8bd107420ab47bd44638cc63db21d3c05b01c2049406d8f6305523dbcb2e83471f0a071c7bf868b00063b8c7b686630cae1964620405b81d2016c092882f0362420c15684092131078e2c4813c80b7036c092805b00060d1c7cf865d0cae535c7c886631f3e000c0f18579035a3e2a0f1c6570cb2211475b41c78a0e027202dc19b00b5045e00184371e8a1a2c80d405b813e049402d930c813b196432d973680b7071c0298041013e4aa4080812505520d1c32e865729ae016c032806900ce000c01f876b0df6193427785090a0e165428590b11fbe41147fc902f1ec210940f182ad03863f043fd909b026e1f5c3ec8851025620f442188d310aa202443a8463013a026c91f858d0c061bc408b83a710d921467e0865d0cae535c817830d29c224dc845450b8cba049432b94d7068e13bc28485070b2a1ddc3b2876b0eea15bc1548067000610dc37d87030cb20ab43fd83c1026e214480d86631e8a142c812868b11b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e020801f07aa27ac1c089eb006e007c00e9389130e249c3d887870082193c0a3865f0f7e1eb49ee85b10d4a010c4b482db008e0e8c3c18a3d146e334ca448a39281628c2023c07b00fa0e6a021c07b0086011c03e85750ae60e6c88d4147a43a0f5c1bd82dd2b35011600f80410e361f0c1e197250b2a0f3a01bc04104c6007400f89eb0f0e1efc3ea807b00f2010c023807d00fe1f1c4c38981124e482c01b82751b724c44a5689dd0d4a1eb420583bd0ffe0b6474a4037803a007c4f580410f8e263440b8987124e227c1ea871b0f0e00dc0228a5f07020fdcbc289a9269e106c24a8161045a0b2436282e712260134037404580fa01ec1cd801d003e27ac02087c71302482c13187bf0faa01e439782cb2f9a1ffc16c87dd233229344e387d68083007c4f5801d0082011430786a50d5e285caa98f071401011650c80418606007400f89eb0f7e1f5403d804700fa01fc3ff832900821ca43918aa916721b5c22188110d522d24aa9839b14be0e048e04041865200743ea801f0f7e1ffc128830313d61e1c3d8807b00f20104022807d00fe0a64b3a82c50786051c59c86d7271226044c6920b102e26a452f82752aa64c445a4414780f6010c022804700fa19eca1586a5073a29041c3911d0f5a41bc8e0917b060a051a194c251003a007c4f5878700f601e40208045008e01f403f872f0e1a0ca414c9675058a0f0c49a94072dee262413a89290e961a9435b867b07ee296a194c01d003e27ac03e807f0e521c8c36b8db3003a007c4f58aa1275e183c4c086af24162cd4be6955314b50c0e4f5801f003a01140238a0d15ba183c35286b7190a2b4a00fc64d105e27842d6864d105e0ca41b7858d07d2007c5068a150606193450c4303870e00743c3807b00f201f403f83032f5a09d49c243e9905e16342d6864d06520dbc1f4864114090fa600e810f2bb22464569436f8b1a00740208045147627fc51782510e520a6400f8a41058a25e45164329905e1634326801d10a20f7c1f48a05141a2854087832914020ddc1b7497987ea563a326c64d105f2d8457285ad156219962f592788c9b16b44bc864d00fa01ec4178301073a07840228665070e0f448bb4665808a0e1c332464d905e078400e83d10c9a276c1fa97a318a120be41785ef155920be41788510bde28ba417c01d0f0e01ec03c807d00fe17bc51783df14e2043c1fa8a5104ea0bb43ef83a3132a0ddc49387ad27ba20ba48cc91914a90ca600e810f13ca0ca416d83f5161e297a4f2c01d07ea01f403d807900fe09d400e87870fbe5eb44ca89270f5a4f744efc6a513bb554c5a449798b1a16b42f78aa0905f1a94aa98aa48c9b2b7c0218045008e45f42bc91128b5b27cc2c689dd0c9a0074020804512f2298c4178a1f04a231442d6872705320fa439783c3058a5aac521482f92f219344ef844300fa01ec1cd8045008e27944178a4303c245e24f2c043008a27924bcc9df088601f403d864d0736007403c897913f2098c16c838100820114023917921a609b48ca497992f2297a4fcc063309e2a0400f8a1893cb0fac19749df8c9a163400e97c315be2b4c52a810f14e6271c519837b07ee5eb456e46658fa245ea326c6650c9a2b7a23cc01d0f0e11e248cc01d0f0e01f403d807900fe09d41de83f50fbe265449384798f5a4f7435284788c9b1634569801d0c823bf43268a0d14e628cc1fa97a48ccb01f403d807900fe09d42c6801d0bd219344f28efd1436277c03e807b00f201fc13a9281123223fc48d93630ab600743c387b10c9e110c38a8eef279a199443c89690d4a0c144fc4a1b9472576453b49f9aaa628f24f2c58d167a290c5868eef03c227863208a1e93bf29fcaec8a3a879f48743e183cf1459276e1f28a8493ab01349e049cda51e4eba4e3c2ef065127065a78a17147a25f60f08dc28f4752d417a92dd042e1e8c4be49b98eaa25524d8c5372bd526a61fb8381083126862ff8d7e926f17fc39b95fe91b3193c4b4486d8e324f3a428c5952f7120be3eb8a4306f2298a3ebc381070e28aa34dc70d157d1a661f88cbe803b01ec03c807d00fe27f400e8699138e27ac4dc896100c626c234cc9eb138e343c2dc89c68d1f1efc4034479aaa62b621dec377070e28cc1b7c2ed0745007600e89c6803f0f8c2d6401d88f200741f2801f16c20dbc0ce94bc86df135493c414792e215dc435401f88f200740ce81472979007623c83ff003a096c1dc83bd25ca25ac3b7801f028f1efc6d2401f803e16b46d2401f93e61d0403c801f00fa01fc2c682d90dae0afc15d968b0d36086200ec79f0e82524c17a972507fe01ec00e807d1dfa0f741ce836f028e32c44034479a9462bac5358b6508f230da004c09101b20024b6a447996ca29ac1948d6105de2a421daccc5079635d213ac479011a17cc901827513fa1a3c4e383b5139a16c44f543b58bd227cc96e89e10e661e3c91183b520e626e21dad72507f60ed4a2a468f938217fc2f289da8a431e940e282ed0d1d1156221921a84eb09d42f9920308f2023429089d508aa27f430289c10d3226e412d94b5033a573a34cd2dd13c21ccc3c7907313e519de38692d084eb17cc9018479011a275422a89fd0c0a270423c808d1dfa27542f992dd0f4a1edc90189fd138e27844dc855b0ca21e3c13a89a905be5f744c983f52595) (ReplayFast.packedGroup 6 0x29ae53585f917e90ace15993970e0d38261e68de085e30bc40fa498385be0f141d5468d8c6a260c3e143b585be0ed22c0c78b12864c042c0868c9bb3248449386670f5a07641bb83309b9b1c3c29b87509b971adc55247dd8952110ca5d8eef127618b447284ce898f289cad0959083af1cbc12482cb07ea0f1c3ee81d72a26256426340a78e7a096c1fd8217296a1e8cbf580a70585370e00b82069b770224a1a46db8e1e14dc36d471d8e3a4a5a5a6cd831699236616f88d89b670fd494c9221296d36ae18e81f284a7094cb954d9b812605da6cac23f04760a526c2c0d92ce1360601c80e325fd35d6077968a9ae3055c243858b000d35960ab85c926ae0e8a6b1c0e52d951f6e3c385f90fb528161e68a049abf12a439793f09a971b943708d4a9aa35b3426491249693061c5a44d4f9a1e17e4a044a9d9a1e17e454e4d458f0e1e3c6254d1b8bf2343c3ef92df123a527268bc2ed0661345601d815901ce203a0f1c10903c5259e06c93451d411f8e3c98d0f123a17e43d8855b0ba21b9437487e312ce264a687c5f9133252b473f8c5099eb1264283974483af092439782cb03ae5f82679c4a92bf64eba678c4d5182533ae250855499a70f6cbd9825505de51ac39181f130791a5634a923a99671ecc6c0445181fe19f422885529963306ca0096f4994b431c2c590da992b12742a74c9190261f125b0c71316c24e22511c039007e12a43878a23183532161fb92ca99074594baf4c81807a00ec1e68d509837156c7b94b69862a4e1c13b4b61a6b62d825b2c55b1ee624044718039007e1c64a584b61807a00fc3354b5f87a60f246784b4fa0660c3443a88430021007600e8f488adb00742b64b49803a5f425a3c01d1d0d098600e826085ef007417b4b3d803a4b620f4c01d03d12ce600e92c2966b0074c2c4b29803a4cea592c01d2f112c6e00e960e961f0074ba54185803a0612586c01d24652c0e00e94c895d700749d14ae5803a4e9a56fc01d273d2b7600e92b292af00744ab4ad9803a4b4a259c01d09652b4e00e92a892eb00744ba4ab1803a4952556c01d249100d600e8034811b00740464aa9a1ae09b48bf40af815e130a552cd852f212a8636f86e71de61f02548d6830fa52a16315927883bb1f540ee406b80a201aa536c7b314d927760b789dc950303845944a7f80a2358a2efc3cd0bbd282e3d78a0a871b00f41c643af8faa0eba4a7c791129d29de2fc8eda94e71e3495a4a398e2e28e22c6c5290b1929c63de8e1894d71f54679420d87ee0832531c7151a891aee38a86ba94bf0f2c6a74a5b8e2a6062008c151002129560828fb6840b120c10240b1897a02c23d1c3fb0f45294610e97068fef1e743fb44358ad210d217cc2f926f529360e28c9094930714ac94331838a0cc219bc1c5066d0cce0e28332948718746ca4a41838a4f9a51ec1c5302d28ee2448ca494730f14bce44bf8dee12fa51bc7112ba128ce3d9989294631e1cbd54a2f8f0e5eb2516c3f72f890c0e72f800282570714aee4011820604aa002c4c92d6e20ac05c800500220c0a216c42d2db528ae50c8a1f8d2e4ea250dd69524d928660e2969e942f0d6c9f0406b81d201aa2c9c1510206164c36e9646942b110c67a4a0db08a0f241ea8b72940b204c90f82df2b1a1b7c1d544c18f221302500c01d0e06400a4ffc4bb2ebd27e63d08d8293e712c4baf49eb80b201543b087670b51279637986f70a3927860398071037d277e94095c725ad145eb7a928f1d6106660e181988a23145c2888706866b071419a49ddac8606fa4edd343000d271e4e392791cc9271e6048c050b6a30424e0c1c506b20e524d4c1c524f925e6077923c8b3f05a4b4a9543028a052c2cf95849233007493a92e890a31274417c0f30aa520462778cf32e9e17dc61947d7803a3b0a2a1c0390a850ad606d82b48f07036c68b46dd90722354bb146d78cc615e4691467b884a120c224464d8072039440e464184760c8cb01896c8b7701442dd85af1c35181e3038c168b5b122c24991e68b2b249c44f878d06f65e441a686a51d191636253873109f515ce75e82df076a0e7c75e81e10d4a15cc449922f2f2a35c4aa9928a8ae761d476643b5879609241da8c81081633aa298c01d0ee64ca4976447985ba0deca3943e9891a11121e7c03d297d0bce0e282f3066d0ef693c8e030b5e38221d1c157027902c612e80d301610dbe36e87c28653007402a9358860b4f1cbf84303807e132424593ec85cf0c2c2104147a33e433c138917480ff2c6c942955c80fb12ac946955c80f71e442fe95fe80f3255494796f4803f110c00f404787ee0b2c90697cc808b1e4c1e48b0280871cbc3a540418bf2247c73940378e5e4aba00fd21d26b6486a00ec01d003e27ac02080370086011452a810f14e6271c519921d07ae07841bd82dd1c390116021803713d601144c38927077a11e2021c037003a007c4f5807b00f201f403f804304ea01142988981241636e44ef801d003e27ac03e807b00f201fc02182750f0e01144c0920b0fbe0fc44c3892713124d8c01b85310c9e010413187bf0f6262443d683770ae625a416d97cb07462702021c037003e010400e89eb0f0e010c0238a4d1426261c4c089272416297c39786b70cde37643d64047808600dc020801f13d6271c515921d13124d8c66286b714bd)) (q (ReplayFast.packedGroup 6 0x11442a54edf8e863b7a647c085191d425e0e295b2898f1cb42634269980a09a46104cc78e5e331a84ac64f0f6a0b7cc0d921a91b31ed446c507d978e2f3c2218bc2a0f30fd45e94dfb8d4a57da453c70d0e5e229a656ccad078e37ea838cbd7078a2e92837c7330e371c6c4534a13a5ea264c4098a128f071e0c87d44fd8a4e13f2835c77f1a7141a600184372062411c78f926b2d1d3abe185826d18bd338689b913f0d1644a258ec003091e120c8584a4b8992292a568c381070e338254fcad1163a110c54f49778f260fdc16e8f02923f3abc4bb86e513264b7a2a8c05300b2146a1b7c55107ea17e468d891f13261744409836e92a71f144c089152416254a3f1c3f70fc5419e4c98d1a9fbf17e46164f7597d2149c5fe4f6f800610dc9aa9015216e3e147fc932b1fbd06667ba8f691eca3db40cc8f6ea0cb17bc40140ab81560ac282cd7092a463a8253cca790a6e0a4282ac5671c010a8e15182af0e0d414e397872d189d410e49185f09c7f30ec0c08e3ea08310942418466a07f20cc750503d95b25aba81dd6c721e90e961d28c56a06720a436e884ea05f13acb68502990be2184424933f2a5e04f27edc1091fb52046408974f14d6300a002c0e500093e3e03a8f8e83c705840f141d78e1e075a813c70d0dd5181e3028606875f1e741d74a3782a255e209fc151027d12e625c8a369d6308f47585025843a5d9a6d5c23b1b5528063bb8a00a03b059c991456d948615b221ac4b90869365e3408d9692330dac48c44dd8e2a137259ec02f1679391e01d8e468a8703842a14dad8e5a36b25a3c7a1168d07a639481e8964b1c14592451f8e021bec28f501ba26a44ec345912688f7039423d4da9ab42199a148c2911b51403e94d92a100851be637986f905754036b0a940306d9400e8ea91c5082645a2776c2d705aa0232178c23905e1397625e971e85e30bc40fd4da9acc239726d0ceed1b52368233fc1eb0cfd3fde06f80eb21e93fd612882bc9fe706747c64feb81c603948d44fe78e1a5ce449a4fdd89520c127eccb0f066d3f5e06d80e121893f563a087f4896b12d4a1e4fd18eca1ddc3ba8ae49f9f054c0af912c9f330c348ba4f8d9f1a3e627e5c7410fd93d5e25d84b10be13d461658b789a0717742f841d5a476075419a42f186660bc419741238eee1dd40914bf7961e0cca0a4c111029116b67c88d030a522fda145c5ad1ea25bca13dc28b04f521967ab88649f773cf47dd4bb797721a9c5db4fc78466075272cc6f50e060a72714c6f7288532ee3798cba85231adc3578e5884ff09fc1484d9386f2364a644cc5d078a38a48b98c88857b1d0415e4fbf95b214727c0d0b7205639ec7c04f0d9e1a30ea7a8c48f0912479279ecfbf237a10248da426784ce002277ccef91ea23cf26e3c1591b8d3ef638f97ce80c301840e98fbc9f7f103420991cc9a073e445f145db8bb614b46814fbba2c2455c202915c876f0edc3bd4f0f9e1e46345c04dcf80060a547b8904f20b239ec80e4c41abd230ea569cad318861abc6204ad38d6e373a091c12315a50bfe32d82fe9eaf3eec8da8415232d2c6636a86cd047a2c62432d14f1eae455a2d6c0e90376218c432881f00d616b27dec65d0ef53eee209841723353ee602792469f6f21c40f34faf80ae08cc0464fab81de35a27d3c76d2d613e9631791669f4310248ef4f9f81ca03648854f9d8076596a53cca7918753d8e0748f628343437c0d0910a9f370e848d043d987b202dc04890fe8037006c0634f99a2a2467c20991989f2708e411f832e9f2314dc2968bda9ec7036c8854a798d5e29e23a8c49d1ec51d3e3a886d90e9d0cae386832a9ec703e47b14f8f80b201cc903839a9f1b0b147c64d838e7a360a7c6d39d082a10448ad4f7f8daa344c0464f7d80b2125c0464f7b821258ea7b9c41523ad3d9e02b8f669ccb09b4732413f820604fa7b3cb0f006a074419b4f6380365c327b0d0d1001243da007c051001d3d7e0798ee49eaf10448ae414d8b3a05327a4ca4902893d160ac80a51b8e210c00588cd08893a0e2c58af69b1b36347414f2f89165baa6a8c48b084a3542796c6f50e0213b241dc4f32d6a20ec102431b838a0c6c3bd46758cea116a795c285307d3c8eab3867a9e3b162cb52918308d1353e2ad8d4e9e1b314429b852d1c752c0e39d87bd07722c0c3b78d828b2713e42c94015a3d215e400680151aa13bce87a84f323493bb66d084f709e24412554d0c509e6436a002c48b0009051e0a390cd155128de39f862108bd206612483c726ea206451b40478702011a772c49d0aa91fe630c87f89dbf094432b87230e0d14c63bb85309db71cf43f64ed5892a08bc3d59714899b042424884cd1d8749e46b24eb78e021bec28e4eb18ce65d24b5c4e9f81f21274b67454f81fe12842a744b383a20aac02b849f0ce6498413c84b32d753a760818fda9d335614afe4e8d8b16040ca9844c185be0f14260421983c24e4c9b994ba83ab075410c4b7f9c3a2dfc61f4e89a2b618cc8e3436b80aa015c1b54e8780ae08dc0464e85a3a250548ec43a7874e3a1422d4a6b8c5629aa2a4c5490a8e02325bfcb7f184d24e6a398939243539ee1388e658cc62e0272fc2a92309393e2c48d648ae734b465785731bf9387670e8c330bea309270ec5fd0bf2305a70dc6f90de64cc270cc7930699) (q (ReplayFast.packedGroup 6 0x48c0ce80050d9a18e4771833922e618ac001916920a20a2c2458301133a404482d8f6a933b016c4ce804f1f5a2bcc7f4499d80b645ea45fc23f0ed61dd43bb87710eca538c1568ae48917122c1ca428b9dc645a48288339000600fc21b876b0eea1ddc3b886590eca0f9c96696410026169c7e68f6f27520a2cb1f40059dc61ddc00280d5866a3852002cee306720012030c19d024617b403080d5142a26748b991792096292c3bb8335117e28d2525cfed133a45cc00184371af640ac79890571ee213247a240d580c2035400184370cae19746d58e511e1e1ffc3ea82b589aa000c14c90b71f823e145258ff88533195c32c82b481ab1c0c3bb86f527b60f9c14c961f01aa28563ff87d50cae196478c84d5056b21146ac40618cae196453286cd00c23c9a091c5eb0bda45cc31581b1035a066c75c87770cae1974a6b8337003a048ca7d8c5d0569048e3bb86570cba535c19b801d0006098c0608123259a22cc6868a29054e32b45af8cfb0792285275cc5ed0bd606c40d6819b0c5600743bb86570cba3ae4a7d82b5191231744748f7995ea0cca75cc7030dea030414b81232cfe3c0437d87030476538c15d42b5800640247da8ff11f2e15e415a4005a2d2000c21b9191000939ee00184372012420c7bc91ed1f2e48448434e5b9e5a000c21b86570cb247b4818908b0522396a656d10f2012016c6564d598cae196475c4005800642ec7c3917d0009299632b86590d9a2994b118c509a5739ec8434d0d8006195c6958d0d08863562757c777066616ac7968003086e413c7da90231ef247b475790609cf7000c32b90bd1f0639ec81650318006408c331908aa017402c11782232069402e836822120894016001908b1ef23fc42478542945328a48059005080a40227b6c01d18b936d6b2981ad1abb3964690c0030cae423c8618f871cf640c2684c0030cae34846da8d0884df357480b426b84d609bc7b6415f82b2057c7d84f278e061bd414c8003086e195c7934e4789923e12630c5ab0266318456f4a359f523f948b38a351c8d461e808905ba2ce0012815c99d22e6000c21b8fed082e3ec4b1485791e893ff66e78e65082a3da218ece7b06393da672c80030cae3ff218ec6332055018600184370ed61dd43b886570eca08ec18e80609ccb000c32b8f79204639948454d5da0b610548474d5b80b6000c01f84371aba45cc40d9247107e356c7b280a51ed1459600184370e021bd48b250018b3a052a7e4d63d1ed533fe97085f095eb000c21b86f50cba08eca2c499d80b64044075900081ab1c0c37a899d01a92a66001865715322b342218af4863f0c7c72b43bf8e061ddc1df927d18ba3f248c34c5d98ba53f467f5187800610dc80491ed1ef205ec7f8517da0620874823510f82c2402281cd031071a411a656d023071a40e2098c83f000610dcaa28d5b026132263bb83370e06195c37a829718ba33fc6568c89082a459a825d04b221e089480f4fc982c23f228bdc003007e5bca8bcc6570cba587c1f388e8a2e7123400151698ed61dc402b82a91a023f4219cc1610671122ea5183ee802b122c00a5167800610dc94151658fa2410a7fecffd20123dac73d9014a2c3058c0b09004a097443c8254fc982ae3f227e6c04f009a3f32641c7431905457603b80710aa93c9e9358f271701454eabd9567227916b67ba85ac946f532c51b514f8a12152a866cbc5021e300a737d0cd1cdd44fea6987ef294932ee65d82951c524a4c0fb5127a1a62e341c08ba2a237446c3c6879318b1446e5de8787178130e607e924c896b12d428e4ae18932139457045ad8b5a30e2620c223001d2b466a08c410bee2b42492c60d2236249270acd391e3e03226f7ce150c0a37ba7bdc7ab1875367642683a29b2700ec40f4d2989223dea68ccd9d224e34a2568cd1915a2364a89dd47b24f60ae26e2c22d1b8944d61fb8793268e3a92740c0491d010cb6248832ca25312442e451278702338a740c2550e4e32ec71487069a332b4468c4e4b9c96149c7404d9d86f20e1c6ce51258fa2454a88dc8392d8d444e0f0871704ed2ed63c3838705be0fd45da933686d701d4039839d06d536de1f18db6a19b16bc86650fd8f0e01e26d4c70b1b5136de773825f15b135066db8ce5070235026dbc3871b6d331e3c88603198d36de6a083791b6d35fe4cc8d7e9e874fa471c4ef99df23d0a2c1c3f30b050e9ec0983a68273481c09c94a08b070b942c150f785b6263a2c1c7c91a86160c44e8a728b2b10bc057458185ba165219ece39067a160209cc13929a1331635b8cc49e5344bc2c491da8a1f143c90247998f320b944b44e799e5230ea737ce6f0b7239e286dcfd701b243b2796c003086e3cb2869c38706f22ef2868cc0f18222f1c5bc95b5175d36ee6dd9596a19b39d42da8e6ea18f2dcc1f98b70a16b10a4b5c50b1847607ca6f9c7771d7e0cda69acdf90b6a37ca68ecd1d0b7216bc69a4d1d9a3a16d46945071a0e242be1e483d3171d3dd67c88f74a1370c8c1ce4fa59f4a426a856c3c72ce142ae24e98048423027c1088034a15303f491e50a785da0cca852c29f005a5c02851c0ff19d5426ea8f916e9c830414b8e8e22992f3cac142802b2ef129062da85af1c8119fe64b919f0812468222dc6b714811166391867e8117116c22c808b2d31426649493c888a3) (ReplayFast.packedGroup 6 0x2cdc1818b40802727a4413805900aa195c32c8af916762d2c51386d0800b195c37a86590eca00140338013003a06b40d781a3004601243e985ef1d7e1b347b48409009234ac00186571cb6016c3188f8080b7000c3bf82b51c7d008e033801303460014403829920d5007600981a31ca2004c00e81af03321c0c37a829b0cae3ff200ec1ad00270014009801d077e0124ab5401d802600143bb86570516007402481a7004607e46e783371cca09ac02d88b300c3319c63285b918c5016e02480608047001415f8012803b0a2c38187770cae1bd400e829b1ca207e46e783371eda399200ec1a70027019c00286f50eca048c06480d50026008c02487d31d7e37cc02d88b3003a019c0028003086e10245c7837f14520ab45b783c71cf5016e0248df31d7e195c32c847f2c9a39e4a6a8ca68047001403381230192004c32e865b0366061440380d5026e1bec3b587f301aa000c01f90bf202e3f0c8618f8716fe016c0ac848f0afa3574b378ebf0602098caa2884b00463a748238d011fc104de4508d5c8027001403381230192035400184370ed61bec38087750eee195c7718231066a380400987d10fe642fc09b926b1e3e351c2fc8d3a80271c0403387751c02048c771877704620cd40098005019203541f78a01054e057c204916482bf000c01f90172186411c834805b02be123c43880228463004c09180c9033a22fc8b4851e81ab000c21b876b0df61c043ba8659068e48a4b268f2d093630ec0c08ead1c7e168c28c82311d361184738401382463b8c002801304de102406a426f800a012438080670eea380400184370dea410a009c04904c6048c77180c900ce00143b587010eea1ddc3b886590eca09bc700819d07ce45a4966964120a20ce400985a71f9a17c49d484c5163a491c6ad8f6a853342fc317901684df0f9cb1740c9824606c413786570cba535c7288777066e0a6445980c921163ce480a42998cae1974a6b8777066e4c1a137c7770eca1dd4033876b033615bc00281230cae1974a6b81b10e06012449f85f082471c0c32b86f51ca20a2c091829b03f23ff2091c28b1e020a2c7288067000a1dac3ba87030eee1d940cd856f04de048c0fc426f85320a2c3bb833700ce00144028131a4060e52091c04919fd019e00281310246019c0d181a9034e1024a8288a11cb20d1c690406780ce04c40918005081209bc0d78eb28813201c02485ef262d09be033813111420352033c13102460d1c002806708fe201c6da83be80cf048c0988005035e06c40ce806707d6122a033d1691dc60d1c0338003086e195c32c880724d646445ab8eb48247048c0d481a7034604c4002950511423964ab54123826209bc09184090dea1d943e985e9003a001451487ef0c520ab420186271d6e167479a440984de0124098823f081206b40cb816d260a04ccbe98ade8813048c137813100921022137c0051ca2201c86195510efd048e0988005000610dc38086f50362248c09180490fa20fac36793052aa2000c21b8c3b1a12450c71f41238262001409181af1dc6201c06a4123833a06c409881af000a122c1808003086e1c0437a819d036206bc19c90430b9a35547e4812304de404c7f2451f847e1bec38197d4891745a43b587770ee20e5496691b31fa111fe0249290826304c40d1847f1e0204c423f81ad1ca21c0c37a829b0cae594c7fe447f835e04c20fcc7770cae19747bc81f88263001438187770cae1bd432e828b053204c40d3829b100e018419981f911660afc6e78e650822000c32b8fb120da1b5c80f42bf8cae196488a89ed0da501863bb806113ba2bd419b413185163c041df828b000a0184098877700922bd419b85ef2c8659042aa413185160efc024829900c217bc00286fb15ea1c0c098962129f60afa030c04900c10efe14c8005100d0a2e00286ab053109be0498e40824759247d44005877e048c002826f068e190c32286f50eca1f4c00186570cb2405c84790c300b612340b08ea905163be4b2982a707a60f5481c43bf835e048a137c0050246190c32281af04dd048e0028643053103563bb80d4800b001432381a30531001623f8005032e06bc09185eb0bda45cc31580031ca2122c8b083bf04c616ac0998adf0552402c28f90111ed63ffc07284c91f71147e31585ed024600140d7819708fe17ac728848b18c20efe3bb8ebf06620efa245c01d2ca605b49828e5902662b7c1549051141a3da400184370cae47b488790311546401223fc005035e048c72881310333594c78041318dea1c0c14d8003086e195c6e78f0f082a396a002c5ed0bd6048c002801d0332000c21b877702620ccc45085ab18ba22cc8f68fb50af23412098c5ed0246001400e81b3033218ac14c86390672000c21b876b0df61dd432c865b0ffe1fecc1d82ad0026169c28f847f2c7e5c0c09884099be64c1a098c2630b560c0409842b59c8e42da14cc003086e464414c8d38826304c415a8f6501223e2a15ad33f026202dc7b2428b8812427a0ccc7030dea0a6c3bb86570cba066419981f918ba3aba0ccc7030dea0a6c0308af51912396a030c7770cae197447483372c5d0016030819d024617b4002863905163b8c3bb83350cb2195c366876b0df61ffc3ea87fb054e0664131946f07dd066680583390006066415a91868517196432b80610bda)))) (q (q (ReplayFast.packedGroup 6 0x714bdb437d87aa2dba1b7cad908be00d21a9c3d31a0d0a662b582130531072e1fb8bb2819f183445a8830810317942f681cb1862033c040832d99fa2582040c1cb019e1f542f28c0709aa17946038bb30bd6020460b85590f92518c5e541cb819e072c19687d50bda33c44b0432d8faa17b467894630641072e06781cb0c72480c0e585ed077e033c0e587d509aa033c0e583530afa18e43ea85eb0bda18ac1b789c5175e2f7419683812dea0dfc4c3894b124e0fc4bc297bf197e16043528c0b16f210c45ca43538c7217ac2f692030faa328c3ea84d50faa0dbc60286d1175e2f741be856112960e04b7a8cf307e232fc4c381710b022de4bd98b948397033cbe381cb181e0cf663d8c50839717ac4b0808106a60df44ce855b0f662d9413493610be6503419e8d531366072c5de437d978e30145d7858318210d4e1a9837d0c122faa1becf0902e252f21a9cbdd180a1b44321940c8103185c3ce9399281a192c04092f909325cdc9899612863b0df41118e18819f17b42f280cf1862033c2f28c2d063a033c2f283532dea26049058bcb07ea19bc61743538e5e17942f58be1275e26049058ea529462eca18ec0cf0bca30ca181c0c101a639720e5c1cb1771033ec4280ce842b1ceca0895e708ea08542b58ad883974ebc4c389271e8e4c0471c8dad0b7e072c11085bd0a724f52067c5e50bd617b41a98303063a2fb46098c5317ae1cbc66381d718462e2430587a50d56315c30a80cf2bb2192c6228ba50a8e5724a15460b97ae0fd4201865d177e42744c9879305ca5f721fcc60b25010c7618e83f917ba3c545f48bc317be1c3470583c907ea4d3c5ed92dd17cd0c7638c871d0f024af478a831d17a62ff460f83c907ea4d3c6de431d8e3a1e049d78989285217cc32585251302482c4948f150e324af439787490d4a0c7433b47eb8d4a2fe49df8ad2863b554c1fa831c8f031c6495e8bc7181e2fc4397813720e61e0496e878f18191c769d7898124161c745dd804517a51c76397911b15ae4a621fccbe913da2eac1fc8bc28cef2f247928dad17a90c0e1a985eb0bda19dc62d8bef182a1c645ec8c551b5e50a44c485f31252192c29288f12aa61a94181987d25ba300a33bc5eb17de17b462d83530c56100c60a8bd917822b5c1e48f09111e458c8e78161036258d486c4353a9460d4a305c91d133239fa1a9ca010bd617b41a98bed17d22eac1fb89ec86a728042f684a9141617cc325852506a6304c33b8c53132e1cbc38788e312521d3426784d10e3a0b1422180b31712096c3058c4486a717cc32585250c0612a43158719142a3c249d78171131251a44718395224e1fac8ad80e126a60d4c8968b53223928566078f07175d282e50085ed14164a0448e89990cee17b450094291417304c09b8c0e9403528c2f58bef0bda316c60a8a0118b230dc5e04a01a23251a24f6ce13175527a654490ce80930fdc16e855b00924dfa1a8ce27070235da067c4a908861adc4ef80cf0be60d424edd39b0dc526765e18bab00c62faa491d5b109a10c865eb8c570642304a19ecba917a20cf45ea49198c0e2fd2478cbef18b236b462743618c0a3002001c00306c10c6e001831a917f000c84b42a380060a8a1b3c00306cd09ee001827a84ff000c13f42b380060aca459c0031d3112ce00184b29153000c50d459f8006167a288c0030a2122860018a70904f000c48c4279800609e23f9c0032a85148600185208f5b000c94f477f80062cf2056c00301591dee00195d68eef000c92847758006560a3b8c0031a65028e00180a28a07000c28142b180060ac208fc003023d1dae00192568ecb000cb78432580060c922d0c0030b411c1e00195848257000c09547038006558a380c0032449045600181148df7000c92c46f58006497a371c0030e0d1b5e001877a8da71ccc83942eb8c0a0bac9c144ad895a30ba368cc051822303c5d7833d18191aae62b86ab180224743028d7e8d57304c53d8c008cef314c397865d9d4a2efa32dd28f1cfd196621284668caf33347a346438be64d822ddc8f10a810ede00187b90fd20eda2d5c3d31542282a2d3c7371d49168e0228ec68adf1e241c586b50f59147e6118603186113f60b683232609135e61580a71765123e8b693d8865b5bd44c38927131224a43868f471b5a377471c804f043e14e4196448b9e86122a19ed6f5130e249c3d7872d0d5e0cf47a3448b8f1211fa196c163065902ae00180f1015512161fa8bca88ff1cb46df44099b4a2f1a1f1d55317a10efe3ff87d51b4a303a1bfcda518190dbe6d28c10868f013c7a38b54867338f462c431d8cee19bc625430398b230942d88c14857f0f145da421180a6084215ac4a709f90a662a8903c85170f8c89f426f8166436a135c0ff1dc908c606c982083f30f24454419987920dba0afc4d7215504de94e8eeb12a9048e24285ba81ab05844ed40c980922c9a033c25f1605016e01d8f2e80931b8c6a54023893628aa00ec4871e39004e2438e8c800b059cacb40038006004c4f080048007001441380750cba195c011804903ea004c02c805500e601c403b800313d200743e885ef153e2a6400d86d11ed2457400186571cc60c747e440238026201c00ec00513d2209c02c805700aa19647f08b571d0642ca009c5eb000a209c02c80550cae27a40098a990da2) (q (ReplayFast.packedGroup 6 0x1624414884b107e06440d49141233e29545449199215246a200ac00303464542001c17d0dea30ec00a816d02f606d431991a9000629040d94003802a4504289816d222e0414276817d000616ac8d18e95091a54c42be94e7040a44ac04780970b1628dc87a4015833613b400185dd02da445c0bd919f002a46a41c583731f32190200ad0cf02da445c0be817b00061bd431980150cfe468cc1d87ad22550dce00185dd02da445c37a838b0c820c041b9912b2a5a3a5426f96a701150dce0bd83728c8305b488b817b069e0dcc895438b8dea15f45648625225614142c591a482db29940bd919f02c206d437a816d035a433cb1a814707160c8c7c6438bac6a0f445cd416d8c6646a40bd81b5035a05b47c690cf0a2605ec1ec832322560a540a381092ce62de441585af1b3905b60d690cf0a2605ec0b081b51f1a05b41ec912b02120e2c1cf8d9b10b2216c426882d027659cc19d8985028d0e2e0d6919f20e217bc91a94150c82468c14a814720fa0f145b7417d82f613b40be9141071619fa0bec17d032e445a1c5c17d222e1bd493c83d922563024084817d222e05ec8cf85b5074606b442590cf267e215c1c543d982225c5a0bec6f524f2000c2d5905d09da144c1ec9141020a05f42da952d225627042cf451382f619fa1ecc6f524f213b4c1d83d889db05ec0da8f8c87170384505417b835e06c486780e100061bd488b838b1d2a355431985af0b6e06748d4914109be13b424e84532da243d421191a502f613bc2a5438b982206c486780e107160f6689581032a5a16d40be438b8362433c070838b02fa04140ce9140871706c486780e1000618cc2e091a9033a450404980a5040a0e2c2ce805123490e2e0d890cf01c200e4001816120ba210c97f821b071646642cf8169038a0e72102c0030dea0414052883d106621540bc85cd0c4a13bc28494ef21e905eeac094ee80d31a4c289956c8007000c2be91ab0b1244ac6d88585234a18bc0da8069219e05ec8a08ac91fe501a68d5862f02c2000c2be8585234a01a40dd8861107e16248958db1222e066c8a080a5205e3a52034c0e901b646a485290f4800746ac31781610dea000c8d2848701aa001c07480e101b624248d490cf21ea234c5209517234613bc1024003a35618bc37a8161036a28544f4912b000645040ce83d880071bd460c8161142a27a4895859b0006445c082817b219e1c0403480e926a246a45208e948e031bd460c8161142a27a4895859b000605ec8679117020a03540be806d1d2a29ecb68417ba22e04140b080e102f605f426296d11d29000e37a905d16a606bc0cb89a90e02000c8cf91411f362f324f4c9e9153d2856429884911f2217c50a8006953f20a488b4a99a1ea13bc28294ef1fee46a2544c5890c5a13323e4c3010f9129ee26284e509d606b48d491a31d2a445c07484911e89292e028803f09065bca520c6f5289920be284882e874303d48958109020629048a040f581ea06448a040f582ce1bd47d580f51ad20214acb91a90742068c88b911529c646640ad80d721ea53bc41b884114f6292a1d0d0f509de13dc77991ab2e32167467c40f58dea3eac87a91a10346445c0b386f5037e035c07a90cf012206448a0810514960e840bb885b1072032a538c4a11d0d1bd62f68a7122a219140c881a7034606a486791171fd6057437a4a7b9c46295418691991e8245d237ad141020a467c8678a7b1082388c52a8301061a46648389175047655dc37a4a7b905621645054a71836a02024f4c197035a27a48a04a65832e4502525c1a9233d29060c59116946f0a7c8d248518a0a4ffa3d6c161219e03840dd8863121a35c48d2885f1066125c21487ad0afa4ffcb4884ef20751eb60b090cf01c206ec431890d1ae24694430933f10be212406a902907461254262800d235a42d40a380b68deb467c180830d197642c48ba45ab81d2038406d91a9219e586487a44ed8a1218dc42843d99f1a0dcec1d867e825f040c1b9830b025d0abe1218aac83433e7c0d08f9f07b10a8e8aa90c90992455a015c2a3005609541f0957705fa1ca415786f50bce1eb42f5825f0bde12941f88171127e07ac1ff881109da28dc5cc8c3317ea30c461487370b5528de2ea891d1316343c62d8c75174d28d6044932289db302461e8b9b184e30d438983d306090abe1f082a325c60abc12f4451855e4b8a151c2a305fb0bf40bf93da85470f8459292e30e521ef422882a32425114606283e104aa542c2f58b2525c61ca43de8183006a1dd4151844f27a213b43b48450945731ac6774a2980ee5d4250dc3fb0782063cae74a1580d206ea505d0ad1b3528063a1873d24e527b66078cdd182126765ff806317e1257e625806318192466879834321d123c68a584a1116b126458947c9946e20a23c0c0552721148e988895f0be64fba28cc4c5086e5b4426784a50a463d7c28c473baf6a0744aad8f668e3b1004abf4335835e0cd236ed235291e2e02368d19f2fa635b487d905921ad19de1658b748cbb0f942bfc57f2469192e2f68be314822f7a321c6a50d5e0f8a305c787303d14be0ae85c10452208429781b90c69182672585370a5a38da303c3f716e116fe39889508b7b037c27986dc895b12b460345819b6206ca22fc3d317322e9c1dfc603172d0b0616089190582181c3018bf286ff) (ReplayFast.packedGroup 6 0xe3602980590717146c4e1431f8bda0c7a1b9c05900a647d488684f323f50c7e02980590a36015418f8ac1158a16942da8abc869f01cc038807500ee27f218fc8051aaa0c7c689807500ee35541a7805900ae2d2c6cb85270bde2aaa18fc34f00ea01dc689805900ae01542968d9715b6169418f434f80e601c403a80771efe17ec2fb834f07160dcc57d8a4316210e2e57c8a4316110dce29686af06690d3e6898af714862c1a19ac05900a647c427c91088663016402a85a5063e2b8c2da8acc863f49e42d78afa8633135457743138c524b2431343098e3223f43e043078e624f2a17bc5f726310a0ea4492c9046e1e040a08549042906060c08c0884e30ef469a426f8aaa33ac45a425d87e64d9a12cc1c5161e1b5a102d19d0c5e45320fdc05300b215446c8915c83e70cd419841ab835635aa0eac7190e6e17fc9d7898911c623b49168009271906ae8fb91fc8343286436b41958bf2246c4cb89b90ba105f625888a082f712243458dc308cd02c6115822f0e95028e05180b082ab0fcc5e940bf8f4a4c7410b92070e7a096412e8473168e0bdc0a194a080371c647ee4011823250ba007c673085a0c6a006c00d21f6003c87c8011063e438a008c05521d2003c87c807300ea004419d924506020e72008c00f21f201cc03a839a801b003487681a7001a43b40d190c50786003c87c8059220a015c879805521d201cc01290e3017e43bc00d801127165b7491a91110d1626143508a3f07a62d42008c02700ee115c871805521d20c04008884300ae43cc05f90ef001e43e418c8151001a43b41e18059220a01d402e946b0ce6444411184891b023b5c001401b80aa43a402b90f3218a02fc00d830102a9006e02a90e900ae43cc05f90ef00364e2a0aac059220a43fc241805521d205440078011107a210c42388d3119a23e42c5857922a6171c32c83130cf502fe1388b4e803743fc02a90e902a2040c02c91050cbe15e4791812c801b0164882805721e60154874802500ea06d40a980bf003643bc0f9938b04c6197c0aa90c51fae395c871817b21fe10940be82232eca4444264800d221505f602c910521fe120c02a90e90af21bb20bdc059220a015c879805d0ce644441118489248e13145144155817e006c8778075004a07cc14284150005006e05f805521d2054c02c910500ae43cc0398075007a087400d90ff02aa395c8718b4f02fa098c421875100d6442a0aac05721e602fc02a90e9218a09c45a782048037015c879821d007a0154874815300b2441402e8483003643147eb827110362d3c99f90e32ce6065c875401b8036438c05f8e568037015c879821d007a0154874815300b24414039807100ea01dc5a7817d04c6210c00d806b09ca442a05fc05721e60154874807300e201d403b80bf21c605547eb80e71ec6000c0bd90ef169e098c272801a82f700842728f2a82ab0c0402a90e9017e438c0088843119a20b441f803b02a60164882805721e6009c02e8c4122220554877817b103654ec87f81950cbe15e433d419580ae43cc10f8003004a01d40fa94d704c64314bbb81a082f70164882802709060dca0aac30100aa43a405f90e30022210c43a803b02a60164882805721e601cc03a805d043a070c5a281e700d64bfc862865f2216120c27090fe817f0c0402a90e902a6003c87c8059220a015c879802700ee0c8c8778155035a43141388b45071a21cc241882b21fe5bb405f4155835a3f5a007c05700aa43a448c834f001e05540bd90e282ab06ac8628039069e01648828027034643b413781550912120c88890ff2a765b6c877865f03f505561a7805700aa43cc874815503aa042420990eb032a43ea0d5c19f03560e2c876400f804a01d4180830721de07cc007828f050a43ec2088002801f01d41808025060e43bc0f9834f00ae015448c90f3044243a40aa8059220a017486280390742438c09f8309109e43ec141800301c63604007848322225b7487f43a18602395a1c5c41321f50c1e185830721c606bc87d4373aa7643fa1a7c05521d201642c59104840b395c87141fb80ae43cc0e1805521d224640fd90e31cae0c04b47886f10f629ba0fdc30b02f71f8409f400d8942086c243800d043e087487c800321de03fc19490e90b1605ec2bc90ff09be53fa0bdc4a101fe0ca4874810321da3e8c9a8862b02f619f43ba97ec801b121c876815904de00e402e822125fe206c421933f10e207ec2bc90ff040a43bc185968f0a7a197c00696f92b79081611e867329fe54ec26280332a96491a0fdc05d04de43b40ac80391036230c99f92ff10865d544108f9d150243bc0068301098a08f405b82631d6207ec87f865f0cf50756110834313a905f6186801082f718ac31990a3221505b619990a70ede50140ea40f5809e4f4a00ac9a90365000e001915101ea44ac0bd858b234a05b48d5819122820054102817d106900560019151034e433c0c89141012603d4895817b0b1646942be816d2356005488b83a102ae1bd431293ff0b9a3a540bc971b0259081628a8a9882fb000c8a881a7219e06a48cf81912282005488b83a1107e215c29e83c51b3505ee00a9117000645441d080f522561bd4414834f1096064499f883f10ae06a40d39141233e433c52a8d9b23320f2c4bc8d8521e905b600a91170006454407a912b0dea))) (q (ReplayFast.packedGroup 6 0x1c1402c805307aa01cc09b89930fbe17cc2fe85ff0bf25d5c7008e76826f204c3e340c794ae16d45334025804a51a204cd27914e901d65b1810f14d1009601080250c6e00942f98171001a1f5402b807513b20c4c4f193111326245c95d89f70baa12a42f789be80eb17cc0b8800d030e26f40fc85e913ed0096006807100ae014c03a802507e20fdc1fa89b5137a0ae4c1c82d8804b00944ec8027804217942f3915c804b05c4012878113a10096006894f0e5e279a006c00d004e009418c4027804a2014006402589aa0034010805900aa009c3fe863d0b4a480c0124027804201c403b855303f61cfc3f78026801b00341a784d50bda27dc4f385ed0132031c1f780210a4a04dc02b80531fe904de1e18d13058a278c3968fe6818f0f9c4b0807100ea0b640638b590a3a2892063c07100ea0b6427c8a611506223c50e4099813217b44b08a69151a2b9c0318b6281335f1c04c83c91379026602c805523a644bc2c589d080e7015c02a912f230a0d0c8dd402780ae014c03a82b905860944bf6402593ee27bc4da89d10b0626f2006c34f00e2008403b85532732344c010807300e201d403b8555167e137c7bf802100e201dc2aa84c51aaa529c4e88053001a016402a8ca500720364b84882b004a16bc56d402580b2015c02a918919c213b424686b32ed5008619a834f00b2014c01089f31386008418f89e7049e009401380c500a613142a4800c804f1c34038807505b2144c00182cb257a283a012c021063e279c0388075004a031416c8003059617bc512402580a6016401089f3098a0c7c00685ef0b55008609b831f13ce00840128275004e031c04c8ab30e4e0a3a013c05900a627942a8839b0be60fc473f899712520a3c3878026851f2acc32583ed0969009e162872f00b2015c3a680430d4a1a7c4fb802714f109d6010824f026e0c7c4f3870d04ea031c2a88743073617cc1f8948d0825031e0638a9484eb093c4f38e0b01322a6a012c021049e279c02b80530572492c1f880250e1a4b441fc4025863e0084128805700a6418c379802500b2320c5598099158d0096012807507da2a4414b424f8bce26fc09b831f13ce016402984c5004202644ff80c78e1e1cbc039807100b2015c03a8077158214dc8c791f3018e0b143a6895924165f345298275240e4c4456140c78e5e015c029924b05722b0c1f892cb0d16562204cc4c50042098c18f89e70e1e014c00680591b420e8425385290be642e404c80c70899026639787b112b625641cb920b01320724be68e7f2622082c1fa887f049d031e18f805900a636842f989e70a520e8423984c50042098c3878137001a015c16282d105720fc44f08e7f27e6265c0048153082a24a428591d930fa0a3c358918080430c7c4f38053001a01c402c8057004201d416c80c700060b2c6418a090012142a09bc31f066a17ac4f382eb0bca04dc02c805315722bbc58b94290be6146c6d08aca826f17943df805900ae04dc1fc8d830d3e1e84352860f077904de2f2878f13b21c3495e838b026e504c54b438b80b2014c2f9838a87f301640298aa7160e04dc95f85f30a362b0a175c9e70c2217b42f28b6d15662b9c58a82eb058a0fe2175c05900ae014c9258c8316a22b1c3c782ea87f31cbc02c805307f22b1c6d0844d0be625649058ea5262229a49038b5087f31544270839b0be62c541f883f915cd18464f3807100ea0b6400182cb0bda28922d5cac70a934164285451d8596000a289c07100b2014c03a82d900060b2c4f98a088a1701640298aa921bd13e600182cb134913863088550896b27ac3e9439b80b2014c285975e866b0c7c1cd84b513ce355423e84e113c20cd2270c62113850cd66aa8d1300b2015c0298fa51386278c4e8873f0c3e147439689d9066a12944df894d1906246c1629098896b344c03a80770daa12d44f384e10c2e27bc4e889e30d5e13b602c805700aa47e42c58ce089c301640298da0896b12d44e144d587fe142c70d877a896b18642a8447380a6003402c80551d9244da216c3f513790e86029800d00b2015c8c584f3231d0e6e18f89ef073625844da439b80a60034039805900ea0cec1cd83810741104e5888aaf253a4c443ef878516990ef65b18ae315f63c54588402799ce009401392350efa0fb42f798068743471c27991c286e730ec5788a7d0b06296219ac05900a612d4312431f863e1a3c4f789f7066a17a40ee89ca866b0c7c402433192b24f2218fc639063e1f546898331066a135456d433580a6016428d831f06620e84039807100ea01dc7bf833506e6279c35789ee866b01cc0388075063e0cc403b8f7f00a6016428d83a1077a104c27b83350b1210b2209c07300e201d418f833100ee3dfc02980590a360e841de858900a6016428d831f06620e84039807100ea01dc7bf841309e2440c216c78115f21abc57d441380b2015c029833521e21a2c88043bd80b2015c029805520360ef427c84f121cd0ef602c805300aa44cc27b90e487431f5426a8aba86630cc41c6cd550b5e16d4571431f863e0e841de838d082610b468f8f15181110b659985af15dd104e1c683318f020cc4578438d863e0e841de838d08261e0458092bf0bd62f7a209c31f07420ef418c8f1513950ef63c08afd15ce16c45b143a193960e843c085af13a10e8670185e513b1) (q (ReplayFast.packedGroup 6 0xa461de80c906f60fb439387b70cbe1c2c14882e703b249c43338933124224544ae86eb07661f749da86db1cea3b049648ea287670dec38587b70e4e0fb406483bd05220b9c0ec86671242257449989150cbe0eccc2f8bea87670dec3759271058a1d2c372872d129a17bc71d8e6125922f7a173c25106f60fb4393893f053a0a5c05982c517d612a429b89231b990a46385865f1746094435286a70522076414e829707f602cc16284a90a6e134447088dd11ce239447f8915102e258c9da844d05ce3b344228ea31cea1e6c23a940485cf3b4c43c862f061a0b9a148c6a70d4a1c2c32f862b07f21f741fd927107660a44c2f8775058a3a44208d55d2cca0c1a1d9c73d28964adc1d943fb9746094449f82971bca39ac73087410f36554c34e83951b120a9c8d743f98d4a2e8c7668df9108a1d041e2879b2aa61a741ca8d1924e245da1dec5ed1aa90ebe647986b1a7a126c1898296821f24a4471870f09a2043c3a641958142242a087c0b3058a51f2064c10f17aa043c5d185e906f61cbc1f6872705be17b46aa83af0bf20eec254870f0a6e0654471892909a24f2405982c50536091465987590ea603221ddc5ef17d50ebe603837b1aaa1f541f683c50756201478585ef17d614dc2218e8486df0e546a091b0821f17a41bd872f07da1c9c1d78c07021e193c38586b706e60dbc4cb9363125232cc3338e0500850dbe1b7866e821f0ebc3ea837b075637d4691810f07ea0e1c6cc8a310d4a554c42243af86f61f541f6872707560ebc1dd95d9179d0eee39383ed06f60ebc3ea83ab17390ebe1d78b8f07ea0944a4543af8d6e1c2c3c3872f070e0944acf958b2ba90eae1f6857e86f717b41bd4367854e0a5a1afc2ed038a36c41b3835f0665014e02991570c5a45621d0cc3718290e6e5918dfc872f0fb439387b7071a15ac39d808c871b1e9445f438b8b5e3b62138c62b04e10dee607927918a106960d28b9486e717bc5ee43719136302a1b7c3f5178d0dae637810f195506161288184869f1c3439a84611282250c245881312ba24d42088ddc850711d430a82830b490a8e323808083930b941d541a58c5620146088301070e07245bc83d111360b2c605877d0e3e0a8c0d28baf21a23a2c1f288bb232617bc20c8421262e0fc43198f3c834b18ac0d242a38c560e540d2c1a5138d07263158805172a30441c3874104a21fb40e483952c82590c0d2840124065a4c28682c3240e07f4bf18c0c839318ac40287410fda0fb4393826318220e1c3db81c9178e0f1415184b1018a617c0558f60854718ac5ee8537236a152c6dd8501224a18bc8db41c98e821fb41f687270f6e12dc1ff81c90bd20bf4056831f17ba10ac0cd81910a9616b479e82a283ff07fc5ca8c11070e25845d78395069e1e6c9638bc721a20f14311434f98223034ae986af16f2472c1f692350d9907fe9bc896103da43420d2d2030c3a301c3108bf1034a14b460741a58c422fc42f98c11069e2e540ff88150c6a17042e181b9034907fe3108bf1172a0e1c1a7896312f6303c39886791c7261446058c0d16f21df41f685ef291e2f743f7870f017d06962558c11070e272448e88ef263217543aa875d0ac615940b8836b178e0f140d2889312e261d41888ebb04522d0a0d2c9c5139224c4607873109f613fc22e8097034a481c41b8c0d103e20340ff89ec86d70f941dd434f972a1e7431589c918260f4c6088387069e301c3e28401130e26044c596bf1bc622544938915102a2fc42f993190eaa1d742b28ebb062214bc187434f8f3a18742008de284b30584a54405580aa49e45ee400d801a096205fc00d017d00ae006802a868700341b74215801a085219ac00d1f7d0c7e0068db68633003472a4313801a3bb2175c00d17ed0ae60068fd8851f00345a44275801a3c5a132c00d0a61098600687d6849f003413241fb801a09820fcc00d097d07a600681e88393003459c4185801a2cd209bc00d1635031e0068184816300345864099801a4c0a046c00d15d501de0068adc80eb00344ab4073801a2b62038c00d12e901660069266806b003401a4057801a023202acd5505ba1e341bd8719275e261c44f92790b6a271c1e98dd10be254b4a4d83f107ee33dc60a40538c5e18cc8e24027977a2ebc6d38bbd175e1cfc1d79278804b1c343e08987124e262449489450ca21cb43578f470f12377471c802501621d240b184a52ee21bc443d81c90405009639686af08fe57c43a440218e163842006c00d13a2009401086370f0100360138025001a17b44fb89cb1e2a2762012c025004217bc8ae402593ee0094006805506d60fc402b83c9135a014c4f74057804a01541b583fb137901560068025135a26d41e983f71dba279a029c2df0f0e11ba012c9f7001a014c01280550f0e1e445438c3b15f606642908b1080ab355402982ed00e2015c02a837106ee01640128073001a27bc1e497bd083641cc36c862f291901ce04c8a8680e3014c3d2838d13a1016600680250859014e029802100e201dc3a1855280a70164012800d0faa015c02992f280b30944012800d00b201d45464059804a003402c8073149e280c8378a5c80e70914012800d0b46264c90f8137140e0f249444059804a1bfc00687d500b2015c4fc86a31f1e1db43c2880106e6031c0398a07021e2882039c00d07ee) (ReplayFast.packedGroup 6 0x30639787870d6e357c5ca8b79139227140f0959f1b52058c1c48534815f02347ef8efe811b17e46aa40898bd22f2a03bcbd500ee022440385e900ee07745e3408980ee1ff43ea8408810b18ec040407797aa01dc2d88bc680ef01dcbe38bc880ef2f540c085b9178d019e1fa8bd480a74b745bf400d801a1c9c02985ed100a339a006c05307da00343b7806703de569419b81ad1b29019e029872707da019c006879f01125ed42f68d5506f617bc3ce864b0a6e339c3f287e90ede17a41bf81d903e21b3412887ed05760b0c25298132eba0b5c2878085066645b4a1c811f0aaa05c403b884503ba0e2cc118a5b12363cec396810e810b04d4099831300e6152c251400d8e820fb403387b700a617bc393800d0112612c3668251117e17b42f486e30866021404683970ae200bc524812b015e0d5cbae92f10a22480a042c8bf04a21b8c219984b2d5229342a580850986030414d92030626165c2514089a476094414b925d1f8e0dfa042c8bf04a2276a03bd1d71f4245aa006c0530f6e021445f83ed149a0bb4033837b0e4e01dc06486cd0bde17b4061854b2f6a00346738089022a2b4c8fd41158fde5a541ba408999be021639383ed06f6014c0338077019217bc2f680c32f6a00346aa85e92b52339c1318fcb1c520454b1082ad022e407499180892c26021473785f70959045e366854b1aaa2b4c042862f22d5045637e87fb1c520b5c37e87052d260b0a064c1c5086207c4bed82410529030e02997b500ee0fb42f687b71dce02be0e28e29022a01ca046c2570119003639380530bda35542f48ce70bde0dec3db853717ba192c0068257015e1cfc046c4bd0dc500365ee8525001901de02997b50e4e17b46aa85e919ce17bc1bd87b7018201dc292853717ba192c006c08d001a12e4057c1dd1e1901de1f6806706f6014c03b81f10d9a0a04bae8727034e1edc0578741057a0aec1598ad31ee645aa057c6cd0e820af415d82b315a6469a03bc72700a606b406080c301665ed403385ed07da355467385e90bde0dec3db812b066e0ae4197877905da45b4247843100ee0b147c983290e821fb42528073085e16a4325870f0a6e13444728963089a1d3c9e488450e5a077474840778e4e0fb4b74406787da014c2f7879b0e72019c95b86a32da2126ca1597a72eea4484984406780ce252c2f987390f361c9c02985ed07da35542f495a919ce17bc1bd87b704a2061476d82170426129403b80af053a032408b8029015a0c0c0af81b502da4fdc22e81830a6e3c340ee8bdc830718d4256892d125623b495d85d10ab62f742c68bf082db17b451a415f858a12944a585f30f3606cc09a831b0626155c2b8846d280a1a942568f750ba259943a7411f864645b403a81b2822f071401a81159492541408a40c98bda17bc47882c5041e252c2f9879b038a1edc0188433085e0c6c192816d0d4a61ac06488a90b5103262f68d550c9614dc6e68963102a3cf431a40af818206b4bae82b9065e10bc8b693f680ef3b6c128806712961c9c1f6947d052e44ec061969280cf1ce43cd872700a617b41f68d550bd256a467385ef06f61edcb108251030a3b6c200806704260a9ca3e80b3018603040d3826f00ee2c4c217800d0aae023432584ad04d21c3c29b85f5132101de2f68d550bde5ab49fa986b22da4be4325853710c9019e39c879b256e0ebc35140538e4e014c03b80c90e721bec1f68ed1072a17b46aa802b04aa0bf42f4837b0f6e045c2f9828b02e2060c0c8819b1d020a7416288f104720ffca4b806703a610ac9de86a502be246c057811e82bf24a47ba874e823f18247dd411780a601dc1f692e48193014c03b83ed04aa1c9c064829d033612da064c05300ee0fb46a4805300ee3b4491d825505fa0fb439387b70ed21de43e980c9076e066c7408741063e4eec16140c987da01dc25b8052815f51c42ea84a917b901de2f6880500ed02162a58d551f224374004910680ef014c77e83ed04c61edca528cc103363a041568395224e435400490f880a70fb402980770bd2301c042923503ba30ba042c0530bd2301c2f783ed00ee17b46aa837b24f22e8c7268e171e161c3c29b83c50886131c3a08f130fda1294c0980651bb60dba03bc5ed00a603242f48c071e0a16e478d40598452371a029c37b077a014c03b85cd07560fb491a81dd00b101de02983bd0c5603241bd83ed00ee20142dc8d2d1d7a0e6c1c386b7022d01de1de837b00a616e402cc1a503fd014e1488c4300a61a941de862b0b9a0dec1f685ef246a0eac9de87412da21fb4c02815f010a0224b208beb0a6e06fc1fc886480a70eec14883bd06f61314254870f0a6e0b9c1d9895b12c6237c40a84d1099e02cc21b8c4307da1c9ca3e82d705aa2e8c1de862b0b9a1edc3be9235075607ac9de874121461fb41fd879b0d92104c08a807300a601dc0578595240e0bfa029c62b036601647dd96210802434c0294115822a047c0d944138c5606d480e86350be617dc4e38d8f17fd0fee31593bd21460eac1f692350efa0b5c2e687272fde2c640449641037e0fe63158fbb2c421004156900300a6146c56843b3877a0dec38782e70a6e12a4262829104a218ac1f687270dd6373436d82c528fa02cc06184d111ba24549da83b30756069c625871d04de0e5443243b3a4e23a3c79d92c91dd1))))) (q (q (q (ReplayFast.packedGroup 6 0x2624126812791c6203426784d31056039405b411595da12a448a85cd0eaa045409a85d7131205cc0ba88e3099e134c24980e5024e59c2099c10715da2e9c02f801f0032033c25489150cc6076c330803d05be098c32f864f0f6617342b0811510d604d42c885d7131221a40b9817511c6203426784d310560394b384107974e017c067891505be193c3d9855b250221ac2c38106824f20ac460880d10d213c43438468820f2e9c02f82df0032198433180cf122a4a0432787b30ab621ac08384a90f4e049c26788e3131204d47ad412780be12545d3801903be00f416f839f024e04a40878163120a23fc44c8987062204d40d541278c5a172448488870c1a14ac5b39714820f003400f40cf8c9e390c16f87b30ab621ac3d38e6a80332e9c16f801f00be193c3d980cf0dbe04cc00c8e430ab621ac0068e6d079a1f0c4c38895024d00660998915019e092c12686ef0dbe2e9c16f801f04c6017c32f816d15da2ba40af83cd026a26244c39363112a19ac18a830f0876056c00c8107020a175a00cc0192ced05b632787b30ab6110c3ee8a5b29761aec777886b1276161c3d388e51206133c08780e5032a44a20afc5cd0229033e5d3865f0b9a033c2ad8bdd02da26040af416d819e156c5ee871509522ba457685650ac62e9c16f805f0cbe193c3d985cd245e254408a83cd0bbe1f0c1d8898702ea225479f8315045e056c096883d10f620244118685067e0822067cba705be193c3d98133019e21aa099c01f174e197c2e68933130204cca5d815f822a04d61e687ca826704cc0068e6c82670f3497740cf97de1e1402f865f0c9e1ecc2e684a90e2a254434180cf022a110c3ee94bb0d763bbc49d84950b0e239426780e50e8a13d42dd4115822a3b3a067c7150f66193c25489510e562e9c48a82df00be1a941e687cb0bae2d844c4898702e605d49b18895297619ac18a830f15da3b1421d815b025a1a7441e81fd039e202205ac1331045007e02f8ba70cbe193c3d980cf0ae6156c00f8ab7156a32746f3871703c20b7c1e58249016a04d49c9827304ee08b4064807f017204a4415831514be21fc44b889302e64d8c917886b0cd65e5421e880d10460d24099413587960b7c0f0855b1116225446c8127861e1ea473540c984920f2c16f81e10e2e156c40f880f105621ec0608127019209dc44588891242225446c922f061e0ec4bca8175068204cc3358825087a2022099c6890411032603f80b8818309241e582df03c21c5c52f8b6902ea02e205ac6bd1cd501fe1e58093095e030200fc65f019e15cc2ad805f174e110c03f862b0192078400f84550d763bbc49d8039016a240c08785ed227238d45b582df212a24e42c38ed4823f028440d40c9819e322c02f865f0ae6336435286a900c63354aa98c7880ff1a940648ccf00fe327c08f94891e95047e2d78cb881931c540f087dd1c420f2c06440cf97de305402f80cf19b21adc66b401b88861c5425483d30f86006c4c4898726c6238c47f94bb09a65d0c08781df0126124c072934c819f1c545d3801f03c211541e887dd14b624f40b888992a0e033ca5a8dd6819f17b4717405f80be2fba032c3850252374202fc05f174e193c3d984a9182a156c511844314c6277c96b893312762454481982310f2024c09380650b6216142c3842710d60b7c1708b671c3d019602f8c1514c6277c254806501ca14dc96b8933122a608c294811f019e59c208fcc15174e017c44d811e8257080c441864c823f277c25480650a6e124496b893b1206043c29485c9311a242208bc6152bcd017e02f8eca822b010c006857280bf39a42ad8ba70c9e1ecc25484430e2a298c4ef92d700ca24cc49d84910c5a2454481982310f2043c049812700be2cc408b890f10b6001c2c38f3702ed017e5d392d71276240c43c812714c624cc48a98230126110c2ad810f1242261c4ef84a900ca18b424880e500721c5432787b300be047c90e85ed16d6045c9af885b0229047e96b893b1206298c49989153046043c25480650922039401c967110562d7440f405f974e4b5c49d890310f2049c5318933122a608c04984430ab6277c25480650c5a124407280390e2a193c3d9805f022e216c08f9671105620c446d854109ea13c40bb8951084e092c406411f8f66193c2ad84a908861c5453189df174e019496b8933127612443168903122a608c0498879024e017c08b885b1242261c072921d022a17b431684911eb616c42dd4115922a608c25487b30229045e072803911ae20b42a080b709ea13c44a88427048e006208ac4f502ee09244a8410f82ba21e2064c24905be110c22a8219127224cc2058d868183156c12482df076222bc48e85d68087303c00680c903da010c06480c11812301c1ff825b07ca5cc41dc92e504be05c43b485f30bde2f7438784a90a6e175448d88e3099e10dc7de8c0a8193010c32e8c0a8087010c2f68c0881831ff41f2896a8087010c315865f01823b34657880511360b2c0018d2d0d9e0f7c1778efb298a60440cb82f103e503066038b7901820f9425482cb25ca12dc2f981710baa246c4948f111b9903063a08bdd0e4a0f941328d488087301c0608042818730340538bae81831cbc60887db0d6e265c49495ad06e5010e3858c0718221e1c35b8f510086257406180c106e5030e1ef82ef1bb1) (q (ReplayFast.packedGroup 6 0x19440119037040e21f4438864f204240940078355020e0cdc442891311063ecc01d803320f605a402780c5103a035c13a90890d8a0b34966904c820f003c011903706761954328864f022249f44b6830120420874a944033801e008c81b80331f660444083821d12da4082019c48d004640dc19d86550ca200f446788830415003e011903706761954328905f0442081c43e88c3001e3ecc019907b022b123401e4033a0be008c81b822106761954328820710fa21c40078fb3021e408485388851226033c844849f0ce65b740198456821f1954327830b03cd003e82f833b0caa194401190370442081c4428913019e42247ae810720f649f424f8d17001e08f433996e2820f0cec32a8651004640dc103887b009e031401f848d101e068c0d6900701c23dda067c6510c9e1eac11784950d8d008e1b2907706b6417c1b1833b018a1944327802321121eac11784950d8e252448988c5118622941c7840d08160c04803904d24fa059c07d82331f66015c185902112de0a147bb803d20f6125c24e907f21020144326403d8ca6193c2bc844880470d9483b835b20be041c0678143028202c484080230b3615a483f803d01be03947ca82111eed008e067814101624204248857d004608dc1b2907706b6417c1b483631eba195432986510c9e0e3436b927d14323ecc810830b03ce21bc469846720fe103455680fb200d033e1b2907706b6417c1b483631eba033c36b88bf143249f48108fb306161034803908d1a3a191c65340cf86d20d8c7ae8767023a033c01e907f0936287a067c3691eba033c84080e91166401a067c23709422ca480380db05523e5201ec48700a2008c1ad905f018a3d7432a864f019e41ec2598d17204249f401e8fb310360c2c7db40cf890e014419d80c50ca61944327803f2d0e01bc45188c911a2119c22485b10af20e3c6e48fb2804708dc1ad905f06d20d941b18f5d019e089c1158767023a408482681d109660aac83d81150046043c4b7900d03ea059433680b105524e5419a88270dc6093c9cd41158ece03147ae86530b3216840a0908520fe02c484083270c5a15e46aa8fb303460202087c27903f215c2083c40b2099033e7ae8221045e089c81b908920420d8c1b481a08193103483b40c5818a058480340c582ba068c7d940c1812602f60cf8f76816f025c05ac18b1fdd02ae8a7850909c602aa04ac4a70e621c3c47188ed12521bc4268938d04ce0c1a03fc385036e106a03ec72d2ba9017e0848e4e803f0c1c00f8958804b1c2c22d401b8f6601f200cc01b0bde006200dc01b17b200640158c5b004a2e9c60a805f02e2025466b807f193d02560b8871307ae487418289890dde12ac446939305963a5a02fcba7182a316c04a81e10e260f4c3e18987112a26249b194b50ab6193c3d9805f18a252146e9405fa96a541c02f4095a96a335c05a8cd880ff31c448e898b2aa90196a5a972502e20f0c18240258e861ef400c8775174e3054032807f016e0cec3d18095004a226c66d40258d6e1ecc65883470b6225f466a8cb90c2a009204accd91eb602544be40b78ab6193c3d980b519b23d6c6ea83d725de25f4afa86a5012a522477b40b58ab6193c3d986b7154a31e44be8dd680ff156c32787b319ae3d64628921d12fa1aa403f40659c5e01942dc8c5080ff261c7a794850f46374a032c55b0f66528c32780651eb6372c6eb40658c9e5bd44c4898713024d8c02f94852bea530c66c8f531dee555c4be405f98f233146ea401f8f6612ac2df401b8036305400c805f30122e9c00d8b8b078a006460a801b00be0e7c2ad8a39111623fc2f584c500ca419400f40658bde0fba02fc65f098a359c66b8eab16ba2d6c38b805f3102314202fc3b504920f1416f855b0c9e1ecc16382c900be24e4a398441087a225c44980c9111a48bc435812922264dd41d880c100fe05cc415887f016a203202fc2c9058e0ed438b840b070a5e5406488ad08825c9a00fc65f00061b449978241047e45fc8ee91bb0d6e198c2bd830b1745006e60a80cf0e260f243e1898d102e26049178987112a00640628729174e0b7c128801b003e05cc0ba85eb17820f2416f8065001a031413184c5187e200c6f68c030eea424c7c48231017a06a47d1882b2032213443f813b1fc6017c850840f081a000c79f82a914a2412202fc2ad06b2000c20b9074803f61ec182401b87e60de463b4019982a007c131805f174e2fbc00c80b71836033c4fd801a819f003462d40b787c2095400684430e2a12a42ad86a50c9e1ecc48088fb11fe4d8c4719825122a261ca5d94b10de6608c0ec80b302e20a549ed921305b61dbc17a886b054e1a7405b86a70f2e374a05bd3af1ea902565138f5280332fbc5d3801f001a006471a805f151e098c549801a8033007c02f8ba7003219840678981012a0034ac68e6c812b033c4c088fb11ba017c00c8663174e077c330803d05be007c131865f095204d40af94b110f2043c26780e5061a1254083881b267e59c405b80951161041e0068b6a819f017c00c8663174e076c330803d003e098c32f8915019e12a40838aed022a057c1e6813510da4d744c4817302ea158c0934115820e2bb45d3805f003e0064067922f0cc6076c330803d05be098c32f864f0f6604cc08a886b0ac615942e7815f09520b7c1e681350762) (ReplayFast.packedGroup 6 0x13406286550ca6202c052884b09de13cc09e907f0afa4ffa043c03d016e3eca01ec01120f6003c7e9804d0076040c01e9085010e15f42c5808320fe3e549ff80df09de029404880971eee06347f740a58caa194c65e4087807a42140078fd3020600ec248804d0caa194c328882908c6212c83f880b034e3ddc04880931f2a35d47f7403d801e3f4c08184910b1218b49d98d65010e49e2003d0810922003c7e980e90c6600f47d980a5210a162400340a5802241ec0078fd3014a3ddc003858b205e41fa003c00f1fa620a40038852814b003c7e981030076013406286550ca606ec42f8849101220a404880831f29001e008907b001e3f4c06288c911f201ac003907f013317acb684083802241ec0078fd30afa162cb44907e807b420431980e90922004483d800f1fa603140dd885f11a601ac83f96d1098a219c27793ff0afa4d4c814803d1fdd01ae32986510b16119a008c6530c9e00442468115088e3ecc0418011022a3ecc0078fd30ca2065c7f78109034601ac83f8081013101aeb52918300d5026604c8011022a3ecc329864f091a111c262800f1fa6065c7f78109007e013432a8cf515c23e547bb809710163bc204cc011022a3ecc329864f091a111c26281a3200e003c7e981971fde042432884ef003a41fc67a85051f2a42142c4936a810742042648023835a3dda008c011200e2344423800f1fa6008c7d981030af25e3a035c58b208100f60c98f76804700fc4638011200e008c019c1971fdd008e424800f1fa6013432a86531fb604240f1858b1012421483f809701263e54b7f8f768023231c01f80230af200447d9402391a2211c0078fd3004655247d94023918e00fc008c00f1fa6013432a8653033e062c7bb8fef01260424404400f801e035c007803300223fbc082802320f603142bc91ff022900ce8038033001e2d4c7d9802320f603142468579007a230c468890b108e1714052857d01e100ce0078b531f66008c83d8651091a18bc2bc803d210a231c46888d3108e0294bc78fef02024b540a6857d0cb241fa011c083210201ac0118633200d008e0198fef001e2d4c7d98023209a3d740b394cf285e00c401780290132422406480f720be0bac43a96dd1086033a04cc00f299e15f40b3806b0046413404190810ca61944327822d09261d1c36289470c5a234c8428467200241fa035c00f16a6020c8408023209a1944327806b02ce533ca17809911ee21d407b9089045a124c3a386c481ef00a401780311f663d74064905f05d608ac08796dd20410266007806b285e00a40178031299e059c0198fef16a63ecc7ae884301324224064905f05d65b74067d6a3204103262b5839905e60c943d096e08133243c007806b299e15f40419081018a124c00380878c8e4232035c0331fde003c5a98fb300464134803806b1086367c20b8301072a417a035c8d5001e401c0419081004641343298651092201ac83f841708ce417c2be95ee80d700cc0078b532da213ac0d94033801e2d4c7d9803b00464134041908101d6031400893e325aa401c82f857d0c6608ac24880331222243c43b88c500d64bfc08780cf20fe013c8109089206e0744b564083893a008c82680f7200e020c04c8169010d02660078b5300ae4c2c07c81b2810f105c82f40838436021c04180f7200e1274011904d001e1954329930b028a052c5a98fef0052040408d857d1f66026401d905f04ea2ac48449037092a013c0648d151f2a025c40440f7893a008c826800f018a195432981671652004407e821b1fde533ca178b530afa00a4080811b1f6600ec04c905f04ea2ac48449037092a013c0648f9501ba025c94340c98caa0a7c51d907e81333ecc10d86510c9e0324844823d14e2408404c903681933ecc014857d093a3d743298651092a033c4a3894911a621c4233810f20fe40843bf84df0ce9008e0078023093a012c82f80c9200e059c59480b1043608e48449021019e2524438810f01af2d4c7d940c98046012c0da80c901ad03c696a8fee81af417c26f808121463dec84440c98c56137c135404b847e04ca019c0c50102001a011c033004615f480390810c661244074900701020352011c033200e420431980e9001e031432a865302923ecc01d80c91f2a012c011810102323fbc04b80d6804703247ca804b001e05247d9803b0066401c8408633092203a4011905f018a55c40628f5d2eb6207c8448227044240842599036819300cc803802320be0ab406440d790125f9204cc30b1a4900ce07d81670046417c84086550ca200cc7d78057206e086c1209089019e55344a340338922059c00786530ca2127c24b908920fe033cb6b89468047377c007c0c5004640dc0078169006641ec06b821b0446087c844904d013202c407d80f101ee42048038f951eee18cc4b340d7820e3ecc01d803320f6003c0b48023206e013c19d80c50caa194c3288207110a21ec44188c9024e08ec094904d0266420424894db103a3ddc06b80df1efa3e54232907e8267127407f83288253003c093823b067619543288023206e081c43d81071f6600ec019907b06b241dc02780c52ee2420424e8b29081e401a093c33b0caa19440119037040e21f4438803320f6003c0b4864f2042409413181270922125484090890162090c826875104da3dda093c33b0caa))) (q (ReplayFast.packedGroup 6 0x5a548498051090e012c53f92ff103a20ac42188c52ce202e413184c500ea024488f972f2d46388c8bf83010c7653fc045961524f2477432f91850d161b1a048cdb1017a2d4a03ac02f2376058c243803900a2012c97f884300b24514007953700e9012e02c9145012600bc8dd800f02ce08ac11780a5002a467c8ee803f01624762017c00f02ce424c017804b230900be2cf81c50ec20d6c11a8a1720020e64017927e8097012c87d8059228a025c00780c100ba424c2cf81c502ce0244065883701920cec5a98399223e47740ae84951b25032602590fb001e424c2cf8083018b069c86b40c181ba037c8cf91d90c7e5412048c00f2126167c0e2816704465b048ee4083838a00247508263106e21fc528917f2c0a42c433881c123ba088c10140598322003a025c00f0c763eac007403fa3a25cbc6a8400fa2be031400780590c564e8403780831592539c8a291cf007e58642c0403f82d2058487d840f233e08fc02580b123a2477401f9685106e03d4b8291848107020c8a291bb22be016431593a100de058400780c51b62447c0d9961909ca017420b919f0192428c2d791dd045e371a041c0590c56003c96a85dd12c2189a00ad1bb044e020a007d15f018a15f42ce91d30182005404890d7001e0162041c08322fd003e243805122be0584849862b27423e3405580c921f6131426f970923a25cbc41588cb001d03268dd911f0076428c07f91dd163e08bca548ee52e5d024600a91bb0182447c01d859d23a6121c028915f0afa031402c862b2742586487d84e5033645140828417233e428c8ee8b1f2eb654c441b972f29de13bc74f40598102355200ac01500b2066c8a2405980b200548af81611aaa1854a8b878280b3424c2cf81c5002a05a4060911f0b3a474c243805122be03149d080f904c213940cd91dd228a041402c8003081e08b48e78b432e2e5becb97405982d203e413091dd223e012c64b972f00b245fa00ad0d72126167c06493a1002a05a4060911f007616748e9848722be0584062983b27c65d848e7835b21f6461404880cb081e20dc8cf80f501624772064d15f0182435c0b081b327c60464064896721f503262ee97250311031607480e101b6476486b961921f503060b281110b32424c0a280bd871a49f2052c1650222424c110822f044e46148ee917f143222a2035c49100d654d48ec406f891a121c31791d123a6476c26f85050a95004e0ab858b23a247742448039009a02948cf80130cf6291446388d111a6410434586b5230a02f40374013809a47748e8858b02ae02948cf84890072030446989090b8e1afc40780e122be068c00940c1814a467c244803920821a2c35486ad230a52a405ec2a901b243ea052c4890072038c116881b101e52a446188d30cf61aa48204013817a162c88f972f002608fc0524013963e004a05ec16f02d62c7c88f972f002502ee07e8554813f53ec05e86f30e46545c28483a723a2027c0d3915e813f02f4a8b80bb0006027c149917f044a03b428491db068a474c0018417237603043178d548183000c073862b0a8e292c0a7815302b22ac4897911f07b21be205ed4fb04a2424c3b240bba9f6098c04f80ed21263cac13e828d22fe140c2a782a923ba32541a2918523a2474c0e197692a4e55ca05bc4db09ce0ac2041d1bb21260884115822f230a467c04191dc816b014402e968923a500068ec90d702de03ec466800123ba0abc13a91d323a2132489e80758346447a000c8d5107222048ec90d701ca01d411f800122fe08a405a911f2d2e44bc08894e30316473c8a28093016e474424b91d32d6a43ec6d88fab2e6215f43fb8a17041a05ec8c240b7905a5b32000d0d723b205bc03a823f016e426c00040b7a3a602dc27e911e816f476486b80e5007205746209185001620e4b5a82a921f5002e0c891448003233441680e5223e120424b91d12e5e0574264800108960fa405d865f0016098cb4392610446461205ac0e500ea1204114815d038e0f3c87d804f1cbd021e143866d11d101ae243848d23a610a48e8403d943210dc11c909301f601ac88f972f007a46ec0b782af23a6021c383912f0b1602963e4839c810f0d7434a406b81f605ac08881131a7a02c4897914523a64764154858b107643ea01ec16306ee123408080290062074421b8239223e0bacb97961503ee0a1432f803d23b201ac2628645214501ae8ff844a807b435c0e881f70cbe585413190ca8067057401d84911a99008e23d9536801f10942418444800f003c00380118c8a0202007c00f1fa600cc7d98103007a0e8c425801120f6001c328802309de007483f806b2e9a3dda011c6530caa003c7e980331f66040c011804d1016004483d8007093a3a7c7bb80911f2a137cba2406b801e3f4c0198fb30206008c003804d09de141c7ca80d901220292019c007002241ec0078fd3007a54e483f848700d6068c464900710a63f6c0194083aa7600c4259403d8afa001c008907b001e3f4c2c4858b210a214483f4023807600e40118fb2800f001c8039081007a3ecc0078fd30106042405a4083a102001c803803d1f66021c7ca8083016e062c0608fee8107003c7e985890106421205bc00f1fa6013432a86530746212c05e880a810f42040039007007a3ecc04380b7017b00e405e40b781be004483d800f1fa6) (q (ReplayFast.packedGroup 6 0xb6005862b004630e48e94023802a004c87d800b0c5600148978029223e121c2c5859323b6012c00ec5250052447cb978579093a3a7c26f854d1d0a03f491a8d030365005600990fb000a44bc014911f09de005400e91d30b1640ca00ec00b0c5600148978029223e141400bd1db1e5218bc8af80fd007a54b200ac00b0052447c0028017225d004e005801323b618b48ec80f30c5e457c0028f29225e00a488f810302a200ec02683a31096213c41f801d25fe0054b97812c802b127400a401d800a44bc014911f020605442db812c8027002c014911f000a44bc00980178b6616dca9640138016005c8e9801323b24e840c880ef228a00b427781a721ae008c00e800b0052447c002912f002a040c0a8803b009a024c410802f0846048a016c0ef000a44bc014911f0ebe545c016808f21ae00fc011802f002b086c00a816f00ad00be01d976b2ddd008e077800b0c5622aa009c005225e18ac01485092a2e20bc86b849d09425cbc0094017801618ac014911f000a44bc28a801700464e8407984990a9a137cb97952c8047002c28a862b01de5bfc6ba875f2d26435c8a280a9004612644174023a126476400e8a010dc613a4b68401d800a44bc014911f02a24744b9784c90045005e28a862b000a44bc014911f020605442be85af2d1247440968843105a233400b91d927425bfc3af90d7011e5b3200bc0f309325c042a68423098a0fa2005c005225e00a488f810302a200ec8488007005e012c2ba801723a6121c0058841109a2434bb5853d2a9e172416e8aa519920e0c1149370801700a488f8005225e054443188f5001606ec8af400b802e474c2438029223e00bc0258005225e040c00591d90c8a3b0a005c00b005e0014897801d0c76133200ec01723a6121c014802f00965cbc002912f223e040c0a8803b009a476c01884f100be43ec2a083a3003a213c35792ff23ba32dc00a40178052447c017804b2e5e001489796d1098a137c27591d921ae124400b8059228a016c41588f52e1214fc87d84ef2e45016e002912f0052447c0a8803b109a2434bb5813f00b6172202cc1032d964ce41d140178052012cb9796d109be47648af85eb002d012e002912f005254b488f402f800a44bc014911f02060544026857d1e52162c8e98059025a210c02596b32d0e00bc8ec404b800a44bc014911f0206054402c812d108e23e403685cb0096457c6ab805b84360cec1c194392375012e02580598b6230ec002912f0b16474c01480992e5d014681f90d68097001489780292d8a447a000c1a7000100e626f80ba80630014897810923b63ca427b9227074500a60d18028805f21448e84029805202148af8197228a00148978153009a06b486b803901c235549d0806f005e3f6c425884f267e4bfcb39821b04c60b1cbf6919e805f457c0148197228a06b486b8d55274201bc002912f02a601342be858b23a6141424c8477006200bc07f83190cfa15348dd91dd098a08bc2a1402f8006105c8dd896d028e0a54ab24029a2be476c3178081000a3ca48af8005225e054c50a8fdb032e4512007d15f01d200a48ec4005801e476c002915f0c5e355400280808053424c07380e101b6467c86b90fb016e027a00bc0e909220352002c1a3223e00148ec8491001e476c31680170afa00bc0c89145020a4d44b9785eb0bda069c86b800523b20394082804b10b2024c01481768097003c8ed800523b21244b6891d309e201440ae803b02ce2304420881f2da6388c00a845306025902014c00f036a005c2be800523b212448ed862d2da2012c8e988f3099613c402880e502ba00ec1cf8029273201648e78ad707ea08542dd8c5b00d6414c722832a80b3005c9cc96d123a601440ae803b001e476c00291d90c5a15f420182b7055a0d646fb8003163e37148ee402982ce30043af87c300525f1c4c081451806482c90383f525962fea025d1db23b2474c2788093020a0574248862d21f624942de8843121e216c71185c9057e05da017c005001e005c005911f0afa476424891db0c5a04147019350800b19140024017809619146d8911f02ba00eca67833b2bfa04743249145001e476c84991d90922005c02e90fb012e037c27b80cd106e207c0d3802f21ae1fcc1ad80832309005e02c91cf0096533cb92896123b2424c0b3835f0bda069c86b8017135627ec4e789bb098227d200bc0e50096533c32495fd00521d7c27784910c5636c488f815d0076451400b8003081601ac8dd935f06b6087c8c24017abfa00a43af94cf0e8636c488f909302ce0d7c19d8649228a003c8ed82a9054a461400b821b073a00ba00bc49102ba424c02d94db0256474446980170ed65dbc8e9406b859e0b2c08f40598c9257f402580290ebe13bca6791d9092218ac6d8911f02ba00ec8a294e706ca0ab401791850006013c07581a726be206c86b82cb0141012e00791db000a47643168d54807b5cbc26f8ee4805f46ec110822b045e089c00a9185233e47748bf803d23a1003e007802f0096435c07291d90c7e0012017c02f21ae012e0d3800e805f00bc8dd816300b2451400781670096474c2ce806b2e3236c40188101223e54d48ec8075004613248e880b5002a208203ac0392376058cb9780b52d120054b6890fb10361314ba9404b80b245140498039005e46ec0b1800f02ce) (ReplayFast.packedGroup 6 0x2ec2f78bdd0bd202ec02183bd180e2f1c12483c707ea010468d875d016102ee1de801b8b72006a05cd27917d502de2be80b58bda271a058d2210cd1014e29684ff09f6014c09040ad8a761ae43a440ab8c4e45ba00dc01b18a102a60aa8bba8053156401440a5814a001462840a5800a006a051cbff2bce312a050c72d2e6a0cc204fc6510e6632ca04cc7b1241650ec43540058bda00146aa408987a20b2c2104005813217bc002800d01120e1c1008b79014207fc5ee809f07a21c4403e87d10f9a1f3c29b9193181a174c07f86cb05b1027e1b88b78813317b493c8c0e80fb1e2403e4005860202240068099000a027c1ca87d112c1027e2f6930713ba590cb20809f24f202867a88c0e813f45344e386330c425b7a002c00d06020e5404483c3078a0f440028b790bd20774bcf4099860204c4044c0890bda49e460a408981121734542804301322a1415f8bc68113026415f80890bda17a493c804281330c041c381b5013200342f68805000617bc98393171d110266006809917160b2c62a40998c5e1e1c20a840f03720e1c2f69279295a265444a89271d761704352822d01324a540ec830f062e0b8c4e48b428133103ca5689951326487c44a83870bda49e420a800d16f2302c634979508f2030c5e3406398a2018c5dd4097978a26745d640938cee3262048c00d1715023e9658b8280fb1abc03e408b80b23142043c38107ee28ba041d72516e501d635286af2aa62e7a037c5e9008501b6618836118b5018e5e98063181d01ae151880680bf017c619803d1a5e305202fc03d0e1a1f044c0920b1b7219bc2f983f115ae0a3c0e5404baaba012a01ec0591876006c62b805f18b21c343e085171302308490597cd177a01ac2f9803c80d7017c62c80591876006c62b870d0f82260490597cd177a2624494851718421cbc9888e7f18960fc405f403d96162a2c2b3852109762e8c700803c80bf016461d806d17fe14b4398806b00be006c403847d18ae5cec5c3806f07922f5400987f1306101b6035805f00b2006c40387b918ae25843ba8bbd170e1f1c4c0922f26ea507c5ea406b80b230ec00d880708fa315c3d78ba32aaa260448a806d0a5a2ffc035861f185e25342b086e92bea394a036c01b18ae2e8c02c880707a6000402f8961224e0e548e387410f72518c26c870307dd017e02c8c3b17d6006c62b880708fa17cc02f80591876006c403847d0c3a271a02fcc2f2852304200dc00d170e0b2c00d8ba300be01b45ea807512c22ef4893825c80eb1f4400d8ba300b230ec2f78beb00be00345c383d1059614dc03a919b0d9e4c1499191b51f761004869407580da2f5402f80590bde152c03a89c680db017c0068b8700362e8c1e882cb00b230ec2f78beb0a6e0f94036919b0a9636ec4e38621040901b63679317260a0ffc9918fba80bf00345c3801b17460f4402c85ef17d6316440281d700be000200dc00d170e016461d85ef17d614dc00d8c590e5e075cc288bd512b23bec90597cd1779006e0068b8700b230ec2f78beb0e1e0fac608806d078e092400389c70bd201d4617801b17fd01d639f800d170e092402c8c3b0bde30445f585370e1e17a43108c2f24062ef440c937503b222b44718a330a322c84621406d83da2f5202cc2a300da2e8c2f68c5700b20f742f28001182230bc1ea8b870bd65ecc88c8bea80b3016462c872f00da2e8c2f68c5717aa1c6c1e48b8700df0f9c000406d8bda01b49738c5717aa5c844c0922f2416016462c8e09177a0f343868da31842019c00c934f1d4e0a0c625406d98ae016462c83d3126a260490597cd29462ef202cc5e5185e0a8c036806b17fe049404080270bda315c02c94bd1aa62f52036c5e5185e0a8c2f68c570e1a5f1c6108601157e304202cc18f031600041ea83c907a62e1c5ea8ba31cfa0162035cbff27323082034c4350069017e1f28bd480bb0f244bf405b87ba062c02cc2ef116d015e1e98b9480a70c1c14486ea80a30e441c98056809b10c413a942a80971c3425587310bee409c29683071bd613fc27d8635045a0374244825880371cc400d40158e8600541a1403fa61e100a01ec3d30ffe000201dcced18a900e628f8c5a80632e2c5be860316f500be1f78c5d000100b61b58c7c80531ed43cc402380a6204200ec3f7063900661e48ef4802f2bfc6f74015815a028a009c1e90055003e00c8c46801744c48f091471a52478a002cb8f20e20f440068b72800300040078005225e002c794858b23a6005487d96ff0025005600080d90189004e000909321ae0394071863b23b202ac8cf400b800200148978029223e54b4b9781a721ae03948ec8645093a00e2000c005225e00a488f81030016004c87d801523b24e8400085af0322069c8a290d70746212c427933f1072358c29396c6800300148978029223e040c0a8812d000a44bc025858b23a615f4005801523b218b48ed84910052447c0a8803b009a424c42192ff000246ec0978221045608bc8bf9185233e47740e8869700d2021c92d82a10dc50006002912f009a00a488f803b02a200548ec849110864bfc41e88490096162c8e9857d00164e840008003045a087c8ee9185165a499200ac00b0c5600148978029223e005c01191d3002a004c87d800b0c5600148978029223e040c00e802d22be5e3c41e8ae100a1)))) (q (q (ReplayFast.packedGroup 6 0x24c5c84073810a015c00985eb009a0f4c02d8ce506a601cc6888737139a3a92039c057009a0f4c042805b19ca0fdc5d1800b078601cc69d97b11a7d01ce17e87bd013a01cc76f409d8e46095417d825f03d60d9c129405b8026002c042805a81271c6495f8cf3291a4b442ab83bf173e045c5c9405780160f0cb92800b00ae004c049805baf66016c040409387a628aa009c04d016e002c04980130016024ca0f804d07aa2df46aa809d07aa2e2c2fc927921fa32a204ec3d5170d024e00583d307aa00ac5b74013802660c2042c3c32e4a002a02bc3d307aa02145b78085001600ac02683d31732015c00583d307862e447848171096d0216a0f800a80b30fc41fb95cf171901360058187010a4f6c17a8059009a0f4c515800b0786024a042c05900fb0f4c1be4059a832002a026c00b28320f4c1ea8b6f00160f0c0c381fb0be6179c1e98b0527b60fc417a804d125e264c40993af2dea342a026d7b319d2005e32d96f4801703e41e48bd9001635541e48059002e17e45e540178016355403e80d9215e0f24026801714ee247c5e18df9026e03eca46404d879203e45ec401780160f2402c8c0724f2385a005c07d00b203e41e4809d001617ac5e193af01fa2604080920b002e30cc6c685a71ae5005e00b90cd1add005e3028bd880170f0c1e490af01f2036402c807d001602741768a4d0bd62f0c9d7898926c603f400b81bd0346013419b81d9010903f638c80fd01fd005e02c83c901f20f0c85780d900fa02742f58bc3275e26049058101002e30cc6f487871655005e4c0920b122a261c47f898911c60bb4081866f002d040e6fe855b3046263c0b884dd1c55040670b8e330c0a37c207fce171bf22afc6f840fd8e32523461994291bf9027607e83c901b217ac5e1805900160ddc07c90af038a0f0c3d793af130e23fc4938bc7013a30cc719855b285216c42f98e0d01fe2f449ee930121ee38aa04ec3c900b201f42f58bc30e324ebc4c0920b178e03f4005837725a22f440808e170b620274aab8dfe820342bc0e283c90786247c78a85f301fe30843378e0681ff4b2423a828324d222f207ec3c901b217ac5e190af03b207c49d7898926c602165e394bb179d002e03e806b002202041e485eb1786021485783c3149218ac06c80f903460644853832f080650bc0ec81f1237e002c4b2835080fb0f24202840701b203e485783c315ae2934033807d00d6000a03ec20d15ae0c4c07e870d0c8601f430783e3093638b2033c0671c6503f683c8e3080b303e485783c900b217946aa8ad70a4209c207dc7131be9016606c80f9215e0f2402c80fb1c622bfca56899310264ebc5e18137282e389207dc70d00b20f2407c87c11302482c3378bd880b30f2407c90af1c6631446fc80fb00b2380a07dc5171c2630842908d7881f30f2403b40f78e1e3342014c64f005103d62968fe680bb0e042c1805c81e726c49d740f1940a264c1e68e93263e4862077c61f1f4e2f92075c78d14e60d3420d82230372485a02ec78d07920fcc1728d43111e017444e88b914e60d3420d841902160e8c0dc821f0f2903965ff80cb175a2fcc2c18bc481532eec0458c0f183e02a463f409780d6006c3fa879d138d018601e8c5080370a8c7ea80e512c24ec499387f701d6018400d809701be018c1a7803c80c3018460240ed81ca0a8c96340eb85461fe2072c76f07fe5152009c4510025038e16e92b081572dfc055406d844a0282002c00500d900e6002803880ab001402a40e1800a3d5a06fc0050641037600286aa81b700141d240d9800a283206bc00513e9035600289f080d7001403540cf800a200a066c0051845032e0028c00819300145df40c5800a315a060c005186102fe0028c12817b00145eb40bb800a313205cc005174902de00285f0816b00145f640b1800a2e22052c00518890286071934c8127061c25b408b800a314a037c79d0546185c523404181160a8cbe3800500de304c1518c0512c22ebc2c18041178d01be2d8806100dd024615197c680df0a8cbe3896125fa09a2030c0050c5617cc30986171a6e305c60f869b1845010604292fc805f1794616402d822e4b2423a86150531007e002802e80372f444af8bb8801b00146188c33179637845d9400798b600162f68d5500360014003800d195100160528005000e00342f68060800b001c0068b79003e0014003800d170e17a40ee401f800a02d49cc81c5000e00342f485ef07d6339c36e86f30e124bdc2f983bd003e00b42dc8ed3198500b60ff8004803f001c00685e917ba324c04984111919001605b800d0bda001c0028cb524f23282002c5ed1aaa01041cf8091003e001c00687b707ea343c48e806f000a17bc5ee802d1ce6155c1c64005800e01bc002800d19550016006800518c501be048801f00820fd454e85ed0bde02e2020c007001a17b40208c8724f231f2020cefd003e024403780b10142001c00685ef008102c6003800d153a0fdc77e8b708143001c00685ed0bde49e464d85e315390246003800d0bd22df2021c38530c9010663687e318bd007e04880078176010460a80b50bd202ec0218c1100ee001405083c70492303c38882cb0bd2301c2f68c0917e22e5400f83eb000d0286607800d049217a460387b3008617b46048711059643442f792dd17ba303425480a08083) (q (ReplayFast.packedGroup 6 0x62022c08b00162f4c026804480ab1564afa404581161f144c3898100b200bc315804500a9016657f808b0f8a26044c38055920e3154045800d183e1564905879101164bd404c892f26220fc416d8bbb02723122017cd55005e0a8c02a97c7183d015601780ed17a60a8c045800b0afa2584054402f811631540068c1f1e2a00ba016c621005901160578c54800f006c0034043808602c2019c00b000100b631580e124c5006e009804d01bd005e3a08096802300445f8927917fd00460658011175a005c5e2801b008a300a00dc011002e0a8c56780e4802f00445d680cb00162ff449a898124165f340768c028023032c0058bfd0e1a004400b8c031e66029ca5a8d45001a57fc0c382c0802f0ff400d401180220cb4601401197fa032c0058bc507ea182c5ff400d801a005c2f28011005a00cc0418bf08067003400b85e5002200b400587c512a626045d68915241628b41fb89770f264a645e28b930dca1764bf8402d8016072c5d98bf50f261cdc02a94068023003400b85e5001600440168f4d00cd00b6008800d002e002c019802d175e3d34642402d8f1e194400587d50f62156c3e28989130e26044a28969122a482c16d92cb190a0fc456b874304b60f040b88f090bae2eac252854502fa148c5dd8721176d00460068011005900ce00b800b17720fdc3c9981f1891005e02d8033001a0a0c624805900b600cc0068283002e173403c8c4a80b7005c005805b00c2254c5fd4061802e1734053808317fe01e45fe405188b201a2019c00d002e002c3d886510f1e018402c8bc70ab61f144c48987130225144b4920b05b64b2c1f8805117862f1c2ad878f0ca21ec400587c5130e25a4784810d13121c6404f809b039a249c47f88e3136e26ec5ea8e1f02ee15bc21c88572e8652c4019857a80a31d0c30a87a50a8a60a49db80d101a61174235869103fa0db41ba816900a20e740a1823b31360d0a02dc00b002e254c34087a500e61f144c0920b25960fc402d8bfe8107002c4a940738016254c5e28bfb00c31e3c369405980e6018200bc059002e1214006800b01062fd4141808e8107016400b8bcb185e1cdc3c3907280b317940064017801a179400b40558e3217ac5f0401786765c9426b83e10e66005c61695f70d5e30ba006c00d2946355402a80231302482c48a800d00b229ac988892f05d2030a02ccd5500aa008c4c0920b122a003400587d5019e00041f08017010a17e40419311125e2ee402c8bbb1bf65222042c1cb1766581c6164067985632145d94055801a3b846aa800d0ace008c4c0920b00ce488ca3485e7010a0fdc4978c8525b617cc5c98055014502164c0920b175a26845de4067830e0032011c00b0f8900360068093132500366aa800b0faa019c042800d00464b743e28981245e00645e58953178900363ea8ad71a360032033cd5500161f542b380d907ea019c5e2861b0976033c700800080cf1f544d0806681b3002c96592db01b21f144c0922f01f22f146f08bad0a422e4caec8bfe81f3159c30d92232bce05c45e885a3296e2ee42908b9e81b330347078bf08127002c6484085810a002c242808f98564b3c3e24085801617e464881991326362a041c00b1922419a03cc70d0e5e1e1c3078e490d4a1abc03c407d87ea190c3074079978e2f2ca058f2480e7002c035800107ba01cc6078ba104b649e42f28c2d12ee2eec04082f5143501ce3c3800b00d600041f080430f8e2604905860b12aa5f3430783f10be61abc14784d7011a01b60d4808080cb029c60e405b85ea1f144c38927014e2fec32b8bfc80b31b9439987d9241e030a021cb79170e010c2d88b7a8087010c3868b848087005c5c5804301223552021cb79002e2e2c0218ded16ee01ac9cc40178016005c5ba871900b22df495f84a916ee1f0c036805b13022e0c905878f259641cc3038b7300ca2de202cc7d500b1005e2f38b7d002e17ac0464017802e2ddc2f38b7d00b62e0c3c7941316f1016e02d94890d4a2e143078b8680db1cbc5c240178016005c6aa85e100d9005e3ea800b002e01b64a98b7c80b72dec5bc87d51e2a2df402cc031002f2e2c00b8b710c0e01645b78b7905ba1e4c00587c51312261c4c0898d1b82238c44a920b102e038c4978ea52456179c2bb86310db21b942678b7480b32e2c00b8b71283201145b940178c562e2c00580cf170a000400b85f30bfe17f45bb8b7b0976415200bc01700f20fd43c78b73014e2e0a021cb7d16f2010c5bd85af0061010e6be804280af488c0b8858e80872dc402680310016267c4d18b73218e0b9402b85e716ea1c643e58989130e26044c688e3112a48bc40b988f039205c4126856d24462dbc5bc8b7706f2541c0218309087e48b4036841880af2dc40268b7316f650fc5bc404d8e820ffc04b40318bca3552009c06b12c1002e1ea804d00ae2df4005803100ae004c1ea80ed171500c602b83d500620164a05807280b31e1c5c34031801601640bf87d500ae01341e983d507920f0c02d807d16de020c177926f16e2181c51e892f011e17cc6c7803080fb01640b88993165e01ce02b83d516f1016e02b83d516ed016602b800b28d201f202bc05707a6016c5d1878700e60214005805927b6484c16d83f11e06338c7098d2680b30f4c02d8ba300e6015c009800b0bd609541e1817100b2) (ReplayFast.packedGroup 6 0xc0ca18801705f2005402840179c3a189c8604013800a002c00081a9035e06c4001819d1aaa00740098e1d0c4e02ac8a490e1224606e40829519033230942da8c5880273554001801d0086001405b8023001a30544c08c330ab6245417b877500210026002800b000200741f38042800700c42f3800500160064009862b100a000400e804304a200243dd8007073e005c00884bb0e863b7c13d827f0006626c0108025240e55fc238803f0a2a031c0698070804b00143869053004a03cc7338bee80430014aaa898912521c3435287472aa600940108e67188d009616f8005189e13041fa80571839005e0029555131224a481380170d4a554c19c40138026001a00bc3f50bfe03c2004c019000e00740218005001624d44c485e500121b84397802480130024002800b126a2624494870d000e007402183f107ea00ac00b82510ca24c745cf4009800a002c49a8981245e2624003801d00861d6c0048171075a1d5cc0f80258056005e6aa80050f5e2e9c20092030eee1e7c639801680133554002800b126a2624003801d00861ebc0048517005e2e9c20092030eee03bc00bc5f3172200442ed809480133554003801d00860014005802b000a2e5c6be92230bce2e9c00881d51721001e00e8043000a002c017800707e60b946a188eb002e1f143ad858f1312261c4c0817111c62254917931b048a1b7c37380250b9a17946aa8029004e1ddc3b88b91002248b400482b5271a11742fd8ad5172d00a6005922f2636092c12686e70dbe350c4ad88b9113a0b941f987af06f248ac03f80e32a0e320420c80e7020a08940bc885910ba216c4208873112204b40f282d300aa02b4a8e92ff009e0d2a013c6f70e4634c45ce8b9500522e5a012c017004a001400580070f8a2604917931b049a1bbc37386df048a0b941f9858f002e1ee46a1897312b624ac47588b9113a3784017801d008618ac0138d5302e600cc01a802d008a4f243ba8b90805b2e5c3a08097134e26ac36f800500161f144c08915130e1ee402187af006e0e0420b804b00221dd40168b91173e14dca2485cf0d1900de4d389ab000a002c5d1841b036e5e1436080ea806b01745d14033800e001400e83f31a8622e400587c5130248bc98d82450c56261c44a804306f2541c20c81d9058a107405b4027800a002c3e28987112a262447180431732274c4eb8379245601fc07195070832039c08281d9044a0b14a8c8179083a21645f0881f0a661342012c0411aa9005e0128007805e00145c68007178213040068bb0800f00641cf8007176201bc6aa802f171a0b7c4d7801d00860014005870d2aaa009c4c48981131a004400b88e311da24a491788170e620fc4375830727fa260c11682d10dde093403f80530bee2ecc3bb8bab000a1c346aa89af13662ebc91680f70141001e00391711aa900be002800b003a010c015c3e700750096002800b1bc2358462c401d803a001c0128005001a305493c8c58804b001c6aa801d004a00ac2d78c24805700144538018804b001460a8c0507ea17f4509401d800a00744478013175d00760028007111e004c93c8bbc803700140368032800f001400582a300da0002002c007000a03143c3803500364a641f8801d05ea029c05d9497298202c405c83872372006200ec007018a1e1c01a801b25320fd405e401b8032001400e80bd132e24a400380a701b6006c01b80b0803b00ac060802f000e00e46aa8025003900e6015802f1326030495d80bf304617ac05a402b805e00d4002802b000e03143c385211b6602e2017c019008e031405f8993000e1e1c06b80d50072026c1d4824b005d011e06280bf02e2011c33280b4808f00ac25384a90022488c0604039817e00ac00380050072194405d804701824b7406e40479a5e031201cc997000e1ec401a8a11014a265437893a50e1e02c405a8137017e001c062878701720b7c53685e7018100d60158005000e1cdc399801125ba02ea015c02b0199006e00282f5132a249c00380c50f0e036c75d80b919a60f6c00d402b818a16c405f402587ea001a00ecd4f017d006e01280a4802b113c01a40058032001c0648005014a021c062400581be032400383f70f26035c06a800501620064397929b05965e843888997133602e48078929102e0bbcc288493018a01ac1c080470d86000c20f83c30d9e60dc074941d28323d247e78171017e03046a796f2800b006402d80df19a6032400383f70f261cbc94d89971332238c494881500be00ac04e80b50e1e00146aa93c90a6e0b1420a8f2101661f9c0608187278a07ea002ccd3005602d438782fd0036001c3c983f72536266c40b899711c602e416e83790e5e44d439187bd01ae035431585e5018212a400e841f058a3c8405980bf009213442f98039000a149400a401d8e1e1e4c1fb929b132a227c4cb89290e5e10540a9874d201e124c29c801d2de5017e00380c90f260fdc94d8995112a037c66980b905ba0de4397805b0e465aac16297af03b20c3a02dc3e101bd007e3dd84bb1dbe332c00f40598bf2017a022cd55000e03d4008403988be00e201dc06b0001006600c8c0e805f156c2af855d2f25006600c8045073e018a00cc33d0032022c0178023130224546be8401185a5afc2ad82f700210066045802f00462604917920b008a18ac62a800d0076))) (q (ReplayFast.packedGroup 3 0x1da006c005000e000c5c795551302482c0068ba92f9a01dc5ec400d800a001c0018b8f2aaa261c4938bd5001a190c75d400d80061e1c3c58bd901222f22003c003000e2f540018007001a2f6400280190e1a1f040358987124e003c5d483812f0a5efc71c86a5179e2f4421893270d32010a007c06b0006001c006896117b100360028019000e000c00587d517aa182c03e8ad6801300345e44007800a002c1ee803a800701ac0038961003600140058001001235540018007003a010c0ce81b1035e06a400987630ee63f147fd90191f1204140dc81b72ce654644158199108204b43e28981016e003c48a955d0022) (q (ReplayFast.packedGroup 2 0x183c1fb8009000201d45c64001800a1c3401e87c1131a205c005806b0002000c1c38081036a02241f0804280130014005870d0e5e00f4b7b80030c16183c35786b707ee1e1c003806b009a3554046807b126e016426b80110fd6007c0324003800a1c34001800b001a35540078bd90e5e01ec004400f8006) (ReplayFast.packedGroup 1 0x19000e000c0268001000a2f041d08c58800b00140018007009a00045d39555130e249c62c98011c72029c6274001800a001c005803d0c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39981 : (runProg 6 (evenMask 217) (s39981,get4 s39981 0) p39981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h58 h64 h78 h79 h87 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3313 u96 96) u124 124),Z6302,(R u1 Z4 1)⟩,⟨Z932,Z4130,(R Z7852 u64 64),Z932⟩,⟨(R u87 Z1597 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2412,Z5552,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z168 68),Z3503,Z6545,(R u68 Z168 68)⟩,⟨Z1108,(R Z4406 u120 120),Z1108,Z1108⟩,⟨Z1818,Z5107,Z1818,Z1818⟩,⟨Z2613,(R Z5728 u120 120),Z2613,Z2613⟩⟩,⟨⟨Z387,Z3712,Z7016,Z387⟩,⟨Z1288,Z4620,Z1288,Z1288⟩,⟨Z2005,Z5339,Z2005,Z2005⟩,⟨(R u117 Z2747 117),(R Z5820 u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3873,(R Z7556 u64 64),(R u78 Z632 78)⟩,⟨(R u32 Z1401 32),(R (R Z4915 u15 15) u79 79),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u44 Z2191 44),Z5445,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u121 Z2981 121),Z6006,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3355,Z6361,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4180 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R (R Z5026 u15 15) u79 79) u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2444,Z5571,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z206 65),Z3581,(R Z6600 u64 64),(R u65 Z206 65)⟩,⟨(R u87 Z1156 87),Z4490,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u68 Z1863 68),(R Z5148 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R (R Z5757 u106 106) u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z3750,(R Z7144 u64 64),(R u65 Z431 65)⟩,⟨Z1327,(R Z4658 u120 120),Z1327,Z1327⟩,⟨Z2028,(R Z5375 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2785 117),(R Z5839 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4050 u15 15) u79 79),(R Z7659 u64 64),(R u78 Z690 78)⟩,⟨Z1450,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1450,Z1450⟩,⟨Z2235,Z5473,Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z6098 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3415,Z6426,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4298 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1726,(R (R Z5042 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2490,(R (R Z5669 u106 106) u124 124),Z2490,Z2490⟩⟩,⟨⟨(R u78 Z262 78),Z3620,(R Z6708 u64 64),(R u78 Z262 78)⟩,⟨(R u87 Z1180 87),Z4528,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u117 Z1917 117),(R Z5168 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2683,(R (R Z5780 u106 106) u124 124),Z2683,Z2683⟩⟩,⟨⟨Z529,Z3786,(R Z7342 u64 64),Z529⟩,⟨Z1348,(R Z4684 u124 124),Z1348,Z1348⟩,⟨Z2055,(R Z5394 u124 124),Z2055,Z2055⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z5857 u120 120) u124 124),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z811,(R (R Z4078 u15 15) u79 79),(R Z7711 u64 64),Z811⟩,⟨Z1499,(R (R Z4965 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u44 Z2259 44),Z5493,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z6162,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3470,Z6494,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R Z4356 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1782,Z5077,Z1782,Z1782⟩,⟨Z2573,(R Z5699 u124 124),Z2573,Z2573⟩⟩,⟨⟨(R u4 Z345 4),Z3674,(R Z6882 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R (R Z4579 u106 106) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1963,Z5316,Z1963,Z1963⟩,⟨(R u53 Z2726 53),(R Z5798 u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z3830,Z7455,(R u44 (R u4 Z564 4) 44)⟩,⟨Z1379,(R Z4722 u124 124),Z1379,Z1379⟩,⟨(R u57 Z2095 57),Z5410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z5947,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z882,(R (R Z4102 u15 15) u79 79),(R Z7786 u64 64),Z882⟩,⟨(R u78 Z1534 78),(R (R Z4994 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u110 Z2376 110),Z5526,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3235 u64 64),(R Z6230 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z6310,(R u1 Z10 1)⟩,⟨(R Z942 u23 23),Z4148,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u32 Z1609 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2423 u15 15),(R Z5556 u124 124),(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨(R u68 Z172 68),Z3527,Z6561,(R u68 Z172 68)⟩,⟨Z1116,Z4413,Z1116,Z1116⟩,⟨(R u4 Z1828 4),Z5113,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2622,(R Z5735 u124 124),Z2622,Z2622⟩⟩,⟨⟨(R u1 Z398 1),Z3725,Z7025,(R u1 Z398 1)⟩,⟨Z1300,(R Z4636 u120 120),Z1300,Z1300⟩,⟨Z2012,Z5356,Z2012,Z2012⟩,⟨Z2753,(R Z5824 u120 120),Z2753,Z2753⟩⟩,⟨⟨(R Z651 u79 79),Z3877,(R Z7611 u64 64),(R Z651 u79 79)⟩,⟨Z1409,(R (R Z4919 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u44 Z2196 44),(R Z5451 u124 124),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3001 57),(R Z6028 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z6374,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4188,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R (R Z5030 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u79 79),Z5575,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u65 Z213 65),Z3591,Z6622,(R u65 Z213 65)⟩,⟨(R u87 Z1161 87),(R Z4498 u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u53 Z1879 53),(R (R Z5153 u106 106) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,(R Z5763 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z456,Z3757,(R Z7226 u64 64),Z456⟩,⟨Z1332,Z4667,Z1332,Z1332⟩,⟨Z2033,(R (R Z5379 u106 106) u124 124),Z2033,Z2033⟩,⟨(R u117 Z2789 117),(R Z5843 u120 120),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4058 u15 15) u79 79),(R Z7677 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1464,(R (R Z4952 u15 15) u79 79),Z1464,Z1464⟩,⟨(R Z2239 u108 108),(R Z5477 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3061,Z6110,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z88,Z3422,(R Z6448 u64 64),Z88⟩,⟨(R u53 Z1032 53),Z4310,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1736,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1736,Z1736⟩,⟨Z2500,Z5678,Z2500,Z2500⟩⟩,⟨⟨Z281,Z3633,Z6782,Z281⟩,⟨(R u32 Z1196 32),Z4551,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1937,Z5173,Z1937,Z1937⟩,⟨Z2695,(R (R Z5784 u106 106) u120 120),Z2695,Z2695⟩⟩,⟨⟨Z543,Z3794,(R Z7396 u64 64),Z543⟩,⟨Z1359,(R Z4694 u120 120),Z1359,Z1359⟩,⟨Z2065,Z5398,Z2065,Z2065⟩,⟨(R Z2880 u64 64),(R Z5861 u124 124),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4083 u15 15) u79 79) u106 106),(R Z7731 u64 64),(R u1 Z823 1)⟩,⟨(R u32 Z1504 32),(R (R Z4970 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u44 Z2267 44),(R Z5499 u120 120),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R (R Z3183 u46 46) u58 58),Z6174,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3477,Z6506,(R u4 Z154 4)⟩,⟨Z1082,Z4364,Z1082,Z1082⟩,⟨Z1790,Z5086,Z1790,Z1790⟩,⟨(R Z2584 u58 58),(R Z5704 u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u4 Z352 4),Z3680,(R Z6916 u64 64),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z4585 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 Z1967 110),(R Z5323 u120 120),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2731 53),(R Z5804 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3837,Z7476,(R u68 Z580 68)⟩,⟨Z1387,Z4730,Z1387,Z1387⟩,⟨(R u121 Z2123 121),(R Z5416 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z5966,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z895,(R (R (R Z4109 u15 15) u79 79) u124 124),(R Z7802 u64 64),Z895⟩,⟨Z1544,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1544,Z1544⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5534,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3244,Z6242,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,Z6326,(R u1 Z14 1)⟩,⟨(R u87 Z954 87),Z4161,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u32 Z1617 32),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2429,Z5560,Z2429,Z2429⟩⟩,⟨⟨(R u1 Z176 1),Z3550,(R Z6567 u64 64),(R u1 Z176 1)⟩,⟨Z1120,Z4418,Z1120,Z1120⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5129,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨Z2639,(R Z5744 u124 124),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),Z3730,(R Z7036 u64 64),(R u65 Z415 65)⟩,⟨(R Z1311 u58 58),(R Z4640 u124 124),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2018,Z5365,Z2018,Z2018⟩,⟨(R u53 Z2757 53),(R Z5828 u120 120),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3881,(R Z7631 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1422,(R (R Z4940 u15 15) u79 79),Z1422,Z1422⟩,⟨Z2206,Z5458,Z2206,Z2206⟩,⟨(R u57 Z3011 57),Z6046,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z6398 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4270,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),(R (R Z5034 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z5583 u120 120),Z2463,Z2463⟩⟩,⟨⟨Z225,Z3596,Z6646,Z225⟩,⟨(R u87 Z1165 87),Z4506,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1900 117),Z5157,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,(R Z5772 u106 106),Z2672,Z2672⟩⟩,⟨⟨(R Z466 u14 14),Z3763,(R Z7264 u64 64),(R Z466 u14 14)⟩,⟨Z1336,Z4671,Z1336,Z1336⟩,⟨Z2040,Z5383,Z2040,Z2040⟩,⟨(R u53 Z2809 53),(R (R Z5847 u120 120) u124 124),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4062 u15 15) u79 79),Z7689,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1472,(R (R Z4957 u15 15) u79 79),Z1472,Z1472⟩,⟨(R u44 Z2245 44),Z5481,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6126,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3428,Z6458,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4322,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1750,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5689 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 Z317 87),Z3641,Z6829,(R u87 Z317 87)⟩,⟨(R u32 Z1202 32),(R Z4564 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1948 u46 46),Z5182,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2715 u120 120),Z5789,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3801,(R Z7433 u64 64),(R u4 Z548 4)⟩,⟨Z1366,Z4704,Z1366,Z1366⟩,⟨(R Z2080 u120 120),Z5402,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2885 u64 64),(R Z5866 u124 124),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4088 u15 15) u79 79),(R Z7747 u64 64),(R u65 Z840 65)⟩,⟨(R u32 Z1511 32),(R (R Z4974 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2316 u46 46),(R Z5504 u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3200 110),Z6190,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3489,(R Z6530 u64 64),(R u68 Z160 68)⟩,⟨Z1093,Z4374,Z1093,Z1093⟩,⟨Z1803,Z5094,Z1803,Z1803⟩,⟨Z2601,(R Z5710 u106 106),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z366 68),Z3689,Z6965,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z4596,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1982,Z5328,Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z5810,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z599,Z3858,(R Z7488 u64 64),Z599⟩,⟨Z1391,(R (R Z4906 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2131 u106 106),(R Z5421 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z5982,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z908,(R (R Z4113 u15 15) u79 79),Z7821,Z908⟩,⟨Z1553,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5539 u124 124),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3257,Z6254,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R Z6348 u64 64),(R u1 Z18 1)⟩,⟨Z967,(R Z4174 u120 120),Z967,Z967⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5022 u15 15) u79 79),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2435,Z5566,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z187 1),Z3570,Z6578,(R u1 Z187 1)⟩,⟨Z1125,Z4480,Z1125,Z1125⟩,⟨(R u68 Z1851 68),(R Z5134 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2659,Z5752,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3737,Z7118,(R u65 Z424 65)⟩,⟨Z1316,Z4649,Z1316,Z1316⟩,⟨Z2024,(R Z5370 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2761 53),(R Z5834 u120 120),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3885,(R Z7642 u64 64),(R u78 Z686 78)⟩,⟨(R Z1444 u124 124),(R (R Z4944 u15 15) u79 79),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2228,(R Z5467 u106 106),Z2228,Z2228⟩,⟨(R u57 Z3015 57),Z6066,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,Z6410,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4282,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1717,(R (R (R Z5038 u15 15) u79 79) u120 120),Z1717,Z1717⟩,⟨(R u110 Z2483 110),Z5658,(R u110 Z2483 110),(R u110 Z2483 110)⟩⟩,⟨⟨(R Z250 u14 14),Z3615,(R Z6669 u64 64),(R Z250 u14 14)⟩,⟨(R u87 Z1176 87),Z4512,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u117 Z1909 117),Z5164,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2678,(R (R Z5776 u106 106) u124 124),Z2678,Z2678⟩⟩,⟨⟨Z493,Z3780,(R Z7282 u64 64),Z493⟩,⟨Z1340,(R Z4678 u120 120),Z1340,Z1340⟩,⟨Z2046,Z5390,Z2046,Z2046⟩,⟨(R u117 Z2843 117),(R Z5853 u120 120),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4066 u15 15) u79 79),Z7695,(R u32 Z778 32)⟩,⟨Z1495,(R (R Z4961 u15 15) u79 79),Z1495,Z1495⟩,⟨(R u44 Z2254 44),Z5488,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6138,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3445,Z6486,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4344,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1763 u106 106),(R (R (R Z5055 u15 15) u79 79) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5693,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3649,(R Z6855 u64 64),(R u4 Z335 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4570 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u110 Z1952 110),(R Z5191 u124 124),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2721 53),(R Z5793 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3826,Z7441,(R u4 Z557 4)⟩,⟨Z1373,(R Z4716 u120 120),Z1373,Z1373⟩,⟨(R u57 Z2086 57),Z5406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R Z5871 u120 120),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z864,(R (R Z4092 u15 15) u79 79),(R Z7758 u64 64),Z864⟩,⟨(R Z1525 u14 14),(R (R Z4978 u15 15) u79 79),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2321,Z5521,Z2321,Z2321⟩,⟨Z3231,Z6202,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3496,Z6534,(R u68 Z164 68)⟩,⟨Z1103,Z4393,Z1103,Z1103⟩,⟨Z1814,Z5101,Z1814,Z1814⟩,⟨Z2608,(R Z5722 u124 124),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z373 68),Z3696,(R Z6991 u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R Z4608 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1995,Z5333,Z1995,Z1995⟩,⟨(R u117 Z2741 117),Z5816,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3862,Z7514,(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u44 Z2151 44),(R Z5428 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2944 121),Z5990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z915,(R (R Z4118 u15 15) u79 79),(R Z7832 u64 64),Z915⟩,⟨Z1566,(R (R Z5006 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2404,(R (R Z5548 u106 106) u124 124),Z2404,Z2404⟩,⟨Z3261,Z6286,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3314 u96 96) u120 120),Z6305,(R u1 Z6 1)⟩,⟨(R Z938 u23 23),Z4132,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5011 u15 15) u79 79),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2413,Z5553,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z169 68),Z3505,Z6546,(R u68 Z169 68)⟩,⟨Z1113,(R Z4408 u120 120),Z1113,Z1113⟩,⟨(R u4 Z1822 4),Z5108,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2618,(R Z5729 u124 124),Z2618,Z2618⟩⟩,⟨⟨(R u1 Z389 1),Z3713,Z7020,(R u1 Z389 1)⟩,⟨Z1290,Z4622,Z1290,Z1290⟩,⟨Z2007,Z5352,Z2007,Z2007⟩,⟨(R u117 Z2748 117),Z5821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3874,(R Z7565 u64 64),(R u78 Z633 78)⟩,⟨Z1403,(R (R Z4916 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u44 Z2193 44),Z5446,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6018,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3357,Z6362,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4181,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1659,(R (R Z5027 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2448,Z5572,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z207 65),Z3585,Z6602,(R u65 Z207 65)⟩,⟨(R u87 Z1157 87),Z4491,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z1865 u108 108),(R Z5149 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2665,(R (R Z5758 u106 106) u124 124),Z2665,Z2665⟩⟩,⟨⟨Z436,Z3753,(R Z7171 u64 64),Z436⟩,⟨Z1328,(R Z4660 u120 120),Z1328,Z1328⟩,⟨Z2029,(R Z5376 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2786 117),(R Z5840 u124 124),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4051 u15 15) u79 79),(R Z7666 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1453,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1453,Z1453⟩,⟨(R Z2236 u108 108),Z5474,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3040 121),(R Z6100 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,Z6438,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4302 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1729,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1729,Z1729⟩,⟨(R u110 Z2494 110),(R Z5671 u106 106),(R u110 Z2494 110),(R u110 Z2494 110)⟩⟩,⟨⟨(R u78 Z268 78),Z3621,(R Z6710 u64 64),(R u78 Z268 78)⟩,⟨(R u87 Z1181 87),Z4536,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1919,(R Z5169 u124 124),Z1919,Z1919⟩,⟨Z2684,(R Z5781 u106 106),Z2684,Z2684⟩⟩,⟨⟨Z535,Z3787,(R Z7352 u64 64),Z535⟩,⟨Z1349,Z4685,Z1349,Z1349⟩,⟨Z2056,Z5395,Z2056,Z2056⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z5858 u120 120),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4080 u15 15) u79 79),(R Z7717 u64 64),(R u1 Z814 1)⟩,⟨Z1500,(R (R Z4967 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u44 Z2261 44),Z5494,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z6166 u64 64),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3471,Z6495,(R u4 Z148 4)⟩,⟨Z1076,(R Z4358 u124 124),Z1076,Z1076⟩,⟨Z1787,(R Z5078 u106 106),Z1787,Z1787⟩,⟨Z2576,Z5701,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3675,(R Z6900 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R (R Z4580 u106 106) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u110 Z1964 110),(R Z5317 u106 106),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2727 53),(R Z5799 u124 124),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z3831,(R Z7460 u64 64),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1381,(R Z4724 u124 124),Z1381,Z1381⟩,⟨(R u57 Z2100 57),Z5411,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z5954,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z885,(R (R Z4104 u15 15) u79 79),(R Z7795 u64 64),Z885⟩,⟨Z1535,(R (R Z4995 u15 15) u79 79),Z1535,Z1535⟩,⟨(R u110 Z2377 110),Z5527,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3237,(R Z6232 u64 64),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z6314,(R u1 Z11 1)⟩,⟨(R Z943 u23 23),(R Z4149 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u32 Z1611 32),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2424 u15 15),Z5557,(R Z2424 u15 15),(R Z2424 u15 15)⟩⟩,⟨⟨(R u68 Z173 68),Z3530,Z6562,(R u68 Z173 68)⟩,⟨Z1117,Z4415,Z1117,Z1117⟩,⟨(R u4 Z1831 4),Z5114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z5736,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z402 1),Z3726,(R Z7026 u64 64),(R u1 Z402 1)⟩,⟨Z1302,(R Z4637 u124 124),Z1302,Z1302⟩,⟨Z2013,(R Z5359 u120 120),Z2013,Z2013⟩,⟨(R u53 Z2754 53),(R Z5825 u124 124),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3878,(R Z7617 u64 64),(R u78 Z679 78)⟩,⟨(R u32 Z1412 32),(R (R Z4920 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u44 Z2198 44),Z5455,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3002 57),Z6030,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z6378,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4254,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),(R (R Z5031 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5576,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z214 65),Z3593,(R Z6626 u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1162 87),(R Z4500 u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u53 Z1885 53),(R (R Z5154 u106 106) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,(R Z5766 u106 106),Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z3759,(R Z7237 u64 64),(R Z461 u14 14)⟩,⟨Z1333,Z4668,Z1333,Z1333⟩,⟨Z2034,(R Z5380 u106 106),Z2034,Z2034⟩,⟨Z2806,(R Z5844 u124 124),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4059 u15 15) u79 79),(R Z7686 u64 64),(R u78 Z695 78)⟩,⟨Z1469,(R (R Z4954 u15 15) u79 79),Z1469,Z1469⟩,⟨(R Z2240 u108 108),(R Z5478 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3072 44),Z6114,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3424,Z6450,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z4312,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1738,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1738,Z1738⟩,⟨(R Z2505 u108 108),(R Z5683 u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3635,(R Z6792 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1197 32),Z4552,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1940,(R Z5174 u120 120),Z1940,Z1940⟩,⟨Z2696,(R (R Z5785 u106 106) u120 120),Z2696,Z2696⟩⟩,⟨⟨(R Z544 u79 79),Z3797,(R Z7422 u64 64),(R Z544 u79 79)⟩,⟨Z1362,(R Z4696 u120 120),Z1362,Z1362⟩,⟨(R Z2077 u120 120),(R Z5399 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2881 u64 64),Z5862,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7732 u64 64),(R u1 Z825 1)⟩,⟨Z1505,(R (R Z4971 u15 15) u79 79),Z1505,Z1505⟩,⟨(R u44 Z2268 44),(R Z5500 u124 124),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z6178,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3481,Z6510,(R u4 Z155 4)⟩,⟨Z1087,Z4366,Z1087,Z1087⟩,⟨Z1796,Z5087,Z1796,Z1796⟩,⟨(R Z2585 u58 58),(R Z5706 u124 124),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u4 Z353 4),Z3682,(R Z6931 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z4586 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z1968 110),(R Z5324 u124 124),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2732 53),Z5805,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3839,Z7477,(R u68 Z583 68)⟩,⟨Z1388,Z4731,Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z5417,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z5970,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z897,(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7807 u64 64),Z897⟩,⟨(R u78 Z1545 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u110 (R u78 Z2389 78) 110),Z5535,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨Z3245,Z6246,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,Z6338,(R u1 Z15 1)⟩,⟨(R u87 Z956 87),Z4163,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u32 Z1618 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2430,Z5561,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z180 1),Z3563,(R Z6568 u64 64),(R u1 Z180 1)⟩,⟨Z1121,Z4419,Z1121,Z1121⟩,⟨(R u4 Z1837 4),Z5130,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R (R Z5747 u120 120) u124 124),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z418 65),Z3732,Z7085,(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),Z4641,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2020,Z5366,Z2020,Z2020⟩,⟨(R u53 Z2758 53),(R Z5829 u124 124),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3882,Z7633,(R u78 Z683 78)⟩,⟨Z1423,(R (R Z4941 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2207,(R Z5461 u124 124),Z2207,Z2207⟩,⟨(R u57 Z3012 57),Z6054,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z6402,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4274 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),(R (R Z5035 u15 15) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u44 Z2472 44),(R Z5585 u124 124),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z228,Z3603,(R Z6650 u64 64),Z228⟩,⟨(R u87 Z1169 87),Z4508,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u117 Z1903 117),Z5158,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,(R Z5773 u106 106),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z472 78),Z3775,Z7272,(R u78 Z472 78)⟩,⟨Z1337,Z4672,Z1337,Z1337⟩,⟨Z2041,Z5384,Z2041,Z2041⟩,⟨(R u53 Z2817 53),(R Z5848 u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4063 u15 15) u79 79),Z7690,(R u78 Z699 78)⟩,⟨Z1473,(R (R Z4958 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u44 Z2247 44),Z5482,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6129,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3430,Z6462,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4328,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1760 u106 106),(R (R (R Z5052 u15 15) u79 79) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5690 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u87 Z323 87),Z3642,Z6831,(R u87 Z323 87)⟩,⟨(R Z1205 u23 23),(R Z4566 u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z1949 u46 46),Z5185,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2716 u124 124),Z5790,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3803,Z7434,(R u4 Z551 4)⟩,⟨Z1367,Z4706,Z1367,Z1367⟩,⟨(R Z2081 u120 120),Z5403,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2920 57),(R Z5867 u124 124),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4089 u15 15) u79 79),(R Z7753 u64 64),(R u65 Z845 65)⟩,⟨(R u32 Z1513 32),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2318 u46 46),(R Z5505 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3206,Z6193,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3491,(R Z6531 u64 64),(R u68 Z161 68)⟩,⟨Z1098,(R Z4382 u106 106),Z1098,Z1098⟩,⟨Z1805,Z5095,Z1805,Z1805⟩,⟨Z2602,(R (R Z5713 u106 106) u120 120),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z367 68),Z3690,(R Z6970 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z4599,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1984,Z5329,Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R (R Z5811 u120 120) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z618,Z3859,Z7502,Z618⟩,⟨Z1392,(R (R Z4907 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u44 Z2138 44),Z5423,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2941 121),Z5985,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z911,(R (R Z4114 u15 15) u79 79),(R Z7822 u64 64),Z911⟩,⟨(R u32 Z1554 32),(R (R Z5003 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2401,(R Z5542 u106 106),Z2401,Z2401⟩,⟨Z3258,Z6262,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z6350,(R u65 Z20 65)⟩,⟨Z970,(R Z4175 u120 120),Z970,Z970⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5023 u15 15) u79 79),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2438,Z5567,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z192 1),Z3572,Z6594,(R u1 Z192 1)⟩,⟨Z1126,Z4484,Z1126,Z1126⟩,⟨(R u68 Z1854 68),(R Z5135 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R Z5754 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z3738,Z7120,(R u65 Z427 65)⟩,⟨Z1322,Z4651,Z1322,Z1322⟩,⟨Z2025,Z5371,Z2025,Z2025⟩,⟨(R u53 Z2762 53),(R Z5836 u124 124),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3886,Z7646,(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z4945 u15 15) u79 79),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2230,(R Z5468 u106 106),Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6070,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3390,Z6414,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4290,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1718,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1718,Z1718⟩,⟨(R u110 Z2484 110),(R Z5660 u124 124),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z251,Z3616,(R Z6670 u64 64),Z251⟩,⟨(R u87 Z1177 87),(R Z4516 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u117 Z1911 117),Z5165,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2679,(R Z5777 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R Z514 u15 15),Z3782,Z7290,(R Z514 u15 15)⟩,⟨Z1341,(R Z4680 u120 120),Z1341,Z1341⟩,⟨Z2047,Z5391,Z2047,Z2047⟩,⟨(R u117 Z2844 117),(R Z5854 u124 124),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4067 u15 15) u79 79),(R Z7696 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨Z1496,(R (R (R Z4962 u15 15) u79 79) u120 120),Z1496,Z1496⟩,⟨(R u44 Z2255 44),(R Z5490 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6142,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3446,(R Z6490 u64 64),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4346,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1764 u106 106),(R (R Z5056 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5694 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3651,(R Z6868 u64 64),(R u4 Z339 4)⟩,⟨Z1235,(R Z4572 u106 106),Z1235,Z1235⟩,⟨Z1954,Z5192,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z5794,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3827,(R Z7443 u64 64),(R u4 Z560 4)⟩,⟨Z1375,(R Z4717 u120 120),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z5407,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R Z5872 u124 124),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z873,(R (R Z4094 u15 15) u79 79),(R Z7767 u64 64),Z873⟩,⟨Z1531,(R (R Z4991 u15 15) u79 79),Z1531,Z1531⟩,⟨(R u110 Z2322 110),Z5523,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R Z3232 u64 64),Z6206,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3498,Z6537,(R u68 Z165 68)⟩,⟨Z1104,Z4394,Z1104,Z1104⟩,⟨Z1815,Z5103,Z1815,Z1815⟩,⟨Z2609,Z5723,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z377 68),Z3707,(R Z7000 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z4612 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1998,Z5334,Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z5817,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3863,(R Z7521 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1398,(R (R Z4912 u15 15) u79 79),Z1398,Z1398⟩,⟨(R (R Z2161 u46 46) u58 58),Z5430,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2945 121),Z5994,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z916,(R (R Z4119 u15 15) u79 79),Z7840,Z916⟩,⟨(R u87 Z1590 87),(R (R Z5007 u15 15) u79 79),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2406,(R Z5549 u106 106),Z2406,Z2406⟩,⟨Z3263,(R Z6292 u64 64),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3315 u96 96) u120 120) u124 124),Z6306,(R u1 Z8 1)⟩,⟨(R Z940 u23 23),Z4134,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u32 Z1607 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2415,Z5554,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z170 68),Z3506,Z6557,(R u68 Z170 68)⟩,⟨Z1114,(R Z4410 u124 124),Z1114,Z1114⟩,⟨(R u4 Z1825 4),Z5110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2620,Z5732,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3715,(R Z7021 u64 64),(R u1 Z392 1)⟩,⟨Z1296,Z4624,Z1296,Z1296⟩,⟨Z2008,(R Z5353 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z5822,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3875,(R Z7596 u64 64),(R u78 Z634 78)⟩,⟨(R u32 Z1406 32),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u44 Z2194 44),Z5447,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z2999,Z6022,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,Z6366,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4184,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R (R Z5028 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u79 79),(R Z5573 u120 120),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u65 Z208 65),Z3587,Z6606,(R u65 Z208 65)⟩,⟨(R u87 Z1158 87),Z4494,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1871,(R Z5150 u106 106),Z1871,Z1871⟩,⟨Z2666,(R Z5759 u106 106),Z2666,Z2666⟩⟩,⟨⟨Z440,Z3754,(R Z7201 u64 64),Z440⟩,⟨Z1329,Z4665,Z1329,Z1329⟩,⟨Z2030,(R Z5377 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2787 117),Z5841,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4052 u15 15) u79 79),(R Z7672 u64 64),(R u78 Z692 78)⟩,⟨Z1455,(R (R Z4950 u15 15) u79 79),Z1455,Z1455⟩,⟨(R Z2237 u108 108),Z5475,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3041 121),Z6102,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3418,Z6442,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4303 u124 124),Z1023,Z1023⟩,⟨Z1734,(R (R Z5045 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u110 Z2495 110),Z5672,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u78 Z274 78),Z3629,(R Z6730 u64 64),(R u78 Z274 78)⟩,⟨Z1182,(R Z4544 u124 124),Z1182,Z1182⟩,⟨Z1924,Z5170,Z1924,Z1924⟩,⟨Z2689,(R Z5782 u106 106),Z2689,Z2689⟩⟩,⟨⟨(R Z540 u79 79),Z3789,(R Z7361 u64 64),(R Z540 u79 79)⟩,⟨Z1350,Z4690,Z1350,Z1350⟩,⟨Z2058,Z5396,Z2058,Z2058⟩,⟨Z2865,(R Z5859 u120 120),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7720,(R u1 Z817 1)⟩,⟨(R u32 Z1501 32),(R (R Z4968 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u44 Z2264 44),(R Z5496 u124 124),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z6168 u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3472,Z6498,(R u4 Z152 4)⟩,⟨Z1077,(R Z4359 u124 124),Z1077,Z1077⟩,⟨Z1788,Z5081,Z1788,Z1788⟩,⟨(R Z2581 u58 58),(R (R Z5702 u120 120) u124 124),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u4 Z347 4),Z3677,Z6910,(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z4582 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z1965 110),Z5319,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2728 53),Z5800,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3833,(R Z7467 u64 64),(R u68 Z574 68)⟩,⟨Z1384,(R Z4726 u124 124),Z1384,Z1384⟩,⟨(R u57 Z2102 57),(R (R Z5412 u120 120) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z5958,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z887,(R (R (R Z4106 u15 15) u79 79) u120 120),Z7797,Z887⟩,⟨(R u78 Z1536 78),(R (R Z4996 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u110 (R u78 Z2378 78) 110),(R Z5529 u124 124),(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨Z3242,Z6234,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z6318,(R u1 Z12 1)⟩,⟨(R u87 Z948 87),(R Z4150 u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u32 Z1612 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2426 u15 15),Z5558,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3531,(R Z6565 u64 64),(R u68 Z174 68)⟩,⟨Z1118,Z4416,Z1118,Z1118⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5127,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2634,Z5737,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z404 1),Z3727,Z7034,(R u1 Z404 1)⟩,⟨Z1305,(R Z4638 u124 124),Z1305,Z1305⟩,⟨Z2014,Z5361,Z2014,Z2014⟩,⟨(R u53 Z2755 53),Z5826,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3879,Z7620,(R u78 Z680 78)⟩,⟨(R u32 Z1413 32),(R (R Z4937 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2200,Z5456,Z2200,Z2200⟩,⟨(R u57 Z3003 57),Z6038,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z6390,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4258,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2459 44),Z5580,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u65 Z218 65),Z3594,Z6630,(R u65 Z218 65)⟩,⟨(R u87 Z1163 87),(R Z4502 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u53 Z1887 53),(R Z5155 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2670,(R Z5769 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R Z462 u14 14),Z3761,(R Z7247 u64 64),(R Z462 u14 14)⟩,⟨Z1334,Z4669,Z1334,Z1334⟩,⟨Z2038,(R Z5381 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z5845,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4060 u15 15) u79 79),(R Z7687 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1470,(R (R Z4955 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2241,Z5479,Z2241,Z2241⟩,⟨(R (R Z3074 u58 58) u64 64),Z6118,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3425,Z6453,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z4314,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1741,(R (R Z5049 u15 15) u79 79),Z1741,Z1741⟩,⟨Z2507,(R Z5684 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R Z303 u15 15),Z3637,(R Z6805 u64 64),(R Z303 u15 15)⟩,⟨Z1198,(R Z4556 u106 106),Z1198,Z1198⟩,⟨Z1943,Z5176,Z1943,Z1943⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z5787 u106 106) u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z545 u79 79),Z3799,Z7424,(R Z545 u79 79)⟩,⟨Z1363,(R Z4700 u124 124),Z1363,Z1363⟩,⟨Z2078,(R Z5400 u124 124),Z2078,Z2078⟩,⟨(R Z2883 u64 64),(R Z5864 u120 120),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4086 u15 15) u79 79),Z7735,(R u1 Z828 1)⟩,⟨Z1507,(R (R Z4972 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2295,Z5502,Z2295,Z2295⟩,⟨(R u110 Z3196 110),Z6182,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3483,Z6526,(R u4 Z157 4)⟩,⟨Z1088,Z4367,Z1088,Z1088⟩,⟨Z1799,Z5090,Z1799,Z1799⟩,⟨Z2599,Z5707,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3684,(R Z6945 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R Z4587 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1973,Z5325,Z1973,Z1973⟩,⟨(R u53 Z2734 53),(R Z5808 u124 124),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3841,(R Z7478 u64 64),(R u68 Z586 68)⟩,⟨Z1389,Z4732,Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z5419,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z5974,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z899,(R (R (R Z4111 u15 15) u79 79) u124 124),(R Z7817 u64 64),Z899⟩,⟨(R u78 Z1546 78),(R (R Z5000 u15 15) u79 79),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u110 (R u78 Z2390 78) 110),Z5536,(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨Z3246,Z6250,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z6342,(R u1 Z16 1)⟩,⟨Z958,Z4166,Z958,Z958⟩,⟨(R u32 Z1620 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2432,(R Z5562 u120 120),Z2432,Z2432⟩⟩,⟨⟨(R u1 Z181 1),Z3566,Z6570,(R u1 Z181 1)⟩,⟨Z1123,Z4472,Z1123,Z1123⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5131,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2648,(R Z5748 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7106 u64 64),(R u65 Z421 65)⟩,⟨(R Z1313 u58 58),Z4644,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2021,Z5367,Z2021,Z2021⟩,⟨(R u53 Z2759 53),(R (R Z5832 u120 120) u124 124),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3883,Z7635,(R u78 Z684 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z4942 u15 15) u79 79) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2215,Z5463,Z2215,Z2215⟩,⟨(R u57 Z3013 57),Z6061,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z6406,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4275 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,(R (R Z5036 u15 15) u79 79),Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z5586,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z244,Z3613,Z6662,Z244⟩,⟨(R u87 Z1172 87),Z4509,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u117 Z1905 117),(R Z5162 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2675,(R Z5774 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z478 78),Z3776,Z7275,(R u78 Z478 78)⟩,⟨Z1338,Z4674,Z1338,Z1338⟩,⟨Z2042,(R Z5387 u124 124),Z2042,Z2042⟩,⟨(R u53 Z2818 53),(R Z5851 u124 124),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z758,(R (R Z4064 u15 15) u79 79),Z7691,Z758⟩,⟨Z1479,(R (R Z4959 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u44 Z2248 44),Z5483,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6130,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3441,Z6466,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4330 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1761,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5691,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z3645,(R Z6838 u64 64),(R Z329 u79 79)⟩,⟨(R u87 Z1209 87),(R Z4567 u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z1950 u46 46),Z5186,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2717 u120 120) u124 124),Z5791,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3806,Z7436,(R u4 Z554 4)⟩,⟨Z1370,Z4707,Z1370,Z1370⟩,⟨(R Z2082 u120 120),(R Z5404 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2921 57),Z5868,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4090 u15 15) u79 79),Z7756,(R u65 Z851 65)⟩,⟨(R u32 Z1515 32),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2319 u46 46),(R Z5507 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,Z6194,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3493,(R Z6532 u64 64),(R u68 Z162 68)⟩,⟨Z1100,(R Z4384 u106 106),Z1100,Z1100⟩,⟨Z1808,Z5097,Z1808,Z1808⟩,⟨Z2606,(R (R Z5714 u106 106) u124 124),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z371 68),Z3691,(R Z6981 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),Z4600,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1985,(R Z5330 u106 106),Z1985,Z1985⟩,⟨(R u117 Z2738 117),(R Z5812 u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z619,Z3860,(R Z7511 u64 64),Z619⟩,⟨Z1393,(R (R Z4909 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u44 Z2140 44),Z5424,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z2942 121),Z5986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z913,(R (R Z4115 u15 15) u79 79),Z7830,Z913⟩,⟨(R u32 Z1557 32),(R (R Z5004 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2402,(R Z5545 u106 106),Z2402,Z2402⟩,⟨Z3259,Z6266,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z6354,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4176 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5024 u15 15) u79 79),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2439,(R Z5568 u120 120),Z2439,Z2439⟩⟩,⟨⟨(R u1 Z193 1),Z3574,(R Z6597 u64 64),(R u1 Z193 1)⟩,⟨Z1127,Z4486,Z1127,Z1127⟩,⟨(R u68 Z1857 68),Z5137,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,(R Z5755 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z3739,(R Z7127 u64 64),(R u65 Z428 65)⟩,⟨Z1325,Z4652,Z1325,Z1325⟩,⟨Z2026,(R Z5373 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z5837,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z3935 u106 106),Z7649,(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4946 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2233,(R (R Z5470 u106 106) u124 124),Z2233,Z2233⟩,⟨(R u121 Z3037 121),Z6078,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3412,Z6418,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4294,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1720,(R (R Z5040 u15 15) u79 79),Z1720,Z1720⟩,⟨Z2488,Z5661,Z2488,Z2488⟩⟩,⟨⟨(R Z253 u14 14),Z3617,Z6702,(R Z253 u14 14)⟩,⟨(R u87 Z1178 87),Z4520,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u117 Z1913 117),Z5166,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2680,(R Z5778 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R Z515 u15 15),Z3783,(R Z7291 u64 64),(R Z515 u15 15)⟩,⟨Z1343,(R Z4682 u124 124),Z1343,Z1343⟩,⟨Z2050,Z5392,Z2050,Z2050⟩,⟨(R u117 (R u87 Z2845 87) 117),Z5855,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4068 u15 15) u79 79),Z7699,(R u78 Z799 78)⟩,⟨Z1497,(R (R (R Z4963 u15 15) u79 79) u124 124),Z1497,Z1497⟩,⟨(R u44 Z2256 44),(R Z5491 u124 124),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6146,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3447,(R Z6492 u64 64),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4352,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1765,Z5074,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5695 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3671,Z6871,(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z4574 u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1957,Z5313,Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z5796,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),Z3828,Z7447,(R u44 (R u4 Z561 4) 44)⟩,⟨Z1376,(R Z4719 u120 120),Z1376,Z1376⟩,⟨(R u57 Z2091 57),(R Z5408 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2928 57),Z5914,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z875,(R (R Z4098 u15 15) u79 79),(R Z7768 u64 64),Z875⟩,⟨(R u78 Z1532 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 Z2325 110),Z5524,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R Z3233 u64 64),Z6210,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3500,Z6538,(R u68 Z166 68)⟩,⟨Z1105,Z4396,Z1105,Z1105⟩,⟨Z1816,(R Z5105 u106 106),Z1816,Z1816⟩,⟨Z2610,Z5725,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z378 68),Z3708,(R Z7008 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z4616,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2000,Z5335,Z2000,Z2000⟩,⟨(R u117 Z2744 117),Z5818,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3866,Z7523,(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R (R Z4913 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2189,Z5443,Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z5998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z917,(R (R Z4120 u15 15) u79 79),(R Z7841 u64 64),Z917⟩,⟨Z1592,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1592,Z1592⟩,⟨Z2407,(R Z5550 u106 106),Z2407,Z2407⟩,⟨Z3293,Z6294,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3316 u96 96) u120 120) u124 124),Z6309,(R u1 Z9 1)⟩,⟨Z941,Z4136,Z941,Z941⟩,⟨(R u32 Z1608 32),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2418,(R Z5555 u120 120),Z2418,Z2418⟩⟩,⟨⟨(R u68 Z171 68),Z3521,Z6558,(R u68 Z171 68)⟩,⟨Z1115,(R Z4412 u124 124),Z1115,Z1115⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z5112 u124 124),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2621,(R Z5734 u120 120),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z396 1),Z3719,Z7024,(R u1 Z396 1)⟩,⟨Z1299,Z4632,Z1299,Z1299⟩,⟨Z2010,Z5355,Z2010,Z2010⟩,⟨(R u117 Z2752 117),Z5823,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3876,Z7609,(R u78 Z635 78)⟩,⟨(R u32 Z1407 32),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u44 Z2195 44),Z5449,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u57 Z3000 57),(R Z6026 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z6370,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4186,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1680,(R (R Z5029 u15 15) u79 79),Z1680,Z1680⟩,⟨(R Z2450 u79 79),(R Z5574 u124 124),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3589,Z6618,(R u65 Z212 65)⟩,⟨(R u87 Z1160 87),Z4496,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u53 Z1874 53),(R Z5152 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,(R Z5762 u106 106),Z2667,Z2667⟩⟩,⟨⟨Z450,Z3756,Z7224,Z450⟩,⟨Z1330,Z4666,Z1330,Z1330⟩,⟨Z2032,(R (R Z5378 u106 106) u120 120),Z2032,Z2032⟩,⟨(R u117 Z2788 117),Z5842,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4057 u15 15) u79 79),Z7676,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1459,(R (R Z4951 u15 15) u79 79),Z1459,Z1459⟩,⟨(R Z2238 u108 108),Z5476,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3060 44),Z6106,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3420,(R Z6446 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),Z4305,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1735,(R (R Z5046 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u110 Z2496 110),Z5673,(R u110 Z2496 110),(R u110 Z2496 110)⟩⟩,⟨⟨Z277,Z3632,(R Z6763 u64 64),Z277⟩,⟨(R u32 Z1193 32),Z4548,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1928,Z5172,Z1928,Z1928⟩,⟨Z2690,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2690,Z2690⟩⟩,⟨⟨(R Z541 u79 79),Z3793,(R Z7369 u64 64),(R Z541 u79 79)⟩,⟨Z1358,Z4692,Z1358,Z1358⟩,⟨Z2061,Z5397,Z2061,Z2061⟩,⟨Z2878,(R Z5860 u124 124),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7722 u64 64),(R u1 Z819 1)⟩,⟨(R u32 Z1502 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u44 Z2266 44),Z5498,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6170,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3475,Z6502,(R u4 Z153 4)⟩,⟨Z1079,(R Z4360 u124 124),Z1079,Z1079⟩,⟨Z1789,(R Z5085 u124 124),Z1789,Z1789⟩,⟨(R Z2582 u58 58),(R Z5703 u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u4 Z351 4),Z3679,Z6911,(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R Z4584 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1966,Z5320,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z5801,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3835,(R Z7473 u64 64),(R u68 Z577 68)⟩,⟨Z1386,(R Z4727 u124 124),Z1386,Z1386⟩,⟨(R u121 Z2121 121),(R Z5414 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z5962,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z888,(R (R (R Z4108 u15 15) u79 79) u120 120),Z7801,Z888⟩,⟨(R u78 Z1543 78),(R (R Z4997 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z5531,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3243,Z6238,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3323,Z6322,(R u1 Z13 1)⟩,⟨(R u87 Z950 87),Z4160,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u32 Z1614 32),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2428,Z5559,Z2428,Z2428⟩⟩,⟨⟨Z175,Z3548,(R Z6566 u64 64),Z175⟩,⟨Z1119,Z4417,Z1119,Z1119⟩,⟨(R u4 Z1834 4),(R Z5128 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,(R Z5740 u124 124),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z405 1),Z3729,(R Z7035 u64 64),(R u1 Z405 1)⟩,⟨(R Z1310 u58 58),(R Z4639 u124 124),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2016,Z5362,Z2016,Z2016⟩,⟨(R u53 Z2756 53),Z5827,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3880,(R Z7622 u64 64),(R u78 Z681 78)⟩,⟨Z1418,(R (R Z4938 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2202,Z5457,Z2202,Z2202⟩,⟨(R u57 Z3010 57),Z6042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z6394,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4266,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u44 Z2461 44),(R Z5582 u120 120),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u65 Z219 65),Z3595,Z6642,(R u65 Z219 65)⟩,⟨(R u87 Z1164 87),(R Z4504 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u53 Z1891 53),(R Z5156 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2671,(R (R Z5771 u106 106) u124 124),Z2671,Z2671⟩⟩,⟨⟨Z464,Z3762,(R Z7256 u64 64),Z464⟩,⟨Z1335,Z4670,Z1335,Z1335⟩,⟨Z2039,Z5382,Z2039,Z2039⟩,⟨(R u53 Z2808 53),Z5846,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4061 u15 15) u79 79),Z7688,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1471,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1471,Z1471⟩,⟨(R u44 Z2243 44),Z5480,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3427,Z6454,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1044 u23 23),Z4316,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1744,(R (R Z5050 u15 15) u79 79),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5687,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3639,(R Z6828 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u32 Z1200 32),(R Z4557 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1945 u46 46),Z5177,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z5788 u106 106),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z546,Z3800,Z7428,Z546⟩,⟨Z1364,Z4702,Z1364,Z1364⟩,⟨(R Z2079 u120 120),Z5401,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2884 u64 64),(R Z5865 u120 120),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z833,(R (R Z4087 u15 15) u79 79),(R Z7740 u64 64),Z833⟩,⟨Z1509,(R (R Z4973 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2308,(R (R Z5503 u120 120) u124 124),Z2308,Z2308⟩,⟨(R u110 Z3198 110),Z6186,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,(R Z6529 u64 64),(R u4 Z158 4)⟩,⟨Z1090,Z4368,Z1090,Z1090⟩,⟨Z1802,(R Z5092 u106 106),Z1802,Z1802⟩,⟨Z2600,(R Z5708 u106 106),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z365 68),Z3686,(R Z6958 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4588 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1977,Z5326,Z1977,Z1977⟩,⟨(R u53 Z2735 53),Z5809,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3854,(R Z7487 u64 64),(R u68 Z589 68)⟩,⟨Z1390,(R (R Z4905 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z5420,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z5978,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z901,(R (R (R Z4112 u15 15) u79 79) u124 124),Z7820,Z901⟩,⟨(R Z1548 u96 96),(R (R Z5001 u15 15) u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z5538 u120 120),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3247,Z6253,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R Z6346 u64 64),(R u1 Z17 1)⟩,⟨(R u87 Z961 87),Z4170,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u32 Z1623 32),(R (R Z5021 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2433,(R Z5563 u124 124),Z2433,Z2433⟩⟩,⟨⟨(R u1 Z186 1),Z3568,Z6574,(R u1 Z186 1)⟩,⟨Z1124,(R Z4476 u106 106),Z1124,Z1124⟩,⟨(R u68 Z1848 68),Z5133,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,(R Z5749 u120 120),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z422 65),Z3735,(R Z7117 u64 64),(R u65 Z422 65)⟩,⟨(R Z1314 u58 58),Z4648,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2023,Z5368,Z2023,Z2023⟩,⟨(R u53 Z2760 53),(R Z5833 u120 120),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3884,Z7637,(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z4943 u15 15) u79 79),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2226,(R Z5465 u106 106),Z2226,Z2226⟩,⟨(R u57 Z3014 57),Z6062,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z6409,Z35⟩,⟨(R u68 Z1006 68),Z4278,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R (R Z5037 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u110 Z2482 110),Z5655,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R Z249 u14 14),Z3614,Z6666,(R Z249 u14 14)⟩,⟨(R u87 Z1175 87),Z4511,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u117 Z1907 117),Z5163,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,(R (R Z5775 u106 106) u120 120),Z2677,Z2677⟩⟩,⟨⟨(R Z490 u106 106),Z3778,(R Z7277 u64 64),(R Z490 u106 106)⟩,⟨Z1339,Z4676,Z1339,Z1339⟩,⟨Z2044,Z5388,Z2044,Z2044⟩,⟨(R u53 Z2820 53),Z5852,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4065 u15 15) u79 79),Z7694,(R u32 Z777 32)⟩,⟨Z1485,(R (R Z4960 u15 15) u79 79),Z1485,Z1485⟩,⟨(R u44 Z2253 44),(R Z5485 u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6134,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3443,Z6470,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4336,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1762 u106 106),(R (R (R Z5054 u15 15) u79 79) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5692,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z334,Z3647,(R Z6847 u64 64),Z334⟩,⟨(R u87 Z1211 87),(R Z4568 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1951,(R Z5189 u120 120),Z1951,Z1951⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5792 u120 120),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),Z3823,Z7438,(R u44 (R u4 Z555 4) 44)⟩,⟨Z1372,Z4708,Z1372,Z1372⟩,⟨Z2083,(R Z5405 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R (R Z5869 u120 120) u124 124),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z859,(R (R Z4091 u15 15) u79 79),Z7757,Z859⟩,⟨Z1518,(R (R Z4977 u15 15) u79 79),Z1518,Z1518⟩,⟨(R Z2320 u46 46),Z5508,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3230,Z6198,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3495,Z6533,(R u68 Z163 68)⟩,⟨Z1101,Z4390,Z1101,Z1101⟩,⟨Z1813,(R Z5099 u124 124),Z1813,Z1813⟩,⟨Z2607,Z5717,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z372 68),Z3692,Z6982,(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z4604,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1986,Z5332,Z1986,Z1986⟩,⟨(R u117 Z2740 117),(R Z5815 u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3861,Z7512,(R (R Z620 u14 14) u15 15)⟩,⟨Z1394,(R (R Z4910 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2145,Z5425,Z2145,Z2145⟩,⟨(R u121 Z2943 121),Z5989,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z914,(R (R Z4116 u15 15) u79 79),(R Z7831 u64 64),Z914⟩,⟨(R u32 Z1560 32),(R (R Z5005 u15 15) u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2403,(R (R Z5547 u106 106) u120 120),Z2403,Z2403⟩,⟨Z3260,Z6270,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,Z6358,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4178 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5025 u15 15) u79 79) u120 120),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2441,Z5570,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z202 65),Z3575,(R Z6598 u64 64),(R u65 Z202 65)⟩,⟨Z1128,Z4488,Z1128,Z1128⟩,⟨(R u68 Z1860 68),Z5147,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,(R Z5756 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z430 65),Z3741,(R Z7136 u64 64),(R u65 Z430 65)⟩,⟨Z1326,(R Z4657 u120 120),Z1326,Z1326⟩,⟨Z2027,(R Z5374 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2784 117),Z5838,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4049 u15 15) u79 79),(R Z7651 u64 64),(R u78 Z689 78)⟩,⟨Z1447,(R (R Z4947 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2234,(R Z5472 u106 106),Z2234,Z2234⟩,⟨(R u121 Z3038 121),Z6094,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3413,Z6422,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4296,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1723,(R (R Z5041 u15 15) u79 79),Z1723,Z1723⟩,⟨Z2489,(R Z5665 u106 106),Z2489,Z2489⟩⟩,⟨⟨(R Z254 u14 14),Z3619,(R Z6706 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1179 87),Z4526,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u117 Z1914 117),Z5167,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2681,(R (R Z5779 u106 106) u120 120),Z2681,Z2681⟩⟩,⟨⟨Z517,Z3784,(R Z7292 u64 64),Z517⟩,⟨Z1346,(R Z4683 u124 124),Z1346,Z1346⟩,⟨Z2052,(R Z5393 u120 120),Z2052,Z2052⟩,⟨(R u117 Z2846 117),Z5856,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4076 u15 15) u79 79),(R Z7704 u64 64),(R (R Z809 u79 79) u96 96)⟩,⟨Z1498,(R (R Z4964 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u44 Z2258 44),Z5492,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3158,Z6158,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3469,Z6493,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z4354 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1777,Z5076,Z1777,Z1777⟩,⟨Z2560,(R Z5698 u120 120),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z341 4),Z3672,(R Z6873 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z4578 u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z1961 110),Z5315,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2725 53),Z5797,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3829,(R Z7452 u64 64),(R u4 Z563 4)⟩,⟨Z1377,(R Z4720 u120 120),Z1377,Z1377⟩,⟨(R u57 Z2093 57),(R Z5409 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u57 Z2929 57) u58 58),Z5923,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z879,(R (R Z4100 u15 15) u79 79),Z7785,Z879⟩,⟨Z1533,(R (R Z4993 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2347,Z5525,Z2347,Z2347⟩,⟨(R Z3234 u64 64),Z6226,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3501,Z6541,(R u68 Z167 68)⟩,⟨Z1107,Z4398,Z1107,Z1107⟩,⟨Z1817,Z5106,Z1817,Z1817⟩,⟨Z2611,Z5726,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z379 68),Z3710,(R Z7015 u64 64),(R u68 Z379 68)⟩,⟨Z1282,Z4619,Z1282,Z1282⟩,⟨Z2001,Z5338,Z2001,Z2001⟩,⟨(R u117 Z2745 117),(R Z5819 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3868,(R Z7530 u64 64),(R u78 Z631 78)⟩,⟨(R u32 Z1400 32),(R (R Z4914 u15 15) u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u44 Z2190 44),(R Z5444 u106 106),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R u121 Z2979 121),Z6002,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z921,Z4126,(R Z7842 u64 64),Z921⟩,⟨(R u87 Z1594 87),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2409,Z5551,Z2409,Z2409⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6298,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39981 ok39981)
