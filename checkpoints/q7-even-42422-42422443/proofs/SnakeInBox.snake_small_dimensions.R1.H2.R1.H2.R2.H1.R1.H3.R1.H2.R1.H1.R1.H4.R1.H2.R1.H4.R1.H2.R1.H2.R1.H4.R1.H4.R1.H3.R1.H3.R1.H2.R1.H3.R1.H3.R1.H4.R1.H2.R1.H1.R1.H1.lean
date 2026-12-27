import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s24169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060335670) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 1022407285701640218) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 936853186164686870) (lf 14430134419) (lf 14430134419)) (lf 2040053)) (node (node (lf 7379454317793767374980) (lf 1135002775152082988) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 124808529051708) (lf 1450033) (lf 1450033)) (node (lf 12765696388745191309338) (lf 891817190561988640) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2089201)) (node (node (lf 12013756563) (lf 138553095569462) (lf 12013756563) (lf 12013756563)) (node (lf 1423171021246464044) (lf 7305586271203111387150) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108608413863) (lf 104465416552496) (lf 128108608413863) (lf 128108608413863)) (lf 3522863)) (node (node (lf 2214780943) (lf 1022413881831981068) (lf 2214780943) (lf 2214780943)) (node (lf 14564270279) (lf 738671706776043540) (lf 14564270279) (lf 14564270279)) (lf 16175177901) (lf 3490145))) (node (node (node (lf 1335431) (lf 126452897726542) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 1022424878290599968) (lf 11611234467) (lf 11611234467)) (node (lf 1761367) (lf 999890387076431898) (lf 1761367) (lf 1761367)) (lf 16712130775)) (node (node (lf 1206973497100812292) (lf 1135039059036340268) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691421747) (lf 1022435876628267088) (lf 3691421747) (lf 3691421747)) (node (lf 139652943790294) (lf 1044957170078908448) (lf 139652943790294) (lf 139652943790294)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 1135043458022441018) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450145) (lf 855774098683625486) (lf 1450145) (lf 1450145)) (node (lf 62129454227497) (lf 8560181064089500958776) (lf 62129454227497) (lf 62129454227497)) (lf 3309881)) (node (node (lf 2617548835) (lf 1022408384407977998) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 104463537242132) (lf 14698504387) (lf 14698504387)) (lf 7449731119) (lf 3285391))) (node (node (node (lf 1105927) (lf 1080983766396960858) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 124805576359972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609976533143) (lf 122056126201882) (lf 122609976533143) (lf 122609976533143)) (lf 16712114393)) (node (node (lf 1140973581) (lf 1135033561612337198) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695334) (lf 855762003921321996) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101206689) (lf 972881984123240484) (lf 15101206689) (lf 15101206689)) (lf 3178773)) (node (node (lf 5973155865) (lf 1135032465053483098) (lf 5973155865) (lf 5973155865)) (node (lf 15369543875) (lf 936853185627815950) (lf 15369543875) (lf 15369543875)) (node (lf 8855486620552901755048) (lf 118753430536252) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661)) (node (node (lf 774711505958748292) (lf 1022401787740766228) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12322920481182758551622) (lf 855771900197208086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175177905) (lf 3416479))) (node (node (node (lf 598057) (lf 138553901228134) (lf 598057) (lf 598057)) (node (lf 11142328842320922066958) (lf 1022425978875985968) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101272279) (lf 7969786161343779700768) (lf 15101272279) (lf 15101272279)) (lf 139105000128748)) (node (node (lf 14026940557) (lf 1035951066443415604) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 7674638245168773726220) (lf 1531963) (lf 1531963)) (node (lf 134705812644037) (lf 122058542727206) (lf 134705812644037) (lf 134705812644037)) (lf 3522851)) (node (node (lf 12550627467) (lf 1135039062794436708) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 675621311992741908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 8560181070686570725444) (lf 1941707) (lf 1941707)) (lf 3490135)) (node (node (lf 1035920284480454790) (lf 1022405086409916438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16175079633) (lf 7674638250666331865110) (lf 16175079633) (lf 16175079633)) (lf 2007267) (lf 95666571739182)))) (node (node (node (node (lf 548871) (lf 16912539702) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 1022425977399590938) (lf 15637749925) (lf 15637749925)) (node (lf 14564352149) (lf 1044939577221775382) (lf 14564352149) (lf 14564352149)) (lf 8523817079)) (node (node (lf 1812062219) (lf 138550008266796) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 124808529952848) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1126021967331803290) (lf 122058542678048) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2072817)) (node (node (lf 10182836929063844724740) (lf 1117019159478976566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17114325179) (lf 8559964868217642598414) (lf 17114325179) (lf 17114325179)) (node (lf 8781695141208057757862) (lf 999907980739133488) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873)) (node (node (lf 157232310435854) (lf 1022424876948422668) (lf 157232310435854) (lf 157232310435854)) (node (lf 15638012101) (lf 999889287162134548) (lf 15638012101) (lf 15638012101)) (lf 2072813) (lf 3424613))) (node (node (node (lf 1335443) (lf 16912539726) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 124805307924512) (lf 12550791339) (lf 12550791339)) (node (lf 12618104419557713788950) (lf 7969786158045244817434) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1144050661371723990)) (node (node (lf 11610988683) (lf 1008901980485484590) (lf 11610988683) (lf 11610988683)) (node (lf 12550824099) (lf 1044959922079203408) (lf 12550824099) (lf 12550824099)) (node (lf 53332555735073) (lf 855780697229885476) (lf 53332555735073) (lf 53332555735073)) (lf 3293449)) (node (node (lf 117657945956486) (lf 138553498271822) (lf 117657945956486) (lf 117657945956486)) (node (lf 5570650179) (lf 792711603769704462) (lf 5570650179) (lf 5570650179)) (node (lf 108807751488355205487591464) (lf 1044936275599786040) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473723)) (node (node (lf 12013838499) (lf 124804099702798) (lf 12013838499) (lf 12013838499)) (node (lf 13624713357) (lf 122058542579732) (lf 13624713357) (lf 13624713357)) (lf 16040911023) (lf 3457393))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1022418281623388198) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571222) (lf 738678303845810208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712016089)) (node (node (lf 2214731789) (lf 5234933812) (lf 2214731789) (lf 2214731789)) (node (lf 31339772813353) (lf 999881590043754508) (lf 31339772813353) (lf 31339772813353)) (node (lf 811043) (lf 8560226089090658467876) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 14563877015) (lf 1144052858447970394) (lf 14563877015) (lf 14563877015)) (node (lf 1876165) (lf 1044939576684904462) (lf 1876165) (lf 1876165)) (node (lf 893027) (lf 127550328897596) (lf 893027) (lf 893027)) (lf 3408207)) (node (node (lf 1026915284316102788) (lf 1022413882368851988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1712209) (lf 999887088273063958) (lf 1712209) (lf 1712209)) (lf 16174948529) (lf 3441023))) (node (node (node (lf 1384583) (lf 138554572316784) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 124809469362224) (lf 97318524477583) (lf 97318524477583)) (node (lf 136903762043081) (lf 828750296393383968) (lf 136903762043081) (lf 136903762043081)) (lf 210015244730486)) (node (node (lf 1204243) (lf 1080989262411497524) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 972881982512627724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229092) (lf 999900284157624368) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861)) (node (node (lf 10805797013) (lf 1135043460975231078) (lf 10805797013) (lf 10805797013)) (node (lf 4899528773) (lf 6051252713483388846100) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 8560226107782356140102) (lf 1958059) (lf 1958059)) (lf 3277145)) (node (node (lf 2751782949) (lf 1022418280549646358) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 855785094336938006) (lf 1728595) (lf 1728595)) (lf 2023635) (lf 138550143148078)))) (node (node (node (node (lf 548899) (lf 138550948438074) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 138003608715290) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16443449493) (lf 999917874599100438) (lf 16443449493) (lf 16443449493)) (lf 8523800679)) (node (node (lf 10403045515) (lf 8265105209906579554348) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 1022431477776384068) (lf 16174686383) (lf 16174686383)) (node (lf 140202833862875) (lf 8560172043696106668064) (lf 140202833862875) (lf 140202833862875)) (lf 1974497)) (node (node (lf 1243022086067363844) (lf 139654889193526) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308705) (lf 693632414114856974) (lf 12819308705) (lf 12819308705)) (node (lf 62129454243941) (lf 104465953161272) (lf 62129454243941) (lf 62129454243941)) (lf 3359031)) (node (node (lf 6509830161) (lf 124803965747212) (lf 6509830161) (lf 6509830161)) (node (lf 8560262142083443769540) (lf 792714902304587796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523751535) (lf 3457383))) (node (node (node (lf 106501) (lf 1080981567373705302) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 1022408385884373028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610110881991) (lf 104463939895322) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164312)) (node (node (lf 5301739535) (lf 1135009372356165678) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 1044959922616074328) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101321433) (lf 855785095276462116) (lf 15101321433) (lf 15101321433)) (lf 3244301)) (node (node (lf 2214797335) (lf 138554572144718) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 999895883829346318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404841) (lf 118760007204924) (lf 132506789404841) (lf 132506789404841)) (lf 3309885)) (node (node (lf 8338730055520019054755) (lf 1022425976594284558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906414733) (lf 6493947550754970746902) (lf 15906414733) (lf 15906414733)) (lf 62129454063665) (lf 3252619))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1022435873809694758) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 8560027928508030550048) (lf 1777753) (lf 1777753)) (lf 9187586568371679461560)) (node (node (lf 5436088337) (lf 1008908577555300404) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136281) (lf 7674566187574735667212) (lf 66524279136281) (lf 66524279136281)) (node (lf 1859747) (lf 792724797909237798) (lf 1859747) (lf 1859747)) (lf 3408159)) (node (node (lf 12416458905) (lf 8855473106447699329120) (lf 12416458905) (lf 12416458905)) (node (lf 98530627489893313900199942) (lf 8560181040999756775438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 114361960726608) (lf 909355) (lf 909355)) (lf 3244369)) (node (node (lf 56628540203047) (lf 1022424877485293588) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 855774099220496406) (lf 53331750412305) (lf 53331750412305)) (lf 974947) (lf 9060122629))) (node (node (node (lf 1384581) (lf 138555109081093) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 124807321944120) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101272217) (lf 999900283083882528) (lf 15101272217) (lf 15101272217)) (lf 17114783935)) (node (node (lf 5570224147) (lf 1117019159478976564) (lf 5570224147) (lf 5570224147)) (node (lf 105015911211163) (lf 855765302590472206) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 891809487940714544) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 87971266199692) (lf 1144052860461236344) (lf 87971266199692) (lf 87971266199692)) (node (lf 5436416069) (lf 855771900062990356) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 999917878491414608) (lf 1663147) (lf 1663147)) (lf 3473755)) (node (node (lf 3288670245) (lf 1022425977131155478) (lf 3288670245) (lf 3288670245)) (node (lf 6107586627) (lf 104463671459862) (lf 6107586627) (lf 6107586627)) (lf 1859795) (lf 123154362794036)))) (node (node (node (node (lf 1335429) (lf 123151745400837) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 1022413883174158368) (lf 3959808043) (lf 3959808043)) (node (lf 134154915823764) (lf 855771900465643546) (lf 134154915823764) (lf 134154915823764)) (lf 7986798647)) (node (node (lf 13624369291) (lf 8855464070661142249516) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 1022435875957178438) (lf 16174686377) (lf 16174686377)) (node (lf 123160269373654) (lf 999913477223612448) (lf 123160269373654) (lf 123160269373654)) (lf 3416479)) (node (node (lf 1253525) (lf 1135030263882711098) (lf 1253525) (lf 1253525)) (node (lf 1564833) (lf 855771899660337166) (lf 1564833) (lf 1564833)) (node (lf 62129454243913) (lf 936853188446388280) (lf 62129454243913) (lf 62129454243913)) (lf 3522871)) (node (node (lf 1319057) (lf 1022398488803180558) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 7969822183543728963604) (lf 6107521035) (lf 6107521035)) (lf 7449927759) (lf 3359083))) (node (node (node (lf 1155205) (lf 1008926172358901850) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 124807321780260) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 122058542628890) (lf 119311441649815) (lf 119311441649815)) (lf 16712130745)) (node (node (lf 79174434898054) (lf 1135026964542472238) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 127558584352872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101321377) (lf 104464610983972) (lf 15101321377) (lf 15101321377)) (lf 3162383)) (node (node (lf 3825410069) (lf 1135032464785047638) (lf 3825410069) (lf 3825410069)) (node (lf 1459221259681832964) (lf 104463134588942) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136904835899593) (lf 1044943972181000252) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 124809469083662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756332376204) (lf 693636812161368086) (lf 129756332376204) (lf 129756332376204)) (lf 16175194345) (lf 3449251))) (node (node (node (lf 335889) (lf 138553767026788) (lf 335889) (lf 335889)) (node (lf 26941189349391) (lf 1022418282294476848) (lf 26941189349391) (lf 26941189349391)) (node (lf 12691792317210438467608) (lf 6789194540624220913696) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2072827)) (node (node (lf 11879456911) (lf 136347495546932) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 999889286625263628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280612) (lf 104464745201702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 1269787) (lf 1144052858850623584) (lf 1269787) (lf 1269787)) (node (lf 118210990497987) (lf 122055320895502) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 122060287754328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359063)) (node (node (lf 127005338443943) (lf 124804502618132) (lf 127005338443943) (lf 127005338443943)) (node (lf 101553901350691461298454544) (lf 855775198732140566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 811059) (lf 1116987274514333740))) (node (node (node (lf 1646737) (lf 1144050653854679160) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 124806918537272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1794139) (lf 972865486348320800) (lf 1794139) (lf 1794139)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 138555109081140) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 5903633721598635327502) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563297027211302) (lf 122057602334768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023)) (node (node (lf 10335977612) (lf 1022401787203895308) (lf 10335977612) (lf 10335977612)) (node (lf 7047094345) (lf 7969714097152671875092) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 127558247841884) (lf 7584194605) (lf 7584194605)) (lf 3277149)) (node (node (lf 7046832169) (lf 124809469149206) (lf 7046832169) (lf 7046832169)) (node (lf 1728707) (lf 972859988790181910) (lf 1728707) (lf 1728707)) (lf 8121131109) (lf 16912523316))))) (node (node (node (node (node (lf 90119) (lf 123154362794038) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 1022413882771505178) (lf 15637749927) (lf 15637749927)) (node (lf 14698569923) (lf 972881983183716374) (lf 14698569923) (lf 14698569923)) (lf 16980549861)) (node (node (lf 1138699) (lf 138550008250412) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 15235530812) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696388194831515674) (lf 936853186835775520) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089185)) (node (node (lf 14161240211) (lf 138553498271798) (lf 14161240211) (lf 14161240211)) (node (lf 173726931304492) (lf 7674521152677973508110) (lf 173726931304492) (lf 173726931304492)) (node (lf 131407143297191) (lf 122058542809136) (lf 131407143297191) (lf 131407143297191)) (lf 3211569)) (node (node (lf 1812127759) (lf 1022418279878557708) (lf 1812127759) (lf 1812127759)) (node (lf 15638012103) (lf 855774099086278676) (lf 15638012103) (lf 15638012103)) (lf 16980484325) (lf 3514795))) (node (node (node (lf 1204363) (lf 131950455947342) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1022425977802244128) (lf 12550774955) (lf 12550774955)) (node (lf 48934106587159) (lf 792718200839471130) (lf 48934106587159) (lf 48934106587159)) (lf 17114783975)) (node (node (lf 1206988890263601156) (lf 1135043457082916908) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3959857203) (lf 124808529150032) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 118207768879251) (lf 1144052856300486714) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954111648) (lf 999889286759481358) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642313) (lf 999913478834225208) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 87650737709102135901454371) (lf 792711606386950158) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698504331) (lf 972858889278554132) (lf 14698504331) (lf 14698504331)) (lf 16175194343) (lf 3375473))) (node (node (node (lf 122887) (lf 138553095921754) (lf 122887) (lf 122887)) (node (lf 90673421184014633310388236) (lf 124809469263908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804653068439) (lf 1044957169676255258) (lf 135804653068439) (lf 135804653068439)) (lf 16712114361)) (node (node (lf 2214731791) (lf 1135039059170557998) (lf 2214731791) (lf 2214731791)) (node (lf 11437512781245968695318) (lf 999877191997177868) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1013431976446263456) (lf 122058542710820) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195157)) (node (node (lf 10268893333) (lf 1135033564565127258) (lf 10268893333) (lf 10268893333)) (node (lf 1646789) (lf 972881982646845454) (lf 1646789) (lf 1646789)) (node (lf 9150634525732254580904) (lf 122060286918716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 1022405086275698708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758551566) (lf 7674566193072293806102) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16175145169) (lf 3359103))) (node (node (node (lf 79791760605869320014184452) (lf 138553901244518) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510375) (lf 1022431476434206768) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384969) (lf 792721501521838112) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 14027071633) (lf 138553498271796) (lf 14027071633) (lf 14027071633)) (node (lf 11585104750433446281258) (lf 999895883695128588) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 134705812644005) (lf 1044939578295517222) (lf 134705812644005) (lf 134705812644005)) (lf 3195173)) (node (node (lf 14698111115) (lf 1135043460841013348) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575462789254) (lf 855766402504769556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 8560226106682844512324) (lf 1941675) (lf 1941675)) (lf 3539287)) (node (node (lf 1035923583082487942) (lf 1022407285433204758) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206673) (lf 7969786155846221561878) (lf 15101206673) (lf 15101206673)) (lf 2007251) (lf 95666571952174)))) (node (node (node (node (lf 155659) (lf 139647037456438) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1022431474957811738) (lf 12416589993) (lf 12416589993)) (node (lf 14161584277) (lf 999906879482658838) (lf 14161584277) (lf 14161584277)) (lf 8121147495)) (node (node (lf 9597722763) (lf 1135009372221947948) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 16846143678) (lf 11879702701) (lf 11879702701)) (node (lf 1126020317460381850) (lf 1044939577892864032) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072801)) (node (node (lf 1243006692703223812) (lf 138553900974134) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 17114325167) (lf 6493947546356924235790) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 999913478297354288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413)) (node (node (lf 157231907782670) (lf 1022425976460066828) (lf 157231907782670) (lf 157231907782670)) (node (lf 14564335817) (lf 8560027921910960783380) (lf 14564335817) (lf 14564335817)) (lf 16980484269) (lf 3457381))) (node (node (node (lf 1597587) (lf 1008923973335646294) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 124809469231136) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713690646) (lf 999895884634652698) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2039929)) (node (node (lf 1187981) (lf 138550142468142) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 124809066020952) (lf 12550824083) (lf 12550824083)) (node (lf 53332287299617) (lf 999895885305741348) (lf 53332287299617) (lf 53332287299617)) (lf 3326217)) (node (node (lf 117657878806662) (lf 1035953265466703950) (lf 117657878806662) (lf 117657878806662)) (node (lf 13356277955) (lf 855780695753490446) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 1044957171689521208) (lf 132506789404901) (lf 132506789404901)) (lf 3506491)) (node (node (lf 11476983971) (lf 124807321600014) (lf 11476983971) (lf 11476983971)) (node (lf 15906513093) (lf 1044939577087557652) (lf 15906513093) (lf 15906513093)) (lf 17114718383) (lf 3482023))) (node (node (node (lf 1171591) (lf 1080987064931844192) (lf 1171591) (lf 1171591)) (node (lf 792728653582860428) (lf 124807321796646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076770979996205891734) (lf 855774099891585056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712016057)) (node (node (lf 3288473613) (lf 123151745204276) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813337) (lf 855768600991186956) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876195) (lf 999917875538624548) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 10805780629) (lf 8486529217773582450784) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 999906878945787918) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 936856487383924804) (lf 893003) (lf 893003)) (lf 3440975)) (node (node (lf 1368103) (lf 1022418280415428628) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 8560009908611962896406) (lf 53331750412361) (lf 53331750412361)) (lf 8892402629997261095088) (lf 3473791))) (node (node (node (lf 1646727) (lf 138554572144647) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 138003608895536) (lf 105015240155279) (lf 105015240155279)) (node (lf 136903762043033) (lf 855785095008026656) (lf 136903762043033) (lf 136903762043033)) (lf 210015244730478)) (node (node (lf 1543675923) (lf 1117018059967332404) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 122058542514188) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8707908163813707907236) (lf 8560118009296671146032) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162407)) (node (node (lf 10805797005) (lf 1144052859253276774) (lf 10805797005) (lf 10805797005)) (node (lf 5436416071) (lf 6493974571253223391252) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 999917877820325958) (lf 1859787) (lf 1859787)) (lf 3342681)) (node (node (lf 3288670247) (lf 124804636573718) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 7969822184643240591382) (lf 6107619411) (lf 6107619411)) (lf 2023603) (lf 102258474123271)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138550948454458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1044959918455324698) (lf 1400875) (lf 1400875)) (node (lf 16443285653) (lf 122055857766422) (lf 16443285653) (lf 16443285653)) (lf 8523800663)) (node (node (lf 11476787339) (lf 1135024765384966188) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 1022435875822960708) (lf 11879686313) (lf 11879686313)) (node (lf 140202833862871) (lf 7674737335355692335136) (lf 140202833862871) (lf 140202833862871)) (lf 1144052860462170336)) (node (node (lf 10268876947) (lf 138550947987514) (lf 10268876947) (lf 10268876947)) (node (lf 1564857) (lf 999883789201260558) (lf 1564857) (lf 1564857)) (node (lf 66527500755045) (lf 101161244262456) (lf 66527500755045) (lf 66527500755045)) (lf 3408183)) (node (node (lf 1297089471455625232) (lf 124809469067276) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 855780696156143636) (lf 1663051) (lf 1663051)) (lf 7584211023) (lf 3506535))) (node (node (node (lf 172037) (lf 138552827486294) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1022413883442593828) (lf 1417261) (lf 1417261)) (node (lf 135804653084887) (lf 122056125939738) (lf 135804653084887) (lf 135804653084887)) (lf 13872496543863466164280)) (node (node (lf 5301985295) (lf 1008901980485697582) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 15235530844) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025179297) (lf 828752497564123172) (lf 123710025179297) (lf 123710025179297)) (lf 3260685)) (node (node (lf 3825410071) (lf 138555109081166) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 855785093800067086) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 12751437884) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 1351717) (lf 1022431474152505358) (lf 1351717) (lf 1351717)) (node (lf 129756332376260) (lf 693636810013884438) (lf 129756332376260) (lf 129756332376260)) (lf 13577312605488510992464) (lf 3375481))) (node (node (node (lf 139271) (lf 1080989262411497479) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 124805710577702) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 6494001599448057430048) (lf 66526963769431) (lf 66526963769431)) (lf 1040507)) (node (node (lf 5436219409) (lf 138550947823668) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 999887087601975308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876069) (lf 999895885439959078) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 14563942553) (lf 1135033564967780448) (lf 14563942553) (lf 14563942553)) (node (lf 98531217785703672605851654) (lf 999913476015652878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 122059750883408) (lf 811083) (lf 811083)) (lf 3260753)) (node (node (lf 88858040197222780681601030) (lf 1022425976996937748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192777) (lf 7674584207470803320854) (lf 62128917192777) (lf 62128917192777)) (lf 974931) (lf 963864887317676076))) (node (node (node (lf 1646725) (lf 138555109187704) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 1022425979412856888) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711885001) (lf 8560118000500578123808) (lf 16711885001) (lf 16711885001)) (lf 17114718431)) (node (node (lf 10134659219) (lf 138553900974132) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 7231790287708884205582) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 936845484885508144) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 87971266199692) (lf 1022395190134030348) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286981) (lf 7231844334202947633172) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 8560262142076933308496) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139)) (node (node (lf 3825541157) (lf 1022431474689376278) (lf 3825541157) (lf 3825541157)) (node (lf 6107586579) (lf 882787994900594710) (lf 6107586579) (lf 6107586579)) (lf 1859763) (lf 125353386082356)))) (node (node (node (node (lf 1597573) (lf 123154362794062) (lf 1597573) (lf 1597573)) (node (lf 3959775267) (lf 1022418281220735008) (lf 3959775267) (lf 3959775267)) (node (lf 1098997070428668052) (lf 720660608948895770) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 1135032461966475308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 124807858061382) (lf 16174686353) (lf 16174686353)) (node (lf 1144037465621479638) (lf 8560226086891635212320) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3514795)) (node (node (lf 1237015) (lf 1135032462905999418) (lf 1237015) (lf 1237015)) (node (lf 12416589985) (lf 7674566188674247294990) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243881) (lf 104465953423416) (lf 62129454243881) (lf 62129454243881)) (lf 3211577)) (node (node (lf 15100813457) (lf 1022399588314824718) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 828743701471100948) (lf 1663171) (lf 1663171)) (lf 7449927727) (lf 3391851))) (node (node (node (lf 1220741) (lf 1026940570734198874) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1022425978070679588) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 1044939577490210842) (lf 135804250415255) (lf 135804250415255)) (lf 136905775456473)) (node (node (lf 95667176464518) (lf 8486511175887282241582) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568007182266614972436) (lf 5903597691702104670220) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272273) (lf 90166127984676) (lf 15101272273) (lf 15101272273)) (lf 3211535)) (node (node (lf 5972893717) (lf 1135039061854912598) (lf 5972893717) (lf 5972893717)) (node (lf 13490495683) (lf 78071500079118) (lf 13490495683) (lf 13490495683)) (node (lf 136904835899561) (lf 972891874627551292) (lf 136904835899561) (lf 136904835899561)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 138003608616974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129755929673868) (lf 999883789738131478) (lf 129755929673868) (lf 129755929673868)) (lf 16175194321) (lf 3473785))) (node (node (node (lf 598033) (lf 1080990361923141639) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 124806381404208) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900403601495359512) (lf 792721499374354464) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2089211)) (node (node (lf 14026940559) (lf 16912072756) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 999890386136907788) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076771388835266596) (lf 122056931246118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 6107389979) (lf 8855473108646722584676) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044291) (lf 1044957168870948878) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1044953873557291096) (lf 1958125) (lf 1958125)) (lf 3408215)) (node (node (lf 127005338427555) (lf 124809469132820) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396716473473078722576) (lf 999890386807996438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 679987) (lf 138550008184837))) (node (node (node (lf 1384601) (lf 139654889250942) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 138003608961080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133398278219) (lf 87967104729120) (lf 51133398278219) (lf 51133398278219)) (lf 2089213)) (node (node (lf 10403111059) (lf 139654889193524) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 6124994650483552600078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407277777095) (lf 1044931877553012784) (lf 131407277777095) (lf 131407277777095)) (lf 3440943)) (node (node (lf 10738630796) (lf 1022405085738827788) (lf 10738630796) (lf 10738630796)) (node (lf 7047159881) (lf 999887088138846228) (lf 7047159881) (lf 7047159881)) (lf 7315693613) (lf 3293533)) (node (node (lf 7046897705) (lf 138003608682518) (lf 7046897705) (lf 7046897705)) (node (lf 1728659) (lf 82469546590230) (lf 1728659) (lf 1728659)) (lf 8121131061) (lf 16911859719))))) (node (node (node (node (node (lf 155655) (lf 131950455947318) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 124804905009178) (lf 11879653541) (lf 11879653541)) (node (lf 14698569875) (lf 104463671722006) (lf 14698569875) (lf 14698569875)) (lf 2072821)) (node (node (lf 1006739467) (lf 1144008871808237612) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 16846143548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1126021967331868874) (lf 972881983854805024) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 16980582641)) (node (node (lf 7748434236364146507923) (lf 1035953265466703926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173726931255340) (lf 675618015605342222) (lf 173726931255340) (lf 173726931255340)) (node (lf 9076870068535266394310) (lf 1044939578966605872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337)) (node (node (lf 157232310468630) (lf 124803965485068) (lf 157232310468630) (lf 157232310468630)) (node (lf 14027399365) (lf 7231862348601457147924) (lf 14027399365) (lf 14027399365)) (lf 1941733) (lf 3375461))) (node (node (node (lf 1335435) (lf 136348502523982) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1022431475360464928) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 855780696558796826) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 1206988890464952324) (lf 9372062976718496792620) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3959873587) (lf 124809469624400) (lf 3959873587) (lf 3959873587)) (node (lf 53332555800657) (lf 6789194542823244169252) (lf 53332555800657) (lf 53332555800657)) (lf 3227913)) (node (node (lf 83573018345606) (lf 138552827101262) (lf 83573018345606) (lf 83573018345606)) (node (lf 4765294659) (lf 855775198195269646) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 999917876880801848) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)) (node (node (lf 11208532131) (lf 1022413881966198798) (lf 11208532131) (lf 11208532131)) (node (lf 14027415749) (lf 81370034962452) (lf 14027415749) (lf 14027415749)) (lf 16175194287) (lf 3408241))) (node (node (node (lf 188423) (lf 138553095938138) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1044959919126413348) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 6493992592248802672672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745)) (node (node (lf 3288473615) (lf 1135043457217134638) (lf 3288473615) (lf 3288473615)) (node (lf 11437512780695877238806) (lf 666609714691473420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 827491) (lf 1044939578161299492) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 10805780631) (lf 1135039062123348058) (lf 10805780631) (lf 10805780631)) (node (lf 15369576645) (lf 104463134851086) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052579047833768) (lf 1044953867785797692) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591)) (node (node (lf 1026913085091496068) (lf 1022407285298987028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920481182758518798) (lf 7969714098252183502870) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16175145137) (lf 3383707))) (node (node (node (lf 1187975) (lf 1144040758250029158) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 1022435874480783408) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885015) (lf 999895885037305888) (lf 16711885015) (lf 16711885015)) (lf 1720444884832141422)) (node (node (lf 14027202705) (lf 1144037459110920244) (lf 14027202705) (lf 14027202705)) (node (lf 11585104750433446281242) (lf 104463000371212) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 128108474179749) (lf 999913477626265638) (lf 128108474179749) (lf 128108474179749)) (lf 3227941)) (node (node (lf 14698373275) (lf 1144052859119059044) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 999881590580625428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 7969930297422576746566) (lf 1958115) (lf 1958115)) (lf 3211609)) (node (node (lf 1035923583015338118) (lf 1022408384944848918) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948497) (lf 999895884366217238) (lf 16174948497) (lf 16174948497)) (lf 2007219) (lf 1035923580867362862)))) (node (node (node (node (lf 286731) (lf 102263641718842) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 1022435873004388378) (lf 15637815465) (lf 15637815465)) (node (lf 16443449541) (lf 999907978994302998) (lf 16443449541) (lf 16443449541)) (lf 8121147479)) (node (node (lf 10403029131) (lf 1008900880974069804) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849709) (lf 127558584090728) (lf 132503030849709) (lf 132503030849709)) (node (lf 23354671197) (lf 7674728328156437577760) (lf 23354671197) (lf 23354671197)) (lf 2040049)) (node (node (lf 10182836929063844724740) (lf 138554572144694) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551866543) (lf 855768601125404686) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 999917876343930928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 1318945) (lf 1022431474018287628) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 855775198597922836) (lf 15638077641) (lf 15638077641)) (lf 1941677) (lf 3408231))) (node (node (node (lf 1597603) (lf 1026938371845161046) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 138003608764448) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419007622332438) (lf 855785094605373466) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 66528305946681)) (node (node (lf 1417357) (lf 95662746550318) (lf 1417357) (lf 1417357)) (node (lf 102266595197074) (lf 124809469689944) (lf 102266595197074) (lf 102266595197074)) (node (lf 1585320401054597152) (lf 8560081973902582349860) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178765)) (node (node (lf 1253401) (lf 138553766740046) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 7674638246268285353998) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 108864402407484) (lf 136904835916005) (lf 136904835916005)) (lf 3522875)) (node (node (lf 12013854883) (lf 138001461133326) (lf 12013854883) (lf 12013854883)) (node (lf 14027366541) (lf 999913476418306068) (lf 14027366541) (lf 14027366541)) (lf 1144046262788341934) (lf 3424627))) (node (node (node (lf 1237127) (lf 138553498574944) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 1022425978204897318) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061472918) (lf 7674584212968361459744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16711884985)) (node (node (lf 5435957261) (lf 16911876148) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 6493974566855176880140) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892579) (lf 1044925280483508260) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 12416393365) (lf 8855464099248444571744) (lf 12416393365) (lf 12416393365)) (node (lf 56630687899719) (lf 8560172033800502018062) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 122059079794758) (lf 892971) (lf 892971)) (lf 3457359)) (node (node (lf 30239724199971) (lf 124804502355988) (lf 30239724199971) (lf 30239724199971)) (node (lf 62127843434569) (lf 6789140491931134230550) (lf 62127843434569) (lf 62127843434569)) (lf 958563) (lf 3506559))) (node (node (node (lf 1187973) (lf 138554572333168) (lf 1187973) (lf 1187973)) (node (lf 105015105904807) (lf 1044959919931719728) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101272265) (lf 7674674284960909033504) (lf 15101272265) (lf 15101272265)) (lf 1720444884832141422)) (node (node (lf 1812111379) (lf 138553766740020) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 999917873928011788) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003056068993060733092) (lf 104465416290352) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211559)) (node (node (lf 10403094669) (lf 1135043461646319728) (lf 10403094669) (lf 10403094669)) (node (lf 5973286983) (lf 6789122476433113088020) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 8560262136579375169606) (lf 1859755) (lf 1859755)) (lf 3391835)) (node (node (lf 3825541159) (lf 137998776107030) (lf 3825541159) (lf 3825541159)) (node (lf 5839151171) (lf 999900282412793878) (lf 5839151171) (lf 5839151171)) (lf 2056419) (lf 9060335668)))) (node (node (node (node (lf 1138821) (lf 117656804573262) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1022407286104293408) (lf 3154485291) (lf 3154485291)) (node (lf 134154915823812) (lf 1044957169407819798) (lf 134154915823812) (lf 134154915823812)) (lf 8523800631)) (node (node (lf 13624270987) (lf 1135026964408254508) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 124809469526084) (lf 11879686289) (lf 11879686289)) (node (lf 140202699612375) (lf 999907979665391648) (lf 140202699612375) (lf 140202699612375)) (lf 3162371)) (node (node (lf 10268876947) (lf 1135024766324490298) (lf 10268876947) (lf 10268876947)) (node (lf 12819243169) (lf 6125039686479826386958) (lf 12819243169) (lf 12819243169)) (node (lf 57731273498665) (lf 122058139205688) (lf 57731273498665) (lf 57731273498665)) (lf 3424567)) (node (node (lf 1319065) (lf 138003608600588) (lf 1319065) (lf 1319065)) (node (lf 6107553867) (lf 999895884231999508) (lf 6107553867) (lf 6107553867)) (lf 7584210991) (lf 3228009))) (node (node (node (lf 303109) (lf 138552827502678) (lf 303109) (lf 303109)) (node (lf 33538393350187) (lf 1022418281489170468) (lf 33538393350187) (lf 33538393350187)) (node (lf 122610110881943) (lf 936853186433122330) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466033208)) (node (node (lf 81605370723237347941498886) (lf 138550142681134) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 16846143580) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101321425) (lf 999900283352317988) (lf 15101321425) (lf 15101321425)) (lf 3293453)) (node (node (lf 5972893719) (lf 139654889193550) (lf 5972893719) (lf 5972893719)) (node (lf 1459205866317692932) (lf 999900281875922958) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132506789388489) (lf 14899724348) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)) (node (node (lf 55528894341157) (lf 1022435872199081998) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362766885004) (lf 855768601662275606) (lf 114362766885004) (lf 114362766885004)) (lf 13577312605488510992432) (lf 3408249))) (node (node (node (lf 335879) (lf 1117018060839911524) (lf 335879) (lf 335879)) (node (lf 1062946280693858444) (lf 124809469280294) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769417) (lf 7674593220167616217120) (lf 66526963769417) (lf 66526963769417)) (lf 1007707)) (node (node (lf 9731956877) (lf 123151745400884) (lf 9731956877) (lf 9731956877)) (node (lf 94300641405253634983526424) (lf 6789140486433576091660) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 57731139018789) (lf 8560081975002093977638) (lf 57731139018789) (lf 57731139018789)) (lf 3490079)) (node (node (lf 14564139161) (lf 1135039062526001248) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 8560226076996030562318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 1044949475510779984) (lf 811051) (lf 811051)) (lf 3293521)) (node (node (lf 88859811084653856798556166) (lf 1022431474555158548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396644407632502259728) (lf 999889287296352278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974899) (lf 1026915279751708679))) (node (node (node (lf 1253521) (lf 138555109081095) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 1022431476971077688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711884953) (lf 104464342548512) (lf 16711884953) (lf 16711884953)) (lf 17114718399)) (node (node (lf 10403094675) (lf 1117024657037197364) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 999880490666328078) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563847118798918) (lf 972874282441343024) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326247)) (node (node (lf 10738679956) (lf 1022398488668962828) (lf 10738679956) (lf 10738679956)) (node (lf 7047028805) (lf 7305631310497920057364) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 122059750080592) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 7046766629) (lf 1022435872735952918) (lf 7046766629) (lf 7046766629)) (node (lf 1761491) (lf 891795194289553430) (lf 1761491) (lf 1761491)) (lf 1728691) (lf 136348368306228)))) (node (node (node (node (lf 1138823) (lf 125353386082382) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 124805307662368) (lf 3959775243) (lf 3959775243)) (node (lf 134154513055892) (lf 999887088541499418) (lf 134154513055892) (lf 134154513055892)) (lf 17114800375)) (node (node (lf 1155085) (lf 8855473077860397006892) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 124809469542470) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139653010940122) (lf 999917875270189088) (lf 139653010940122) (lf 139653010940122)) (lf 3547567)) (node (node (lf 3691192343) (lf 1135033562417643578) (lf 3691192343) (lf 3691192343)) (node (lf 1515697) (lf 720654011879129102) (lf 1515697) (lf 1515697)) (node (lf 66528037642341) (lf 122058542874680) (lf 66528037642341) (lf 66528037642341)) (lf 3227961)) (node (node (lf 1843361) (lf 1022405085873045518) (lf 1843361) (lf 1843361)) (node (lf 1794251) (lf 999900282278576148) (lf 1794251) (lf 1794251)) (lf 8523735119) (lf 3457387))) (node (node (node (lf 1351813) (lf 1026940570868416602) (lf 1351813) (lf 1351813)) (node (lf 59927477755949) (lf 1022431475628900388) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976631495) (lf 999913476820959258) (lf 122609976631495) (lf 122609976631495)) (lf 136905775325369)) (node (node (lf 95667109314694) (lf 1135030263077404718) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025196665124454420) (lf 6493893502061884063756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622460577) (lf 1044925280483246116) (lf 123709622460577) (lf 123709622460577)) (lf 3244303)) (node (node (lf 3825475609) (lf 1144052858179534934) (lf 3825475609) (lf 3825475609)) (node (lf 1614019) (lf 122055320633358) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063176) (lf 114355383959612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 125905692565667) (lf 1044959917650018318) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332327052) (lf 6493974572352735019030) (lf 129756332327052) (lf 129756332327052)) (lf 16175194289) (lf 3187075))) (node (node (node (lf 335897) (lf 1080990363466727526) (lf 335897) (lf 335897)) (node (lf 11142328842871013457934) (lf 138000520937520) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 103972048137830297584074776) (lf 855780696961450016) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056411)) (node (node (lf 10805715085) (lf 138552827101236) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 792710504258076684) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132933) (lf 936853187238428710) (lf 130307766132933) (lf 130307766132933)) (lf 3277089)) (node (node (lf 12550627475) (lf 9150621013826612281444) (lf 12550627475) (lf 12550627475)) (node (lf 963880284776317062) (lf 5903633724897170210836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 14899724380) (lf 1941731) (lf 1941731)) (lf 3424599)) (node (node (lf 783718705347707014) (lf 1044959918052671508) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15101206729) (lf 792716001816215574) (lf 15101206729) (lf 15101206729)) (lf 111830139851395718072385586) (lf 138550008913964))) (node (node (node (lf 1646745) (lf 139654889267326) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 1044959920468590648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133398278171) (lf 122056528592928) (lf 51133398278171) (lf 51133398278171)) (lf 17114800369)) (node (node (lf 12013723795) (lf 138550947823670) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 675618013457858574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288199) (lf 936853187909517360) (lf 135805324288199) (lf 135805324288199)) (lf 3457327)) (node (node (lf 2214813719) (lf 1022407284762116108) (lf 2214813719) (lf 2214813719)) (node (lf 13490512069) (lf 8560009907512451268628) (lf 13490512069) (lf 13490512069)) (lf 16175177957) (lf 3318163)) (node (node (lf 11342766245) (lf 1044959918186889238) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 122055857504278) (lf 14698602707) (lf 14698602707)) (lf 7852564533) (lf 16912539700))))) (node (node (node (node (node (lf 286727) (lf 16912523318) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 1022424877887946778) (lf 12416524453) (lf 12416524453)) (node (lf 14564352197) (lf 122058542596118) (lf 14564352197) (lf 14564352197)) (lf 2007269)) (node (node (lf 1812045835) (lf 1008900880973873196) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 124807858864198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1126021967331868826) (lf 104464342810656) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2072825)) (node (node (lf 1220629) (lf 138553766740022) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 999881590177972238) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 999906881227489328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721)) (node (node (lf 157232310468622) (lf 124807321583628) (lf 157232310468622) (lf 157232310468622)) (node (lf 14564270277) (lf 738671708923527188) (lf 14564270277) (lf 14564270277)) (lf 15906676909) (lf 3391845))) (node (node (node (lf 1597579) (lf 16912523342) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1022435873407041568) (lf 11745452195) (lf 11745452195)) (node (lf 12618104419557713788998) (lf 7674638252865355120666) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577781975)) (node (node (lf 1155211) (lf 1144052855360962604) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 138003609157712) (lf 3959840803) (lf 3959840803)) (node (lf 53332555800609) (lf 792723698397610020) (lf 53332555800609) (lf 53332555800609)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 138553095569486) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570601027) (lf 999890386271125518) (lf 5570601027) (lf 5570601027)) (node (lf 108807751456828358694338600) (lf 122058139467832) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955)) (node (node (lf 11476967587) (lf 1022418280012775438) (lf 11476967587) (lf 11476967587)) (node (lf 14027415693) (lf 1044916484390223892) (lf 14027415693) (lf 14027415693)) (lf 17114718439) (lf 3441009))) (node (node (node (lf 319495) (lf 1026943869403299936) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1022413883576811558) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191327264458147414166) (lf 6789140497428692369440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641107641)) (node (node (lf 5435957263) (lf 1144052855495180334) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 675616913946230796) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 7674728330355460833316) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 12416393367) (lf 1135043460169924698) (lf 12416393367) (lf 12416393367)) (node (lf 15369576645) (lf 122058542530574) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052578913616040) (lf 14898921532) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 1022408384810631188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12322920480632667160590) (lf 720658409925640214) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132506789224625) (lf 3408255))) (node (node (node (lf 1253511) (lf 138554572144645) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 124806381666352) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564384921) (lf 8560081971703559094304) (lf 14564384921) (lf 14564384921)) (lf 1720444884832141422)) (node (node (lf 7674638256168252850316) (lf 1035953265466703924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446215706) (lf 1044912086343712780) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9003074085041039229124) (lf 828759092486406192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260709)) (node (node (lf 981886983751221386) (lf 1135039062928654438) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1646665) (lf 999883789603913748) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 999913479773749318) (lf 1958091) (lf 1958091)) (lf 3227993)) (node (node (lf 1384489) (lf 1022413882503069718) (lf 1384489) (lf 1384489)) (node (lf 1080987069898621072) (lf 828744798835245078) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023651) (lf 138550143131694)))) (node (node (node (node (lf 548875) (lf 1080966174210916410) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 124804905271322) (lf 15637881001) (lf 15637881001)) (node (lf 14564237461) (lf 999913476552523798) (lf 14564237461) (lf 14564237461)) (lf 8121147447)) (node (node (lf 11476770955) (lf 138550008463404) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 1022425980218163268) (lf 11879702697) (lf 11879702697)) (node (lf 123710025195735) (lf 999906880153747488) (lf 123710025195735) (lf 123710025195735)) (lf 2040033)) (node (node (lf 1243022085866012676) (lf 138555109081142) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 139650796044462) (lf 7231817309306648477710) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 122057602596912) (lf 1908841) (lf 1908841)) (lf 3473717)) (node (node (lf 6509830169) (lf 1022435872064864268) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 6789194534027151147028) (lf 15638143177) (lf 15638143177)) (lf 7584211047) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 1035945571099918422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1044959918857977888) (lf 12550758539) (lf 12550758539)) (node (lf 122610110882003) (lf 999900282681229338) (lf 122610110882003) (lf 122610110882003)) (lf 66527500640313)) (node (node (lf 1171471) (lf 138550142484526) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 138003609223256) (lf 33538930286629) (lf 33538930286629)) (node (lf 123710025179345) (lf 828752495416639524) (lf 123710025179345) (lf 123710025179345)) (lf 3195149)) (node (node (lf 1677910037) (lf 138553900974158) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 7969786151448175050766) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803303) (lf 114361960628284) (lf 136905372803303) (lf 136905372803303)) (lf 3244349)) (node (node (lf 12013887651) (lf 1022424877082640398) (lf 12013887651) (lf 12013887651)) (node (lf 15906513037) (lf 1044957169273602068) (lf 15906513037) (lf 15906513037)) (lf 1974385) (lf 3539315))) (node (node (node (lf 1368199) (lf 138553498591328) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1022431475763118118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798001593970114710) (lf 999889287967440928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136904835801273)) (node (node (lf 3288604689) (lf 963872580610506804) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136297) (lf 855771899526119436) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859779) (lf 6789194543922755797030) (lf 1859779) (lf 1859779)) (lf 3277079)) (node (node (lf 14563877013) (lf 1135032465456136288) (lf 14563877013) (lf 14563877013)) (node (lf 56630687948871) (lf 999907978457432078) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 972891881472720976) (lf 909387) (lf 909387)) (lf 3490127)) (node (node (lf 56628540137507) (lf 124807321649172) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192783) (lf 738672806287671318) (lf 62128917192783) (lf 62128917192783)) (lf 958547) (lf 3539327))) (node (node (node (lf 1253509) (lf 1144046255808168048) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 124806918275128) (lf 105015105904783) (lf 105015105904783)) (node (lf 16711950553) (lf 7969822190140798730272) (lf 16711950553) (lf 16711950553)) (lf 17114783967)) (node (node (lf 1812127763) (lf 1080990361923141684) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 5903624714399380570126) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 882802288551755824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943)) (node (node (lf 10805747853) (lf 1144052859924365424) (lf 10805747853) (lf 10805747853)) (node (lf 7047028807) (lf 720657308266528788) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 122059078991942) (lf 2056395) (lf 2056395)) (lf 3440987)) (node (node (lf 7046766631) (lf 1022424877619511318) (lf 7046766631) (lf 7046766631)) (node (lf 5839151123) (lf 8560117995003019984918) (lf 5839151123) (lf 5839151123)) (lf 2056371) (lf 117656804573236)))) (node (node (node (node (lf 1204357) (lf 119855827861582) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 1022408385615937568) (lf 3959791659) (lf 3959791659)) (node (lf 118761350267028) (lf 6493974574551758274586) (lf 118761350267028) (lf 118761350267028)) (lf 7986798679)) (node (node (lf 11476885643) (lf 1135030262943186988) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 1022431477910601798) (lf 16174686381) (lf 16174686381)) (node (lf 1144037465621479638) (lf 8560181050895361425440) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227907)) (node (node (lf 1220755) (lf 1135026965347778618) (lf 1220755) (lf 1220755)) (node (lf 1564849) (lf 6493974567954688507918) (lf 1564849) (lf 1564849)) (node (lf 66528037642343) (lf 1044936275599523896) (lf 66528037642343) (lf 66528037642343)) (lf 3473719)) (node (node (lf 15100813465) (lf 1044959917515800588) (lf 15100813465) (lf 15100813465)) (node (lf 6107521091) (lf 855785094202720276) (lf 6107521091) (lf 6107521091)) (lf 8523735143) (lf 3309929))) (node (node (node (lf 565253) (lf 1144031962157006934) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 124805576097828) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804250415303) (lf 972881983452151834) (lf 135804250415303) (lf 135804250415303)) (lf 16712130777)) (node (node (lf 783705509597364358) (lf 1135024765519183918) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 127558583386204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025113761) (lf 8560118002699601379364) (lf 123710025113761) (lf 123710025113761)) (lf 3326221)) (node (node (lf 2214797333) (lf 1135030265761759318) (lf 2214797333) (lf 2214797333)) (node (lf 11953940559313576148996) (lf 8560117990604973473806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 127556100358204) (lf 132506789388457) (lf 132506789388457)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 124804099964942) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062963874826322060) (lf 7231817313704694988822) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13577312605488510795824) (lf 3424633))) (node (node (node (lf 204817) (lf 138553767010404) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 1044959919260631078) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 999890387479085088) (lf 66526963769369) (lf 66526963769369)) (lf 1007675)) (node (node (lf 10805715087) (lf 125351037091892) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 855774098549407756) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076773038304280644) (lf 8560118003799113007142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522847)) (node (node (lf 7969822190145161576596) (lf 1135043460572577888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217821735768226848774) (lf 999917874062229518) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 118760007237720) (lf 614443) (lf 614443)) (lf 3342673)) (node (node (lf 88859811120682653817520134) (lf 1022435872601735188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716465226540187664) (lf 747680005542428694) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 811091) (lf 1080958476085460999))) (node (node (node (lf 1384593) (lf 138555109204088) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 1022435875017654328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9150593986187843141784) (lf 936836688792485920) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 17114587327)) (node (node (lf 12013707411) (lf 138554572144692) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 8559955861018387841038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108203214782563847118798886) (lf 96763197751344) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325)) (node (node (lf 10738679948) (lf 1022399588180606988) (lf 10738679948) (lf 10738679948)) (node (lf 5973352521) (lf 7674566191972782178324) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 122060286951512) (lf 7584194661) (lf 7584194661)) (lf 3244381)) (node (node (lf 3825606697) (lf 124804636835862) (lf 3825606697) (lf 3825606697)) (node (lf 1794259) (lf 936831191234347030) (lf 1794259) (lf 1794259)) (lf 9224480056518695862450) (lf 16911859717)))) (node (node (node (node (lf 1204359) (lf 126452763508814) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 124807321747488) (lf 11745468587) (lf 11745468587)) (node (lf 134154915709076) (lf 855775199000576026) (lf 134154915709076) (lf 134154915709076)) (lf 16712130791)) (node (node (lf 9887652990688889487364) (lf 1135033561478119468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1044959921408114758) (lf 1466419) (lf 1466419)) (node (lf 139653010940118) (lf 122056528855072) (lf 139653010940118) (lf 139653010940118)) (lf 3383707)) (node (node (lf 5838921751) (lf 1135039059975864378) (lf 5838921751) (lf 5838921751)) (node (lf 1515681) (lf 999887087736193038) (lf 1515681) (lf 1515681)) (node (lf 62129454227529) (lf 1044939579503476792) (lf 62129454227529) (lf 62129454227529)) (lf 3277113)) (node (node (lf 1335331) (lf 1022407284896333838) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 8560117993903508357140) (lf 1663115) (lf 1663115)) (lf 8523735087) (lf 3539307))) (node (node (node (lf 1613957) (lf 1035947770123173978) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 1022435873675477028) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804653068487) (lf 999917874867535898) (lf 135804653068487) (lf 135804653068487)) (lf 16712114409)) (node (node (lf 1187857) (lf 1135032462100693038) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 639588116927201292) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272225) (lf 936853187104210980) (lf 15101272225) (lf 15101272225)) (lf 3293455)) (node (node (lf 5972959257) (lf 1135030266030194778) (lf 5972959257) (lf 5972959257)) (node (lf 15369543875) (lf 1044913185855340558) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063144) (lf 122059749982268) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509)) (node (node (lf 125905692598437) (lf 1022399588717477908) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535523106831) (lf 6789122477532624715798) (lf 44535523106831) (lf 44535523106831)) (lf 16175177937) (lf 3219847))) (node (node (node (lf 598041) (lf 1117019160485757030) (lf 598041) (lf 598041)) (node (lf 11142328842871013425166) (lf 124807321878576) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12691900407449987383320) (lf 7674638256163890004000) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2056379)) (node (node (lf 11879456909) (lf 138553095569460) (lf 11879456909) (lf 11879456909)) (node (lf 136351858360472) (lf 855780695619272716) (lf 136351858360472) (lf 136351858360472)) (node (lf 130307766132901) (lf 104464745463846) (lf 130307766132901) (lf 130307766132901)) (lf 3326241)) (node (node (lf 14698111123) (lf 1135033565236215908) (lf 14698111123) (lf 14698111123)) (node (lf 1035937878814244998) (lf 6789077440436839301140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 127558248546408) (lf 2056429) (lf 2056429)) (lf 3473751)) (node (node (lf 8486285992611741450374) (lf 1022401787874983958) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948553) (lf 855780696290361366) (lf 16174948553) (lf 16174948553)) (lf 2023669) (lf 138550008930348))) (node (node (node (lf 1646761) (lf 8264925065921484406828) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 124807857881148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388745191374874) (lf 1044923081459990560) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2089209)) (node (node (lf 14161207443) (lf 16912072758) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504365) (lf 855766402102116366) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288167) (lf 972881984928546864) (lf 135805324288167) (lf 135805324288167)) (lf 3506479)) (node (node (lf 2214813711) (lf 1022408384273760268) (lf 2214813711) (lf 2214813711)) (node (lf 14027399367) (lf 6493992585651732906004) (lf 14027399367) (lf 14027399367)) (lf 1974509) (lf 3375457)) (node (node (lf 11879653543) (lf 1022405086678351898) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 1044917583901851670) (lf 14430134467) (lf 14430134467)) (lf 16712114405) (lf 139647037456436))))))
set_option maxRecDepth 524288 in
private def p24169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd721b1c05106c519e632d867883c7013c0f141c3807a070a244c65d0911121e32e848685fb197c17e44858cba1212245c65d091538b632e8e2c836313440d84331899e0cc205ec04b01791436266850c824f0134093412b809a04aa094c04d025102ee02580ba816f012c05b40b9809602e2092c04d024913a626584e889db132c276450b899a142a284c4cd0a11141e26685068a0b133428241c1807a07020e4c03d0391071601e81c4838f00f40e342f78cbe0bda275c4cb09d513be26584ee9ccf012c7334c81807a3202273c57d09cd0a362c0828c9c3f197470f4799809e1e6234ac695002539b605b80931cd702542b9410980c6042436186a29cd317dc082809a9afb0ffc200802e813715b42b5809b1be11d3e6688ce7057e2f72336c6530b3a0f0c3368d7d0e9d399e06d809501713996025804f04f1398e32a8657122d37562cf80b31b4237541304e618caa194c4a44e5f80a2111a72ec4c5098e257a5bac465088d2bbe5bb8aef077e2dd2640c0690042071260dcb471aa60efc6a64bc799022c641df8c82963b306c5e381831639396e3e187849cb3131c2cd861903a213da37bc7ab0ded395e01c803f07c20ef26c8c2191b211d363d5874c9cab0ab42fb4e538cae0864171478b852e0952387c2b70f161eac387428d807200f4146821f049d367e6cf85dc8df31f1437c4e5183d2295a723c0631c8e0292727c5a30a0d1e3e42183f70839139e26584e68a671e3c3dc874a89cf17fc29984e68adf15bc1dd4e4d8f561e2a352c7b10d4a018a1ecc3d91c7738ec0314e4b828e0202133c26703bd1b363de86cc8d4f1a9c0314db38eca1b0e3df86c28d5f1abc6d982889c93018c04f8e479c7e1a8a3b3c7670f62391636d819281f303e435747158f721c52721c5fd0f5b1ee43d685dc9c831ec43b346b98f7a1ae26f0c617084e378427a4e3f8f7e1aba6e8c2bf1ba120f60718080907720f441d80808d4f1a9c08587a10d8d373e0318dcf0ed138ee71d86a49c7b0ddc09f84ab08be0f6c3b38e3b8f621d42372c7b10dc938e606d80809c6f05540404e3185360a640404d7f8b4a09ea32cc6591afd107e1738e310905105e20b85e3083d100e70f848b0ae6101420182251c6b0884017432f865e0cac20a4e3385560aa46fd4e318e5a1cd43ba4e2f8cae1e0270ec61b1c391d763dc875c9c5b0fdc2424e2b8f061d3a714c7350e59389e14582769c4b0a2c13d4e238e2e1e463d587909bbb195c6ee4e2182ca0be26f1c4c71bc5184630885970cc9387e2b585f10915387608f82c49c370d3c27a4d7b8bca0aa420a833d005d14fe06c80b887430e2404042fb8cbe14fc17d8d7b05520aac1d04e199b9e018a29fc65f0ae208b4117853e8e3b1b6c3d8871c9c2f08242a247218efa1c8270ac3eb0851384e28085428f3b1e742ac4e11815a06740bb42f98cbe08a418382f89c1f08a42b94e039c061d72706c5e50bea106217ac65f04520c342d582f50bd619e26c5c58d1b15382e1118d8a8cd7167433547818c2a19a234dc69b0f01382607d812a9c0f197c17c444d87f20fec0174447889a17a42234e058b3e3682701c7b90f9113e626384f89c03080c0fe84e88f33133426881de8d3f1a7c3cc85588ee71a6c3b94dff8cbe0bea6fac65f1be937f63e0876c87430e8c1d0802e9bf70e7c1cd802e8d331a643b64df98b2237de329866a9bbf16346ef4df582ba0bea6f9cde70f9137c626784d1005d16262c488f89bdf184c3324ded83f607d46584deb8f861e8a6ddc58d1b7537a62c886648e0308a413d469d8d3a1c026f3c7b90f1d37962b4855b04991e6e3cd85589bc70d3c27c4de18f221eac3af4ddf815a094a6eec2a505c509662a685570b6e09641e14ddb84320a941754dd982920492332c6530cc9375e2b4855b1b151bf63d586fc9bab1bf43d587ca9ba707742d481e09b4f013c0ee85a91b4d374616b80630e3e373e3d086a69b9b0cac1af4dcb807a07f40d281c49b93013c0ff826703b910ce36180f98f7e1b6207bc0f901ee17da217c42f086617da6e3cdc718b207ec6334dc783ee07e46394dc5807605340404dc3899a140c2b94dbf834a070a648c0511b7d32366468c9106e2326a6e0ca2306d628926dfc32d06b932361bc8375191936f61be837f076536ee32f82230ae536c60278db09b73013c10080809b6f07dc1694b6f82da2dba6dac21f0b1a1b8e1ce8572800307c40068001046e06dc37182849b671efc3814db183c200b41b04daf86fe0f9a6d6c051070602026d5c4cd0cb6188c2fb4da9871a192c2e185448dc71c0c3df86e28033013c00c4da783fa013c0d281e08033078400c80808e871ef43a14da587ba0202392c2eb03161c943e086d09b4702cc0c342db85b60b740404da18ca618543364d9f8f5a1ee439347238f8a1c8a333c653054a18541758d950ccd1a6634c87c69b1f13142fe857b1b1d367626584e69b370fdc6c6c65d1b1936660ad82ea8eff1f0c3bf4d97823e06126cac7c71b271f043924d9185460b8a330c6590cc1363e0da84da9b1b0e742454d8b815a09426c1c6591b05362632f82f49b0f259c6c2c6590b1235fa6c1c5890cc13606329859f042a199c2ac87c70f371f043cd47c38f8a1f0a6bfc6050cc135f634d87cc9af7122c2fa82fa8a7f122c2018405005d14f629e807f0a7d) (q (ReplayFast.packedGroup 6 0x101c20685f69ecf12ec23b4f65820217da7b1c0eb02153d860d481c49ebf082401480f709c7138c0e24f5d89ca151a7adc05f00b601840db86e10d921ad4086800b013d3d6621c81269eaf1b8435a46e58dca1ac404f4f5581da042a376c05b00c2096c04281d5013e38fc3764f5388820d727a8c6c302153d3e270860107c2151a7a6c6e10d913d2e2e183e69e93021405a4f479c7e02827a2c08b01aa02e27a1c6651b2a0b8a7a0c25104a63cfe10281c49e7b06840dd81d709a613c42a143a1807e0e8279dc3fd08912e065c88b8104722b1279cc7570c653cde06280c318bd3cd606880c7162d2e160198037006a2e12799c37715513cc60f483d69e5f35f42244f2d8bd617d422447b186fa1ec2795c7570f913ca60d081b6848b09140e14f27807e00e41db4dd583a23752792c14502513c8e06b80ba9e43060c58c4f1f8d661b1a78ec6090cd13c6e07d81269e330a841614f17842a3b922eac7750ee638a43e685d49e2b06cc26c4f13836a17f426c4f1185421eb2787c55705d53c366c987948bab37dc33485510baa0baa785c59f1bed3c2610c87949e0f087c13d4f0581920292781c15b05d13c060da82b69dff0e542d083c69dfb134c19b4efb8b4e143234ec1d11c39156634e85589df3133431385f69c0317fc7004ef7811600ba760c5ab1d813bd630f850c9de7050c0924ef18c4e141a711ce2305813bbe26386190f591ede2d087b69ddb08bc7034eeb815e09ea774c11f18053b9e3ab86349dcb02cc2d0825c9dc702b42c6821f05160942770c72f0d8a043276fc12b1c1203f417b4edd854a387276dc2bf0c693b660cc80809c2b114408f8e149daf15c41284ed5823e186c70a4ed3872a02cc2d083c29da305240944ecf87ea1062766c33d08293b2e1168d889d93189433c478d8f1a19e2762c4bb1d8a3b1e608818116ad3b1626084bb19393b0e0a281249d830c2c33c4ebf8d861a8275cc58709dd3ade75c8eb69d770e747574eb79d763adc30086050d253af60b28d8c9d77360c4864e3b8b1a02b41de43d79c760f5a75cc68b12193ade33d890c9d6b024c05e4e018c3e3802716c39d1c593ace29687c49d630c1c73f4eaf8b1a02b41dc4e039c0610a2753c50f06961412700c52d1c0112be1ce8585069239f425783b29c031414285855b0b52380475381dc9d5b11443184eab8b521412754c1a903810bee0b282fa9d4f06942744ea586560d72751c3f71cfa1f141a4838f08ee053c20e4ea18b4e188c1c0838f0a093a7e2d386230a1a141474ec2030a8d3a6e1fa84149d33080c0ee4e97866a1ccc0314e958b0a0d146ce4e93812202da748c0f302493a3e07d8e8d828e0492745c20f0a813a262fc85130c651e4e10785448f1b15a47034761872a0fac3c687931bfa38ac3b08483078e060c2164e8784f609f411381e09d0b1bac3514e83812202f23e2c5850f893a0635186eb050d39fe1148d889cfb0fdc1a484149cf70ff47364e7986920fd42308607082939de048853e9ceb024405c4e6d873a1212723c2a305d52dbe2c28b6e9c7b036c05d4e1b886211da6f0c2050391366610685409b230a5414980809af703ec0924b6f8c0e1f161a48d9c8f831a8c37582888f7f0d2430384ee8f7b0864175474b841a1512213c74b0eba109a3dcc0d901751ede10a877c8f630cac1b047af8d2a1a5a3d5c2ab1af51ea60188e4688071974201441f8cae107a12cc5a104b11c9632b87248f43012c736479f898e37823cec0d11c791e5e30b8e1a8f2b195c6cc478b8cae36423c4c5810f15099e02782668f03194c3c0478782d62dba173c65705cd135e26284d689eb131c27a41b9806a06e20ddc035037506de01a81b6866b00dc19a4337806e0cda051c0310145027e018809e814300c405040a580620292090c04502410436019810c816b010c05a41d5808e07520ebc04703ad074e02381d2822300cc0884339806e0ce2087c033021d042e019810a86a701241a9435580920d521a8c04906a10d5e02483568cd3194c33444f7898e13da3c1c7c10f0d1d663e287588e231f14388473d8f421cf2378c7a10de11b9e3d086e68d671e8435947078f421c1a3a9c7a10ea5004e3d880128e8f1ec43ca473b8f621cea377c7b10ddd1b163d886c48e6b1ec43a341a38e6a068a38cc7350e311b5e39a86d68ec31e0c3b046d58f061b523bec7ab0f391dae3d587a88eaf1ee43db470d8f721c323a0c7b90f111cce39987408e731ccc3b547318e661d5a384c77d0f2d1bce3be87308dd71df438446e98efa1bca370c77d0dd11aae3df87388d2b1ef434a46a98f7a1baa2eec7af0bb915663cf855883471b840d140638d56018a351c6a900c51a8635180628d2f1a8403140138d2e004a739c1b309b51cb639687350f9e1992738c15b05ca176c32982e70aae17542a886650edb1f1c3e0876d090519ae329866a85c7195c17142eb8cae0baa172c65705c90ba632b82e88903195424044838caa120a23fc65508fd136626284d889b7131426d4dd9809a376229fc04b0a7d393e2668e4e9c1716347054e578afe395a6d3c1fd1b4d374e0278dd29c03132c7004dcd80a23732704c04d1c1139be2ce8dee9b7f07f46df4da9841e36a20eec04f03b9077e02781de83c3013c0f041e5809e07921b0c05106c10d96028836486bf01441af435d80a2) (ReplayFast.packedGroup 6 0x4bc02284e301d202fc3534063972200a477e806319ea0b547af4733819a33ca16ac425025e011401984e3004600a419281c509a60cdc39b86ab0e860b543504351884a011427180230d821b1c3a18e1905ab0d4405f80b12101018e77e82d5172200a41c784ff19de1ccc03181c48e67046c00f8017005202fc040815502a61d3c62d81dd018641aa031c4d3064a04bc022803309c6018c39983369dfb0da427f8cee85ab2e4409780450066138c16a8cf5071e13fc67783252132018c3998efd213700a40e250998046007c00b80bf0102054c62d90978186420227fc02909fd0b5601482d51ebf33bc27fc4e503890b5616a84d30389138e8498ce703f633ec0f98ca703da33440f3802914b629742718f5f09fe0782367c18316510b5619282d50d9e0cda7a8c1532081138e00f80170052008c226909319ce07ec67d81f3194e079c0e284e309ca10723b2c45b1ea21d9284ac4e50a85424e1898ceca12314040f050838046420a847c155071e41968328476a11b33cc1bf835ca11707047f481c4a1130e0c1ae5087884204a2323c6471f2d41ae8358b28a10b0c7c62d5083a0f2420605c8b28a0ff00a42718f96a0fb0784668507b965241e60c0817f17ba03ec61150738c5e41ca83bc0cd014141d604380a0a0e70c7c673507187ee122a837c31919d941b606b80b8a0d709c467650699e8a2ca2833c1551b7141962588cf8a0c71b640c9506181e6049a82fc35d19e141761c584bd08ed416e02483aea0b3005c00f8080a0af06a41564015802a00740404db782720ac46db8f9d9f3a044282ac38b20a710c41ae505180920c9474b504f826e3d52826c4352089412e01981930db21b6c36180058d4a00140854fe183fa3f82353c0330d4d4126019813b06ee1a9a823c32509e60d4a822c1491e35410e1fa844ea08300e406e80808e8b0cd43558744a07f03b47ba4f578d82042a794c0a31eae3ca281ec07b00fa14042a2503b829210d409350398e420b4a6d9c13b021636cc22c503781f637620ddc1e9034206ea20dc3f508ca180420d503587ce40ce2bf83ba84cb024c13280b6a0630df4752502f84d2077c01280b6a05b00dc1b98e18a05302446f84a6f8ada40a24e6c9cd146a29bc15a89caa057030c4d9502984a628dc12850258b622892475c5e10cc123a615881390219239e26584cd11ce23ac28b88e89ca340947288a4493af04fc09b89d6a04f035480f4f3f807a00e41294a378996134479f48f591ea23c24e6ca37139a0abc4e24a3785620acc51b502583ea07bc5185021a0421a82811c0c901a22632810c6c30221407e04580b6a03b406c53681eb14ad406e0fc81ef148d40361c0900ca0331df439482e8a003096c4de4fa58aee3e9247ac51111e9254626584d1200125364a6894b0a3a25424a6c5130a2e253280bc7230e15405626a8a208d9f1cf43675013809201144f847c1819e1f02808c5e70be21334267835f08952aae80884ab09522aaa808caa3094e2a82807c4cb09a208240e246a38e121a8a806c4cd099e10c41b0500b948a27741598a7ca013018c3998338a00f132c266806b00d21502802c1e104ed3a167428284a007372c13b4e659cca37c2800c20703893ffe50d8a150566270a556ca9d155a10944fc4ffd83fe077a7fdc38d0b8e3fe607283e69fef180c3304ff582c6057c0174ff38b223fc630486649c270e0c7094dcf9b9e11627f7c55b0ac609ea7f6c1ad05593fae6e58fe11fd3161c6ce4f5982923d62709c2031c253f9e39e87689fcb3e5c0924fe3840207827f0c1a503813b2e1548eca9fbf143474c85049fbb13bc1048d9c89af17e426b4fdb8b920c8a7ecc3eb09053b9e77387c89faf081c0e44797898e1e5a7eac4950cf13f4e0a381289fa301d40924e458d4a3912318c51d0c613f3e3e487570c613f362478e6c8e07032c142809f1c7e1c0a7e5cfb70c613f2631385049f8f08240e44fc5869e39bc3e5874d07811e7e1a7879e85c7085c17144e78692139a7e1c50f16dd3f060d281dc9f4b1644304851d1f4a19927dfc33d066116b630f85ac9f673ecc3e54fbd8f061e9279ccf390f913eee28e84d91f6e18ca3e2c3490f8a105c20e838f1f730fd423b44d78a3a135a7dbc7830f693c567268f149f6b16141d983bb1b3a038429d853901013ece3b585b49f6317a43284deb9bd61992739c3331ce53ebe0b28d9a9f5b0a7c0ac82ea9f570d2420e4fa982ca3e9e1fe8d8c9f4b37ac2d9463b81fa03fc322863b0bed3e8e15981b69f2f03fc07e85f68d2f031c05086b10e6a0efc1a843bd9f2e1a5a1dac3bd0ac20ed27d0c2a9045a37fa7cfc10d05a63e7639086c89eeb0da4192810b1eea0cd27cdc4f303a93e6610082de9f2f1aa40e98257016d3e5627d835e886f13f421b83609f270324018804501d61a9a7c8c5630ae20ee27c7c06100ba01643b384589f1b0c9419a4f8b809201146064f898b4e19e27c3c3350e661ada7c2c5451f0701ec23b4f8186ea1ea27bfc07508ed3df607083e69ef70e0c1b14f798bbe17a420c4f778ab6159c1dc4f758e661b2a7b9c15308ed3dc603f807707cd0ebe1b786a4874f0e9c1d785729edf07cc01a8045026638627b6c20f071e193c2a342d5827603ac212812080af068402b80590dd21c8437081d705aa144c0dd4f6b88ee180430f85f69ed3))) (q (ReplayFast.packedGroup 6 0x15a413a425d8b2a0972360c5831fed1aa63e78df68913122424583fd093d1a5e2d5830b04520c8413d466796ae10945a746479b2e1b5c3e78da08c7b18f40c3464581ae39d2242c3fd092a121231fc7811b2e18f636a87cc8c770a446bf44e381662d0a270c2190ccd137e5ab8d71077e35aa1aac12f1ec50d4e340849c8207040c7b24063810a018a16ac0c115b9048e2c287be801f003c8378c5a80c7030405040118b0a13a2007c00f00ee420a007c00f01ea03cc6118bdd002205f462d401787020202008c00f0296004482c80f5184603cc5ee80d70d9d004600780f317ba01e407a8c230046060c840400f89be0b540a28123001e33ec0318cf506f600445c884e301d2007c00b86a70216012402180090d8e33c4594873d01ae02041be833519dd0b56091800f19f6018c67a837b00222e442718c5b05aa33cc255904a85ab137c07d81711722048c0078cfb00c633d41bd801109c603a401180e120a9048e05f84df003e005c0918081028a316c06180c909c1048e0078cfb00c633d41bd8011172203a40918cf301a2316c67b84a502161b2c39c907308bd048e03e812319e2003c67d806319ea0dec0088b9101d200a41c28cef064a3d5c3a182d506a60d5216ad08709bd048e05f84df004618ec091905906fe33cc05c82d48c7702fc0078cfb00c633d41bd8b91005618ec62d906b211918ee26f80bf028a18ec82c44df801e33ec0318cf506f600445c884e301d200ac5ee80450d4e137c210842519e20d7431dc37f19e6033406384e1a0d22b7226fc10b0d961ce41bd876508b218bc0c8908519cd0d4e27884f320f90d461388e9285ab031c594406380c633c41c084de81ff00ac16a406380c6316c07f8cf3004641e477e8b2881ff00440078cfb1722138c0318c5b01a20dbc02480fe84ab19dc24e41218c8218dc7cb406380222e4400f801702a6018c6788ed901d20e1c7ba8cee81ff03a4353406380c62f740a9801f002e00ac52d8a5d0702020406b8b290306308c081810119f20e040a9843109663dac1b0406382a6007c00b802b14b6297407f80fd00c633c41c0843901020d840cd8f6a80c703ec611800f19f6054c0088b910066138c00f801700c633bc1c3904101022b7405f808720b61ac4050406381f640fc6114011972204b402f8137025e04ec09c8c5b17ba33d467380fb1846004456e808704aa33bc0908cf1064a018c679838b20a5048652d8a5d070210e4090864720c9095607e8a5b14ba0e1c7b481218c7a10ec83240639f0e41da008cb91027633d409b8c5b00be04b40078cfb0046007c01480dd20820e041c3838b19e233bc679832500221d14192904706a6334427881e080230efc840400f9722007c0078011026e04ec62d835119e900460078063194e2e4400f80170242004467a838f06a2316c12a808101aa41ea12ac01f06a2316c1c784e301d200a40a4815519ce0acc08686c10d8e1aa43738ced04aa0774138907a84ab33443a78f3c8023048400790971722138c074801702161b0436386a90e7a138412a8cef06e640b47c68339066a33c42698011070636b4709854319a213c40ea81d704ae18ec0a281510e9d18ee62d80c3203e2ca2270c4e301d202fc070904919e50956074810b0d961ce484b84e3003e0eb467b8cf320920ddc25280bf01a211641d08c5b084205145ee8425206233c2090c0630c56192c0748b9102161b243908ca709c6339c15982d8801f003c31f8b91212e2b74007863b19ea04ec32280e909c600ac270812104aa1a9c1b6905e8c8b138c0748367071a1ccc353412188422b740748b91001e18ec67a813b02161b0436685e50bc6177c270905902462f740828121089600a473a909116521d3c83c815118b51386074813b02161b1c84b84e3017e41248168cf319de13841f285468c77425c27180e9003e005c1c78645081a33bc31d8bdd025e1a5c0409065017e1a9c1b48cf1086233e234bc12f09c6054c7af8c5b19e20da47c9463b871e425c27180e9003e005c0a48081017e18ec353836919e210e4832463b81f6308c0438017071e007c0a4808100be04dc09c8c5b19ce414c06b908f19e62ca4210843919e20c9434b400f9722296c52e800f025e04ec09c8bdd19ea339c31d90991f2d003e56e800f017e09560608b29004602e2007cadd1722425c07484e30d4e0d9c08586c70d66008c0158a5b14ba02840078087010a308c59480fb020604045ee85f704aa33d421b8cf106d633cc77ec0db0171095607484e30d4e0d9c08580330056095467884fd89fa0d7a1a8c38f1ea109561b683508497092c2b1825480c72e440318bdd20fe425c7a98c5b028a3bf427180e9002e13fc3538cef017e36b47ba8cf0a0ff296c52e813b027233d4673863b20fe426621d908ea12f00a484c4f53972204dc77e84e301d2008c0148f532132425c35350998092011c678909119a141ae068813709c603a401190558d4e010c8404f539722018c5ee81371dfa138c074802b00f202fc353804919e23d4c67c4efd80c62f7401583671dfa33c427f8cef06e633d416ac43906b9018e015806319e213fc67782d506e60dc467a8cf320aa33e2829c15301c641627afc38309bf00ac8298cf885ab2e44097804509c603a401180292136137c0e082d50d4e02b456e82510182087c05b8b2885ab) (q (ReplayFast.packedGroup 6 0x10162028d8c98ff18bc63f5053873a0ee219bc4d5066d3ec62f18fb0a0a30de41ea504b8c3e141212fc0470086097a823c58509fd41062d0877ca07f013c028850c8b1f01fc0ef44f78b1e145c30584f6a07339d413d502f87923aba816c5170c1618ca80fc5930b693956015802d1ca940660568f911b153fde1fe85f68d3f166434f4fe7805a0cfc78a4fcd8aee14742d94fbd9f7a16ca3bac5a70c46141a3b7c6570ede1dd43d68e290aaa0baa3b0c34f0ec21e5a7e3c5610ae2094a7e2cf4502ed3f0601e803904953eee56e853c9f6b059c07a817a9f67072c2834fa38056059a7cfc10302cd3e6e05583b48dc715fc3714f118c1e3c42727c6271c9d3e560598b34967b2ff40c08b3c9f2731c44f6c9ed17d93e36056817a9f130c347c3c2291c0d3e164b689610a26259a4b4c51d12d13dfe1d483b10ae50aee0d982ba9ed715dc7dd4f658ab6159c1d94f638b2a16d2296c52d17f7187c2834b3b967631ec0c08bfa9ec3143c0d984e89ebf01441ad802e9eb708040ef4f578a2225aa7aace7504e93d4e2d481db03623f1c283453f84ee14fc13f4dd99bb2113a7a8c3b5077200fc6fd4f1589de3f740e044f98f2213e2126c51d0bf215dc7948ff305021f2c78a824c9e9f1bf438b4f499c9a1dac26c82370b693d0628785b49e7b3a0c05e80931bfd3ce61ce80ad0b1a0eea6d2c3e31b4915661ca85591dc93cde28e8f359e723fca795c65720313ca62c885771fe614747d94e2383a2388c72cc5131cb13bf60ad8df70cd215442a785d3083d3b662fe851d1d4518f62cf80b30c7a1992762c3fd1f993ace2c68f409d4b14747518f2b1fe50b8e15182ff05c53a8e166860f0c653a2609b904a9cfb17fc7da47ab8bea1eaa71bc1f3207138d61b490509c2707a47944df582723e7a3e2c6070f89377625a8ec48e5b1854396473b86da1cea27dc37b09f5376e2ce8fc49b9b0e3c7c24dbf8c0e3a8a6d3c2a505c5296e2d38a5a8f4318943d0437386f60dca132c13904c91cce02687328d97082c3654d9781b240ba6bfc137021533ee0f78f9a99ef07cc7d144c98c163a220d1c4c90345104e104841299e3054c82e4cef8286418226bc57709ad29be2ae8a6e8f2f16643cb4cd181823d22122c2050489308e0638f3697ef034c79a4bf58bfe3aca5f9c6071cf9099e0ff826697af195c6ed4bb383fa3f0256ec6231f1106960d28da6958f0df46e64a5d807a36fa396c72d1bb9296e3118fde93db060459a483d9bf638cc6fa4403815a132c1ce8403077615cc0af8163067e38d23d0c5a71f121104286474f841638da3a2c20503811cee09a8325084a0cdc7f3845a8e0f181c276441387124252205c40b082617da376c6270a151b7602281350d4913fe2ff84e884e708ac1398e6a89fb036c73a44fb83f613960a086a486e70504317845e801300dc39d86a500120cd2070c0d91d25017e02f8bf306e62fe41b88bf70976139402f8bf306d22fd41b98bf906ce038427f847681c3017c5f9837317f2119c03a80e106d22fd41b88bf706ce324481a426585660442070c05f17e60dc45fb80e106ea09945ff40f981f2064a272c05f17e60dd45ff83730c922fe2132c3671e95054674f853c80bf017c5fa836f17fe0dac5fb836d17f2103c5b08265179e05441078203041a2f9c5eb8bdd0566068427d84fc82a30d2402f8bf506da2fe41b78bff06d62fdc1b38150886f1c1c36e426580be2fd41b78bff06d62fdc1b68bf906ce139410481518b8619242a3405f907a017c02d8151176609945ff837b17f20eb4563808701421ac43628f55081e2d82132c83d09fa0d9c6e6850117ae13c4132819f004a0cac41e83ab1f2a10dc5e789ed13d62b742b98221044e308c5ee82390dda2bf43a1c0db016d099641e826509fb0eb4563426586ce0cac41e83ab1f2a05445d98437179e00fc02d806113da27ac0438add0ae609940508b610d621bbc6e684f10a022f5c0d081d504ae13f45ee8a5b15fa036c3d044fd9d4a3734313832b00a200fc1068c231ff608947a780f7005d05460a884fd16c1026604c80970ae513f61b3832b107a27ac4f6840f17f20dec5ff83ab1f2a03d4028803f074a15cc04b802f035e104c20584fd0bed05460a88bff06f61d120a8ca5d020e2b74563883d086e2f3c1958051007e0d9c4f689eb1f2a1d0c1d58573012e00bc0cf8221044e308c5ee82391eb60acc5f3874f041e0e840a8817a9847039410685c705392b761d2883c8e870d9c195883d1f2a29745638437179e00fc4f689eb005209941d283ab0ae50996028805f00b61d0c36386b300c6029457e823901b609945ee4a5d875a20f252dc06106ce096c0ea84f106bd20f65fb83770e8b2fe4195836706ba13fe2188bfc89f708e47ad44378656014401f836713da27ac3a284fb17ee0ddc1bc8bf917fe139410484371ed206a427f8f771f22070c6fd858d0ae513ee1b38ea51b9a189c1d589ed13d60e941a484fb17fe0dec5fc84611ed2372c7b08e4f1ee113ee10484fb0ae61efe0d381c48ecb0d247e3474f81c605ea3a2c745075a2fda3a2c32b00a200fc1b389ed13d60ddc1bc8bf917fe1394104843709fe3da40d481c3015200ba3a1cf5502162ecc0748097005d1cf62bf85728e67051441e46cf81b21e82366c37f06bd1b2e103824a84fb01e47bf427584fa) (ReplayFast.packedGroup 6 0x38bc15287c71b260b3c10b801305ca36143ca87c71b262f5a167c7c71b26004c1728d85112a0b3c0ad8772859f0b946c28013112a1f2430782a50cae0b3c44d84c50bf21eb41f5889308fa0b34441447d8bf21d5c38a860f09920b04319889f039642f2167c2e51b0a1f243ab8b6f0a1e3a5c44140139b0a183c16790b70f8e364c6c282e5059e1dcc0ac801309460e74331848888470f3c2db42cf9c5e195c15287c90846131430785f90f5a0fa438a824d0cba004c25182cf0b4a0a441ce8d8d0ebe3c9c0b1815f0426399437142cf87d20b940098d850c1e0e743af82170fb60b3c45044238cba0b946c2860f0c560e7485a8213042e226c265858502462fcc5b7857304120e3c2d285a90a890e8e2c885b2860b08ec38142e59b0a183c18283a30bf20b941fb839d0ebe086477188be87470c1477182e50746183c6c283f7073a1d7c10c88aa874736143078013216e1f243ab8ea30a1e1c5415282cd0582072c31a8453084608641fb875f074636143e487571d46143c38a82a50c1e0b3416081cb002618d4229842309c20b0c33182e1061e02f40c1817d16320c7c5994423859a22fc45b8ed90992108a172c2e5060b361418285fb11be38bc3e38d931dc60a9478488aa8847230c72788c0860b0c140098ee30946198c170830f07e312746ae43059b0a3b8c71787c9015a0c143ab858d0c1e0a9432b82bb02460d245b783e90bd20fd40de83bb076a143c1c68eef1922159c7518fdf11e50c163078d8500263b8c71787c71b261f2405684a30cc60a9432b82e107e215342a482eb0f5a11f44a088b901e2251414b8d8b124e0c147c843f18c1e36140098ee31c5e1f2c72687c70b1a02b41f88941117213140788f29128a0e4c73943f19b260a941f882971b16084c3ca43f18026128c6c286630c561a4a182c0b3093a0c3c71e8b4685cb0d2479c42bb8c0e2dbc1a4850f1d5a105210dc0ad02f103c67f987c90eae3e942528630802718ac3318d851dfa16bc34980f102b603c477e8ff30f8e364c6fe82a505d6155c15d82a51dfa3fcc3e38d9305d6085c10d821d0aaa0b9427080f10c1e1f2438a824d0eae361432b87ad07e60fc41f58013059a3a8c81682c3058218d42928523026a075422c87390de9004e182872f0fee004a15dc5cf090509360238045058903c677e8da701e2056470840f19dfa369c12685870c0e36147f987c71b261f243ab87150e1a183c152865705d6155449c82cd0bf63a8c78882c30c6a143c291842301e213a46d982ba9273181c25788de849b369c0ce90ad1b4e3fcc3e38d931b0a0a941758213049a0a947f987c71b260bac2aa84e10f921d5c38a860f0cae0b342fd8ed91d463c4481682c3058218d445f850f12be108c0e590a91271093612688ec9b4f16bc6c28da70c0e12bc8554da79fe61f248598f431b4e23b2859c75711363b6444150ad82b241ba126c58d0499405e1b78e449e1f3c3c2414efd9b0a42b44aa819d2166230c80b87c71b263bf477188a0a167183c83b84e10f8e05646c981771dfa02b445050ad9b0a1a4485690bb217e42ca856cd850d2242cc1528897042e42b471750bf82b6138285ec50f215142de8528664a167361485b8691127e183c44b83f7216642ee77188bca167086485944af895e38b285cc5f702060ab285bc2171b0a183c348893f216b0fdc859c39d0ebd42b678687c6a02f183c8564f4986f6116279bc2a5202d369e2fc8ff30f8e364c3e585910af2369a794c6570b3e08643be4e978bf63a8a193c657042e15e43be42cf9fe61f2c72687c90c1e0a9432b84c50bf23ca479b8fa509ae1eb406982d1059e0f4c1938e969b4f3d246d346318bf218c277ec2e311ed2f5e44a82e311bd1dce15282eb17ae085c440472b9ce2365477e454f9c521f3c395877307d619942a78482a1631124857c627158d42b67f986650b3a24c2855c8df112a3d0c4a250a58b3e4292854c6270b52141a853c07700ea0b7a852c59d1169428e2d18508a14340c428444e18b3e138278bc2831e2d0e7e053839f0771427e2c28dfb213e00ba121c6f70485427e19f83b29dff02cc77f4f19859a3c6284ec2150506090a7e4c5a91f913ece3138fb2a1370a941754dd7873a1222201cdd7080510160958e0908093d2628e8f489e4f15fc79350998ab64262712c5ab1c4942667bb83bb070a0f9a84bc20b1b89425603a829ca11f00fc01c83ba9d7b0bdc2fa8ebc9e87423c7f9475f854a122c0ac8f430cd11cb610b872c89f313e43af4dd5842a375280bc2170f293f2e28e8fcb09ad3d0e6ca82ea9b3f155c2a98d9f0f291a66152815b0edd0ba634c8dee857b0a8c10b81b505d2405c15e47858b3e08647a147238e461e12848cfd50ace1212847c7c71b260b8a820c395208142362b48250a10f15f46ce50858b3a19922c0c58104a11a7e263869e9ce70eec7398788929714744a550838aee1df2840c17502f602340b34d9783fe365a83fc1ff053941f610b82831dc941ee31285f69fab18947ea507998ba2f7c0c08b2aa0ef167c33248b38b3e22ca839c3e51b7122ce2ce88b2a0df02b40bb506b8cb616ac7075035873a1212793c073007e00e403690351e4d41a65a28c050302321a44ecf5f1fbd226644c8513113941967e383baa0c30c3473f505f8b4e141282ec03f007a13ba82ac6250889)))) (q (q (ReplayFast.packedGroup 6 0x289c20789c306aa27841ab8a1b027207ec35243579fc628bc1b7834b21f60d5c2108fd289f70dbc02185f10bc2114427d84191436254450a81f50dba3bcc4f04a058ad60d2c1e483d5099613445108a8d151e05ac475816f140a270475781c714022a4e15a88da9523045c8764a8d93fe2a341e48a8f8ad615741dc4a8d807e157426884cf0bc2262433088291fea28ac50f85e70be219dc24e84a10962112a510c5f10ad60564245855d0bc228843308926944305640ad856d0be623ac6ff8912940f10d424c49ef899a2b1a41dd00700d2132c2668841107620fc2888a8c93a32a941df8a9c935f051478d4989809a03ec85e471f8c9214f235bc5f10bc210621eaca95223e281c35b89af07aa36f4259904d144206044f746b78e3e27bc025911d13a2441435b471fa23a27441ea903b15291ade5038e1f02fa28821eac3d51b7a12d454a43d59526387c5108dbd094644744e884cd099e2a44261837701a2447c503912702da26bc4c480630d6e1cc41ea83bf0e3e2a3c88c89eea23f387c510911f02b205dc70fc19d1b7b44744e88dbd01e6387c8959131225d36f670f912b0bce15ac2f8855d089636f480851318bce17c40268051089544ae70f8a95086a27bc88e89d1225615ac2ae912ca25f00ec8658df08de31bc44ab4e1fa23a274467789ef225e387c0b4912aa25f126454a512d82de0eea895c71f14413bde0258ef6a253053c4a6c38b08ed1c7e88e89d102fa06045039127135d1bc626584cd12990b5e0798df083a704cc15f81d305ae1bc438f503b81e640ea893c04b220942f626884cf007242f2892c1ff04d21e62891c1f920b544861358e92a23f3d140bf89aea23b041c88dc5f10bc2107286dc20f0c9e436a88cc44106c904260758108a22705a40799112a22f15ac2ae83b2a22b08342e28540a227013404d41d383da0afc0e951118186033c4d250ed807643b2887c5130a2225b2883d10702fa05fc4cd510d8aca15b4025804f04fd442e11c8702a213133426881ff03c1441e4f081831339441601d84d1099e024407a802ea207021c3815101899a134410181e08c63248c31888faa1ff3a3c4fe50fba1f6288a799cf3306f60de45504f339e662ac287ec36f06da2ac287dca1709e628ba7f1c4cd09a23f8a87cd015145d1c8e387872305c5438626584d121c143de26584cd041e0e242a150f592f6286411c8a14a1e709440e150f183e607dc519428983ee033c14450ef953612a454b4361899a133c21c8360a02b405450a50ed82de05a404d4f579eae2592875c6490831432e2b5855d2195438e26884cf21c543a606a808091d7157447550e784061e62872c4cb099a01e403b8540a1c73fd470f50e1840a070a812ca2f204a2862814c385077135fe0058d7ea00303ec8144a57a002295a65dc2b1056632ea86fc2a1058143761c583e6a1b70e348644e39871638e26b7cd7516b20efc6b750d99b0a204a86bc62507fa434a86ac06700d619f423b903f8c4a0fd48694fcf8c123f3c7f8c59d1fe13d662d38623207d14be297904a81ff0e0407f8f58a1a70134028844e9de703cc779401780a2005a868c3311b5e0eca847c5710ac6423a7a7c0d7214e0c8a6c1ce1d1e9e0982392c2a50e4925b64b686051b0625b2867ceb3062e3b2a776c13d1c89295626881e514a9154605b8e931dd9153e0bf8b4685d70fac2a782cf05d61f1c2a886649bc7185c6f150cd814e05da841c4c52105432e05383baa193133426585429c4f087c71350c78412070a862c2a9045a0bf2861cb3918ea06045f850c1867e0eea4abcd8512ad378e2cc8de2a17f0e542404e278b56389a85ec08d005d3fde32e8ff6a0bf195c82f50658b1a419285dc3eb02b6120a82fc15b072a417c85d4da382b60e543688da321771ca43b890b69b47063c05985a1072a086432b84c50dfa1d3482f87b71dca0984769857703d60f2c3e046d182b60e546d186d11bfa364c85bc4830bb61ef23dbc4c50f6d42d62b883b29217242c48e50b3922e004c48050ad897612fc64c50ab9226004c47f490b8026242a486c90d0026247a3dbc57b0f6d1c7609e81930e3a0b4a82fc21920811dbe3b784829fcf1f2c7854dd98bc6177c6ec844489f313e42164fdf82da0ee27e6c215050609727dbc5110f2d1c9608f87248ec3185c3b04fa58b4a1b8a495c3cf12553e7e1c58ff89e87035c05b4f298a2e14444b146a38d4614a2793c38106c13c4e19e8f389e1f0a5c6c54581852e160277ec0991f3d3bbe7a28e8302ed24766c2891c9d5b03ec751c09102cd39ce08c84169ccb10842504e2f8c0e0d241da8fdd1b4938461f083b49b7f02cc58344e98c0e13a26dac1af0559369e1fa84650891098e0ff81ab04c60772608c74d078d2f5e09481250c423e5a49cc387007e012c06c874e91e70aac17e442f9c5a132c257842f17e51fde2c682231bbe02b41a481bd107a0eea3cac0eb0d4d1dce2878e96866f0dd419b475f8cba36d239cc5851fcd1b8e32e86e2895f36fc30384ae8e1f15ec78943bd808e0ef232cc57b1e2606d4387458b8b161962397c52b16dd13262bd85131e263edc26446ff8c46417a37ac677182118c617f88a68923124473645838b2624d22aac58320b9100e7e0865d080515262c983cf0b6511f671586fe85cb164c1e78fcc859f364c6fe8f0e8027) (q (ReplayFast.packedGroup 6 0xee406980d5011600bc07486ad144e14a431586a710b6443c4294529870e289450c80d3204a28bc1bc803f099a14a423284750f62020451181fd009243ec35146ad943628bc2f385e108a218bc32885288b8f139450d8a2f08b6179c26584d10bc2103c8938a270ca218bc294824502ed14a62b2855d204a172c4b644e5945e116c26584d1040e070c2b58eae88b725441d6897b08b608cc8708a190476287222dca1b03f613345638a2306de01241d6897b0146103c4e18a37027228641b9c0cb0f51028e1d6897b0be21784513841906f60504317912713fe366c04380a30d6239041b9845b0946108424c8a2a801b103c4e1897b007e139436386b30dce029405180cb001a286467b8939143513964e1804b06aa27848008172897b0eb41c284fb096625ec50c80cb081e436c4e18a1b0272029435886c50222403c7ff44b38996134411990c721e9043e5128a2f06f215ac26584cd01a607e41ed87510d8a1d1c087810b06aa04b409c89e10102286c1b08201040e43ec50a895b0a5206d475788988917133447a88e681bb15ac2f8855d0bc2037420c43d7817202ec04182570d0212744c98a43221629a218dc4cd0096013c4d889bd134213cc43140dd82de0ee2000c3d500020c6c1ea83d7011217c42f08419099a2b1c4e8803f0ad615741c383b902d612f42f885f3096615ac2458a07020a15741dc80dd0ada1344267839f005e37fc86c849d09a201a426581c50966054c021849908ca139441d910d05be27343e887e10fe6368c3f844e589a201a426581c506220c2c2e344bd8be215742b583b902d6122c34084b309390f5e1ea803f07ae12f435690e2897b17c42f08419070a038c25e83e7075a1394356c31f00d2132c2ae84d10bc219840e289cd0ff9171e4e680b30fc113962f885e10832054c265803f0ada13447188f0f038e0c64272451581d60afc6fa44e5815e15942b684cd0d0209ec24e8a551326276c5418a43010a08fc15a8e1287af0f541d680af007e444c1ea840f099a2b1c1d683d7155a17c42f3844b015e132c2688a9100d220b453781c50fde1f4c0da8a4287af103c2668ac70be2179c225856b096e05a42458498863713345638a23077e289451583ad12f6018c35886c50be2178418d89c3083205cc1aa904d13c10c6e72083ad12f603040188385007e132c268840f144e0db418d89e1084a1b7409a81e708b607143158a15219207d4517431b822e0464057804d1af6026a000c3d5099a000418d8ac714450c6e1ea831b075a27bc4c580630d621b1405783d713e2013454889d3150e0c445398a7f02720ac408843d780c61ac4362818306aa28240b489d286af01442f385f10be617b42f0809b022e10641b08e6886370f542668ac707aa0c6c2b584cb09a2022475789d3218e23ac51d8a9314fd0c6e044831b0ad617c426584cd13de2a7c4e98a8f02d623ac245892d125e00cc1bc80c70086144428a83d7025e04ec4f88a99153a12cc503431b899a077e5638a9680030f54502800106ad02260b78a8e8003000404483191511022604480630d621b140ef84e506360c6452f89cf14e228dc1328a3889cb077c27285c706370c6c1888a5e8b8f296418a8a7089cb103c87e808909960e1403186ad0d72334412b8e3f0d6203040188043007e13442e387330f32071472886a109ca04cc4fa45c7808602bc03481e70d42139409989f501e643b20efc08900c61ab435c8cd104ae1ac43628e3f018200c402180af099a134412d85c714ae077c10081fd03ce29f452284e504ca2ac420789dc8b8f0eb42f884cd09a217841b781f90d42171c08380b5027210640bc903713ca3d6c4f445c7875a00fc26684d10d76171c026809b01e607944e345c7875a00fc2e3840f022e026c0278a51026a279235dc12d1af605a42e3c4cd09a2271c4df81df040204cc4e54089875a010c4cb836f0642260406281f90112171c0a2c1451af5171e1d6897702d225d405ac12f0f2902261c283ad007e25e4044818312ed02264bc808903f203141b780e3008602bc0268733028a026c07480f312ea1a9c09c89831b72081c4bf897d04b6068405a8cfb0dd21afa000c389000203040628735075a13ec4c0400189960e242f8856d0aba13442f085c70d621af40318735075a13ec4c086bb016a02244bc8169083209444c290db218e2734000897c8d77095c12d90e712fd171e36284cb0be215b42ae84d10bc228842e3800b010a022439a83ad12f205a420c897504a2436c08790c71399171e2e38043016a1aec71f80a10e6a0eb42e186c509960e2426685411d16079c104898312fa00d413284e512ea103c4c74735931a15ac26584d11d5e23ac0b790c70e692886265838909a213ec54788eb02de091439aca8113aa2a4c51e45c784ae439c2e38a4f04b6298c18a8a888b8f095c8738389075a13ec2e3803112fe096c4c044fb8996133427d45c78b8e095c87386c50086291c5258311149207dc2728a51081e271c132900f1461171e021825b0e6a171c52f8a2106222962510c6c5099615b426881ed09ca299420789c904ca3c3c8638a3289cb0db4272473589960e242668d990632297a1abc4cb099a28941c283ad12f600c404280c101421ac435686b9016a095c1ab90e7142e096c50c84fb8b8e36621abc6c50e6a010c517836f09f6) (ReplayFast.packedGroup 6 0x43c40f881eb0a8228d48398a308297404c0a582391482278c51d84a701e5052e80987a9014a0db471f8a9b0db2129c0c9409b8002020c2ae856b0772263c4c884a7013503ce1b680f281370f541c484fb1302403c4be81f10636026a051c193086e0a1204dc001027e0f541c484fb07ae1334563898b00920db472240838be2178420c8119022e04941ea80a309960eb42b684d10106026c75981c68137000406184cd07aa0e1480887b106e60d5c80983ad0636026c4cb898f132225dc4c5897d094e10940fa8dce81370f541d6831b0002030c26684d100c61ac435281e703c23942041c4cd07aa028c1c290110f6217c42f08419022e04641d68001099613440419127029629bc0e3408380020f541d683850be2178420c84cd20221ec41b98253007e132c041814b1902026a041c001019200c426683d5070a40443d89013099e0eb401f84d10096036c01780810106079c1a9425392e625dc893825287af033c064898086a70d5c1a94373a1fa2a641bd8a9e86af04fc09889f486a71a8471f80a112ee094e0be897882970c6c80989bd136a26dc4cf8973133626c41bd813f094e07d406480f3884a373a051c00107aa2aac79983a106ae052c08683d7014626d44cf837306a5028e00083d5007e157426884cf014604fc4eb813113ea03cc026839f005d028e1eb800107aa0e841ab814b021a028c799825308b607d40fc831d1465116e1ea83a106ae116c02180011556391222dc03501ba0c6c0b68a0087af00040a580a3137a094c509818121fd0d4e09f803506a50ef602480471499052e2b5855d1e8a0ee2051c3d507420d5c051814a874301a400643578ad6132c2688eaf0385052e000810d06ae3ccc55583d5029626f44d3899f03f600d47228373808200321abc13f027a29da0a5c6b7000215ac2ae82531fbe052a1a9c1f51c890c6e01a803112f9094e0bf80008297060477989de821b034481540dd806600d44e240a387aa012c006c03f0be215742f08419073e045c6f8400187aa00340518001063e012c06b810d0636052c0b782530aba17842f3856b0996134432881c7064240a418c819d0aba1784330816f029600fc02590e301ae179c2b280dd01020d4c0f3867907ae1a4a129c03f0ad615b42ae825104a60814814808086a70d4c1f3431b821a1ada107c1f71be9043606b840f021a02e20a6c9fd06de27c2086c08b012205e2044c4cd11ce122c887851d11dd0006051800d00020f5404489990ada132c2ae84d10bc20c8418f89a90cc226946c589a7038e0ac44cf82371105022601f855d0bc202240b4816f070a198454883570635028e000800d01460c644d540a387aa0e24087800d0aca15ac2b6855d0096035c086814d02a60ee41d0808b0406028c05b414d801a0374086c00d01ae0f541c484c11e95028e18c8276801b00041ea85f10bc2267400683890146043c08a810d097a106208ac64b21ed043e26584cd222904361ea8001133a028c00683890be2178408690eb2191043650d8a1903ee289406989c3027200cc2678389009600fc2b5855d09a2080c1048a17142a3ffc023810f144e0ee4045802f01d2043436386c91c3238dc6e082bf06c22782087c4510d6d028e267800d009600fc2b5855d09a2103c51380a3144a0ee41bb80d5011600bc079811513c20e84807813503ce083c101820d142a286c50b8a19006a0afc0d080d30779028e265800d081e289c1c484cd075a170c5638da909f625ec2a08a231436286425981e700920db40a08372801b012c087838501b600340a69097081e289c2668ac7001a449487d845b142a28bc2f384cb0bc2286c328862f014625740da88f0829b043c00685c9070a036c2f885e1083212ec1f3400d875a116c50a85f10bc243d40a6800d083105361d6897b1432032c22d90f5145e1334563838501b628540fa803f081e449c05189ff1436021c0a680a11b721ac450b90fb0dde06840ea82571c79043e517845b142a07d401a804b007e28941bc810f081e289c2728a19204a034c29486dd13c203cc6f8855d073d14a6069840f144e1d4451484a507b51396087840f144e2894517804b007e179c26684d1099e17848928a1709ca03344bd808b005e03cc4f0831d1436194431782bf12122b1c87d44e588b628548928a1703420364087840f144e449c5178a2506f207d401a804b007e134426784e512f6022c01780f313c204d41de82bf143e0c4c50d44e5942e011c4ff8a2f144a0de450a81f5006a021c2728f470d4113962078a2702820c7450d410f945e28941bc89c3021e25ec06684e50a5204e409d8a1b1272289a294c45b142a449450b8047145e07d401a86a11c7e14a483a89fe8a5303648908a1e89cb2894087897b019a270c517837908b628540fa804b007e15942b6855d204a172c87a824f0fae05cc80089e1025e1ea2087c9c3009600fc2b2855d09a2133c06a808b005e03a4272812d027204bc09d8a1b13c2289c1c389390c9a286481285cb021e128c23b84351455139651284e501a62864813826b143d1396517845b142a07d4512837909ca012c26784d1007e022c01780e90d4e270a272c5f10bc201240228a2313c20df41b0841888b728bc025803f0aca15ac265855d099a1344267845b144a0de42728a1b03f6171c4e18a37006604e450c90250b96))) (q (q (ReplayFast.packedGroup 6 0xde41b781de82e7022c02e8e89000100162ae80f9011615ac1dc8173021a0014079c28700920dac079410d8016133426881e703c24072079c00100ba04dc07980b5142626244fe400582e604341b58049001a05542ae800b01f2022c1ea856b0772000402e8137070e00fc0558db9051203cc05a8005140626244f3410d82e6043400681550aca157400580f90b96022c1ea856b0772000402e8137070e00fc2668287015636e4378901b000a11843d88a60850f003454f900d1571001601983790b620f6c3a886c5000905ce086800d02aa15942ae800b01f2172c1ea856b07720e1c01f84cd14c62aa40fc80ab1b72293c023817306de2a5c3d884610de105ce000808b0aba15ac1dc805d026e03cc05a8a0b131227ca086c64d001903e600683d501f2193c87b40f98116000402e813700660f5400683870996133432484130a86079c1018ac7077a03e436286a5021a0dac53a82651479043602e8a3b04ca29ca07cc6db0116000404dc05d026e064a045c00b000203440678a628113033c0c9405d87aa133456383d5001a103c000800b1392033c4e9808913aa0dac4ec84a901160f6c39886df0eaa1bac2ae856b0772064c02e8131050e26fc12b8989138205fc81389988117002c1ea800d081e272426584cd0b5e16c438f89dc8113000400583d5001a103c4e480cf099613441d689750112277486d89cb027a022c0c986d91c7e02941198239218e2712045c3d5001a026c1c384a31e9502261ea800d081e0eb44ba80310002012400589c9019e15942b684cd03f20dbc04589cb1fc602244e380db07c613cc13c899900c6096c35888bb031e1a92045c00b07aa003420789c903f20eb44ba80310002033c09e905b0d62018c83a899909fa2702044c36f00160f54006840f139207e41d6897500020124067818d007e05540448999009638e410389c504721ea40b98131200226fa044c3d5001a103c1c38155007e36e44e384f312ea002c4e485650ada1334057806304b609e435887e50dde020467d820703422712005c3d5001a103c1c3803f0ad6157404583b901ca13ec00589dd05ae274c04481fb03de272c83389c68113000400583d5001a103c04489cb027a022c4ba80c900620e1c2ae856b077213ec4ee810d0092405a044c00101160f54006840f001625d40648031070e15742b583b909f62774072803f12721d3c4cc804d0082014403189bf13a61ac409883ae801704341ea800d070e15742b5808b077213ec00084cd00160324061899712e62b1c8928939131625fc51b898309e625f415988e107c211bc044400b801603e4000400b87aa022c2668357001610dc563898a886f0d5c00580010aba15ac04583b9021e018c1d0c00d07aa13341d08ac709fa28221d0c9b1201a26e21abc3d5001a0e1c2ae856b01160ee427d8001132e043c031831b942613f44de400b8092000409b80330aba0f54006856b01160ee40728387007e0dbc18d80b50d421a9c361800b014225dc51b804d12fa1d3c1328982863715741ea800d0ad6022c1dc80e5070e00fc0fd81f503de0c6c4c1906712fd0c6e1ea800d070e15742b5808b077213ec00080631e0a08cc8708e51224a267a07cc137021a03e216bc9ef07a9037607280dc821f03248278f1f20e90436251855d07aa00342b5808b077203941c380dd8b920f9a045c0df09a2132c12283d5075a00341c38001007e0b5c04589390e9e0434026805101ba043c18d89f11336278c4f583bf056a1fb218dc001026e0c6c1aa410f821e000206ec051009e01040268001021a43bc06e810f936606044f940dd800212a41b58a4113ee294c0f480b48117000416b813707aa003420784d10996091406e89cd02221b1c0458357021e12a45208a79156607cc8068a9b00920dac70c410f80020b5c09b84d1099609141ea800d081e273408883570d8e03741d6838714ea28f40f98aa5201a043c88483bd152e2aa41b9c36f1c310d5e1ea83ad000203440868a8904d6409a045c3d50002037c1d6835701a2043404580b704d62a221abc3d5001a0b5c000813709a2132c122840f139a0d4e088831b8d86418a16bc3d5001a103c26884cb048a037406f83ad070e000401f89d913aa12a406882d7009a05241b0874f0102274c4e581e700920dac77642d780020f54006840f075a275406889d9095213442658245138a26fc16b89cd139644240f989c7057e1c7216bc00107aa0034207893903022662144c4cb09a240741228e5084a715b4265855d09a243cc519414b88961262079c0ed0d4d026e1f290e48107013416b400d80020f5401f85f1099613342f080830712106408c900f01360eb40b680ab0742003486485411b5a01340258041009e18ac2d78357021a03cc5508a3f153226d4528836b006a0efc79840f38f3a282c0be89f28137020c2f883d5201e178420c811702320e24000856b0aba0ee418d84fb07ae026c5328a67146604fc253910101e607a452340f3871213ec53284cd22020494523901113ce011c3d880f314c1026e2f885e10832045c08c812507aa00fc04183890be2178420c8119201e15742b583b904a6026c00084fb07ae0c6c266901106ae1ec40a589f5147e08e405286b50dd60d4c53b8289050a16bc0c0817d04ae43944da8e9314190d4e2668da884a713ec26584cd03ce) (ReplayFast.packedGroup 6 0xec20d8833029a185401d803f1c2a105a00dc2d30b52053430a81df007e00ec20d801b00e637a416b82b710d10b5e34381de85a7053430a86650c22167440f42b786ba14ba146c06f007200f403882df01362b52143c27b1ba609d2142c8570a3a21a20efc25303bd091e16682a1056d077e0a68663007a048c1278693051a0a1412388570a1e144c2bf82910b4a172c1e4814d104e21842ce8ff1099a1f2c0ef88070e9a210c009839510220f0c11483071dd50a161278872848f093c01e812310ae1f744138ff10f96393438787f8814300e401f80a0829b05340ddc1bb048e093c133c69304a700ec01c803f082e12ec1da424f80de00ec01c803f00e6181420b841d076a0fd47b34249973e0ad468b4247829a091c302887a848f06ec037803b007e01cc20b841d1cae3ee2122c03d007e181c2be84ee83bf423c37141d780da00e401f8073076a1a141f341bb829a1a1c43d41b7898a390a0b9c23b1955053601f806d007201cc3418681014104560c18bc8821f311c15a8c68821b17d420e40f98bbe17a420e40f398323c845e040d58bfe3ae205bc13d173102861f383b48137201c3fc82cd10e5014e3018554800f011c0218f8b17b62c1c029809b016e2b2406a857f0b0a29740508bd5182a03cc5f282390fae1f5400384d5181e0eac60540f381b241fa06ac58d00a502de04d8043204e2c1a050c203070614042a0409b97fa011c5ed8043160e09a45f2809b00a6011c5ed8233046e2f542c28a5c8137010c583804717b609a45f28257000601543818f451591014e0218b07008e2f6c0298271180d014e0218b0700a6036c60780d5159203645f28077008e2f6c7c581dd03c62ecc0d585030a022f541278c150b9608e400387d68117025405e405380862c1c0238bdb1f1627ec029808a800f001c2d88be4811702dc0138025012602546e1858f06bd014e0218b07008e2f6c4fd89f904e602e2003c04717b6010c58389f913f63e2c04585af008e2f6c0218b0704d207fc06c829d000e0c745f6400784922b240218b070466000c02980550dca011c5ed8f8b000e27ec4fc808b0466091c5fe8bd5055e06da045c2691b2e140c367400d84b60a12005c2b3174d001600083330ad615741d98005011602fc0b7809b02da028426884cb048a0004199816f001643e42ae85e10cc21334892800d21f6257a04dc08b017e00140b78a19018a267408b809a817f0004199911a8143441c4ff409b807213442678ef68117000419980598ad615741dd400580b2032400280c312e6408c4c3826b1c79016602c805b80020ccc88b405989a2001406184cd1e8a016413389aa80b3030c7a28059001a26c40008005001626f426884cb048a267c26a89a109e60c744da89bd0bce132c26685e10ca2269c317895c80b3030c7a2800d13620004002800b137a13442658245133e135401c80bf099a0e2c02c899b2212268427988510e9e269c15f890480b30e2c00080c31e8a00344d88325000a002c4de84d1099609144cf84d5007202fc02681490e9e02044d381ff134213cc02c873f066d01660d0805b00b21ba4370870903ae06ec166852680bb185415282ea801b133426786cc80170e3427d400587ae3d14888400187aa0004005800507ae0eb4045400580020f54006840f000a15742b583b900ba04dc00584cb09a2028404d81e7021a03e435886c5022207140798e511fc6402a086c1e703f207d412940a1800a017400680010142043c4c9900d1315028600080050aba15ac1dc83a103020f54006838701422a741b089f8814340344f8904d1411026e000800d000a026c2ae856b0772017409b803300920d2c350836f0142043c07c86b10d8a0d540798a13157241340a640f98002003402e855d0ad60ee4050810f00c60c6c079c4cb099a077a050c4cb099a077c4cb4005800a128c000805d026e002c1ea800d070e0eb4050814906c2262487780f30092026c827871b0d8e04542548a63154a10d4086847714ea18ac0fb80f905b104561ea800d00ba00041d680a1131203cc82786c7000a0e1c1b090ef009205240268137006600fc551836b02fe38644db81e721d102861ea83ad000a000402e81370066002c00680a10d8e05cc5518a6713ee0114559900d21de0dac70c81f903ee2adc08a8a7882e70f541d680a10d921c8436380050002017409b800b001a12a453189f3154a011480690ef021a29d40fb80f905a606040be82bf13662a240798a4f01aa0d42086c00100ba04dc01983d5022a2aa4086837281f30ac454040a1800a017400080a109520d544f940a180ba0d544fb409b87aa017400086c3209e0014050835501360eb4079898913e612a44fb40f3800a000450584a9141d026e006897912ee41344c940058002017409b803300160f5400283ad07ae03cc16b809b0db21b6c05089812246262a04dc00107aa00141d6800b07ae026a079c00107aa00141d6800b07ae017409b80f901e605cc83141df8b861c7a0b9c00100160f5c02e81370d86028408889830566403c4be40f380020f5400283ad00160f5c02e813701e503e600083d5001a00141d6800b07ae017409b90db01e7265c83180a19c7e1b0c6bf80a0800b002c2b5855d0772022c07c800502e62aa453680f303ee29f20b9c0050016077c0b981fb03f229620efc3d5099a)) (q (ReplayFast.packedGroup 6 0x30c06480d103fe374c1318dc922122d044d683a715811e260ff81dc8c2733a469185b11a55174e30985d28f0b114c76a4761990a2d0c0c08c028eab189c2254751859a074435b463585a20b0c09a86348e471474391474f976a30640c08b0c8e8f03cc0bf817d15fd045639f811502fa2c1a39fcc1d022a2c7a39ec1390d4d1ce619e802e8e6307441a787308e6b074459247338b321e7a02ec15b00b9161e10f84cb0b0e15ca036c5f300d91cc605985a11c3a360c38b85571821163e025858e8e4306bc2fb471f8bca17d420a471d827604fc0a08b6c8e370e347a5452d8b5214b2384ceb7059a25b208ac17f02291c0e03d90948de32c2c60b818117611bae014802304611b3e01286ce8dd306b40f046e7910e047c44846e582362c740be818116211b866aa8cbf09aa352a22fc37708bd1b7e331849d18351b760d782310d9f008c15646cd86963802362c04f04060202360c1a9038d1afe10b909a82e705cc11b823f15c505ce0b98ad88cdb02cc33646bd80f201fc14e46bb8c42369a35ccfe103920a3c13b46b78c2a0b02358c0ed01d62ed20f4cbbb03022c4a0dcccb91a220acc5d041a1834207a40dc8f4d06a91ab66c2889a8d4b02f405d802500ee0772351c1f71c891a162fb84150666000232cc2cd0c1e18d2327c7bb1d2d0b9e10b83270e520b9a30cc4cb0bfe17da27fc58709fd180e1418f628bdf02b47e38eae8bd3161432f85731b7608bc39c802e8b6b15e42da45d3823e380c6d0449187ee124226dc035006e17f426d45c7891639d22dac031006a4272213c1eb057e0ac46fa40838c2e0d3c2cc839507d6109c1e0401b8036020a2c7c01b1c71005e00d80168b17006c717456d80361fda2acc01b1139155600d909e8a87006c7af454180363692299c01b10790bee00d82fa8a5f006c7fa4529803639f2293c01b1e5d140e00d8d7c89f7006c6c844f5803638c2275c01b0f55139600d8dfa889b006c22644d7803637c2017c01b005d020600d80808967074425944c182660e8a25ec65b20f512ce6f18df31cdd122e06c8f4e801b031400641d383da074a175c61305d510be303842e88df16643b042bd85fe0af222dc0ed11d1110e1858e2687430c2c1d042b787ea0ada003c045000d10de24a90d6883719542ac44038b0a100a209c56721310f8e1138f5287b7186471143d78bfa19621eac5f91f950af62fe82bc877b195482043b78bf63c421d7c5f91ed50e8e01b8e348743087c71240a980360d241fd844d1bf602a41dd437382fe2c121b0cff31cb6135a1abc3f508ca0282078c0f104910c966c2869281e303c41ce848902ca36141928351902621dc19bc01310110c961fb8e6d056e127a18dc12f1ee90b6e2ef85e308950ade028804d08ca1884225428d827e04f431a4267884a137a078c49d049203c441c881b072a0a34133866b0f921f1c3ab8dfd056e0144026818105af30341df8c0e856f20e4028804f009601345938b0702fa120c2e785d307d620ac2238b7508a2255c76d8802851b014402582b681e303c4028804b051a20a2078c6890d0e0b5c36088250c12208c034806b103a151c078851d1af10b5e028804b051b091414682d384ce0ade18c8c1a851b012c02684a9050b2d4c0c08c0e84cf0144025825399322c7c1df8c94849f129464c42499b0a21f2122c051009635ba120c4351da1051e0a381250252110c7cb41d780360b6a0ddce67017602e41f380930b4a1cf20d2c07900ee151206ac4f50a660f02050c6010831026e1b883791ac101ce12d8cde80e30a2c7838275034a3792037c579042a0a0c120406d803617bc7198e0e80730a84166803880a7092c3df8250807b006c0268e4a807702cc5a4401b803601b403982530141006e340801b037500e62fe8f008017002c124401b8072162c01c809b00760b4c037801b0072026c141868712d9006e01c809b00361a1c3fa401b813600e400d803b8d0e1f6200dc06f0072026c029806d003601c414e803b007a06d40eb405380a61a1c42a409b807218ac127403f85622e2a01cc7f900de198c133806d00de006c038803f053a026c01c803d1f8e035201fc09b007e00ec01e81d796fe329c1588ca5062632a204dc06f10d20b4c14081d6807f01bc43482d3003601b401c803d007e01c404d8281053a3f1c3fc80d510e618242fd824510ae161c2758f3f0a1e088c408831b055e3cd2122c5fb1d4a201a06ac06f10d20b4c2cf8039007e035442b82450aee1e8c2db83c90b1a0eda04dc06f10d20b4c04d81d785060ada04dc2d3013621cc304828503ae1e8a142c2d700de21a4169859f0b6a0a3414242d780de21a42bc82b79f821f72146c5b50a1e0ada04dc06f10d20b4c2cf868f048a1e8c04d88570bfe00f401f905d09da15d47a0424585a61f0c785409b8aee21342db83cf104d01be34686890ff20b5c03781b5048a215a037c689051a01bc01e807105be026c657428d8d120c9416b823704761a3414643258d120b4c16b82150b3e37dc3e586fd1dca209a18dc2a30f090b5e3448039007a1e243ee42d3803636143f3400b855e002a15bc03d007e1c1a0efc5a30a5d075e3e19076836f0a840db414d8f961dac1d140d5807a00fc06a40b5808a02d200dc25303be006c0eb88068037077c00d87c90eba1a1c0ef8601007600fc3c7803f03be) (ReplayFast.packedGroup 6 0x4204074810f104e1f9c3ec82f30d4e1b0c36c819307a606bc3708906803316bc33f8683001219dc1d880370646037c02b816d0ce619ec145828f002e215c3e287f50dfe1ae413f801906ce0dc60b68b850dfe043c41387e70fb20bcc36186d903260dc405a851b07f710cc5aa40b58d4202d442d437185e61b1c1e784a91676221c47082b111b5043e0b6826d11b6043c5774285a04e1d1a101c41d07ee1262047c10d04ea3fbc13d804f0ae2023c113844d020a00bc198843104fa434201bcf45006d06be68c8c01057e337201bc0090cee1d1a004c68300ae16bc004816d01f200dc18983b11eca19e201bc057001205b407c86830b5e00dc191867901be156c2b390dd076504362f2810c806f015c004816d01f23b04046865b0cea0c24088841d0bc200dc1d380ad1c5a213411840378b5e1a0c33d867f062e1f4c02f800902da015c1848111083a181c056808d1c5a059c01481c701d216bc341867b0cfe0c5c3e98bf71f260a14413882d0b6207dc0d7838f0a8e080c176803707a612a435387e116b10a167c98bf702da2dec632826d0a42236c0fb83cd10d1017e1428c98806f017c01b87e115e506be3f28af71066017a088c3fb07ee4202004c00906262242004c6830cf6015c33f865b0b5e05d42088409022e226c19187d30cea19c41848787001244a405390d309ae00bc39083a680130024088873e80132fdc39f8f93022a1bc40d7813d03ee0dc400486db032612a4620489b862e22467a28746903f1e1c1af47f58ac642d23c3c4cf1ca91b261af9042880f1af4381847687630e2c7be426d82da09b21aac07f08ed044661e817d181d017e0c986d90d860d5402f811085e70d5444842ed808a23a20d7cb0f03022eda085c0d106f2391201bc03701a223ba02bc0ad014e0ccc000865b00ae19cc7bf840d080e19bc2fb81af081e0bcc11883b10752196c2fb87870d9103ce067881e80af02b42068387080e19fc02b815505da24e4341847680af1a0c2078057104e38b41d883a9075a02ac0568349066600042068387080e19fc2d780f308ee01ec2a382ed15ba3d143ec8323053a41ac84080e902161b0c36c87e7032620cc0c08c068fcf0344061819110aa2d523cccadd0dbb16ac74342ed8666000432d86750ce20c241858f7f0dba17da079c3330002196c1764057814e196c1998001081a101c02b866f0bee19cc7bf840f05e619dc258833d07620e1c33f879908ee424477e8f4501e51e660d7840f00ce00bc3c3c10102e90bce179817480af1a0c02b41ef84de07ba02bc0ad0666000420684070cb6015c176c4bd127219d47bf82ed06161b7202bc33d014e0eb40568349081a0e1c203840f0cfe16bc23b807b00ce04b40aa8547039219ec02b8add0f623d145bd810f821e2f1c46d426f8fea207a136c10f0f0d015e18b830900ad07be3f381ee80af371c19980010cb619d43388f7f0bee06bc118826d005e09bc02b879901d223ac44d8bf70d4d017e158805f1d1125d60be8c388147033c05148919122044249cc62515ba24e2413c137104d24e6563844e905b20b45f247e79272324c5e18b770fce326a4b9c65b061219c485c49398b6224e24add0570bed1fd606987f4841b08343f9495183f207c40fb88f5196d252e47a88f092731f0c1b58c969213026401749058d82071c26885f691eb079c7f5879491e307cc0fd8cac91df0dc472247d797a633243eb8cc691d72dac2d88b7c89ab07dc16cc2b105b100d601a84d506ea4022364c65b0bee41ac6da857280af40c41d68c9317862ddc6368c9b189a31541b78355016a0acc15f80570d9123a6023804315f5239e45d8c7303ea311a470ccb303ea34a245dc1f303f63142430c04510c1227602781ff010122464488bcd056a2f9a44dc3c9191a0de41b59031192d043e08782b1056631223c3c78716da0abc5b4489997de060459b489185620acc5e748878066386405a804316091f4e3e9902690f7317c613817d17c121ce612818317bd1cee269873a90d302d441d886180862be242dc043160520ee0199020816f1c7405b41ef96d6314c63381ef1075215e1c786490fe61a4a42ac81d12ad214e012884d8052059a290c139026e04bc5df4015802a059a28dc5250a42146c4ae474f83da314a359c6c70d66018a3a3c7470e9d210e1909018907b06640ce90dc819b033406480d115c1033656680cd18bd201e4038b1701822b3241dcc5f18ce2ef41bc80b490672d4c2548b58905b06045984827827a04c45af46f1822a1bc240fcc2317ee2cb240ec5171295204681b81748fb31f6457848078192030c55e419b832e066c04047f98a860cc216cc1391f3a0b623fbc22b1cd609e23fac0c516351fce2a28f5901011fc61b58d6c86fb01441be80808fdf010c58047ed818a032c55d47e786de02d23f2c18118291f860c08b648fbb060456447d983022d8a219c1811811022609b8111086602221a9c13706a51f5e1ba80b4824f16bc1f341218242049a3eac44102551f4e191830b0d251f460198d1f19c604e402390208f872df405a8bca8f7f17fc6ce47ab82fa284221cc3810872052423b479f8f3e28b455384a915691e7e18c8a8a8f3b196c32e849a8f33011c0218b148f2b1e543cc81f903d6335a3ccc795199e07bc675479583da07ec0fb8cd48f1f0ac415a8cb084c7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4a242c0cf01862cc221dcb95175e16c45d6442785de0c3a208cba517360abc5c341bf837e13fa206cdeb0b6d10262bb85790d590d561aa8c9e80df06cc0374407863632821fdc82d18c90ebe1d7880687c70a5414980148437086c632427d87160ed2086c27d02190f56677874684fb09f45c782af16fd0efe894810e875f033c3f6426f8b1a0942079c0f304dd0dce61a8b41030630020e9c25b03a50dc61048ea8848309043728373163901ce0398d0086ab31040be8c12856703ac21342799f4209e214ec4e50e72101a13ec10d056a0ac4652426d808a0dc2120c6e51771086e5f2817d1855037e14e8951194a07d467540a782aa0b7a04dc07f1f0501ce0398b44811f07fc374403f8ac23b5a01dc55b211900de41383548033085c795400b834e071a004c009063e0024005816f081e12fc2d781990671002e0538465001212fc0a985af0632002c3e2809b1f75002e00484bf014e118c0a984650632099400585af03320f9c33d87c500ae3552005c00902a612fc053846508c60c8410d800b1fc20c6433d8199003205e47a28795036609942d783e7017e189432d87c5038e1b041f183fb005a3da41af80370076341406987d1175500ee1fd84090c1e0b3459b8d21075e0efc49640198b5e118c1f3862508ca0fd40a9865b02d61f141da840d1209002e053800902a612fc00c846508c60c64228821b04ca00fc0bc8f450cf60c842d7803b0b56037c04783330f8a002c13684110876183c68283d50d5a34dc11b8cc4807705e47a287c5001600ea01fc5af03320c641f3867b064205ac73a803f1d961a5c0f28211010209043e283b507c60ccc30783d510b100fe73a85af07ce00fa132c4850dfd00fe848820d0c4a0d7c8218673007e3e4413d403f8f8a0f8c1fd8265007e00ee46d83cf0075099665e8b3f15ce2e9c68b86b304c9005682c80148437002425f80a70642086c2d7846303320f9c05f816b0496382c1da86250cb610347b4810320ad029e33f80a684f33e240ee42038b5609e2086cca719ce0acc5c840a7801212fc13e8f7300fe3a841908319014e04342d580b903df00940499004821b002425f827d0176029a005c05700163312053c009097e0c641908f73070e33c42778019014e04160b783b4814f3dcc7508387070201fc0358cf10b5e07bc36e81c9021a078c3fa83b5036205ac053844d020a139420341ef8c0e080c0f744ef8cfe0024678884285cf056c173448588622b7221dc957079e2362208c8c9079e232a204c903079e23fa120c803079e200200cc241001212fc18c8f25087619e42b3855b08c6054c2d78409081a006201dc85511aa00ec45444098cf2159432d8fe4880f00bc226833087f7215428e851712550f8e4ab83cf12650ec6677817486d31924131400980123bcc4088008807f015c01f426d90aa0f3c46b851d11b106be2548d46807f002c01f8cb680af3ca44b4895e80330eec7be83b2801319fc00c800902aa015a004c683001206ba131c38f1c2d07be3038add01f2107433c83f50ab637346ce4009803200241d884110812045c338865b03de24141848a6f12b507be338865b099617dc1849056803319fc2d780190962098c0f7838b214e0f9a066c0cd04d9098e00c8677096206be2d78262806f06bc01b8d6906d2358a1e9c18116810ec6004817a86e301243f743558a422d740998b6c816b30940be8bde81370e3c2a3815100f602d200cc0090cfe026c00c86830b5e429c19cd0dd07690c6e3f28b5a81371a0c04d42f383ce078c3ca429d92a2252a066c0cf019909b606680d301962b4204dc5af0136098e0f78f9f064508360138fa283df00240a7c17b021f103c1da40df9d821e6431283548137026c004867f0b5e05ec207817701be0e3c2a380770e360ed206fc4090822037c26687751b5606b44b940df881e196c1848671081210443c383b507161b24894409b8d0600242d7867f0136006456e86070e0e13bc6e6855b1d91026e3418607001219fc04d870709de0e3c2b0830901be11dc0a7817a81bf181c26583f5097a1b3c0bd811702ee12140b3409b80120066207817a801319fc00c81550012015e10382de801319fc00c81551f3216bc00c81230cfe1a0c00480570cee0ec43fa831d0ce609dc813809b02da1d1a05ac3811c35026e17685af1eda1dd40aa810d1b120b7c03f81e708ee3f54218908103de03a4079809b021e1f6204dc855035e1f640c786a680333d1400c403786d6026a00cc01908ce04b403d807d001219dc3378057006e19cc341867f015a0c8c06f85af07ce02d2087c433021d06be28f85230a322572087cb0916a20c6c5a640b582da04342d7832301be0a7433d87f504fe3f840918547021e06bc2d78fe10246151c0b68b850fb20bcc36186d9032602d410684a91bda0fea106c8e103e607ec66640b585e61b0c36380b507a61f5c370820d11d902d644384a90169083615a82b31a2106be3f383e304c5043e7f0826d0b5e048c2a38c8d10c205b45c287f50cb6043c74f8c911b8616240d7820d11761494639420d8d4220ec3e186ab16e6147419c41af9906031c58c410f8b5e3f8409185471b620dc200ccf450cfe1a0c0048677006e0c8c02b867b003202b42d783b101be05b408686bd053a101c3e287f5113a08340f38205212210c474f8d8905da) (q (ReplayFast.packedGroup 6 0x1ad66988d110c5e34da235cc6f027204f45bc446988d611a404046ab808a010c57e469f92ae2394465801311a119663c78b83055e2e5a328c6c103521b82314c3771b9d11761bb845c8be70e0c40f45f187ee106209dc13b16c1014e2c680528bdb085c32b869e8bcf180c72945ad8a1e16b22eac5fb0cb114e62ff85391d2913662bb84d88b970fac3e245c18c3606da2dcc6010ca116b65b780571f091696466801311f1166645780131189161e855893281531634054406f8dee01ba2b0c5850692181c78a454f8a3a1c3a2a3c34f01a914de30d82a50f5914a61a485288a6b347460382bf19c107d62a381f5196e07c467540e781ce322222dc0331d7e116a298c23b07b113fe1c1903d0d8907d60fc81f4898300cc0188ac48967081c0e043ab80fa0eaa205c587043e400a0b9c5370a6a0202076c0ed02e50f8e2b085670b950f6606981f70f5101260248043169d0e965a38c390306301a052c0a51a1d0d7606580c5158108b661f84a71881083e0238043164d05ce158820e8223153c61c40e781ce25d45da40e782fa301a050c7e115e9017e02f80978be617842f885ed0bce1a1202fcd8500bd01b62268ecd005d017e088849f00be0be40ba817719de409c0f4405f8222058402f84eb1d61017e03680970222017c0b680a102c2197c27580e7076a102c349861f07c5039e04b811119de05b40b0815d093e02f42ad869301ce3fe41fd81730476075e56987dd158505ce43f86e71b7e2232073c60106860dfc1c68415053a3ec41898eca80db04442bf80e71d62169403640e78222017c0b6857f02c2057432f80bd03ae0ed47a88f77055215fc08c81730686102c07385cb0d1a0204298862883af025c088805f02c20bec0b689590afe05740ac868d12ae075c1dd83931166182433287c71bfa24dc7ec893e83af15fc32f833d074a00bc11686dc83632d1c60381811911028602f816d0222088c705856d219d017e04b81111f1a05ec0b0815d0cbe127c20b8e0d075a3ac481380ab06860cf4017822d1d963dfc1ae8e0900be02840eb8fb102ae1d9436281b080bf255c00386930b5e0c4c18b85b9006e3e4c27f83fb00be101c355862f06f2137c40c83d887c724dc4ac8929120622f425989528223127c1f18c7d022230cc260817487c70f8c04b83b0898333bc0be8bfc87c7044483743af97fa30cc0be8c7c8223025c1f1849f0fca0ec463e83af0c02044407a8cef1d462cf21f1c7e510a602b42c6817b01ea046427287391ea2209c1f1445f8ece117a1fcc5c106450ebe4ab83af12b10ec6471889705fe24621d7c6090d710eae03a83e6812f361404b42f1826a05045df42ef827a04c45f5409785de025c1d842ef812e05dc7a28097106607a20b9c119068613d204bc833012e382412784fd0b31025e42b817b19de20cc04b87d6814b34342538c64812f20cc42b87e5105a1cfc0bd884310b20c5c189824f012e0b84178830705de3cf41d7811909821a4c7b8862b0c020eac20a83f91f620e341ae80a502e608ec0e48be51a1a341c39d8d08814b029435a86f306050eae1d583a5081616b42b944c190b20f7c2df83e5074a32440f384c1094e3b1a04bc0f502b2214c0b384e5012e16fc3188f71038205cc44a888b1126223c1f583950baa120a42bc83310ad216655784a71459215e3f7824e90ab08dc426cb2317aa0604627484395a6129c576482d8fca20b441983170fad20b6056817b01ea382c4168d8a90671f9424b47398b1a00fc6c583bb044a088439c411182221062416c22502cd209e1c283ba8fcf0fdc050414d829a37e23e9c7e70fa612942538c8290230dbc6b2480782662f123f7c3ad0fdb05b420b463b84520c1c31d4331870a0dfc19847e78fa6353c2548c848fcb127c71647d39aae35442558c868c6717e431947c58b220ba4241424f849e1f123ccc7990fa51cfe39f8d468faf32246ac84a71ab9089e1138fa48fa7350463d84ab1a791f163e28c9e87cb0f941ef80808f331e6425384a91a751f46110802e8f8b35d42558d768f870fdc243c49f090d093e3e1824f19391f0e25384a91ae11db61ca876d21091e6663c84a518ed1cfe63e84a71a851a5e34b89188b7f16ec2df47218952357201ac001006a0e8c51d40e787ca039a38dcf4503760ed234bc69712b11bc6586825b183d1b962dd8f648dc3161478a46dd877216ec2b946c980020ccc05680588d8f0b8c6ca8f1c8377036c0dd45bf8b7e15ca361c853041a03ec48446b98cd21f1c6c9891911c60b8c44b46b3871e0e2c2e540c9819e032457146ab83f207dc69546a9928e42cc4a4427d870e09f2350c6090bf61e041668ee68d2f004c48146039c521aa22dbc16703d114862908c5c8b33327c609818116b115c64398b2a8adf150c82145658b5e3dc20f4c11503d21cfa0fac1f503f61e546e58ca48ab72cf463e40b7826e02da08ac159022915662bc8602801b07ac006442f8cba10ba2a3c1f711e106fe29d81be8837168420d40d58b320352299c6270ab1148e2b8853284232474288891a8357157c2b741a78356069c10840df91ea037a290cacf0472312a279cc0d182a13cc5ed44d99f7a136228fc051005e1134195841c8a37181c7d54519827a04c45f644c198e2323c5e484c1192913fe27f80d1019e342a27fcc6501a63262277c0d10186) (ReplayFast.packedGroup 6 0x19c43788790a2e1ffc16f8267059a202a133c04b009a1b020f7c6910d1e066c0f782d309620cdc133868b05b5099e028804d10ca099c41b42db866e10dc23c84a100a2013416d83f51d361d54199885f06c239e4428443780a2013441a848f07ea1d5441f43379eb2124c41742d389620144026883110ba099e1fa875483df07bc122c68b10ed07be0cd86831cca1a2c1fb887d1b1a059419b88128337118434184611eb2012c027804d0336208412281ef101a200417a87e303a22c9c3d68bda83df0134025805103d2206c7ac882100ce013c00f801d00d60b840b38437102a200408f81ef09e6303c25581c30c9211da122cf591042019c032804f009601a40358319064219fc3408275104a1fcc41188010fee1f8a0cdc461048a099c7ac80510096066c5a78b53079e1a04403834f10b9066e0258051009a066c0c082d284cf0144025804d107210dc415819b023e200a122c4611b0a0144025824504ce137c00490d500a20134333883084cf3614230824500a2013422884471069091625f804b00a201340cd8245079e00241338d66848b12fc7ac805100960914431886d069e43546b384a509bd12fe81f84bf1055199e3129042897f3d64424804b00a201340cd8395069e2d3c0c18fd90ee21e443cb850f097e2dbc42344bf9eb221243cb84d31f6e1bbc33e884a88c33614413804b00a20134414887d033603c42308835072a0144025804d1cde0fac3e38dfd090604540c184bf0ccd209e6c28e2d1089207e1a78862903316148294807906210dc420446188c21d3a3fbc517009e074467144238b26108a30cc3fd0cba188430c47bf8b0a1efa2fcc5fb0bf223b23f3c91f11ee0bfc450473f80be05a43f346618b3a02cc39f43d587aa05d2302cef302f107ae05985a11dca07ac13044039d763ce41c280ad1ee23fe420180528b1323e42c486050cc111c62388e728c0b181447c47f1991e2d2c0c08c0a8a03111c28083f521623a6a351c13d019e1a8a1e9cc8307a630023f0d0710faf05a420b401780f201f403f80168fa330240c18b488d633174595817f18491506358873c891330b45f4818316651056197844a88170db46d942fb8912127216bc38b0375088e125803b007e102a102c1e706f9066e16b8b06832f088c32f80ad05f6382c6ef82050fa206a47658197052a0c2418a849d02f60464779808104fa017c2808414832f088c6ef8e0b040a02b43eb8197033615043eec34307691f5e1118ddf1c1608140568f8d023215041da834309f51f4611180ad0ada3aca3e2c4fb0e711f066078d23057e339200bc125002d055e08c81568f5b060462b47ab8c4614323d4c95508a625b2316c2cf0eb510a6161862d08511e3e08f863488db11c423684f48ecf03ec840476582b60e5485b447d88fa0f0a3afcef302e91d4648b889505fe237a3a7c04d1cbd1cfe1e1874d1fcd1cee31085968e6b0d2474d471d81661cd2000ceb5000109060bb8175204e3bcc120471b8c4218041fa84d088df145c23746e78f921e02371cd9b02be3c4c364c2250fa11b0e4fd87ab145919461008f548c6b183c78c462987ea4152045c6170a8d0006000808a844f000411345bf800216fa2fbc0010e3517a600086c28243000409045e780021fda2f0c0010bd1051e0008146837700040dd44bd800212f22cbc0011fed162e0008bd68ad7000477e4099800202622aec0010ebd13e600086e284e7000413941038002040a26bc0011f2d0e9e00083a681ef000407b44d1800217da267c2191c8d07ae0f587c0899b16442cb896689970344314401b8bb6006a22dcb33164a0afc57f404180823d22144c90b12d507be08f8e09179102860508b7a83873b1c64e4131880e0fec2d88d52822323fc46d82cd126502fe0888c88812f167c2f3405b85421d4202cc5e50ca101063078634806b07bc743401b8c2e13e2002c5850b1500060028001066615ac2ae912d017d001600d80010666132c26684d1012e01a402780510dce001487d8a2f10a2405436481c2800b025c026800500361b9c028804f008201a402d80010666132c26684d102621bbc02c86c9051207040c780348263006c04b86e7009a012c4fe81811379025e00083332196135c08b80be80b7025c25d805a81cb019403583e681bf04e422d401b8ad60004199855d0776006c0b780be8037025c347801b00b603942e490dc8037132c268873b00020ccc05f80970e3a178432480df2196006c098800500021334267846507463c9c54f901300691cee36481c68e3b193404b470583ee1d3a377c957108e144c42446e780d601a486441318262286c09989e0826304c409e89e88dc307ec0f681f3194515ce22684188117022c2b940b5816a317236ec0e31b5d1b0644c8c7288672d242198c8a8d0b01f403f82de8be72ce45f8818318610bc61bc83770fe1055e233815685df0bc4177880718dd07560fb81f1195d026e04d80a6802f0fd48218017089100360f5825b001a07543778704887f2ba467f8239198110f621f843d0be516e631084650b7110561fa8685082a42bc223441d87ea10722ccc8c70b3222c20b9c17316dd1ae61fa844a8bc73364676825b1671149e22380510a4d14062ef85e3089113fe013835e81b7036c6d7446b89fe14040d240b7816e1c7423542f1827e0bc22b7c6270add))) (q (ReplayFast.packedGroup 6 0x9341f98375066a1cdc1cb81cd0345172e2e58c6a8a4719542f043898712054220fc52318d10b9e8548fc903b6150a10dc7570e1a3a5c7b0824683bb086c74183fa8253085c17385d7083d00ae094812b00f600ac01481dd0a0d0ba617490ba8bd302b40bb81790642045c0e94145828a1812034c02f00d21fe225fc90d12dd01ce03984be81c70e34071803a8bcf345433b8d108bc30a941f58d9f21760fac34c45d99f8a0f522e8c33d005d12fe25f88ac8b9b16ac38045cb966606045f445b7985e2cd40bf8c708b0716dc58f80c50b0631922dbcf450192160e18b8c888a17187c28544ef89de32640638b1e857b16bc74e4107820e0af22b9cc3b186a16c461244e39d06138a2b7cd85120d042609781088adb3a6c02f455f82d2017a084c045006604222aac3f509790eae7798ece84f716bc1d542738456179c139827a8a8f231c059893484a31bc4612422380ee194210fc21f04a2157c1114537997632cc15a8d128a5f07dc0f68cd28a53237c48082cd128d05160a28ef302f5148e63f8c788a431434677869106420c5c3408511893e06c2286c46708c6019200ec01d19110c06770830088eb03840bb443f8a42129c21f442f848a10ba02cc3f50c0e0d240918059097909161ce824508ea2fca283c50d2112141a16ac511018a0b52288cb2901962afa284cded0dc2347a281c6570a6d074e05681d2868f01fc1a342478bf6091a1cdc39b1f7d05261b68148896f12dc36e40f1809e03c227dc161005d13d60b2849c876715fc1d944f3928a247c368893089d7222447e82ff119910060a2840089cb03f47f644df972e2e3415f8b62868f181c1a3908b0e0d100617b82ab1d8506e632c81b884970494094840101fa12f2033c0ad049617bc832838500cd0ade05682b689b3103c223426984d21ee225fccdf180a0afc68d44bb871e1b121bfc37f0375043e0b7810e89271f645b8444f9de605bc3a3444987ea1124227846306bd11b62ce83c288d316442c1401b8e62047c1a7801a88c33a6c56386b8889b14442a344378a3a06d426c4399872a056c82f85d70b9a17442ec876e872f0e5c1cc8694881b33b433b8cf8880708bc0b08e0687cb180c17143e1815600ea1e8cd8511610e9e1e88e8086a33ed40bb43378b5e0baa199cd530e42322218ac7150da503260648c6501962b4a0a4c37706f635a2090c14902410c4626b8124802b005439f42eb802a100a169c01508d9065e00a8196856f00543e242a7802a1b8a14ec0150d91099e00a857282e700540b94249802a11a2122c0150a5101b600a806c80bf005402f41df802a0f920e9c0150e71066e00a85e8822b005414e40f1802a1782054c0150151001600a800481cb00542b64083802a1552040c0150a4501ae00a852e80d300542814067802a13ea032c01509e9014600a84ea809f0054272404d802a1132025c0151b8900be00a802e807700540404021874e093a00ecd590956354a00ac249003a00ec0328015108a38843478350803f1644206401d88f20394124804f003a007c407805d1009007e01d8015033a012c0268307010606c200ec03b002a067401082490cc6007c00e804b009a18ec25085b6809f01440728249009e172a028c065072a20a2027c015033a03c4025804d096a045201dc0e500ca00540ce824901e20f2441487e9214a39bc3e586fd0e9a019c436803b1e2e3b4c3ef884502ca41ba01dc06500ce21b403580f101ca20a41248e6f0f961d3437e83c900a2013c034881304323c5c76980b31dca1f7c42283c5050202b479c8267049600ec28483331eb9039603280211069020e01082490cc63884250406781e20f8400a40658d1600560ef804b009a008407282490cc6126c0cd806905c2019c0358065002a0e940f48311062a020c343862b009e056c41a8b1305d630845dd8c2b185e0a9c0e941df81ca020c34388448337066c04186871011066e01080830d0e20d4041868701e2077c4318249009a008407286630936047c0278bdb03a2301c041868703360c1c409419b81061a1c3f440838042020c6c288348107092404180e5107203c41e4806500d60f9c40d83951bb60b4c42440838106361443b40e58042092433187e48107092401086630fca020c229802100ce03c44a6806500d60f9c01082490cc603c402884971ad60b4c122408388a603c41e48d8501ca20a404182d310c5008615b83371b0a213c028804d086e111c228824901e20f24027801f003a008402590430ade17ac1a88eb10fd2066c2308bdb03022c9a230c4ad0efe3c2a21bc0f100ca01ac19b83e7066e1a2421b82490cc612740b2868d06a10cde19b80f0886f03c419b82490cc60d867d3849c866f12ec25a874e83bf0194028806b03bd0cce028804f1de9099e40f88288493099c12441df83be0f9a169c051009e170c85142678d061a040724245907e0d3c40b40e581ca03c20f7c3491c7615820cdc7e910c6074440440f183de066c12282d301e2099a16dc49d1f52127a133c84f0c56019c032806900d621b43498f590cee1fcc43182670a2e3552078c68101e1091612282d383de19ec078424590ee19fc1224267879e20a2122c0f103df07bc345869110d907be0f782670d1e091434585170c221f243ab87fd1d2e2022133c68f0d0601a40f784f103361a4403585450972) (q (ReplayFast.packedGroup 6 0x3d1456d800704fa308473a80751af509f612b8055220608ec0238cda84db37e478e896c83c7091424b41538642148424940f9833a03e424f83191a6a0ce418c8ba9033a078c7b98153033200ec0f3862b06320c7c16c8d1c83c703e40ce8473064a0e1c1c5838f06420f8c1d940f983c61a0407c41e3833a19fc7b940f981f205ac13e40f9863e0c6419c80091d420e041c7836700fe0c840bc80f90b563c940f140f9833a0c6419c83871b3603e424c867883c73adc179902703c609b422d857109be12240628540857f1e5c26d82ff0bc10a366748b9517ca33e4669852f05621452066c0cd17b5005600a8486848706540cc803a847f12c4856400587c2001211cc06b1b19081e1a48e1108e202ac0b941dd910a18d445241b987561aea085c28d021506ce318801309d5050634b8956821b06e434f406f80de1ca2068cbf10cee2ff2066c25b160d027604e82830dc102762d78141013a0344086831d019a409c23a40cd84661c0c2c486f91d9603343a285cb055e05f66258bd103022c82086c0d1013a050421182330996409c11c852b0646081c76581c081a3108c2d7819d0649027618c8317013903367798d7b02e902762118579062603347798589021a06cc37186e10dba08540a28e05013a090c3e540cd884616bc19284a3062605040688c59177a04cc0ee84b50962317c6308377019a409c07986e3023e0afc22e8c530ed22ecc7b78c44819b04cc02280cd159a00c411f8c451766314c3828dd081a3077418984230b5e0c9425a84b105de034443d8be103023a0c59640d1884616bc19284b101a22f8c0be818118523a0c59740d1884616bc19284a301a2117a0a0c423046616bc3fa87b1064a12d425884b906260c5c2518cf319ea339c0078c5b01a205040c986db1c821174210812b17ba047c37147f58b5e1fd2265c5af1a0641e43588c5d16560c9425a84b11de6382402184a319fa33fc5c984211f1e132a3facced0e060c843dc87dd98ea2ce4861817f1af630c23d8c31719f11be617f87da88471f7c37082830d06255c2bc84230f461be478b452b8fb60bfc2c444e98bca01b219ac52b09d10bc674788f31d1905261788335029235ca30ec2b51075166e10a89a30835006e3448eb70cf619f400d8d868a3f1a0c184861d0c4618942f585df1b123b2c17b822f02ba045403687b10a3e44a43fa42fd90423a0c17e44ed80ee0a3c81c44d189a23fa475484ec809f013c1dd44e98b4615f4303908709d22ecc72790a0803707442cd801a87bb06740568f8d0232045c15b83dd0fb9208e7e1819e877f43147c38e0705ee15a411782ab0a650ce60cc819d077e05bc207868d06710efe0b783be80c3018415882d908aa0d4a265c1370066132a410c2291d691f460ce81748eab0d6c3aa4573881e017a1b9c57106e616c43e88572897f361425f45299b0a14a22a3cd850a8d11a66c2846889d7361427544f39b0a13ca2fccd850bf11f9e6c287e68f5336143d447519b0a1d422c3cd850b0d207e6c2890c8223361408842899b0a0a22266cd8509991aa66c286a88b3336142cc45ad9b0a16b22d2cd850b49206e6c28f568d2f361434b43b19b0a0ec2108cd850421015e6c280568c63361431848179b0a397240acd851cc5204e6c28e6090233614438480f9b0a21d23fdcd850ff520366c2894e9017361443348099b0a2592403cd8511f920166c289009007361445c48019b0a23023ffcd8511551ff66c288b68ff3361448947f79b0a24923f9cd8511b51fa66c289628fc7361445147df9b0a24ca3edcd8512411f666c289548f8b361449f47979b0a24523c0cd8511a51dfe6c289468edf361448b474f9b0a250a39fcd8511ed1cee6c289028e73361447147379b0a254a398cd8512b11c866c288ae8e0f361447f47019b0a2442378cd8512311bbe6c289368dc7361448746e19b0a231236ecd8512e11b266c289288d8b361445e46c19b0a24ba357cd8511691a666c288c68d2b361449e46939b0a248a345cd8512d51a266c2893a8d0f36144b0467d9b0a24c233dcd851185199e6c289348ccb36144b746599b0a229a32bcd850fb519466c2891e8c873614493463b9b0a2522302cd851289180e6c2886a8be3361446645ef9b0a23ea2f0cd8511b9162e6c288de8b03361444145379b0a2202278cd851129136e6c2889289773614447443f9b0a225a208cd8511150fce6c2889e86eb361445042dd9b0a2502156cd85117d0a7e6c2892c833f361448d40cb8196392207bc2ab005d003632e82dd0c86162c1ba868f0cfe0c7418f83130c72193432582c7093e1cec1fe829f1f5e1b3c2f880f7049a0ab47f68461033e13c45fd90a91b36379405e816d072e36148349079087e430c15386310f021f2438a86b7001a2d0c2538b18872f36141d890c286eb197418f864d0d1e19fc31c82dd0c86162c79d805e827704ec5fc812f174504ee09a813a866b0de41bd881084033f1405f41218402029a060c16d03d1027e21a8120810b021406086af013d0ca60a984ba85d714dc20842a79b0a222211cc239054e2b7c11b8ad6854f08fc11d8ca8847332e4676823915c909ce2d58272849b03dc82b84d0839b0a9c056858105d506de1e7814c8347167c10a81b50af6131432982a10c2a19943e587c90f9e39343be8715036e136c3878d8f0652) (ReplayFast.packedGroup 6 0x17400d867d020202dc7a28351012205da080c03d00ca017486e80ab06a2008c0e987e6816f0ccc21a843107a641a42548bc680e302fc0328321063e063402e8605007a19440ad80b712da1f64301867d107a13cc33d8eb700e219147a28c25186a30b456583cb05a214c205fc05d0c0a00f4328815b016e25b403287d91016180c19280bf031a0c8418f84f30cf604347718100821b30c4698840d0bce05ac322845708aa07dc1ae8e80817f01943ec80bf1a6231d42538d32817f01743028065016e0c9433e839512da00f432887d91016180c05f845708aa0404119810d0cf6086427980b30b4212ac23e81ea821b0e841458f45043d040601e87e6817f02dc02e8605007a19440ad8c37017e171c038c0710fcd02fe33e84e30cf502de33f866500d300f4328805d0c0a006c39584650c020d5c74d87e7022e04641a182b6807b006c05b83091d6e3b2c33e803d05f2381c1df867b03ca208438e8d86807b006c05b8309032e0dd4765808102c20574017873f0cbe019419e8561007a01a42fb8687038e361c0da80bf0c0225b438484c8817f0454017833d00da10742328439086205a442640b78cbe019402e801b1d6e02dc18382f91d623b2c0ae81610bca17d4017833d007a0e6c036841d0bee1274232843902d206c205bc6650cf6167c6d087c90eae0174302865f00361cfc0cb8375016e068c15486870e362dbc3b9896c816f1cfc02e860506ea068c2b0868680cb1a0c332868f12da207c75b86830cca1a3c13687c90eae1c544b6801b00ca19ec14e8e7f05f23b2c39f85e50bd617d408081610c6a1754017811b08a21052032c73f0d061994347826d0f921d5c38a87cb0e9a25b402e860500360b341508e9700b61adc2878d8703961bb41a58eff0cf90176032815900ba199433e859d1d6e36843e38d93016e194435f84e106ea3b8c33d40b782ca019600d8065091e01746eb40659cf6006a02ed03500373adc02e86650d061f6400d865100ca19fc4b6401b80ba199434187d90d12006c33f896d0f521cfc2ea87b31c421d643c286048037006c02e86650d12047c2d3867b0a3e1a0c33e802b016602dc5838027817a1a940138506816f19dc24c8aff1d063af202ec1430d12198c08f861b1016180c39f82a100ba361c26686110f921f1c38a875d1b260b0c70e869d05960b240e7867b021a0fdc34787d91c42194405b801502b2114484d86470ba610ac10e819107da0fbc1a687ae80bb1a240a1873f0cc6186c02e867b0cd202fc3e383eb1b26181434787d91f5e02dc3288159099d01760a186890e7e16a402e815717f614b428786870dce1d04387855d06e9055e39f82a10396387438a86e682871a244b6873f0f1e1c543e4826c821b1cfc344860507d602fc02e867a817f0a84329811f0c3619a43e487150eba170434e842d0d0e1b346c3405d8d12181402e86510cc6047c1838edf0942301a05bc4a30f85019675b82a505c21a242298065097e181405b81591b3502de152811f0c3602dc21580bf0cf6086439280b30cf902fe1a585ab017e0dd435f87270e2a3b7433e81cb069e1eac6c340bf823e0e8422180af0396062c18a8edc816f047c3ad87631b261b5c38c87bd21361afc0c58edd0cf6084c1ba80af03960a2c101406587d61e140ad862c8097147c3c6403d87ea0d641cd4037a04e05da00ec317006e143401e804b0d22019405b8f2d05ee007205bc0370d2200f4340836080cb012c3468685062e1a442e283211fb6012c01e80370d0214341488177204e02fc220839107520bea025c03d06420194025814302e9012e0328299053602dc025803d062e0a44190828502e102de01b832102ad007618b83210d1a1a147ed80370d02143400e8140807b0a4414d8e93063a00f43488317006e14341908fdb016e05943e9831706423f6c14b83b105e6110486140b7862e17142de832107f23f6c01e8691006e1a0428682970522043424e84ef03f63b2c0ae81610e8a00bc2a18ffd06b2083c0328119016d07ee1d883050ab504363488681093a0c5c1908fdb006e1434127403d8d02172419080370a1a1a4418b803d0fa60c5c34680370a1a171407a8691023201941c8833b02823b2c27d403d83f600dc286831706420b4c35c849d0fa60a5c01b850d1d9e181c6f084170d1a0a6414d831702ca0d0c01e810c85a700dc2868f7883f700dc28683f502a7111c22285df075502de05b8d591a6a3474644850900c22ea2053c5ef0b4a1e0201bc31705321a3416c868105a60a5c148829b0642029c7688fdb0b8a054c7658faf0aa21d143c4849b0a420bb4277803701420f4c2e584070ab60de417741538d1a1a040a08291053602ec76883210d1a0a640538521006e0c5c2e28fdb0d020a5c3a383d30b96054c21990c302b20ac41bc81fb04fa18c40d984eb119e1fac31f819110750c161d880bf150a066a179c01d076234d2177c2b11076239c0fd831a85b30c84340869100bd0a7618384be84fb14ac3f142718ab607fe7c982b1014101861588061107506b60ff80fb0bd606b43c486e90faa3aaa12dcbd904b62bfa135c3311ff109a618f8d1c80ab0a7413740478b5e0c92001c0470d4a011c138825704d23d1400180551a062bac1828d3483b32b1c0ec837c808f011c00380bd0176008c7e84047808e3384023826b19a6)))) (q (q (ReplayFast.packedGroup 6 0x12ea032c15b0b2a086426787290ed6034414f85770e46420c28e85b300ca12ea065c7f7010e1c1c04ac15b07d618341528523023e0b3c389875b0851024e1e785930e9a1dac1e08ea70a91021e049877f00961f6c3ef868312ae3b8c04340938fbe1dfc02587db0fc6164c1ca827d02b604a2043c6e1013a203c4088da3009e1fa2018c0950e86024c10f400381ce067419083a5151600c46ac8d3505ae340c073831f1a3a07dc61c83a50006035c6a9810f01a62ea406f80ed06f214d41948d5e806303bc603813501ce0c846818c39151606540ce83a506fe35341b680e300623d145754031874a000c0188087019608ec69a40e383ce07e40718d5e81df301c09a80e70642340c1d280031aa60ddc077816f15d634d411d83d904d103be07383211a06034c2288c39180e03bc1d28003032a035c6ae8ba904ce412420b82051a9904be09b812f178109be67f85b11ab5025604a874284db02dc250426b8d8a02cc364424983961d3c28781c684430c4c135420186263e5206cc1330a3231c204fc2210402036404f84350f39036610087470f72036433f849f051e0922110c22108ca4112110c0091cee119428841cd8ece05d20dec1cd0cfe06f20e6c0ad064209bc2f48221044a01a20dec3dd0c0202b40bd8119022e0adc23983430ad904f61ee81cc80cb0e4c817404f815a163403281230692045c0de804e827317ec3c040c19de60302099c13d026604e45e48ef316f509ae59a82b115e906ee1c681ba84cf03ac21284a50815027604e87e284cb1cb439d42638cb20a0c34c425b86b601aa0e9cebb1e720e1406e81d284a312d424e42078c76196433386990a8e15e4141859a8107100c76582070556020a103c585073e3b2c17b815d0105012e2d7804a80fb16bc03e401b840e006a00ec01d0035093e19a801a849b16bc1c4424b8b5e12da0b9c1730035036e2d780da848b16bc2d6422f8b5e11aa113c2270035088e819801a843f16fc00d41df83be006a10ec6e50035083e359801a841716bc86e42038b5e0da20fdc5af0e0507ae2d786bc83cb1cbc00d41a58b5e06920e7cf0f0035071e727801a837316bc20941b589f2006a0d9c4e7003506b62d7874a835716bc2a241a38d1a006a0c1c5c3003505862dd801a82af168c00d41518afe006a0a5c57d0035051e340801a826316bc29e40f18d22006a055c3df0035023e30081b880eb1a04025406d8bf61ffa034c60102d20d5c07c826680bb1274293404d8ffe14dc2b0870f0559012e7d7801b009a01d4025806d0cfe0c2434184990dc201a435788010ffe1c8428b8e970f761dac172805d055901b634186c480970c2476584030a3e19e4025856902ba36242f2800900d901d618484030cfe03dc03a407d89ba0e2203ad06106120aac2f28ecb1f0e08a417a85ab0cfe02ac13f807504961f540d6807d01e101d683085ab04520c2413f80ab011e100c03a8f8702ca0aac2f28ecb05ea19fc3418499016e150c1328ea101e303c40a840f7891602e203ac2a901ed013602680750612100c7658321003600240ba841702ba1742026c117003600241848ecb009a0bdc70385e5045e01b2026c131022e006c0048faf1de60c2476582570d0605840a3816d005e013403a83090d06147c24c86b908c20cb42f2826b1f223622098c1170036002403a8ef306123b2c190867f0d06095c28f867915ba08043dc85690ace05846c4802f009a179438f826b065e0d041c4824f12ae20742034075861204c412b81990aa21004765801b0d06052c03a82791d3201fc1f3837280eb006c03a82830262052c1848257033215442008e0b054e0c7c128845b0306096a0a5c3091d9605a40ae8161005e0cf40048416828f0594034849882630c2409881470a3e19e42b482f10645051e098865f0646051c2f28e8f05ed04c60a5874700ea1a0c33f816102ca05747658323026219cc12b801b093214cc34290a70f260f9c1e985b1086504c656e867f00360c8c34290a70f260f9c098414b8cfe095c245855080eb0c2403a40b582fe2cc203ac14b00ea41e43588e8f064501d60a5825700ea3a0c05a407585fa02ec2f280750495052e12b814b01ae15420a5c6830a3e006c0ab8009080215c40b0815d02d23b2c7068417009a00bc6c4832b0ad2052c33c415782ca424476f857082870f3c1e1410d82d215ca080c2e103650396105822281a3181c39a40bf8cb609ca05bc3ff0ea902ae18685cc81530914257404980060122038c43d1ef501a67658a5b077e0d6c0ae84fa80cb048c0de80a90a35017632f83f516de048c303873501ca119413183711df100f630384650e69006e00d803d00ba0fd4303812316de0d2439a8209071e1074232846704c600ec31380ab0356093202ec687007a194403287d900ba1814405860300d21994038867b1b4619f2038c30b00e101a605b867b00e2198c14e806912d902de038803d0cc6095c1874071807a01943ec805d0036202c30180bf00e2040469a80b70cfa20f421a8431063e063419080d10bce13cc6968d2f19da07dc099836b074d040601e865100ba18143958664816f02fc03880b700ba181401e865102b63d14618809106a102de00d8d35086a430a038c0bf00ca01c4080810d1f3e006c03287d9016e19f2086c10100e239dc7e2410180e202fc01e80650fb2) (q (ReplayFast.packedGroup 6 0x10fa040cdef0f2d01f63fc87970de224741e78617089a208c04540058a72048c5b78349041211c400240798dba1a543498701012a02a431d40778b52024a03ac7010dba1e3c2f740739db21ab2038c151077101963fc80650c8501a60c1838d0579018618981b080bb0c1c013404da06a0fdc716814707920e7475d8d8d009a05ac1dc83b5064201741e790310c8a05a44d78009063e19dc33f8fef00fa09bc25280731fc20bac3f9405d828e0f2475d804d1b1a05ac1da903110320e741dc8169135e002433f804b00fa255c37f881d076234e45d38d451a92099c5ff404d9b1a382471686771b1a0f2475d81470012012c02687d3072d013633b867f02c603da024d027018100be0168027062e0c1c189802f204e013402e8b7b01422e5457a817f16ce40dc6bd8e090b0201ec11b8049171101760138313005e01341839027005a0c5c02e83fb18ca02d42428c2b206e02941a9405d805a05d4013802d062600bc1839027009a017409982e100c201a42c08237109a2ecc038818105662c9a038c0cd0ffd01a65e48b1f056603ac3d683011fc22152030c02f02b2009c0168313060e409c026805d03ee04cc03a811b206e35ec704807b00c2160c0c28c9d163e1b4c36b8db709aa010c38a87cf0c5620ec78e81dd08aa1a64472828301e101860fb802d0266033c2c0823700c2012466540618ff6018202ec5b718e227b481b80cf1a4e34942538352809b009c1839027005a07fc110805d05620ad42db804d196901760168027060e409c0ff8b7b173a05fc1578b671712013681b8d7b1c1201ec024c0d1039100be0bd802d8632009e016802700e2100c7658068805b009c00c807100ea00b420181651d960c8c0cb86391d1e192c326804d00ba12646448d351a06330c6038d591abe033c0f8837b0abe2ea415a8108805b01dc00c8ecb00e201d40cb874502ca12740d88d3519122d1c6618d7b1d1e3bcc81b8043018604b468e8ba91ab207cc0304027803201d401380470039009e03885c7004e0064038807506463a3c02440279d96100c038815d005e05ac0138ecb01020cf41114027803201d4023401980e201d400c8079080605940ae819d01e23b2c017802706461a3c25a84b11d1e00b42458e92805b0f4c83c85b1086609b40418130804f065c038807901c23b2c201815d005e03c40ce801903d6009c016804d0d1e0c7425885cb01761d8405b8589035a18bc219402d80e20594016801880f300647588403096201e205dc17d21860abc2e540799d960aac274401980e2067400c81b1206e130c3f78144803301c4741801900ef39dc038c07100f201dc17c819d006d01e60388ef30fa101de03883a509721d1a038c07108020be42018f43074a01d416d407185f205dc0ba9027089d013625987450645012627a81b0805b01d425040279d1e35ec0fd832280331a3c76582f9045206741918019214e39d200cc01906450096842876d0f8e176c786401981ca0a1a00bc5a702b6164c1ca8087009620542048019042e005c24187712106024c40640198812169c21f85810d5a024c28e864f054d005e2ed85d702b60c9c00c872905fe3cdc2f84001800201940ad8395010e00b40128017009600241858049004e015c61d40278b560fd4312865b0c0e1e1c25e80270d722b1c1af807f09a1009e36784d709ca009a024c5ab07ea1894025865b0262181c03884bd0d721b3c27280fd004f36d429f4025805a0004341806502b60e54043802702b6164c1ca8025016620043ff84c7054617a429b857905fe0062012c15b0092009405e8255161901262c9839500921d241e1814307921b142f481ef08120e62024cdfd1b261e0c3b285e9048a0132016c001009601940ad8395010e08344298077002e01240168431158e00bc08b841680ef012c429820d000201940ad8395010e005c024830b08621104563835f00f20e0c73a834700ae1f5c21940498096214c106808700ca0e540ad8001002e18942c988150cb601242d5830b00121ae4756819b0742158c2ba8fef04fe0a040e584e50aaa181c02b8817203e1e9c3d28de70f3613dc10b83f280931894016802f01f6002435c402d8d0600b432d8673013100b62c983950aea0e643628801079e145c2d987a30b1a17b429b402b871a06aa00bc62500963b04013820d089203ec00b90370c51005e312801706bd009e1fa86830c4a0024222834b004e2c4c05d80bd00f213fa013c0b304d620041e785170c160352000c15b010e012c00486830932000401383651ef60d8c016820d18860d1c02b40278c46169c56e8ec106260c64015802703d23e4c0e1820d0c5e422420340018d06126402580010c46169c56e85051df63b0418c8e990d4a00ac42981e8800301940ad86830932021c32d804900ee032c1cc80b3187215d45898675000101de0ad830b1871012634184990012012c069830b1d82382402481691ef101264298049036239dc7a28e751d4613f40648077034a429c07481170292078430987950e7a10ea069c08700ca1a0c24c80090096196c0658e8307321b440598575031a2d5c5a386750ce208042b5819b0c5e181c098840681971ff4237880080cb002404380cb009620543f980650d5e1fcc2fd87070222183c06987130f6a437c74b902d0396143c3ba86c081a7056c6c986bf1dc6) (ReplayFast.packedGroup 6 0xf943b7401f80ba3ebc0cb809d1fe61f2c37e801f100613c4011cf170c85007e0cb805d013a008400c831705c23fcc3e487570e2a1f2c3b586fd0c12128c01d848d0eee1dec3bc8e410de61d4c011801f0ffe1c8403685d50f1e0a840208e96803f3c5c00f40238eae0a9c2c083031db217ec011401f8af20a0c7e68559003e031c828403b9fe61f1c6fe87c90eae18240ce824102b211fc24090bf07d2173c2a582bb0d5e00ec15380730b0100ee7f987c90eae1f2c3b586fd0dee18242c8819d094616d41418559003e318c12f8525021500a6056819707ba00a403f807b03ce0a4c365806703fa0adc0568d8b044a40647718233022e05ec0bc813d037a3d0c07d8083004202d41468aeb010a2d1a014c0ad00aa00a4029803b02f603d40bb403b8b1a02b40cc8321007600fc1a283ba80a7065405d402980aa00a40568053038a0c8403380bb822605ea02ac3dd032e02b402a832102f605dc02781d30232019c42981c480ab1634056803f00aa43040294079845a3072000c00100f101d600080748173000413140b78002081a05ac00104a102a600081e2814f000405340a580020402051c00107e10286000854681330004234409780020a2204ac0010d51024e00085988123000440d405f8002017a046c001084d022e000863081130004409408780022022041c001061d01a6000849c80cb0004380406380021b7202cc0010d31015e0008694809b0004349404b80021a2a023c0010ccd00de0008658802f000431d400f800217ba004c001002e1bc402e86c50e761cc400780091c0a1f2c3e48e4d0f221c5401b8957032e396421f87370e721c3c0ab82a1059a1e3c28786b71f661bba01bc1a3001f005c378800f032e10fa007c001001d00ce000800700bd005e00087310e76004c4ab82e1034616440de8016802b000400a402b8002127a011c2a1059a183c3868715048e0ae416181a1058100860008046802b0fdc045801480130024406400f8e621cec30a802080130004398873b0c2a00242c8800f087e005c010c05d1bd21b143e58283042a1bf4135825c802f000439886f10762020a007c1971dc6000437887310e7618540048de90f8e364c39c82a10d8a3c243e280010d8a1ce437882a30e62025c19b83b08013000400481a300ba0502004c0010346255c34b8197087e000439886c50e761b246ea824f0e6d00060a380090002005c18586770042012c716800e8043156c74183ae801f3bcc0e640098d0619fc0048001002e00dc0108957001e008c015817f1a6230c409f81930db21b6c71f8e41006634bc3f7806315c900ce02683770932108422c402b8002005c63a4023818e030c0628c770046316a007c00f002e2ce2011c31d1ff6107a010c0090002005c3cc867f006e005c00080090d06003c01090c30882159406880230f4201a437f40238056015c69b4021a1860f543cc827b1e35003e007867f0b8d003e7e2800180b219dc00b8059033a00040048499009a34bc0cc819d024e0e141ce87e0800319fc02c819d0096196c24a8087001e008c21a8065004203442c985f9006600042c584f1086e0b72019c43f0e7210dc4064023801e0164337801703320674697820b04961ae2007c059092a008c00b831f0642012c00480330d5634c41bb808904ae0e8413a8fef1fc202fc2f981690276003a044c67f0012016433780330d721084011801701a234c41bb86ab063e0c8404485e3045e372c2f981f502d605a469982d5098204ec2528dce8113067469984a50d8900ce33f8059092a021c220800900b219bc00b867f063e065432d83110c0e1ad41e4824d020a105a011c19520da008c0928089006601643378195033a005c0468d2f0aca163c06d844a811b00cc19080590ce63c8c836822b04ee3d140cc866f032a0f2400486b903b20ed2044c3f50067066402c80170642067424c804d1a5e159406d803280b30c6401bc0171a6900d618c83a48067124432d8f23017216ac0dd86ff0069005e00b803309220cda019c0170096196c010c3dd015a16340108321052a06e42f4809906a10086056804f00a6159480c401780960224010804b006619fc010804b04fa000623c804b094618940328593079e00dc0008059002d00de025813908221e0421b8059033d00ce81a8750804300dc02582bf011a19fc13e8453006633bc20287670041023602580898d060ec2019c04b057e002401984eb023e1bd2019c04b057e00240194037809606741d882bf001219fc18c827d08a63c94019cee909d50086025868307621764004804b0cb619dc1858675006e07a40958cef0dd600840b8400f82d605a40b382d5098203a400781d50d4e2e0474240078012022c00384b10935001e07c8ed101260c4c18b80d9000e29ec5428a6b145a27ec36181f7030226ec7a28e8309fa265412b879f0476028a003c0f901260c4c04580091da2036418b8451012202340238ddd029e03cc2518f9307f607a40b682710142001c044823f079a1fca003c03303ee001c35181091791023607c8f9307f607dc2ad81e90d1e18dc32086490206101c04a808d02da059c0cb802e812b156c1fd81e9000e03240eb817b047604347c087f081233d140bb8f451d06024402e835081273b4404580f9004e039c0d880911e8a0d42045c0090fca12c4716408384ca))) (q (q (ReplayFast.packedGroup 6 0x1a6c3e38dfd0f921c543e5874d011200741ca859d00d20054014801702b2009424185d70bb600640c381850c7a02bc058811b023a14042288463095a0f241e5801b18ca01847c981f71d0231f40088656803700140d1831902d600b41218f911eee13b404940198b3a1854004818d0322063c254846d078206041a582c3058a0b1c0e581ed074600643e08c0b075a13640bd4019a06e03ec7798dd91d9d005e00280690346002400387cb0e9a00640c684a9094e005c2368c3f015e119c0ba8e9103d1006600283f500d216740d18009000e1f3436a869b0f961d3400c80af003612b41e084510696054a00dc06900120f24252801b00d20c6401a86df01fe356200dc75f03d100661e183c703120f241a5811b00060c640bb8f4504a5005e254817f08d9005600281a3000e1f1c6fe90bf02b201a405183190ebe0d52009c0050346001c3e58089100a1c1c2ce83950052003c153856f098a15ec3db877d0e42085c02e8806801f00140074011846a08f43be400780023c7433587de8003001400381b3000a004c025801100ae018c00380011f5e005c1f5801b16de0024023850f08a61cca000c0110002001a009c00503ca001a008c005000e003e0a5860701a20d242338fdd02e6077c7cd40078052001a006c00501e1001e00281a3000e015c032800f0542021c01b857b098a018c166860f001a022c02e8059042a00440e582c10e2e011c1de8fa9002d0046002800f00ca018c166800d0116017402c82a107b6012c0ab860f006e3bc4287870f1c9a1eec319400d800a0194031860f001e0b34150803700720f5c385850f0a261c4402581c703960b02003c087000e00340328037001e018c01c870b0e221e3a003c007002e3ebc045400d800a068a003c00500ca186c00785fd0542131432a83eb0bba1c643c781a300c500160068005002e001c00a4005801a003c0098011001a001c02b83eb0caa00141198019009a017403280590172170410a86fb0142097200cc005001a001c02b83eb0bfa131400c850300c9006617f821705461c9c7814007801a00640268007002e056c0068019009a004c3008005037a11941fa8419001e041c01b4019801a001c00b80050aee131402e8059004e0c5c70580370172085420d8046800f00340098007002306f401b4007801a3ebc02680651d8a002402383cf01323e9c0b1815f02b200142bb86bf0e521bf43b5907d00b216cc00284d3001a143c1738090800b004c3478009000a0c8418b800d010e14e404f80dd0fa500160068087024600340088ee30026021c00f8ea9038200140068013010e00f40048021001a006402680870026001c21780a9002e214c0ad8078803f0034043801f002500860068087002614e4121801f8a762dba008c00d010e00640098539009a17fc02c801f048606fc29d803701160044007806f0f15007e0068019003e008405c808b21250086006804f010d007e19180830033003404380130bfe1a3c0168bf502460d245b782031d3600ca006c01f003200a4278800d0042001c2c8803b005a128c02f401f802a00360068fa9001a006400f819709e1007e006805d0032200c6fc87cb0dfa008a006c00d002600fc00f814d0a1e16e200fc03f003e004c31080211bf21f1c6c984a3003215342a585770af2010c02083370bfe1ab2021c4f10c863b8c330880280833e9c7d68596807f007c0108df90f8e364c00c83c9079e190c7d38ebb02b212ec35f8706803f00846fc87cb0dfa128c00c876f003e0f443fc8f17066e104200fc01f0af23b8c208401f802600643b7801f0c3200843fc81b70a1e3e9c82387bf067e06a4035401f804237e43e5876b033e15dc00f82110a921fe200fc0190ede004c01085a90ff206dc28790a920963e9c0ed825a802b008400984a300290036009801f001a00642c884f100760c4c013401f8042128c00c801f066e190a00fc0210946006400f83371009007e01083cf1bf21f2c3b5874d0dfa004c25180190b221854771801f0cda02cc12c854b04c20f140db8337039607441a5850f0a161d3a00fc0210946006419b88028033007c00c87f9003e37e43e38d93007e006479b8029097500fe4038e71005213aa010c03f0011007e0098021004e00b402e865f0026128c01984650e3602348668050803300fc00c847900d2004c232808e803300fc1ca8591005200cc01680190e560ba415f4019872a00fc00483cf0cc200cc016802907a2007c00c403f8d1e004a010c68f0011007e004805d00261fe420883950af201f430f8076803316443e580808027004c00c805d1dc600dc026806300ca003c04582e30e461c9c04386070b0a086a00cc02107ba004c00f801700b200840ce8037007e006418b8eef016d00fe2bc8013009a0e64023401f802601640108ec50142015c01480371f9a1bec38a8074802700a400987e3003e1f6c2c883e50b11009602280430315004e00983dd0041004e01f8013004a0a9a01fc021003e3fcc3e487570e2a1f2c3a686090f0204e4403878f059a437c74b8797205a072c2878ec5012e42a437680950b0e0d2c77f83d0804b007c7f987c90e2a1644012803f07ca1e5c3c78806807f007c05340258042007c7f986090b223b1401d803f0f02085c0ad80250fe500fe01087cb1c9a007c2c883e50a9e39e40cf403b8b16) (ReplayFast.packedGroup 4 0x34d415f808b0c7e13aa003c0050002068c04d831f00be00060088faf0022000400283fd1b1a0e74736822702c6057c11c8115067a10c43f6822280030014000818302c2001c00883fd003a363405581b502c608c4005831f034e090a005c005010600741918005000e003c0008161002206d400583fd1b1a020c32e8031034600747479079218605f413e80a5046e1042000c005000e000400883fd0346007400480831b1a0e7400780711d0605b40b580f306461f4c0aa8e8f05be3f5c09087dd09260bb40f3817d025e1872003c13d0021000600080111f5e0024003845500261a842fd801107fa36340ac8029002a16747f883cb1f9e1f1c3e6836f1b2638ac1e085571c8e201a00ac4bb0d8e1fe2003c005002600441fe81a30fb6001c3e38d9305c61f8c6c681cf02b2084c7234013800a00447d781a3014d004600080050346001c3e487150eae004c30a80110efe025402e88030b1614a402d90df04923a5a008c0050346004400a80690b0e009c18981111a4d00560088015000a068c034858700ba00b40ba804902ed00560028011002618540d180070f92022400a855308f61f7c1db87f2802b00140d180070f8e37f40ac84830bae00a40078005034612ec2c3829f00ba15ec6c086ae8023001400986150346002400387cd0daa)) (q (ReplayFast.packedGroup 2 0x2600280090002068c005800f005e022c13e84eb057e114c35080a6801f003c0048003063231f40d78d3e801f0014005800100060c4c18c81a302ea13f470482710ab600bc053400b80060c647c64007800200aa001c0010056009c0148005003a001c19180011e4a000c002801d000e0c8c000818d02b2) (ReplayFast.packedGroup 0 0x3400380030012001408c83190002068c00e815100be103c23b821d041d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24169 : (runProg 6 (evenMask 217) (s24169,get4 s24169 0) p24169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h47 h62 h64 h78 h90 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4328 u91 91) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z6238,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),(R Z7259 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z174 68),(R Z5071 u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z6546 u94 94),Z1182,Z1182⟩,⟨(R Z2319 u47 47),(R Z7454 u31 31),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5486 u62 62) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6910,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2649,(R (R Z7656 u31 31) u110 110),Z2649,Z2649⟩,Z3543⟩,⟨⟨(R u15 Z710 15),Z5982,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1853 68),(R Z7085 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2783 117),Z3762⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4536 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z6318,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2189,(R Z7329 u47 47),Z2189,Z2189⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5188 u62 62),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 Z1239 57),Z6654,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7486 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3351⟩,⟨⟨Z517,(R Z5584 u62 62),Z517,Z517⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6950 u31 31),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2679,Z7716,Z2679,Z2679⟩,Z3586⟩,⟨⟨(R u1 Z814 1),Z6050,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),(R (R Z7128 u31 31) u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2822 53),Z3823⟩⟩,⟨⟨⟨Z88,Z4636,Z88,Z88⟩,⟨Z1098,(R Z6386 u110 110),Z1098,Z1098⟩,⟨Z2233,(R (R Z7392 u47 47) u110 110),Z2233,Z2233⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z335 4),(R Z5305 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1363 u31 31),(R Z6722 u31 31),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u128 Z2500 128),(R Z7534 u31 31),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3412⟩,⟨⟨(R u4 Z566 4),(R Z5826 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1746 106),(R Z7003 u31 31),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2715,(R (R Z7759 u94 94) u110 110),Z2715,Z2715⟩,Z3641⟩,⟨⟨(R Z911 u90 90),Z6106,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1998 u47 47),(R Z7193 u31 31),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u128 Z2900 128),Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4702 u62 62),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1155 u31 31),Z6466,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2269 106),Z7429,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u68 Z373 68),(R Z5398 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,Z6823,Z1447,Z1447⟩,⟨Z2600,(R (R Z7602 u31 31) u47 47),Z2600,Z2600⟩,Z3486⟩,⟨⟨(R u78 Z633 78),(R Z5858 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1815,(R Z7043 u94 94),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7801,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩,⟨⟨(R Z967 u91 91),Z6174,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z2070 102),Z7232,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z2932 121),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4364 u62 62) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z6266,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2166 106),(R Z7263 u31 31),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z186 1),(R (R Z5100 u62 62) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),(R Z6578 u31 31),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2345 u110 110),(R (R Z7458 u31 31) u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R Z461 u14 14),(R Z5500 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1583 96),Z6915,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2662,(R Z7670 u47 47),Z2662,Z2662⟩,Z3550⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5998,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u68 Z1860 68),(R Z7092 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u102 Z2787 102) 117),Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4548 u62 62) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z6334 u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2212 u47 47),Z7338,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u102 Z264 102),(R Z5201 u90 90),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u121 Z1279 121),Z6666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2469,(R Z7503 u31 31),Z2469,Z2469⟩,Z3357⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5736 u62 62) u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u1 Z1677 1),(R Z6972 u94 94),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2691,(R Z7728 u110 110),Z2691,Z2691⟩,Z3594⟩,⟨⟨(R u65 Z845 65),(R Z6062 u94 94),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1957 102),(R (R Z7142 u31 31) u47 47),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u117 Z2845 117),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4656,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z6406,Z1118,Z1118⟩,⟨Z2238,(R Z7401 u94 94),Z2238,Z2238⟩,(R u128 Z3095 128)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5316 u90 90) u91 91) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1396,(R Z6761 u47 47),Z1396,Z1396⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7555,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u68 Z581 68),(R Z5837 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z7007 u31 31),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2722 53),(R (R Z7764 u94 94) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3682⟩,⟨⟨(R Z916 u90 90),Z6122,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z2030,(R Z7199 u47 47),Z2030,Z2030⟩,(R u128 Z2905 128),Z3883⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4714 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z6482 u47 47),Z1161,Z1161⟩,⟨Z2276,(R Z7434 u94 94),Z2276,Z2276⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨Z387,(R Z5404 u90 90),Z387,Z387⟩,⟨Z1472,(R Z6851 u31 31),Z1472,Z1472⟩,⟨Z2608,(R Z7640 u47 47),Z2608,Z2608⟩,Z3495⟩,⟨⟨(R u78 Z679 78),(R Z5866 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1822 4),Z7068,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7821,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩,⟨⟨(R u4 Z973 4),Z6190,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R Z7239 u31 31),Z2083,Z2083⟩,(R u121 Z2937 121),(R Z4248 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4414 u62 62),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1018,(R Z6284 u47 47),Z1018,Z1018⟩,⟨(R u106 Z2178 106),(R Z7284 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z212 65),Z5158,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),Z6606,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2430,Z7466,Z2430,Z2430⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5508 u62 62) u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1638 96),(R Z6928 u110 110),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2667,(R (R Z7688 u31 31) u94 94),Z2667,Z2667⟩,Z3572⟩,⟨⟨(R u15 Z767 15),(R Z6014 u110 110),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1865,(R Z7108 u94 94),Z1865,Z1865⟩,(R u53 Z2808 53),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4608,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z6350,Z1070,Z1070⟩,⟨Z2220,(R (R Z7353 u31 31) u94 94),Z2220,Z2220⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z290 15),(R Z5233 u62 62),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1300,Z6682,Z1300,Z1300⟩,⟨(R u128 Z2486 128),(R Z7513 u31 31),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3375⟩,⟨⟨(R u4 Z551 4),(R (R Z5748 u62 62) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,(R Z6979 u47 47),Z1706,Z1706⟩,⟨Z2699,(R (R Z7736 u31 31) u94 94),Z2699,Z2699⟩,Z3603⟩,⟨⟨Z859,Z6074,Z859,Z859⟩,⟨(R u102 Z1969 102),Z7176,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2878,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4676,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),Z6430,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z7409,Z2242,Z2242⟩,Z3102⟩,⟨⟨(R u4 Z352 4),(R Z5333 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1404,Z6787,Z1404,Z1404⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7568 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3462⟩,⟨⟨(R u68 Z589 68),Z5843,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1787,Z7020,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R (R Z7783 u31 31) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩,⟨⟨Z935,Z6138,Z935,Z935⟩,⟨Z2039,(R Z7206 u31 31),Z2039,Z2039⟩,(R u57 Z2920 57),(R Z3910 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4721 u62 62),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R Z6498 u31 31),Z1172,Z1172⟩,⟨(R u106 Z2281 106),(R Z7441 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u1 Z402 1),(R Z5409 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1487,(R Z6892 u31 31),Z1487,Z1487⟩,⟨Z2613,(R Z7645 u94 94),Z2613,Z2613⟩,Z3503⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5872 u62 62),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1831 4),(R Z7073 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7834 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩,⟨⟨(R u4 Z982 4),Z6206,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2100 57),(R (R Z7248 u31 31) u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2942 121),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4525 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z6302,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7298 u31 31),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z219 65),Z5179,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),Z6634,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7476 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3331⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5570 u62 62),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6937 u31 31),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2672,(R Z7699 u31 31),Z2672,Z2672⟩,Z3579⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6030,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1891 53),Z7123,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2818 53),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4624,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z6366 u31 31),Z1088,Z1088⟩,⟨Z2224,(R (R Z7367 u31 31) u47 47),Z2224,Z2224⟩,(R u128 Z3085 128)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5290 u62 62),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1311,(R Z6702 u47 47),Z1311,Z1311⟩,⟨(R u128 Z2490 128),(R (R Z7522 u31 31) u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3382⟩,⟨⟨(R u4 Z560 4),(R Z5805 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6992 u31 31) u94 94),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2706,(R Z7752 u94 94),Z2706,Z2706⟩,Z3633⟩,⟨⟨Z887,(R Z6090 u47 47),Z887,Z887⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7184 u110 110),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u128 Z2890 128),Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4688 u62 62),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1132,Z6450,Z1132,Z1132⟩,⟨(R Z2264 u42 42),Z7423,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z5370 u90 90) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),(R Z6803 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2582,(R (R Z7588 u31 31) u94 94),Z2582,Z2582⟩,Z3470⟩,⟨⟨Z599,(R Z5852 u62 62),Z599,Z599⟩,⟨Z1793,(R (R Z7031 u47 47) u110 110),Z1793,Z1793⟩,⟨(R u53 Z2736 53),(R (R Z7788 u31 31) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3716⟩,⟨⟨Z950,(R Z6154 u110 110),Z950,Z950⟩,⟨Z2055,(R Z7218 u31 31),Z2055,Z2055⟩,(R u57 Z2927 57),Z4178⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4728,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R Z6518 u110 110),Z1178,Z1178⟩,⟨Z2295,(R Z7448 u94 94),Z2295,Z2295⟩,Z3263⟩,⟨⟨(R u65 Z422 65),(R (R Z5415 u62 62) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u94 94),Z6902,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2639,(R (R Z7649 u47 47) u94 94),Z2639,Z2639⟩,Z3536⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5966,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u4 Z1837 4),Z7077,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R (R Z7849 u47 47) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3746⟩,⟨⟨(R u4 Z989 4),(R Z6222 u47 47),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7252 u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2948 57),(R (R Z4306 u62 62) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4344 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z6246,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2126 121),(R Z7260 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z175,(R (R Z5086 u62 62) u90 90),Z175,Z175⟩,⟨Z1186,(R (R Z6558 u47 47) u94 94),Z1186,Z1186⟩,⟨(R Z2321 u47 47),(R Z7455 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5492 u62 62) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6911,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2658,(R (R Z7657 u31 31) u47 47),Z2658,Z2658⟩,Z3546⟩,⟨⟨(R u15 Z716 15),Z5986,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1854 68),(R Z7086 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2784 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4540 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z6322,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2193,(R Z7333 u94 94),Z2193,Z2193⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z5190 u62 62),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u57 Z1242 57),(R Z6658 u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7499,Z2454,Z2454⟩,Z3352⟩,⟨⟨Z523,(R Z5586 u62 62),Z523,Z523⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6956 u47 47),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2683,(R Z7720 u47 47),Z2683,Z2683⟩,Z3589⟩,⟨⟨Z833,Z6053,Z833,Z833⟩,⟨(R u117 Z1917 117),(R Z7132 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2833 117),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4642 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R Z6390 u47 47),Z1099,Z1099⟩,⟨Z2234,(R Z7395 u47 47),Z2234,Z2234⟩,(R u128 Z3091 128)⟩,⟨⟨(R u4 Z339 4),(R Z5308 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1364 u31 31),(R Z6728 u47 47),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2502 u110 110),(R (R Z7536 u31 31) u47 47),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3413⟩,⟨⟨(R u68 Z574 68),(R Z5830 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z7004 u31 31),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2716,(R (R Z7760 u47 47) u94 94),Z2716,Z2716⟩,Z3642⟩,⟨⟨Z913,Z6110,Z913,Z913⟩,⟨(R Z2001 u47 47),Z7196,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u128 Z2902 128),Z3880⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4704 u62 62),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1156,Z6470,Z1156,Z1156⟩,⟨(R u106 Z2270 106),(R Z7430 u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3211⟩,⟨⟨(R u68 Z378 68),(R (R Z5401 u62 62) u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1469 u31 31),(R Z6826 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2601,(R Z7603 u31 31),Z2601,Z2601⟩,Z3489⟩,⟨⟨(R u78 Z634 78),(R Z5860 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1816 u103 103),(R Z7044 u31 31),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z7806,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3724⟩,⟨⟨(R Z968 u91 91),Z6178,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z2071 102),Z7233,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2933 121),(R Z4212 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4368 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z6270,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2171 106),(R Z7269 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z202 65),(R Z5113 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1210 96),(R (R Z6592 u31 31) u47 47),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2346 u110 110),(R Z7459 u31 31),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5501 u62 62) u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1588 96),Z6920,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2663,(R Z7675 u47 47),Z2663,Z2663⟩,Z3563⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z6002,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u68 Z1862 68),Z7093,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2788 117),Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z6338 u47 47),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2214 u47 47),(R Z7340 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3052⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5206 u62 62) u90 90),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u121 Z1280 121),(R Z6674 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2472,(R Z7509 u47 47),Z2472,Z2472⟩,Z3359⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5738 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z6973 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R Z7730 u47 47),Z2693,Z2693⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R Z6066 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1962 102),(R Z7143 u31 31),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u117 Z2847 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4660,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),(R Z6414 u31 31),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2239,(R Z7402 u31 31),Z2239,Z2239⟩,(R u128 Z3096 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z5320 u90 90) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1397,(R Z6770 u31 31),Z1397,Z1397⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7558 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨(R u68 Z583 68),Z5838,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1765,(R Z7013 u47 47),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z7770 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3683⟩,⟨⟨Z917,Z6126,Z917,Z917⟩,⟨Z2035,Z7200,Z2035,Z2035⟩,Z2908,Z3884⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4715 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,(R Z6484 u47 47),Z1163,Z1163⟩,⟨Z2278,(R Z7435 u31 31),Z2278,Z2278⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5405 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1473 u31 31),(R (R Z6853 u31 31) u47 47),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2609,Z7641,Z2609,Z2609⟩,Z3498⟩,⟨⟨(R u78 Z680 78),(R Z5868 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1825 4),Z7070,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7824 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3732⟩,⟨⟨(R u4 Z976 4),(R Z6194 u94 94),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2095 57),Z7243,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2938 121),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z6286,Z1023,Z1023⟩,⟨(R u106 Z2182 106),(R (R Z7287 u47 47) u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z213 65),(R Z5163 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),Z6610,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2433,Z7468,Z2433,Z2433⟩,(R u128 Z3311 128)⟩,⟨⟨(R u78 Z467 78),(R (R Z5540 u62 62) u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6929 u47 47),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2668,(R (R Z7693 u94 94) u110 110),Z2668,Z2668⟩,Z3574⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6018 u47 47),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1871,(R Z7109 u31 31),Z1871,Z1871⟩,(R u53 Z2809 53),Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4614 u62 62),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z6354,Z1076,Z1076⟩,⟨Z2221,(R (R Z7359 u47 47) u94 94),Z2221,Z2221⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z301 15),(R Z5261 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1302,(R (R Z6690 u47 47) u110 110),Z1302,Z1302⟩,⟨Z2487,(R Z7518 u110 110),Z2487,Z2487⟩,Z3376⟩,⟨⟨(R u4 Z554 4),(R (R Z5750 u62 62) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,(R Z6983 u31 31),Z1712,Z1712⟩,⟨Z2703,(R (R (R Z7737 u31 31) u94 94) u110 110),Z2703,Z2703⟩,Z3613⟩,⟨⟨Z864,Z6078,Z864,Z864⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z7178 u94 94),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R Z2880 u64 64),Z3858⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4679,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1127 u94 94),(R Z6434 u110 110),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z7411,Z2248,Z2248⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5338 u62 62) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),(R Z6790 u47 47),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2560,(R Z7575 u47 47),Z2560,Z2560⟩,Z3463⟩,⟨⟨(R u68 Z590 68),(R Z5845 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1788,(R Z7024 u47 47),Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R (R Z7784 u31 31) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩,⟨⟨Z938,Z6142,Z938,Z938⟩,⟨Z2047,Z7209,Z2047,Z2047⟩,(R u57 Z2921 57),Z4156⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4722 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,Z6506,Z1174,Z1174⟩,⟨(R u106 Z2282 106),Z7442,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5410 u62 62) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z6893,Z1490,Z1490⟩,⟨Z2623,(R Z7646 u94 94),Z2623,Z2623⟩,Z3505⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5954,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1833 4),Z7074,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z7835,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩,⟨⟨(R u4 Z984 4),Z6210,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2102 57),(R Z7249 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2943 121),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4528 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),Z6306,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2186 106),(R Z7303 u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z3015 57)⟩,⟨⟨Z225,(R Z5181 u62 62),Z225,Z225⟩,⟨(R u96 Z1228 96),(R Z6638 u110 110),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2450 u79 79),Z7477,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3337⟩,⟨⟨Z493,(R Z5575 u62 62),Z493,Z493⟩,⟨(R u96 Z1649 96),Z6940,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,(R (R Z7701 u31 31) u110 110),Z2673,Z2673⟩,Z3582⟩,⟨⟨(R u78 Z799 78),Z6034,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7124 u110 110),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u53 Z2819 53),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4626,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z6374,Z1090,Z1090⟩,⟨Z2225,(R Z7368 u31 31),Z2225,Z2225⟩,Z3086⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5293,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1312,Z6716,Z1312,Z1312⟩,⟨(R u128 Z2497 128),(R (R Z7527 u94 94) u110 110),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3384⟩,⟨⟨(R u4 Z561 4),(R Z5812 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u106 Z1740 106),(R (R Z6997 u94 94) u110 110),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2707,(R Z7754 u94 94),Z2707,Z2707⟩,Z3635⟩,⟨⟨Z888,(R Z6092 u47 47),Z888,Z888⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7185 u47 47),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u128 Z2893 128),Z3862⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4695,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R Z6454 u94 94),Z1135,Z1135⟩,⟨(R Z2266 u42 42),(R Z7424 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5371 u62 62) u90 90) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1438 96),(R Z6815 u47 47),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2585,(R (R Z7594 u47 47) u94 94),Z2585,Z2585⟩,Z3471⟩,⟨⟨(R u15 Z615 15),Z5853,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1805,(R Z7034 u47 47),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z7789 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3718⟩,⟨⟨Z956,(R Z6158 u47 47),Z956,Z956⟩,⟨(R Z2056 u38 38),(R Z7224 u47 47),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u57 Z2928 57),(R Z4181 u62 62)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4730 u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,(R Z6524 u47 47),Z1179,Z1179⟩,⟨Z2300,(R (R Z7449 u94 94) u110 110),Z2300,Z2300⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5417 u62 62) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),Z6904,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2645,(R Z7650 u94 94),Z2645,Z2645⟩,Z3539⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5970,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1838 4),(R Z7079 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2760 53),Z3747⟩,⟨⟨(R u4 Z990 4),(R Z6224 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7253 u94 94) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2950 57),(R (R Z4307 u62 62) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4356 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z6254 u94 94),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2128 121),(R (R Z7261 u31 31) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u1 Z176 1),(R Z5087 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),(R (R Z6560 u47 47) u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2342 u110 110),(R Z7456 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u128 Z3301 128)⟩,⟨⟨Z436,(R Z5494 u91 91),Z436,Z436⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z6913 u110 110),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2660,(R Z7658 u31 31),Z2660,Z2660⟩,Z3547⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5990 u94 94),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u68 Z1857 68),Z7087,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 (R u102 Z2785 102) 117),Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4544 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z6326,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2198,(R Z7334 u31 31),Z2198,Z2198⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z5191,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),(R Z6662 u47 47),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2465,Z7501,Z2465,Z2465⟩,Z3353⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5723 u62 62) u103 103),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R Z6962 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,(R Z7724 u47 47),Z2684,Z2684⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z6054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1951 102),(R (R Z7133 u94 94) u110 110),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u117 Z2836 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4644 u62 62),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,Z6394,Z1114,Z1114⟩,⟨Z2236,Z7399,Z2236,Z2236⟩,Z3092⟩,⟨⟨(R u4 Z340 4),(R Z5310 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1367 u31 31),(R Z6738 u94 94),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7537 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨(R u68 Z577 68),(R Z5833 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u102 Z1750 102),(R (R Z7005 u31 31) u110 110),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2717,(R Z7761 u94 94),Z2717,Z2717⟩,Z3644⟩,⟨⟨(R Z914 u90 90),Z6114,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2002 u47 47),Z7197,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u128 Z2903 128),Z3881⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4708,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z6474,Z1158,Z1158⟩,⟨(R u106 Z2271 106),(R Z7431 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z5402 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1470 u31 31),(R (R Z6839 u31 31) u94 94),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2602,(R Z7620 u47 47),Z2602,Z2602⟩,Z3491⟩,⟨⟨(R u78 Z635 78),(R Z5862 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1817 u103 103),(R Z7050 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z7818,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩,⟨⟨(R Z969 u91 91),Z6182,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z2072 102),(R Z7235 u47 47),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2934 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4380 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),Z6274,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2176 106),(R Z7275 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z206 65),(R Z5141 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1212,(R Z6594 u31 31),Z1212,Z1212⟩,⟨(R (R (R (R Z2374 u14 14) u38 38) u42 42) u62 62),Z7462,(R (R (R (R Z2374 u14 14) u38 38) u42 42) u62 62),(R (R (R (R Z2374 u14 14) u38 38) u42 42) u62 62)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z464 u42 42),(R (R Z5504 u62 62) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1594,(R Z6923 u31 31),Z1594,Z1594⟩,⟨Z2665,(R Z7679 u47 47),Z2665,Z2665⟩,Z3566⟩,⟨⟨Z758,Z6006,Z758,Z758⟩,⟨(R u68 Z1863 68),(R Z7098 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u102 Z2789 102) 117),Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4600,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z6340 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2215 u47 47),(R Z7344 u31 31),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3068⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z5211 u91 91) u103 103),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6678 u47 47),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7510,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3372⟩,⟨⟨Z546,(R (R Z5741 u62 62) u103 103),Z546,Z546⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R (R Z7734 u31 31) u94 94),Z2694,Z2694⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R Z6068 u31 31),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1963 102),(R Z7160 u47 47),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2857 u103 103),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4666 u62 62),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),Z6422,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2240,Z7405,Z2240,Z2240⟩,(R u128 Z3097 128)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5325 u62 62) u90 90) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1398,Z6781,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7562 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨(R u68 Z586 68),Z5839,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1773,Z7014,Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R (R Z7779 u31 31) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩,⟨⟨Z928,(R Z6130 u94 94),Z928,Z928⟩,⟨Z2036,Z7204,Z2036,Z2036⟩,(R u57 Z2916 57),Z3885⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4716 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1166,Z6486,Z1166,Z1166⟩,⟨(R u106 Z2279 106),Z7438,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u1 Z392 1),(R (R Z5406 u62 62) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z6875 u47 47),Z1484,Z1484⟩,⟨Z2610,(R (R Z7643 u31 31) u94 94),Z2610,Z2610⟩,Z3500⟩,⟨⟨(R u78 Z683 78),(R Z5869 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1827 4),Z7071,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7825,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩,⟨⟨(R u4 Z978 4),(R Z6196 u94 94),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2097 57),(R Z7245 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2939 121),(R (R Z4272 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4520 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z6294,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7290 u47 47),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z214 65),(R Z5170 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),(R Z6618 u47 47),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2439,(R Z7471 u47 47),Z2439,Z2439⟩,Z3317⟩,⟨⟨(R u106 Z470 106),(R Z5557 u62 62),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1640 96),Z6933,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2670,(R (R Z7694 u47 47) u94 94),Z2670,Z2670⟩,Z3575⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z6020 u47 47),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u53 Z1885 53),(R Z7115 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2810 53),Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4616 u62 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1078,Z6358,Z1078,Z1078⟩,⟨Z2222,(R Z7364 u31 31),Z2222,Z2222⟩,(R Z3075 u64 64)⟩,⟨⟨Z304,(R (R Z5266 u62 62) u103 103),Z304,Z304⟩,⟨Z1305,(R (R Z6692 u47 47) u110 110),Z1305,Z1305⟩,⟨(R u128 Z2488 128),(R Z7519 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3378⟩,⟨⟨(R u4 Z555 4),(R (R Z5752 u62 62) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6989 u47 47),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2704,(R (R (R Z7738 u31 31) u47 47) u94 94),Z2704,Z2704⟩,Z3620⟩,⟨⟨Z882,Z6082,Z882,Z882⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7179 u31 31),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z2881 u64 64),Z3859⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4682,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1128 u94 94),(R Z6438 u47 47),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2259,Z7417,Z2259,Z2259⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5366 u90 90) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1418,Z6795,Z1418,Z1418⟩,⟨Z2576,Z7576,Z2576,Z2576⟩,Z3465⟩,⟨⟨(R u68 Z592 68),(R Z5848 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z7025,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7785 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3694⟩,⟨⟨Z940,Z6146,Z940,Z940⟩,⟨(R Z2052 u38 38),(R Z7212 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2922 57),Z4167⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4723 u62 62),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z6510,Z1176,Z1176⟩,⟨(R u106 Z2284 106),(R (R Z7444 u31 31) u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z418 65),(R Z5412 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u94 94),(R Z6898 u47 47),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2634,(R Z7647 u94 94),Z2634,Z2634⟩,Z3506⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5958,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u4 Z1834 4),Z7075,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R (R Z7837 u47 47) u110 110),Z2753,Z2753⟩,Z3741⟩,⟨⟨(R u4 Z986 4),Z6214,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7250 u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2944 121),(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4532 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z6310 u94 94),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7304 u47 47),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u121 Z3026 121)⟩,⟨⟨Z228,Z5183,Z228,Z228⟩,⟨Z1231,(R Z6642 u47 47),Z1231,Z1231⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7480 u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3339⟩,⟨⟨(R u15 Z499 15),(R Z5579 u62 62),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6942 u110 110),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2677,(R (R Z7702 u31 31) u47 47),Z2677,Z2677⟩,Z3583⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z6042,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7125 u47 47),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u53 Z2820 53),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4628,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1091,Z6378,Z1091,Z1091⟩,⟨Z2226,(R Z7385 u47 47),Z2226,Z2226⟩,Z3088⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5296 u62 62),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1313,Z6719,Z1313,Z1313⟩,⟨Z2498,(R Z7529 u94 94),Z2498,Z2498⟩,Z3385⟩,⟨⟨(R u4 Z563 4),(R Z5816 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z6998 u47 47) u94 94),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2713,(R (R Z7755 u94 94) u110 110),Z2713,Z2713⟩,Z3637⟩,⟨⟨Z897,Z6094,Z897,Z897⟩,⟨(R (R u102 Z1976 102) u110 110),Z7190,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u128 Z2894 128),Z3866⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4696,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1153 u31 31),(R Z6456 u94 94),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2267,(R Z7425 u31 31),Z2267,Z2267⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z5388 u62 62) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1439 96),(R Z6819 u94 94),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2598,(R Z7599 u31 31),Z2598,Z2598⟩,Z3472⟩,⟨⟨(R u78 Z631 78),Z5854,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1813 u103 103),Z7038,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩,⟨⟨(R Z964 u91 91),Z6162,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z2067 102),(R Z7228 u94 94),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u57 Z2929 57),(R Z4182 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4732 u62 62),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z6526,Z1180,Z1180⟩,⟨Z2302,(R (R Z7450 u47 47) u94 94),Z2302,Z2302⟩,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5429 u62 62) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R Z6907 u94 94),Z1499,Z1499⟩,⟨Z2647,(R Z7654 u31 31),Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u15 Z706 15),Z5974,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1848 68),Z7080,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2780 117),Z3756⟩,⟨⟨(R u68 Z999 68),Z6226,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2121 121),(R (R Z7254 u47 47) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2955 57),(R (R Z4308 u62 62) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4362 u62 62) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),Z6262,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2164 106),(R (R Z7262 u31 31) u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z180 1),(R Z5095 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),(R Z6574 u31 31),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2344 u110 110),(R (R Z7457 u31 31) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z440,(R (R Z5497 u62 62) u91 91),Z440,Z440⟩,⟨(R u96 Z1581 96),(R Z6914 u47 47),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,(R Z7664 u47 47),Z2661,Z2661⟩,Z3548⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5994 u31 31),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u68 Z1859 68),(R Z7091 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2786 117),Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4546 u62 62) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z6330,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2210 u47 47),Z7337,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5192 u62 62),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u57 Z1253 57),(R Z6664 u47 47),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2467,(R Z7502 u94 94),Z2467,Z2467⟩,Z3355⟩,⟨⟨(R Z543 u91 91),(R (R Z5730 u62 62) u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1668 1),(R Z6968 u47 47),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2690,(R (R Z7727 u47 47) u110 110),Z2690,Z2690⟩,Z3593⟩,⟨⟨(R u65 Z843 65),Z6058,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1954 102),(R Z7135 u94 94),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u117 Z2843 117),Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4652,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,Z6402,Z1115,Z1115⟩,⟨Z2237,Z7400,Z2237,Z2237⟩,Z3094⟩,⟨⟨(R u4 Z341 4),(R Z5312 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,(R Z6754 u94 94),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7540,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R u68 Z580 68),(R Z5835 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1752 106),(R (R Z7006 u31 31) u47 47),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2718,(R (R (R Z7763 u47 47) u94 94) u110 110),Z2718,Z2718⟩,Z3645⟩,⟨⟨(R Z915 u90 90),Z6118,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2003 u47 47),(R Z7198 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2904,Z3882⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4713 u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z6478 u110 110),Z1160,Z1160⟩,⟨(R u106 Z2272 106),Z7432,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z384,(R Z5403 u90 90),Z384,Z384⟩,⟨(R Z1471 u31 31),(R Z6846 u94 94),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2607,(R Z7633 u94 94),Z2607,Z2607⟩,Z3493⟩,⟨⟨(R Z651 u79 79),(R Z5864 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1818,(R Z7065 u47 47),Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7820 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3727⟩,⟨⟨Z970,Z6186,Z970,Z970⟩,⟨(R Z2081 u103 103),(R Z7238 u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2936 121),(R Z4246 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4408,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z6278 u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2177 106),(R Z7280 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z5146 u62 62) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z6602,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2428,(R Z7465 u47 47),Z2428,Z2428⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5506 u62 62) u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6924,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2666,(R (R Z7682 u47 47) u110 110),Z2666,Z2666⟩,Z3568⟩,⟨⟨(R u15 Z765 15),Z6010,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1864 68),Z7107,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2807 53),Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4604,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z6342,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2216,(R Z7350 u47 47),Z2216,Z2216⟩,Z3072⟩,⟨⟨Z281,(R (R Z5220 u62 62) u91 91),Z281,Z281⟩,⟨Z1299,(R Z6680 u47 47),Z1299,Z1299⟩,⟨Z2485,(R Z7512 u94 94),Z2485,Z2485⟩,Z3373⟩,⟨⟨(R u4 Z548 4),(R (R Z5745 u62 62) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),Z6977,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2697,(R (R Z7735 u31 31) u94 94),Z2697,Z2697⟩,Z3601⟩,⟨⟨(R u65 Z854 65),Z6070,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1966 102),(R Z7170 u47 47),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2859,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4668 u62 62),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,Z6426,Z1125,Z1125⟩,⟨Z2241,(R Z7408 u47 47),Z2241,Z2241⟩,Z3098⟩,⟨⟨(R u4 Z351 4),(R Z5331 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1403,(R Z6784 u31 31),Z1403,Z1403⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7567,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3427⟩,⟨⟨(R u68 Z587 68),(R Z5841 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1782,(R Z7019 u47 47),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7782 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3686⟩,⟨⟨Z932,(R Z6134 u31 31),Z932,Z932⟩,⟨Z2038,(R Z7205 u94 94),Z2038,Z2038⟩,(R u57 Z2917 57),Z3886⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4720,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R Z6494 u94 94),Z1169,Z1169⟩,⟨(R u106 Z2280 106),Z7439,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u1 Z398 1),(R Z5408 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z6886,Z1485,Z1485⟩,⟨Z2611,(R Z7644 u94 94),Z2611,Z2611⟩,Z3501⟩,⟨⟨(R u78 Z689 78),(R Z5871 u62 62),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1828 4),(R Z7072 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R (R Z7827 u47 47) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩,⟨⟨(R u4 Z980 4),Z6202,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2099 57),Z7246,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2941 121),(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z6298,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 Z2184 106) u110 110),Z7295,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z218 65),(R Z5176 u62 62),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),Z6630,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2448 u103 103),Z7472,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3321⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5564 u62 62),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6934,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2671,(R Z7695 u94 94),Z2671,Z2671⟩,Z3577⟩,⟨⟨(R u78 Z797 78),Z6022,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1888 53),(R Z7119 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2817 53),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z6362 u94 94),Z1087,Z1087⟩,⟨Z2223,(R Z7365 u31 31),Z2223,Z2223⟩,(R u128 Z3084 128)⟩,⟨⟨(R Z328 u79 79),(R Z5283 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,(R Z6694 u110 110),Z1310,Z1310⟩,⟨Z2489,Z7520,Z2489,Z2489⟩,Z3380⟩,⟨⟨(R u4 Z557 4),(R Z5800 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1736 u42 42),Z6990,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2705,(R (R Z7739 u31 31) u94 94),Z2705,Z2705⟩,Z3632⟩,⟨⟨Z885,(R Z6086 u110 110),Z885,Z885⟩,⟨(R u102 Z1973 102),Z7180,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2883 u64 64),Z3860⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4686 u62 62),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z6442,Z1129,Z1129⟩,⟨Z2261,(R Z7420 u47 47),Z2261,Z2261⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5367 u90 90) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),(R Z6797 u31 31),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2581,Z7586,Z2581,Z2581⟩,Z3467⟩,⟨⟨Z595,(R Z5850 u62 62),Z595,Z595⟩,⟨Z1790,(R Z7028 u47 47),Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R (R Z7787 u31 31) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩,⟨⟨Z941,Z6150,Z941,Z941⟩,⟨(R Z2053 u38 38),(R Z7217 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z2926 57),Z4175⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4724 u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z6514,Z1177,Z1177⟩,⟨Z2293,(R Z7447 u94 94),Z2293,Z2293⟩,(R u128 Z3247 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5413 u62 62) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1496 u94 94),Z6899,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2635,(R (R Z7648 u94 94) u110 110),Z2635,Z2635⟩,Z3531⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5962,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1836 4),Z7076,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R (R Z7843 u47 47) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3745⟩,⟨⟨(R u4 Z987 4),(R Z6218 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7251 u94 94),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2945 121),(R (R Z4305 u62 62) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4534 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z6314 u31 31),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7323 u31 31),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z249 u14 14),(R Z5185 u62 62),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,Z6646,Z1235,Z1235⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7483 u47 47) u110 110),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3341⟩,⟨⟨(R u15 Z512 15),(R Z5582 u62 62),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6943 u47 47),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2678,(R Z7703 u31 31),Z2678,Z2678⟩,Z3585⟩,⟨⟨Z811,Z6046,Z811,Z811⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7126,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u53 Z2821 53),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4632,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z6382,Z1093,Z1093⟩,⟨Z2232,(R Z7389 u47 47),Z2232,Z2232⟩,(R u128 Z3089 128)⟩,⟨⟨Z334,(R Z5301 u62 62),Z334,Z334⟩,⟨Z1349,(R Z6721 u94 94),Z1349,Z1349⟩,⟨(R u128 Z2499 128),(R Z7533 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3388⟩,⟨⟨(R u4 Z564 4),(R Z5821 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u102 Z1744 102),(R Z6999 u94 94),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2714,(R (R Z7756 u47 47) u94 94),Z2714,Z2714⟩,Z3639⟩,⟨⟨Z903,Z6102,Z903,Z903⟩,⟨Z1984,Z7191,Z1984,Z1984⟩,(R u128 Z2899 128),Z3868⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4700,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1154 u31 31),(R Z6458 u31 31),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2268 u42 42),Z7428,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5395 u62 62) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z6820 u31 31),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2599,(R (R Z7601 u31 31) u110 110),Z2599,Z2599⟩,Z3475⟩,⟨⟨(R u78 Z632 78),(R Z5855 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1814 u103 103),Z7042,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R (R Z7794 u31 31) u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3721⟩,⟨⟨Z966,Z6170,Z966,Z966⟩,⟨(R u102 Z2068 102),(R Z7229 u31 31),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z2930 121),(R Z4184 u62 62)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5066,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z6542 u94 94),Z1181,Z1181⟩,⟨(R Z2318 u47 47),(R Z7451 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5462 u62 62) u91 91) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1505,(R Z6908 u31 31),Z1505,Z1505⟩,⟨Z2648,(R Z7655 u31 31),Z2648,Z2648⟩,Z3542⟩,⟨⟨(R u15 Z707 15),Z5978,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1851 68),Z7083,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u102 Z2782 102) 117),Z3758⟩,⟨⟨(R u68 Z1002 68),Z6234,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),(R Z7255 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2974 121),(R Z4312 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24169 ok24169)
