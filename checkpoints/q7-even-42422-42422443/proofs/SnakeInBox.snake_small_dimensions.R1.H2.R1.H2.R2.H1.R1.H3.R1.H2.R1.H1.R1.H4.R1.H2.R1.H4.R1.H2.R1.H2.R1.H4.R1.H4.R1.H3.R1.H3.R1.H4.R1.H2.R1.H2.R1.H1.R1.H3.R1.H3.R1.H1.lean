import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s31451 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3547567) (lf 8117450189224807006246) (lf 155659)) (node (lf 88255274378863047984037892) (lf 16912252958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 8486484171881704013902) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241853473) (lf 6789077437138304417806) (lf 6241853473) (lf 6241853473))) (node (node (lf 1812062219) (lf 3359083) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 139646432886830) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1130507969604599822) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 8117243013746342936596) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 139646903238710) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1135024765921837108) (lf 12416622745) (lf 12416622745)) (node (lf 64327403610133) (lf 1022439171941974048) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094669) (lf 98959536537630) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705583) (lf 9371900854828492554298) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 1130522266477199422) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7010591498306157215776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3408207) (lf 8560280143281303289912) (lf 1597603)) (node (lf 92370185240710) (lf 138550008266796) (lf 92370185240710) (lf 92370185240710)) (node (lf 5436416069) (lf 1144052858045317204) (lf 5436416069) (lf 5436416069)) (node (lf 57731139018789) (lf 6051252710184853962766) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 138552692867118) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 1130506870495608852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 8560027921910960783380) (lf 8523735119) (lf 8523735119))) (node (node (lf 84023517546404981246148614) (lf 105562176782400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 981890277923356726) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003002018649834406084) (lf 1022439172210409508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 8191201127926667378710) (lf 2072827) (lf 2072827))) (node (node (lf 846764701211852940) (lf 98962757812254) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4362592289) (lf 7896125303430559924288) (lf 4362592289) (lf 4362592289)) (node (lf 14832853197) (lf 1130525566220091472) (lf 14832853197) (lf 14832853197)) (node (lf 3440927) (lf 8117423164328507850784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1171591) (lf 3211609) (lf 8560226102284798001212) (lf 1171591)) (node (lf 1384613) (lf 7600977387255553949740) (lf 1384613) (lf 1384613)) (node (lf 1663051) (lf 1144040757645852772) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 7674674275065304383502) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 116557292929054) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 138550545137716) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781650092566125265038) (lf 855766399216762902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723298000) (lf 7231979442191768993812) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3825475609) (lf 1144027564110495822) (lf 3825475609) (lf 3825475609)) (node (lf 12953559227) (lf 1035945568885194806) (lf 12953559227) (lf 12953559227)) (node (lf 122610110881943) (lf 1022421581366280248) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204511707326) (lf 8560280124589605617686) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 17044242358287) (lf 138550947823646) (lf 17044242358287) (lf 17044242358287)) (node (lf 4765294659) (lf 9371909865326282195008) (lf 4765294659) (lf 4765294659)) (node (lf 6375989279) (lf 7231799293808627335180) (lf 6375989279) (lf 6375989279)) (node (lf 3375405) (lf 6789149506826970382372) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3391845) (lf 8117504248913009967172) (lf 1384583)) (node (lf 1417261) (lf 9371927868729675431980) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1022424876948422668) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 7969930266636251168782) (lf 811083) (lf 811083))) (node (node (lf 1712273) (lf 16912523310) (lf 1712273) (lf 1712273)) (node (lf 65424767508519) (lf 9371810779537410097204) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 1022425977399590938) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8117261029244364079126) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 139647037456484) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9298023808194401697964) (lf 9371810782835944980538) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14564368585) (lf 936852083230507068) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 8117504225823265783834) (lf 3227913) (lf 3227913))) (node (node (lf 10625612834976808763408) (lf 963883575726948382) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289283) (lf 1135024767532449868) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177982670) (lf 8191210129628363997196) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522871) (lf 7969930278730879074340) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8117414170323392626744) (lf 1138821)) (node (lf 774711505958748292) (lf 94561624244268) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486173379) (lf 138552290345038) (lf 127007486173379) (lf 127007486173379)) (node (lf 729169) (lf 7674521152677973508110) (lf 729169) (lf 729169))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 981890277923356718) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 1022435872199081998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 6125012668180596998164) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268876947) (lf 927843786880041018) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 1135026964945125428) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 747687706351681572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443580601) (lf 7969741119849947774998) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832328845) (lf 113254932529182) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672799) (lf 981886980059775034) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 1022435875822960708) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326229) (lf 8117396142730743578656) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3539279) (lf 7969849227131725791292) (lf 172037)) (node (lf 126455045701766) (lf 7822257251347178405932) (lf 126455045701766) (lf 126455045701766)) (node (lf 7047094345) (lf 9371927891819419615318) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 7010483402019495477262) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 138553095569454) (lf 12148170915) (lf 12148170915)) (node (lf 114912858300559) (lf 1022425976996937748) (lf 114912858300559) (lf 114912858300559)) (node (lf 2089199) (lf 6936804515414115024916) (lf 2089199) (lf 2089199))) (node (node (lf 963853893275631750) (lf 1144019867529101376) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 954875276826345526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002017000365523092) (lf 1022420480646676518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664395965) (lf 8191210135125922136086) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282450497676) (lf 102258474139678) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4362543137) (lf 9371864829330008408128) (lf 4362543137) (lf 4362543137)) (node (lf 16980353237) (lf 1044959922616074328) (lf 16980353237) (lf 16980353237)) (node (lf 3178785) (lf 7969876233336327274528) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204807) (lf 3440987) (lf 7305793463174249873470) (lf 204807)) (node (lf 1908905) (lf 1135019267826745388) (lf 1908905) (lf 1908905)) (node (lf 13893214411) (lf 1022395190134030348) (lf 13893214411) (lf 13893214411)) (node (lf 1621353596925313064) (lf 8117414147233648443406) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 2214731789) (lf 16912539678) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 7822257255745224917044) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396576851988690042896) (lf 1022431474689376278) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 8191210134026410508308) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1144030862645379156) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 138553095569462) (lf 139100906021045) (lf 139100906021045)) (node (lf 122609976533143) (lf 1022431476971077688) (lf 122609976533143) (lf 122609976533143)) (node (lf 25770836032) (lf 7231844337501482516506) (lf 25770836032) (lf 25770836032))) (node (node (lf 52228882915343) (lf 954868679756480542) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161584323) (lf 9371927879724791709760) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938719) (lf 7231844329804901122060) (lf 52232909938719) (lf 52232909938719)) (node (lf 3408175) (lf 8560036937906308562980) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3539301) (lf 8117504250012521594950) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 9371981911925203976236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1022438071088152588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 8191345238716696985614) (lf 1958125) (lf 1958125))) (node (node (lf 5570207763) (lf 954862086109429812) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 8043699249423435006004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 1022408385615937568) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 6789122477532624715798) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 1144040758250029158) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 918836585276473402) (lf 35738356244511) (lf 35738356244511)) (node (lf 52233044189211) (lf 990895278759051324) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 6125057710773940551712) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1144027563506122782) (lf 1335331) (lf 1335331)) (node (lf 954873085387358340) (lf 1135026966555738188) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6376104025) (lf 8117504218126684389388) (lf 6376104025) (lf 6376104025)) (node (lf 3309881) (lf 7010591501604692099110) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 8191210153817619808312) (lf 1204359)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 963886875201421396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986931216839938277408) (lf 5903651735997144842254) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 11476885643) (lf 3473779) (lf 11476885643) (lf 11476885643)) (node (lf 12953428137) (lf 954875276826345518) (lf 12953428137) (lf 12953428137)) (node (lf 8707854107422429315212) (lf 1022399588717477908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 7674566191972782178324) (lf 1941677) (lf 1941677))) (node (node (lf 14295441557) (lf 102263641899066) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550600218) (lf 1135033562014990388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311307530389) (lf 1130506871569350692) (lf 119311307530389) (lf 119311307530389)) (node (lf 16376463544) (lf 7010591492808599076886) (lf 16376463544) (lf 16376463544))) (node (node (lf 14832378005) (lf 139646432821278) (lf 14832378005) (lf 14832378005)) (node (lf 139650863194298) (lf 1035930175722520634) (lf 139650863194298) (lf 139650863194298)) (node (lf 6241869901) (lf 1022431477910601798) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 7674692299359418548256) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3424597) (lf 8117450201319434911804) (lf 1220741)) (node (lf 7046766631) (lf 7527136367765052981292) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 9371981935014948159574) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 7969714093854136991758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81604190059559036492267526) (lf 3309953) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 837768498751226002) (lf 138553900974126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609439695047) (lf 1022439171136667668) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 7674674278363839266836) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 138552156414028) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1144026463994478646) (lf 1548349) (lf 1548349)) (node (lf 52232775720983) (lf 1022424878693253158) (lf 52232775720983) (lf 52232775720983)) (node (lf 1139548161054572732) (lf 8117459187627968741398) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 34636831121435) (lf 117653515976734) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953575609) (lf 1135020368680566848) (lf 12953575609) (lf 12953575609)) (node (lf 6376087639) (lf 5903597691702104670220) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 8117459193125526880288) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3244381) (lf 7969930293024530235454) (lf 598033)) (node (lf 3959791659) (lf 7896161321232462676012) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1022405085738827788) (lf 13893198019) (lf 13893198019)) (node (lf 15638257833) (lf 8117423154432903200782) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805715087) (lf 810742499986800684) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1135009372758818868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448465) (lf 1044959918186889238) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 8191291198819703324692) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 138552827502678) (lf 12416393365) (lf 12416393365)) (node (lf 106115557138605) (lf 138553900974134) (lf 106115557138605) (lf 106115557138605)) (node (lf 999917878962077846) (lf 855787291548303420) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260675) (lf 8191075029336124031002) (lf 3260675) (lf 3260675))) (node (node (lf 52231030431767) (lf 138551350525982) (lf 52231030431767) (lf 52231030431767)) (node (lf 8338874188302428700867) (lf 9371981922920320254016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364418639) (lf 8191075021639542636556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522863) (lf 8117396144929766834212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3457383) (lf 8117540284307098763344) (lf 1646737)) (node (lf 95119232770189) (lf 864790088797028398) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 1022399588314824718) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941675) (lf 6124994653782087483412) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 138550545784884) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8486430114392524308532) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569875) (lf 855771896774901792) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 7305631311597431685142) (lf 2007253) (lf 2007253))) (node (node (lf 14698373275) (lf 810742494416699422) (lf 14698373275) (lf 14698373275)) (node (lf 69823350956087) (lf 7822347331036307374138) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584816600607743361050) (lf 1044959920737026108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293453) (lf 7969732118148251156512) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 981902372551442462) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1144026463994675276) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376071249) (lf 5682263785514463297550) (lf 6376071249) (lf 6376071249)) (node (lf 3473723) (lf 7010609516003201613862) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 7969930289725995352120) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8043591158634331406380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 1035944469373681748) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 7231817309306648477710) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581225) (lf 1035941170838618158) (lf 1581225) (lf 1581225)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 918839886160166976) (lf 47830836387863) (lf 47830836387863)) (node (lf 105016045559979) (lf 918836583665713206) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510599237781) (lf 1022425978070679588) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 7010609507207108591638) (lf 2056315) (lf 2056315))) (node (node (lf 12684796045) (lf 918833285130780702) (lf 12684796045) (lf 12684796045)) (node (lf 17047216314) (lf 9371981919621785370682) (lf 17047216314) (lf 17047216314)) (node (lf 121510733455565) (lf 1044959921408114758) (lf 121510733455565) (lf 121510733455565)) (node (lf 3195163) (lf 7231979448788838760480) (lf 3195163) (lf 3195163)))) (node (node (node (lf 122887) (lf 3424599) (lf 8191246184813662093372) (lf 122887)) (node (lf 11342766245) (lf 864785693166534700) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1144034160576069722) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 6936723447322287325198) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 927820697673220230) (lf 102263641554974) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 954862082686631988) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 1022407285433204758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 7010609506107596963860) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893719) (lf 113258758176846) (lf 5972893719) (lf 5972893719)) (node (lf 35738221977645) (lf 116554944118838) (lf 35738221977645) (lf 35738221977645)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523604031) (lf 8191291199919214952470) (lf 8523604031) (lf 8523604031))) (node (node (lf 52229017165847) (lf 139646432886814) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557171361) (lf 8486457142587358347328) (lf 106115557171361) (lf 106115557171361)) (node (lf 6376054863) (lf 5534689831825006821388) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 8117540257918819696672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3440993) (lf 8191327250706466537534) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9371900847131911159852) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 846753702403866636) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8191237152325639897102) (lf 909411) (lf 909411))) (node (node (lf 1187981) (lf 138550008930348) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424645268) (lf 8043645206227906461748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1022420479841370138) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6936669408524805292054) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 126452763508836) (lf 14564139161) (lf 14564139161)) (node (lf 16980123837) (lf 7822284280641524072506) (lf 16980123837) (lf 16980123837)) (node (lf 12691760790363645214744) (lf 1130511271226540092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 8117423161029972967450) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 1035940071326973982) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 97926681079912863791333380) (lf 8486457149184428113996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 7231952416195958210572) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522869) (lf 8117423166527531106340) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7379454317793767374980) (lf 3228009) (lf 8560289170271767347292) (lf 7379454317793767374980)) (node (lf 15906218149) (lf 105557411676206) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 1022408384407977998) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7231799298206673846292) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 105562176487478) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710483300376) (lf 954862083760619572) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 46734814781461) (lf 1022425977802244128) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 8191075027137100775446) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805797013) (lf 954857684640038942) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 8043735281518988918842) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 1022425979815510078) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 1035947767908483102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8043744299713359953998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376005665) (lf 8191020979543525720078) (lf 6376005665) (lf 6376005665)) (node (lf 3277117) (lf 7305766428382346068006) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286739) (lf 3178821) (lf 8191291208715307974694) (lf 286739)) (node (lf 88255274414891845003001860) (lf 139646433263646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 1135026966689955918) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 6936651389728249266190) (lf 761937) (lf 761937))) (node (node (lf 9597722763) (lf 3391851) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 864793387331960878) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1022424877082640398) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 8191029990041315360788) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 139647037456438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526441) (lf 9371909858729212428340) (lf 12953526441) (lf 12953526441)) (node (lf 51132995510293) (lf 1130525562998865952) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845205) (lf 3624255518) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705567) (lf 8043744288718243676218) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675210) (lf 1022439173955239998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 7231952427191074488352) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7231979464182001549372) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144008871808253996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 981902373222563926) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 6125039686479826386958) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758505101) (lf 3408255) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 1144030862041055278) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 1022421578950361108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 6789149498030877360148) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279848181766) (lf 1035933476472012864) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 105559827677238) (lf 105015911211163) (lf 105015911211163)) (node (lf 8117540287063797563540) (lf 1044959919126413348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089211) (lf 7674701301061115166742) (lf 2089211) (lf 2089211))) (node (node (lf 990879889287708812) (lf 1035926877187244062) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738222010401) (lf 8043699256020504772672) (lf 35738222010401) (lf 35738222010401)) (node (lf 16980353243) (lf 1044959922079203408) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 8191210140623480274976) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1237127) (lf 3227993) (lf 8117540273311982485564) (lf 1237127)) (node (lf 12416524453) (lf 7822338316140471222316) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 139654889193572) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 8117396132835138928654) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1140973581) (lf 119855827861534) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1144013269854765108) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092016033906830) (lf 1130507970141470742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974965) (lf 7674701299961603538964) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 116557293060180) (lf 5972959257) (lf 5972959257)) (node (lf 139101174472891) (lf 138552827101238) (lf 139101174472891) (lf 139101174472891)) (node (lf 119311441649815) (lf 1130507972423172152) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204511576254) (lf 6789122479731647971354) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 34636696870935) (lf 1144016568389681182) (lf 34636696870935) (lf 34636696870935)) (node (lf 5570617411) (lf 981890278594658368) (lf 5570617411) (lf 5570617411)) (node (lf 8523603999) (lf 7674521151578461880332) (lf 8523603999) (lf 8523603999)) (node (lf 3440941) (lf 6936723459416915230756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3424613) (lf 8191291225207982391364) (lf 1646727)) (node (lf 24741897609229) (lf 138550008643628) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 1022425976460066828) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 8117504219226196017166) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 16912539694) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 7600977391653600460852) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 1022438072027676698) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8191048005539336503318) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 138553901228134) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 7822338323837052616762) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 1022431477239513148) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 8191291202118238208026) (lf 3260681) (lf 3260681))) (node (node (lf 12953329817) (lf 981897974504865822) (lf 12953329817) (lf 12953329817)) (node (lf 117111747322053) (lf 9371909871923351961676) (lf 117111747322053) (lf 117111747322053)) (node (lf 139652943790294) (lf 8560145011103226118156) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211577) (lf 8191345250811324891172) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674701319752812838968) (lf 1204357)) (node (lf 810740302977712260) (lf 837764092583591980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 1135033563759820878) (lf 127008023109831) (lf 127008023109831)) (node (lf 5973352481) (lf 7969669057857863204878) (lf 5973352481) (lf 5973352481))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 11142328850567594852390) (lf 1035933474257109038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 1022438071222370318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 6789095454835348815892) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 954865384644313146) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399003) (lf 9371927873127721943092) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726246480931749908) (lf 1022418281489170468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443449529) (lf 8117315072439892623382) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607387) (lf 116553870065694) (lf 14832607387) (lf 14832607387)) (node (lf 69823216607263) (lf 8486484160886587736122) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956382669815962) (lf 1022438074846249028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 8191183119025716002848) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3178833) (lf 8191210156016643063868) (lf 303109)) (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1035945568885309526) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 7231844330904412749838) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 1144034160575987758) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945543) (lf 1022431474555158548) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958095) (lf 7010591491709087449108) (lf 1958095) (lf 1958095))) (node (node (lf 963853893275631750) (lf 927853682484691020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150619963546) (lf 981896874993221686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003002018649834291348) (lf 1130506871703568422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104127525053) (lf 7674728322658879438870) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853150860) (lf 105557411676190) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11806208975238779568160) (lf 7896134310629814681664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980353229) (lf 1022439175968505948) (lf 16980353229) (lf 16980353229)) (node (lf 3211553) (lf 8117450185926272122912) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204805) (lf 3473755) (lf 8117450202418946539582) (lf 204805)) (node (lf 15637881001) (lf 9371864818334892130348) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1022398488668962828) (lf 13758980291) (lf 13758980291)) (node (lf 1908967) (lf 8191201123528620867598) (lf 1908967) (lf 1908967))) (node (node (lf 5435957261) (lf 139646903238686) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 7896044232040197341236) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 1022435872735952918) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 8560145015501272629268) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 981902375571374166) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 126450683117622) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176198) (lf 1022438074040942648) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431771) (lf 963875879145439262) (lf 52231030431771) (lf 52231030431771)) (node (lf 13624729795) (lf 138551350820928) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451407) (lf 7674566187574735667212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440943) (lf 6936804524210208047140) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3359079) (lf 8191291226307494019142) (lf 1646725)) (node (lf 11611234469) (lf 1144052855360962604) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 1022439170599796748) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 5682272796012252938260) (lf 1941731) (lf 1941731))) (node (node (lf 1812127763) (lf 963869285364187188) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 918833286741590068) (lf 1515577) (lf 1515577)) (node (lf 14430134467) (lf 1022418281220735008) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 6936696430122569564182) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 139654889250942) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956091) (lf 8486421110491804434490) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961290) (lf 1022438074309378108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 6789140497428692369440) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 981901273039798302) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 9371927886321861476428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376104017) (lf 8191291194421656813580) (lf 6376104017) (lf 6376104017)) (node (lf 3359035) (lf 7674674288259443916838) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 8560145035292481929272) (lf 1335431)) (node (lf 30239724216359) (lf 7084360466799689891884) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093574) (lf 981901273710936148) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 6789095451536813932558) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3506547) (lf 13624369291) (lf 13624369291)) (node (lf 1417385) (lf 981896874993221678) (lf 1417385) (lf 1417385)) (node (lf 8707854109071898083468) (lf 1022401787740766228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 7969714097152671875092) (lf 16980484301) (lf 16980484301))) (node (node (lf 14295670933) (lf 138550948438074) (lf 14295670933) (lf 14295670933)) (node (lf 94905178115550791936065562) (lf 9371981916323250487348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510330785941) (lf 1022421580024102948) (lf 121510330785941) (lf 121510330785941)) (node (lf 16376332472) (lf 7674674279463350894614) (lf 16376332472) (lf 16376332472))) (node (node (lf 12684894349) (lf 98959670804510) (lf 12684894349) (lf 12684894349)) (node (lf 139650863194298) (lf 138550948167738) (lf 139650863194298) (lf 139650863194298)) (node (lf 51133398294605) (lf 1022435875957178438) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293463) (lf 7969840204539308245024) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3473749) (lf 7674737350748855124028) (lf 1351813)) (node (lf 3825541157) (lf 7600923344060025405484) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1144052858179534934) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 8117288046444081840142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370651179753903570950) (lf 16912539653) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 139654889193518) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 1044959918052671508) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927441) (lf 7969822183543728963604) (lf 16040927441) (lf 16040927441))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026805) (lf 113256409186358) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548160517701820) (lf 8191246163922941165590) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52229017165851) (lf 119852807667742) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691389089) (lf 9371873836529263165504) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376087631) (lf 6124958620587021942796) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 7969930276531855818784) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3293533) (lf 8117504245614475083838) (lf 335897)) (node (lf 3959808043) (lf 8043735273822407524396) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 1022407284762116108) (lf 14698537163) (lf 14698537163)) (node (lf 1908937) (lf 8191210130727875624974) (lf 1908937) (lf 1908937))) (node (node (lf 1187983) (lf 927836090298646572) (lf 1187983) (lf 1187983)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 1022405086678351898) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 8560280123490093989908) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 138553095921754) (lf 14563877013) (lf 14563877013)) (node (lf 12953559221) (lf 1144040757645852726) (lf 12953559221) (lf 12953559221)) (node (lf 999917328870719638) (lf 1130507972691607612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 7010591495007622332442) (lf 3293443) (lf 3293443))) (node (node (lf 52231030431759) (lf 1144019866924613662) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 1144052856703139904) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 8560009903114404757516) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 7010609514903689986084) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384601) (lf 3539303) (lf 8191327260602071187536) (lf 1384601)) (node (lf 103915460059277) (lf 138550545121326) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1022401787338113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 138550545801268) (lf 14161191059) (lf 14161191059)) (node (lf 94298575369917379513745432) (lf 1135020367875260468) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8043744303020015894674) (lf 1022421579755667488) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 7674566193072293806102) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 837764092583575582) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356146207) (lf 8486430117691059191866) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825607806998102042) (lf 1130531062436134972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 8117306070738196004896) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 138552827101214) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1135033563625603148) (lf 56630687948871) (lf 56630687948871)) (node (lf 778329) (lf 5903624714399380570126) (lf 778329) (lf 778329)) (node (lf 3506491) (lf 7674692302657953431590) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 8117504242315940200504) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1135006073687015468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 138552692998228) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 7674539167076483022862) (lf 1892579) (lf 1892579))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1581201) (lf 138552290164782) (lf 1581201) (lf 1581201)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 6789140490831622602772) (lf 8523735143) (lf 8523735143))) (node (node (lf 47832447049751) (lf 954868683179196480) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559963) (lf 102261292744758) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311307415701) (lf 1022431475628900388) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 7305757412386998288406) (lf 1040507) (lf 1040507))) (node (node (lf 14832279693) (lf 927840484519739422) (lf 14832279693) (lf 14832279693)) (node (lf 1581121) (lf 1144052856300486714) (lf 1581121) (lf 1581121)) (node (lf 139103053766869) (lf 1022435876628267088) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244315) (lf 7305766425083811184672) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3473751) (lf 7969930291925018607676) (lf 188423)) (node (lf 1384615) (lf 8486367059599694495788) (lf 1384615) (lf 1384615)) (node (lf 14564335817) (lf 1135033564565127258) (lf 14564335817) (lf 14564335817)) (node (lf 1044962122311188646) (lf 7010510423617259749390) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 927820697673220230) (lf 105562176487454) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661720085) (lf 981883680853508148) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191291231262545068174) (lf 1022408384944848918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941737) (lf 7231970434992514236436) (lf 1941737) (lf 1941737))) (node (node (lf 2214797333) (lf 1035941173053407310) (lf 2214797333) (lf 2214797333)) (node (lf 11658630518499585720364) (lf 138552692867126) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 122610110882003) (lf 846777891659677752) (lf 122610110882003) (lf 122610110882003)) (node (lf 115457101795695841518534718) (lf 8560226081394077073430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 34636831121423) (lf 864793387331960862) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953559201) (lf 1135023667215499328) (lf 12953559201) (lf 12953559201)) (node (lf 8523604055) (lf 7231790286609372577804) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 8191327234213792120864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1106053) (lf 3473761) (lf 8191345265104976052286) (lf 1106053)) (node (lf 12550758563) (lf 8043744281021662281772) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 1022420478901846028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007727) (lf 8560172033800502018062) (lf 1007727) (lf 1007727))) (node (node (lf 14026940557) (lf 1144008872412823596) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 864790091213045812) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 1022421579353014298) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7010456384819777716246) (lf 2056403) (lf 2056403))) (node (node (lf 7969822190145161576596) (lf 126452897726564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058221) (lf 8043645209526441345082) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 891816086956720188) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 8191210137324945391642) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572064459407374) (lf 138552155930654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 1135023668020805708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612367) (lf 7674674273965792755724) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 8191210142822503530532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 12684992653) (lf 112155286749230) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 1022418280012775438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 7305586274501646270484) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 113258757996598) (lf 12013756563) (lf 12013756563)) (node (lf 106115288703145) (lf 1135023666410192948) (lf 106115288703145) (lf 106115288703145)) (node (lf 51133264076869) (lf 1022431475360464928) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 8560009908611962896406) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 981879282806915102) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148511) (lf 954865382295502906) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733439131) (lf 1022431477373730878) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260687) (lf 7969741125347505913888) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 138553095569438) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1135024767666667598) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 778273) (lf 5682272792713718054926) (lf 778273) (lf 778273)) (node (lf 3309885) (lf 7674701309857208188966) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 548899) (lf 3195205) (lf 8191345251910836518950) (lf 548899)) (node (lf 88255274414894044227608580) (lf 138553900974110) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 6241787937) (lf 7010438366023221690382) (lf 6241787937) (lf 6241787937))) (node (node (lf 10403029131) (lf 3441003) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 138550947823662) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1022425976594284558) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 8559964871516177481748) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182981044251920580612) (lf 864793392096739386) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526425) (lf 981883681524891700) (lf 12953526425) (lf 12953526425)) (node (lf 64327672045589) (lf 1044959918857977888) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832328853) (lf 102258474074142) (lf 14832328853) (lf 14832328853)) (node (lf 34638307647519) (lf 8486466146488078221370) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956933029675162) (lf 1022425980218163268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 7674674284960909033504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7305766440476973973564) (lf 1089541)) (node (lf 1035920284480454790) (lf 7527109346167288709164) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 8486484176279750525014) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 6789122473134578204686) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758734477) (lf 3441023) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 138552827101230) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300615) (lf 1130507970007253012) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119))) (node (node (lf 118207768879251) (lf 138551351091264) (lf 118207768879251) (lf 118207768879251)) (node (lf 102816351084699) (lf 138551350526006) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003002018649834406036) (lf 1022418281623388198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 7969849206241004863510) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200020) (lf 138550545121310) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4362575929) (lf 8486421113790339317824) (lf 4362575929) (lf 4362575929)) (node (lf 139103053717709) (lf 1022438076188426328) (lf 139103053717709) (lf 139103053717709)) (node (lf 3490079) (lf 8560145022098342395936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3359067) (lf 8191327249606954909756) (lf 1368199)) (node (lf 15637749925) (lf 8043699245025388494892) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1144052859253276774) (lf 6107537483) (lf 6107537483)) (node (lf 13282128667113555558440) (lf 8191183109130111352846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731791) (lf 9060515870) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995733) (lf 7527109350565335220276) (lf 103915996995733) (lf 103915996995733)) (node (lf 1712209) (lf 1022424877619511318) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7969849205141493235732) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 138552693268564) (lf 5973155865) (lf 5973155865)) (node (lf 103916399665325) (lf 1144031961552699446) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976631495) (lf 1022424879901212728) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148555359906676926) (lf 6936696432321592819738) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 52228882915351) (lf 918839882200645662) (lf 52228882915351) (lf 52228882915351)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 8117243009348296425484) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 7010510435711887654948) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3457381) (lf 8191345268403510935620) (lf 1187973)) (node (lf 33538124849165) (lf 1144008871808630828) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 1022431474018287628) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 8117540248023215046670) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 139647037456430) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 7822338320538517733428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916739) (lf 1022439171539320858) (lf 14295916739) (lf 14295916739)) (node (lf 1126034062429536434) (lf 6051252714582900473878) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10404369013426501148690) (lf 138553901244518) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738356244535) (lf 7896125300132025040954) (lf 35738356244535) (lf 35738356244535)) (node (lf 977398781112287384) (lf 972880880249536572) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 8191327230915257237530) (lf 3293449) (lf 3293449))) (node (node (lf 12953329809) (lf 1035941170838618142) (lf 12953329809) (lf 12953329809)) (node (lf 7822338331541218279556) (lf 981896875664425036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139652943790286) (lf 8191237151226128269324) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227961) (lf 8560280132286187012132) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 7969849224932702535736) (lf 1335429)) (node (lf 810742502000967812) (lf 138550008201260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7896134315035445444742) (lf 1144052857642664014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 729121) (lf 8117243010447808053262) (lf 729121) (lf 729121))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 138551350525998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072813) (lf 6789122476433113088020) (lf 2072813) (lf 2072813))) (node (node (lf 14295408787) (lf 963872583899070522) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665770) (lf 138550545514548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510599237843) (lf 846766896543399972) (lf 121510599237843) (lf 121510599237843)) (node (lf 15638143161) (lf 8191102048734865047574) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805747853) (lf 119852807602206) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117051) (lf 1135026965347778618) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 1022439174357893188) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8560118000500578123808) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3244369) (lf 7674728343549600366652) (lf 565253)) (node (lf 2751782949) (lf 1135009372221947948) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 138552827215958) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 7305631307199385174030) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43432789811215) (lf 3211649) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824099) (lf 16912252974) (lf 12550824099) (lf 12550824099)) (node (lf 114912858267791) (lf 1022435872601735188) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 7231952420594004721684) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657945956486) (lf 954875280248963148) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224218816401005428890) (lf 112156897542198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1761367) (lf 1022421580158320678) (lf 1761367) (lf 1761367)) (node (lf 1139548161054703836) (lf 8117450180428713984022) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022454295) (lf 113254932594718) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953575613) (lf 8043708263219759530048) (lf 12953575613) (lf 12953575613)) (node (lf 1135028616763703500) (lf 1044959922884509788) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3244321) (lf 8191237162221244547104) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204817) (lf 3490139) (lf 8191237178713918963774) (lf 204817)) (node (lf 1400875) (lf 8043708252224643252268) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022399588180606988) (lf 14698520779) (lf 14698520779)) (node (lf 15638257865) (lf 7674701296663068655630) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 139647037456414) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 8043618184630142189620) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858316945) (lf 1022438071759241238) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 8117450179329202356244) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 117656804687958) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 16912252982) (lf 139100906021037) (lf 139100906021037)) (node (lf 999917878962176150) (lf 1022439173552586808) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 7969714100451206758426) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 981890277923356702) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 1144019866924908608) (lf 14161600707) (lf 14161600707)) (node (lf 52232909873183) (lf 7969714092754625363980) (lf 52232909873183) (lf 52232909873183)) (node (lf 3457327) (lf 7010591500505180471332) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3408231) (lf 8191327255104513048646) (lf 1253521)) (node (lf 12684992683) (lf 98959670804526) (lf 12684992683) (lf 12684992683)) (node (lf 121510062301387) (lf 1044959917515800588) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 5903633724897170210836) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 1035926877187244039) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1135019268363616308) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 846764697520144416) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7010483406417541988374) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 139654889267326) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211759) (lf 1135019268766269498) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357961242) (lf 999902478013808700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 7010501426313609642016) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1035944469373550622) (lf 11208532131) (lf 11208532131)) (node (lf 954875284611965060) (lf 1035940071327170636) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778333) (lf 8191345237617185357836) (lf 778333) (lf 778333)) (node (lf 3391803) (lf 8117396146029278461990) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 7674728341350577111096) (lf 1597575)) (node (lf 30239724199971) (lf 7527082324569524437036) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489704943750) (lf 8486484175180238897236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 6936669404126758780942) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581229) (lf 112156897542190) (lf 1581229) (lf 1581229)) (node (lf 1695823) (lf 1022405086275698708) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 8117288049742616723476) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230218758660702340) (lf 138550948454458) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124557991190806554) (lf 1144052855897833524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510599237829) (lf 1130507971080994852) (lf 121510599237829) (lf 121510599237829)) (node (lf 134155989614776) (lf 8117396137233185439766) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14832377997) (lf 837768490630152222) (lf 14832377997) (lf 14832377997)) (node (lf 139650863194298) (lf 1144016568390025274) (lf 139650863194298) (lf 139650863194298)) (node (lf 6241820749) (lf 1022438074980466758) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 8117414157129253093408) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3490133) (lf 7969885255928744820796) (lf 1613957)) (node (lf 7046766629) (lf 7822284272944942678060) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1035947767908565082) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 8191075022739054264334) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723237347941498886) (lf 16912523271) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 864790088797044788) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609439662223) (lf 1022401787874983958) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958121) (lf 8117396136133673811988) (lf 1958121) (lf 1958121))) (node (node (lf 2214797335) (lf 954876379760590926) (lf 2214797335) (lf 2214797335)) (node (lf 35738222026797) (lf 138552290164790) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232641372183) (lf 1022431475763118118) (lf 52232641372183) (lf 52232641372183)) (node (lf 9335178535360133824700) (lf 7969930271034297679894) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022421519) (lf 6711328798) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575585) (lf 8043735284817523802176) (lf 12953575585) (lf 12953575585)) (node (lf 8523604059) (lf 7010402336126691033100) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 8117504229121800667168) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3318163) (lf 8191291221909447508030) (lf 598041)) (node (lf 11611234467) (lf 8486457131592242069548) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 1908905) (lf 7305793436785970806798) (lf 1908905) (lf 1908905))) (node (node (lf 14026940559) (lf 963864887317676076) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 7600923348458071916596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 1022407285701640218) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 138553095938138) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472885) (lf 139654889193526) (lf 139101174472885) (lf 139101174472885)) (node (lf 1777753) (lf 882808887701962812) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 7010609509406131847194) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 963882476215304222) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55531042086981) (lf 1135020369485873228) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364353055) (lf 7231862344203410636812) (lf 69825364353055) (lf 69825364353055)) (node (lf 3424565) (lf 7674692301558441803812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646745) (lf 3178857) (lf 8191345275000580702288) (lf 1646745)) (node (lf 12684992677) (lf 1144013269854748718) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 1022405085873045518) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 6936651393026784149524) (lf 2056431) (lf 2056431))) (node (node (lf 10403111059) (lf 1144013269854748679) (lf 10403111059) (lf 10403111059)) (node (lf 11511056563710617616408) (lf 7896161325630509187124) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1744981) (lf 1130507970812559392) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 7969714098252183502870) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073868939) (lf 864785690750451742) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823350956079) (lf 1135020368277913658) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350227) (lf 1022424880303865918) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162383) (lf 6789149504627947126816) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 1144031961552699422) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1144052857508446284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376071201) (lf 6789068429939049660430) (lf 6376071201) (lf 6376071201)) (node (lf 3522875) (lf 8560136018197622521894) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 8191291218610912624696) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 9371756731943835041836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 1144030862041186388) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 8117261024846317568014) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105564660367504) (lf 981901273039798318) (lf 105564660367504) (lf 105564660367504)) (node (lf 52232104501263) (lf 846758100450377748) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 7010501419716539875348) (lf 7449927759) (lf 7449927759))) (node (node (lf 84022336846697872777953286) (lf 963875882433953856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648939) (lf 138550947823670) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704738771093) (lf 1022435873675477028) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007707) (lf 7969840199041750106134) (lf 1007707) (lf 1007707))) (node (node (lf 14832607381) (lf 954862082686615582) (lf 14832607381) (lf 14832607381)) (node (lf 4362592317) (lf 7600977398250670227520) (lf 4362592317) (lf 4362592317)) (node (lf 14832853205) (lf 1022438075651555408) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 7674701306558673305632) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3490135) (lf 8117504244514963456060) (lf 319495)) (node (lf 12416524455) (lf 1135012670756880428) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1144052858447970394) (lf 15638077641) (lf 15638077641)) (node (lf 1071983720075411622) (lf 7674593210272011567118) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113259362508934) (lf 112159246352414) (lf 113259362508934) (lf 113259362508934)) (node (lf 93091568025198314593337380) (lf 98962757828660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781587041621250719886) (lf 846759199962005526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941713) (lf 7969840197942238478356) (lf 1941713) (lf 1941713))) (node (node (lf 3825410069) (lf 138552290615374) (lf 3825410069) (lf 3825410069)) (node (lf 106115557187765) (lf 1144030862041055286) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311441748119) (lf 1022420481854636088) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773386943) (lf 8191327228716233981974) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52229017165839) (lf 102261292744734) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526433) (lf 8043744292016778559552) (lf 12953526433) (lf 12953526433)) (node (lf 6376054815) (lf 8117234002149041668108) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 8560262115688654241824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3514795) (lf 7674737355146901635140) (lf 1187975)) (node (lf 12550758539) (lf 8486484153190006341676) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1022421578413490188) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 8117459183229922230286) (lf 909387) (lf 909387))) (node (node (lf 1319057) (lf 102263641554990) (lf 1319057) (lf 1319057)) (node (lf 34638441930775) (lf 8486367063997741006900) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 7231817313704694988822) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 16912523364) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 864793389747929146) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 1022425979681292348) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 8117450182627737239578) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1144026463994478622) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 9371900864724097204300) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699579599) (lf 8117396131735627300876) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424567) (lf 7969876235535350530084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 15906349229) (lf 6711328814) (lf 15906349229) (lf 15906349229)) (node (lf 130306960662733) (lf 846754801915494414) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859755) (lf 7674521155976508391444) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 16912523318) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 9371900851529957670964) (lf 12953526453) (lf 12953526453)) (node (lf 51133264076821) (lf 1022435873407041568) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 6125057705276382412822) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894363) (lf 138550008184862) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 8486457139288823463994) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 1130517868430622782) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 8117315077937450762272) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 1144034160575987742) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9371909873022863589454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241853521) (lf 5903633721598635327502) (lf 6241853521) (lf 6241853521)) (node (lf 3350935) (lf 8117423167627042734118) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7010609525898806263864) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 139654889193502) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 1035941170838798414) (lf 118211393151171) (lf 118211393151171)) (node (lf 761889) (lf 7231799294908138962958) (lf 761889) (lf 761889))) (node (node (lf 11476770955) (lf 3457387) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1144016568389681198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 1022431474152505358) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 5903651739295679725588) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645284720644) (lf 918836587625283642) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 864792845361676440) (lf 8486484157588052852788) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 102762974726248130400632900) (lf 1022408385884373028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443580633) (lf 7674593214670058078230) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684845197) (lf 105557411610654) (lf 12684845197) (lf 12684845197)) (node (lf 69823216672815) (lf 1135024766324490298) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 1022431477776384068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293461) (lf 7969822190140798730272) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3490127) (lf 7674701321951836094524) (lf 106501)) (node (lf 126455112851590) (lf 7600896322462261133356) (lf 126455112851590) (lf 126455112851590)) (node (lf 5973352521) (lf 1135026967226826838) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 6936696425724523053070) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 119853479051310) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945547) (lf 1022424877485293588) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958119) (lf 7010510426915794632724) (lf 1958119) (lf 1958119))) (node (node (lf 83573018345606) (lf 138551351107648) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150620029098) (lf 1144019866924613686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9002984002601856041108) (lf 846767996055027750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 8117423158830949711894) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853200012) (lf 1144013269854748702) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4362575905) (lf 1135019269168922688) (lf 4362575905) (lf 4362575905)) (node (lf 14832804045) (lf 1022439175700070488) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 7674728328156437577760) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1630343) (lf 3391835) (lf 8191345264005464424508) (lf 1630343)) (node (lf 1515689) (lf 8486421102795223040044) (lf 1515689) (lf 1515689)) (node (lf 6107553867) (lf 138001326563388) (lf 6107553867) (lf 6107553867)) (node (lf 1621353597059530792) (lf 7010609502809062080526) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5435957263) (lf 16912523294) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 7600896326860307644468) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465229) (lf 1022425977131155478) (lf 5436465229) (lf 5436465229)) (node (lf 958515) (lf 8117423157731438084116) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 138552693284948) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 119853479051318) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 1022425979412856888) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040449) (lf 7010483408616565243930) (lf 1040449) (lf 1040449))) (node (node (lf 34636696870927) (lf 927847081589604382) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624713411) (lf 1135026965750431808) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 7010483400919983849484) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 7231871364596804927524) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3506533) (lf 8560280149878373056580) (lf 1253509)) (node (lf 11068532865973856059428) (lf 1135033561478119468) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114947140) (lf 1022435872064864268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 8191327224318187470862) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 927840488345157684) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 7896125296833490157620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 1022407286104293408) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 6125039690877872898070) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426501148682) (lf 1144040758115811430) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738356244527) (lf 8043699252721969889338) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1022435875286089788) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 8191345245313766752282) (lf 3326217) (lf 3326217))) (node (node (lf 105563922038928) (lf 138552290164766) (lf 105563922038928) (lf 105563922038928)) (node (lf 918844288368394372) (lf 8486484170782192386124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139652943757518) (lf 7969930265536739541004) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277113) (lf 6936804525309719674918) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8117423177522647384120) (lf 1138823)) (node (lf 810742502202318980) (lf 1144008871808188460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 8043744303011894837332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 663585) (lf 8191029986742780477454) (lf 663585) (lf 663585))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1144019866924613678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 1044959917650018318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7010483405318030360596) (lf 1941709) (lf 1941709))) (node (node (lf 12147957909) (lf 981886982408585274) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 1144013269855141940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311307530437) (lf 1022420480512458788) (lf 119311307530437) (lf 119311307530437)) (node (lf 16376463576) (lf 6936804516513626652694) (lf 16376463576) (lf 16376463576))) (node (node (lf 12684894357) (lf 16911810590) (lf 12684894357) (lf 12684894357)) (node (lf 12886466746) (lf 9371927876426256826426) (lf 12886466746) (lf 12886466746)) (node (lf 6241869909) (lf 1044959921273897028) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7010609512704666730528) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3342673) (lf 7969876248729490063420) (lf 1155205)) (node (lf 3825541159) (lf 9371783753541599313964) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1135033564296691798) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 7674566188674247294990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863667727) (lf 3277185) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550824083) (lf 139646433263662) (lf 12550824083) (lf 12550824083)) (node (lf 122609573945487) (lf 1022438071625023508) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 7305739396888977145876) (lf 16040911055) (lf 16040911055))) (node (node (lf 117657878806662) (lf 138552156397644) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227823600260169882) (lf 138552155930678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232775721031) (lf 1130507971215212582) (lf 52232775721031) (lf 52232775721031)) (node (lf 1139548161054703804) (lf 8191237156723686408214) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18144022454287) (lf 116553870131230) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115691421857) (lf 8486430120989594075200) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826911) (lf 1044959923018727518) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7969885240535582031904) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335889) (lf 3539291) (lf 8191246185913173721150) (lf 335889)) (node (lf 3154485291) (lf 1135020367338389548) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022401787203895308) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 7969849201842958352398) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956877) (lf 810742499852582956) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 837768493448773684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448521) (lf 1022439171270885398) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395718072385586) (lf 7969930269934786052116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 138552827486294) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 139646433263670) (lf 16980091067) (lf 16980091067)) (node (lf 972895731106496662) (lf 1022421581634715708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227907) (lf 8117288053041151606810) (lf 3227907) (lf 3227907))) (node (node (lf 52228882882575) (lf 105559827677214) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161633475) (lf 1135033562820296768) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451359) (lf 8117288045344570212364) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506479) (lf 7305739405685070168100) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384593) (lf 3424615) (lf 8191345269503022563398) (lf 1384593)) (node (lf 11611234445) (lf 837768490630152238) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082829) (lf 1022398488803180558) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 6051207677487115059220) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 9371864822732938641460) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 7231844335302459260950) (lf 2072821) (lf 2072821))) (node (node (lf 14698111115) (lf 94561087356958) (lf 14698111115) (lf 14698111115)) (node (lf 35738356211743) (lf 9371864826031473524794) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357895706) (lf 1044938474623098940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260685) (lf 7231862355198526914592) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 138552692867102) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 138552156127308) (lf 1630279) (lf 1630279)) (node (lf 6376103969) (lf 5534689832924518449166) (lf 6376103969) (lf 6376103969)) (node (lf 3440955) (lf 8191183122324250886182) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 8117450199120411656248) (lf 1204363)) (node (lf 56628540203047) (lf 7822230229749414133804) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1135026967092609108) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 7010456380421731205134) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1417361) (lf 138552155930670) (lf 1417361) (lf 1417361)) (node (lf 52232238784583) (lf 1022407285298987028) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906480301) (lf 8191075026037589147668) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 864793387331960886) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705007239381) (lf 1022424878559035428) (lf 134705007239381) (lf 134705007239381)) (node (lf 15571026104) (lf 8191183113528157863958) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832607393) (lf 864790088797028382) (lf 14832607393) (lf 14832607393)) (node (lf 17047224511) (lf 1135033562417643578) (lf 17047224511) (lf 17047224511)) (node (lf 1567303803656110156) (lf 1022439174492110918) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3162395) (lf 8191201133424225517600) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8117459208518689669180) (lf 1105927)) (node (lf 7046897705) (lf 8043645201829859950636) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 138553095651418) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999238) (lf 6789149494732342476814) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 79174434898054) (lf 94567060045854) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286613) (lf 918833285130797108) (lf 33538930286613) (lf 33538930286613)) (node (lf 131406606491791) (lf 1022405086409916438) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958097) (lf 8560117993903508357140) (lf 1958097) (lf 1958097))) (node (node (lf 3825410071) (lf 981897977524863054) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 981901273039798326) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215151174) (lf 1022438072832983078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 8117504223624242528278) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 16911876126) (lf 34636831121431) (lf 34636831121431)) (node (lf 12953559225) (lf 954868680830386240) (lf 12953559225) (lf 12953559225)) (node (lf 6376087583) (lf 7674485122781442850828) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 8191291205416773091360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3375457) (lf 8117540274411494113342) (lf 598057)) (node (lf 12550774955) (lf 1135023665873322028) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1022418279878557708) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 7674728318260832927758) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 138550008913964) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 941365585509941392) (lf 846761398985261082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 6789095455934860443670) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1144034161180262490) (lf 14563942553) (lf 14563942553)) (node (lf 12953559213) (lf 7527136375461634375738) (lf 12953559213) (lf 12953559213)) (node (lf 5973401685) (lf 1022424880169648188) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 7674701303260138422298) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 981896874993221662) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97926090784102505085681668) (lf 7896161338824648720460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 8117306059743079727116) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473717) (lf 7674701308757696561188) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646761) (lf 3211625) (lf 8191345279398627213400) (lf 1646761)) (node (lf 11611185293) (lf 102258474139694) (lf 11611185293) (lf 11611185293)) (node (lf 121510062301381) (lf 1022407284896333838) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 7010438369321756573716) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 1144013270459334708) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710617518104) (lf 8043735278220454035508) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 48933972369429) (lf 1022424878290599968) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 8117288050842128351254) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 918828887084204062) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823350956063) (lf 7896161328929044070458) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350219) (lf 1130511271360757822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 7010510433512864399392) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 119853479051294) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1135023668155023438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778321) (lf 7010429358823966933006) (lf 778321) (lf 778321)) (node (lf 3244349) (lf 7231979452087373643814) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 8191345261806441168952) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 837764092583657516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 1135033564162474068) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 8191048001141289992206) (lf 1859747) (lf 1859747))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 116554944118830) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1022420479438716948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 8117306064141126238228) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517438318590189256710) (lf 981890280943468608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276715) (lf 1144016568389681206) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510330671253) (lf 1022438072698765348) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 8117414151631694954518) (lf 1007675) (lf 1007675))) (node (node (lf 14832607373) (lf 981883680853491742) (lf 14832607373) (lf 14832607373)) (node (lf 4362592313) (lf 7822338327135587500096) (lf 4362592313) (lf 4362592313)) (node (lf 139103053766861) (lf 1022439175163199568) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408159) (lf 7969849211738563002400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581639) (lf 3539287) (lf 8191291220809935880252) (lf 581639)) (node (lf 15637749927) (lf 9371810775139363586092) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 138553900974180) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 7010591488410552565774) (lf 1908841) (lf 1908841))) (node (node (lf 113259295359110) (lf 113258757996574) (lf 113259295359110) (lf 113259295359110)) (node (lf 93091568025196665124454420) (lf 1035926877187260468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297806) (lf 1022420479572934678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1908945) (lf 8117414150532183326740) (lf 1908945) (lf 1908945))) (node (node (lf 5972893717) (lf 138552290631758) (lf 5972893717) (lf 5972893717)) (node (lf 106115557187757) (lf 117654455762998) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610110881991) (lf 1130506872911527992) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204511707358) (lf 8191345243114743496726) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 52231030448159) (lf 1035930175722176542) (lf 52231030448159) (lf 52231030448159)) (node (lf 869299194305118368) (lf 1135024766727143488) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8523604047) (lf 5903633720499123699724) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 8191345248612301635616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253511) (lf 3375461) (lf 8117459212916736180292) (lf 1253511)) (node (lf 837764100167843978) (lf 1135026964408254508) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132727140421) (lf 1130507969470382092) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 8560181040999756775438) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 105562176487470) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 1135012671293751348) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7674539171474529533974) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 16912539748) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 1135012671696404538) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 1130512370738184252) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 7969930273233320935450) (lf 3211529) (lf 3211529))) (node (node (lf 4362346527) (lf 954876376337989662) (lf 4362346527) (lf 4362346527)) (node (lf 117111478853827) (lf 8043744298613848326220) (lf 117111478853827) (lf 117111478853827)) (node (lf 1144036915530088654) (lf 8117423153333391573004) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3473719) (lf 8117450188125295378468) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1812045835) (lf 3342697) (lf 1812045835) (lf 1812045835)) (node (lf 15906218125) (lf 16911876142) (lf 15906218125) (lf 15906218125)) (node (lf 121510062301325) (lf 1022420479036063758) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 7969669061156398088212) (lf 2056395) (lf 2056395))) (node (node (lf 7748434236364146507923) (lf 16912539702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 8043744285419708792884) (lf 12416622761) (lf 12416622761)) (node (lf 48933972254741) (lf 1022438072430329888) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 6936714444521079078934) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378011) (lf 1144008871808172062) (lf 14832378011) (lf 14832378011)) (node (lf 34638576082975) (lf 1135023666812846138) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245066907) (lf 972881979761164350) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8191102054232423186464) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 126450683117598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497987) (lf 981897975176052814) (lf 118210990497987) (lf 118210990497987)) (node (lf 761945) (lf 6124994650483552600078) (lf 761945) (lf 761945)) (node (lf 3473729) (lf 8191210143922015158310) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p31451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184c31f86bf1a5646545cb919923371d1c5af51998df61a6c38c8727052a28b4542824f233243e410b8b1ca3331c9c1c38b1ca32b328435f8d3f0caa461c8ca8d02a32f45f454651958caa461c35f87250e461c9c6b98d590bc636862af91949a0736843078d02a32b45f41c8518782ae460e06e80789ae70df46afc38114fd35666be860f19e934ae2da8041008e24544b284bd0d361bec47f893f06fa111c39d88a71146222c44f8871108e454c4a8855b230e251a650cc2d1a7e1c8c36c86750e4e1b4436087111942091c0708d5900f24354023896d122a18e44b28747124e0bf41db829511e634ac19b88d89ab31b44388872312d635643a389249ab31c9c48982fd076e0a544788d59066e235a6acc033006a35cc68886211ab134be10b8d2e9a5735cc695862b1abd30b66168d3f8cea1b4432986c108761c3a616cc2d230634fa8c2c0df00f134fe4ae895f22fa2f2a650c6d10e1e05643884c2d985a019c03987230dba1c9c3688c4317264614389815305a61d1c5868bcb052a298c10783371a2234fc15c8ca0a30b0c148c251938d7e1c428c8c6bf0e1d463e2ad85dea31b00ec3c6811ea317085c8bfc7230e4e0e441138d2e905b1d8444b882c99bb0a5c03c47b3912e1eca616c3310e4a1c8c38c867f0e4e1b446218c37172645fc50085cf02be33740c3818b23161c44389863f0caa194c3258c3f0d361bec616873b091e228c5f7889f088a211c3f685730d9a0c3a8c5c3b72309432639190c8a313035403c4cdd8e46310c3938b9322fe1c9461b8a0102be33741d68392a30f13742c7856a985b1bec34d895f12ba461c60484cb09a22fbc03c85b50b2211142af873b185a228c88f915ca30f1bec34d861512be25742e584470e76229c451888b113e21c44239153185a157c2ad8079183613543e88beea30b2f2c8c1c7230e8e310a8c0c747179545fe1be8b4ca2fb0a6c14c80788a570c448b885728a47148c36a852aa2f7455c2c4868509e213bc12c8255004545e61e683c50a41423e1a5908ea2ef05f40c58fa0a2eb0abc1569118a2e71c74152815f213e15b48b8c7f51002213a42bc7230d5a1d02422c8571089455638291548deb1c8437a85a90e5945be06e81e6a2db226441c516b81c201e28b4c8010fe9459e3ef9165911621c2811c3d52045440e38f837d2205458e35280af051945862058636a2bf1c7c1b29102a2bb137c2d8856aa2b71c7c0af85b70add45661b49088903f228440f51078c2a441a8abc67b0dbe16228aac11b05d1454e1f9862ca2a30f84011514f8d1a1cba8a6c4cb0979452e2248488a29310e403c511d889a138c2cc8588a10b1c9c840832d210a0ab4157911c8f2f226c3cb47af8f5e1d8e3b18058a1031c9c341825b04ba42023f2c8970fc91fa642a87e8a28f137c29c475b8eb61f028a2c68f0d81450e4438666a2831aa439f513f8d2244f62299126a2371c9c37182ad055e446c2c5513b8e4e1614371832ea24b449441c51398dae1b8c2925137914221120bac72704ba05d419651358dea16a439851338d564362898c0f5025d44be2ab8538a25b16ac247512b89ca139c011512984920a72893c6ab0d09449644c88a488ab115422880228c631854318511188924442891c61b0c3e088a440c75b1102199a426c6670516220c44f87c88eaf1d5c4265121814a0a1a88fc89f108d447622c911b88ae008a88cc44f0896008a3aac755108d445e88588a4a22b187430f80229037222c40d5113846e08d47e651118d2e43623e8c4dd0b2615aa3acc7590fa1443e317910d8f96442e44c886ea213094c145510787e618c241dc871111620ea87cc73b21f20a2a882c6671096222c4435103854a0c32880c253054a0c5287fc4db0a6d206642288a1103143f64068874a1f7222c3e650f98f9a222c4534129817e02f400b806d025143de0768114a1eb0114110476391121d8a239c3c5081d0b6601a808908e6029a167c2cf0dae0b62879c04504760882878c78121df22743d5416789d216120b2c16700020592876c0c903c143ae07980f10dc943a61538326a1cf14ec37250cf8062054403c46338c6610cc86746358c3618d434250e583da0822871c6f305a5438602383cb0892103286fc4a709ad437630e83e6a1b74364342872502ed41f6258907ca1b31c9c12b8684a1af056421f90d4a19f011486750d5808a08f403c50d38b021a12868c44d0d09433e1128021082143362a286e4a197011c2198078a1931c9c1c950c78e461b92862c30721871bcc16b50c1831a064c16b47b1913a1ec285fc0450476089a406c89b101942f618a81db0fda227c3cf50bb86fe02bc0eb50b986060c1403c50b78e361bfc1c4873aa16b10f403c50b3911e22643f750b180da1592857c55d0a9542b645087ea90af228442b47558eaa228a83fd07f0b15424630986eb0d124242855c2a705ad42a6390869506be1bbc39750a78e4a11342c450a582260692851c2fd05a5428621b870ea13f057c18a509d8236075284dc72509d2175c2298582a1331c9427485d708a6162a84bc8a3212b227c3f6509385460c32848c1fd0c4d423e12b832aa11b114c274858aa1170f1421686f107d1422638e815f0621421e3ab88a8a10b1624371832ca107165428350818b1241fe27784f1004541f61e58414a0f716e422183f3093d) (ReplayFast.packedGroup 6 0xb3c16a88fd06620d4419e829f0e06085c46b89130c5e093c38f837910dd22d64ae888783fa21c614a88d690df34441864325804a192c4b188e10d3e18fc4ae8613051a249419288fd0e06085c317886f10e2226444587cb0fbe20e447888e100ca00bc0198069053a0a2c1268253050e0d14489483985420bb417246759f3a18247cf428fa1f61fc205dd0b30d9d01ae34f8703042e443c147402592ba00c40178033051a01ac36986e10cfa1c4401283bd124a02ec16b828711e2235c19c81fd1a1d02ee33d86df0da600c40178035032e05f4294849122ae25144978d3f07aa362a012c03300d6009430d896300b6003403488e10446341c10b88fc804b01ac33986c112ba1b4c388861b12c622d402d800d00d2088c443893d11ae0a5449280bb0cea00943108d0503be231a05dc0650012016c41c86211a0a323c2fd80bb095e36ba49ec06500d209840fe829d05fa23c2443c643110b08b469c4025806200bc012803518c233dc6538d8f00fa04ec3208d769107357c02c483980d2016c30d800d0446019400480351906363c69880bb0c5612b46c2406b80d623f233ac02f006a03140618dc90c42374a192c36306ea25ac110c6a90e8101ae03586f311e2257402d800d00d20a3433a892511c2088433f8963042e1c0c34f88c7070a20e44b5871b0b861cec19288a6907300cc3548741052a0eb41c688d712260cdc0fe8fc2864b222c3e683248cff1a9c31c46758de623c4033806907360bb418388c70736019c0328033006a077c0f38f6b1f1a18847c1406b92ba019c032800b00b601a4146806b12d64504354870f0e221d041d88925118e079c0ef88fd060e049c33a811b129e439c153838e8ceb00cc01a8efb1dde188477243258d360a5447088d7070e0b1e10b824f051501ae463828d006a2574163893d0d561b0426284cb0e1e1c44192894f00ce01ac2b286750aaa24bc018867f12a61c66271859d0a5119fe37e871b088a137c2c8856b1092226441c8539023623f2192c675125e1a1c38d855b128a16541ea88c7064a254c22287d11032119a192c03508a613a42eb908d0d0a1b941928747122624941c183b1209919d62e188c6858f16fc1638747052a2492163c05b001a01a446b82c712c61a9c1108638858f238447e86fb049e1a8438d8387042e43e2146c2c7051a1c8c3a3896a851b328435f828c8ccf156c2a5462d91162192146c2c7005e00d4650864b0c7e30b439287230e3219fc33a8727091a184c4a9896b1226258c492892f0df61a6c14a8687088a235c47082510702199c442888711062264445889f10de229c3e4862d0e760a341f785cb015212f449e462d8d3618b23b0c8970ec20162416c82d00b1460e0dd8987070226ea8bfd18721de1c4a3c5c89b0f1543be0aa91829b03227c44686ce9afb126447d4781913a1e026bbc0590132357e695875e9ab3039408f4c058b6216cc2da8bfc97f32fe461485b918092fe62dd85bf17f134fe69f858f0b222f6a69fcbe90b2a305a697c14d024d1dae877876a9a2b34541c0836b15193456559836717a533d658e8d5f16a9330e37d870316a9317e15182a515811f7644c87dc98071bac447c899111e1b3a421c89710851dd63d486d191361dd2163cca10c9619546168d3f0e461c9c36886bf18061c4c6ac82c700be01b4098830102aa0544182814b1b420a741c8917f1b0235f467a8cc3194a109c06680e518be09d46a983a7179e2a3410b8b2498bf3294014803d04c23454697822d04f6016462f875f113a1dac3c0809d1aee04126d0cda123172d7c1be8b249b430dac1b88b1c9a5f33d468a8ca51aa60e9c15d8ade99031bec34d854f19021532681c6fb0d3612fc25e8c818b5e0fbc39d91170c590b1e32a864b0da21c4c6ac8727058e0ec48be90bf122a259447188ff070234ba163c6550c961b443898d590d7e1c9c68190bf1b420b1c5cb8b5f150a2c741ba918a858f42fc6d0807901a6037406c80c1058e465c5e78b250702462a163c7230e4e0e44159836b22fe36046be8cf518be320401e8427074e050c013807d1aa60b1c1648d15194a08b402c875f113a1dac3c0809b020e35de22e83d509ea0fb46bb4da18e461c9c1c8896511c6249c47f83751a5d340e35f863f0c261c6436d867f0cea1c9c68180792196010c020891512ca238c49388f30a9e12f434d86fb06ea094c19982a312a224fc18691531a2345943f84d038e4e0a5c1b0820f1a062d7c5168ad103fa0ce46884d038e4e0d843a38a3d15be0cdc6814d598e4625b46ac917d0e461c9c5cd8ab317a60d9c622896d23162d526acc723156631143938b9b060a42fc5e98b5507220d9c6974d0383fa3442601cca10d7e192c32a863f185a184c69f87250e4619fc33a8555180630f44b68c45230e340c2d78d590ab6158c61985df00f2137c06984bd15660fbc34f883a9ab3328432a86bf180634fc391896d230e340c3928d5900f2157c2f1483b8e0214dc41d862c9ab3300c3918d3f194219544b691870e4e2e6c35f806d053615945e98ab306ce36846ac4d038e461c9461e867f0cea340c2d985b1181a30cc25c84bf0abe034c8654d2b913a1daa601cca10d7e195469f87250cfe19d43938d2b171a25548ca85af0b7e16ec6018c27097e157c06980789a57328432587270b6a19d433f8719185a)) (q (ReplayFast.packedGroup 6 0x1c743e848798876437a188c71f0621188e3098622820700a4081420180560802101c02b040507fe01581fe87b300b41ec43d7805a0f5a1edc02d07b5026601380988137009c04d409d804e0272090c03b0241047e01d811e824700ec091411d80760472058c039016102d601c80b4816700e4059421b807a086a10ec03d0439086601e8218820f00a408343dd805a0f72102c02b0409087e01e821e820b00a408243f7807e0fda1fcc03f07f10fd601f83f487fb00fc1fe43fb807e0fea317c6150c5d218644f8860800f222400347b591121ed23b7c8890edd2176444887a8ef722243bd48139112204a3a7c8970e9d204644b8878900f225c403478f912e1e3a3c1c8970f05200644b88108fc320043f047d990021f623e3c8010f8d1e9e40087a6907b217441e483590ba20d240ec85d10391e9642e87a49063222c8a147d591321f52405c89910611ff63fe880a90fb1ff443f482f8ffa20ba40bc7fd102d215642a887c8ff721543fd47bd90aa1ef23dbc8550f6d224642a88b08e9b22743a64805913a20123ccc89d0f311d2e44d874a8f73226c3dc46cf912a1b3a3b3c8930d9d1d9644886ce80b31d9c02c475f8eca01623aec75f00b11d463ae8058800f1d4400347538ea6001a3a7c74f000d1d363a680068feb1fd440088ab0e75211e2e7838302be0c3c366871b06221994364865f0e76228c44f88470ae50c3638f830c862b1c7c18a430f8e3e0c3a189c71f06251cee38d873a8adf1c742b745738e3a15ca2b5c71d0ad515b638e856c8ae31c742b846258c261892313c6130c4d4676023919ca32f01048cb4ee58c3a3b92697c0431a5d088639182208cff186c33f4d5f8996357a146c7210519423e393908ea29f1c848a751418e46450211cc23921e944d63909134a1ef00c487b4473808e11ca898c0432261059e3928166a1d31c9c874507d808e41f2872c23921c918ce11f8632844b01141124229808a08a2208c047082110560238414881f011c207440d808e1032209c04708251d0e39187428e831c8c3a0473f8e461cfa3a2c7230e89089e0228226841300cc10445878e4a161a2c2c7250b090cbe393832e8b171c942c545838e4a160a2c4c7250b111cc6390873083f3187c0fc43d18c3a0f4205fc041017d18f630d863c8257010c095412f808604ba096c043025902f602080bc816f010405b40b9808202e2053c02f014d04560188114824f010c093463b8c3618ea31cc61b0c7118de30d8636841f00cc107420b8066082a106c03304190f9e01a83e687cb00d41f243eb806a0faa1f4c03507d10fb601a83ec864f1c9c19343298e4e0ca2195c72706550cb6393832c8e6b1c8439a47338e421cca397c7210e5d1cb6390872ca23b1c9488e4ca1806632828abc72522ad448e0229122a1bb00d486e508b806a422a3a5c74b000d469e05b808d011f023c34251a5882218741e686e4a3471b9407f919ea34319f412e825b0dca13b627584ed004540ee81d8f910c123e4a81dc60f0c1a40ea8cfc67d0cf6025488a5087803e005c22d4fcf8356069404280a69f830bb402d81fd1f9e18ac7e044a18e361a84250873b104f421c413519d8796103a8ccc6d30e1d465e04780b8a32b1a24133c1fd04cd45862e185b513f5457e38e871b1879443e355861b0c9645827b4cf69008e1542859c443098e1282849c6f10ac61c4a846c6fb0dfa30ba7f1d0791fc61884832504f8a9a413636a87129f971bc42ad87129f1b1a8c34d8ab09ed7156c2a84f698aa215341e6840e9e931c24383815a9df713b46d74ee5886210dc1e84dd3829a052c3894daf8abe153a6bbc70f0e2205641834d5f8d56112425f4d398de2138c3724d09979e0fcc5df4ca180c2004c1054c2d9ca6415424c904e92d738ac77781c11e9124f67a78ef7038238ca489c6f10ac21c3a450c6ab0ca6133c36047eb8c2a1a7c38187ea8f9b1fc444587cd051521c623690de8fd7085c317475b8eb61faa435c61310be1f4c31282bd0c7e0bac38843518c360d42432cfcb1dfe0b7c7e147d78fae1f1644587c4904b1bcc85547ed84a6424a1a8c64b0cfd09b61368684864b084414542239116209202dc1fd10c900961a880250c96258c31f895d0c2600c402d800d006601a447082230d3e0c943f688fd0e06085c317886b1142217c43886f305fa0b3c16a82a7075e244c1bc8fc490e318fc4ae861311e21bac312868910e1221e15886e48fdb009432589630d3e18fc4ae8613006200cc47e8703042e18bc436889f0fda221c47886f305fa0b3c16a82a706620a7c48989258e3e094c1bc830c916b459c41c488d806200cc44648658d12184c375833905420bb431282bd10ca222c3eb44f984a20cd48af4351804a192c018805b001a00cc03488e104460d4445a84f911e2223617e8353059d13e6012864b12c61a7c31f803512ba184c01880330dd623f43818217054234247e38e990c5e21ac43688a1113e217c44686250d9e1a1c26c84f9125e251437885a70a5122d61a8806900b60094325800d044623844b180650066249445a88f111fa085c7b483a71f86231e1ad829c916b24941a8806900b60094325800d044623844b1806700660acc47e8307042e0bb47e0486f84ce218e43188990f850d46012864b12c6238434f863f12ba184c0188033064a22d447886f305fa) (ReplayFast.packedGroup 6 0x4ab415087d8a65318b442553278c46119c992c81d10cd42861f6843921414c8e122820ea64310e41f6531f89ca1c3c98ec43907cd4c6e111849e8d87045c17345398d8e1b0c36286e70fba45b4173853905d61554389483b87e620ea98cc251061944ae37192fb22560cb298bc38921394c560ab931381be079a988c2ab02160b4a987c4e30b3a4872986c17122394c2e0b8924389d24822439c72724851f863f5821710e61f84174530981f234ba983ca570b1e297a982c655004a01e207cc0f701f24c0e38386e4a603070495e52ff857207fa97ec12b0efb03e407b86e48927205c3be448b8cd219dc2464487892619bc2454475890e11d434252fb855a096c19652f982060bcc970c7e90f0d0f5e20c83c1020a4b841eb421b8c56086a97bc02701961d4297ac0c9004e00ec07292f3a59a1d72978c15501a2452235cc6b90d661a12977c2cb02294bb640b87948983040415c84ff0a4e0b5457c44bb89761302975c3d70ffa1dca974c43d087601dc03a83070de61c3a973d2e1020916662268598a5cb19a433b848ea5c7169c29252e18ffa1e2296fc41f0ec1120637b873488df11bc2408684a5bb04fc072853302414b6e8b28764a543033c95052d981ca0412000c1030002026296bc54302554b560738104a5a712ac2a4840ca5a32254967c78d259b1e0408252cb8ad24afa964c7b70f0d4b1e16f81eb04394b161e283e8a57b01f495e52c382064a2408f52c180da135a95ec0b3257a1dda95fc0eb02c6047c3c7879aa57b34ac04d52bb81064ae606780b8a56f095c8ea834b054e0ab414392b58482082a959c6f902264ac616982d7255f090c10452ad85420bb415e52ab81ba4a6a954c1b5026a4a7407587790f1e047a8a4c03522914a9e56f8a3d066e2d7a952cad1066a286a951c339066628b2950c083014d4a7e075811ca53b0204059529b82aa079a864c0d3219234e294cc75f10aa192284fc42d213d4a5e0f581fea52b09dc104529381a60a72948c39706514a3e0a4812ca51b034405e528b82064a263c0878ca50f1abc342528587164a0e351873aa5030704714527f8f4e20a293bc36f24ed49f6150922ea4931a1c924527b8ede1e1293cc2a306660c3a93bc11b0e0a49ba93ac6ef0e1d49ce34a834d0e5d49c607a812aa4df0bb415082e6a4db0dcc1279162a4d7095c1a58326a4d3046c1735267871e1d02932c60908cd47ee2aa91faa4c71be43724efb8d463bea930c6af081618da92fc1fd0dd6189292ec6650629496e1a083bea4171b2439d433f867e482a92cc6f70e5d495e377872ea4ab1bbc38952538dee0d54397489b86fe094c44d525181920272927c15f062549360fe82bca49713742b6524987aa189a923c397245949161a390e8a45b0d1c9165243854e468487444a3888e1a9425141d58236077c0ea5241888a456a91fc4550d0948f68d0832c8cc319842b5523b8106008a91cc0af00d548de35090b6a46b1bcc17e8712a467051c09352318e06085c3f59167a2ce0b92917c6150e06223a916c2a7065142f635290bca4571be40898526a453097419547af8f5e0782913c0af0d4a42ca8f6d1ed0a7144be08d870509b644ba851c6f32145451e08d8705228d4896152830ea447053409647d98fb21b3a910c4490bc1487e11e8226a43b1be40898524a4370f9c291521989c2149290bc2a705a547561a591d49ccf3cf40da8e66a42b0524093521389ee223a908c44d23fd483e0b89208a41b0cd41288310a417095c1935209889a16842c45207854e1b92416c82d0991481612b90e8a2570974895520382aa01e2900c33d21d147fe34b80a5091d47f6376888ea24b449429c51fb8c7e1c3a8fcc7570ad947de0898564a3eb05c484251f3878a10328f8c1ad0a71454608982a922a214a28f7c6870aae1ba426d859510670f542838467103620ca8f6c83d0ecd47ae2708520a3d3193c31b51e7847e43d28f1c6ef23c547961eb87fd00b1478e1ac85a30e6147863ab8766a2a70f548a951df811602da8eec6ef22f610fc38951db8de2158438951d981ea475e0a58126a3ab095c19651d3868e0cb28e8c247060d473e29b916d1091473611887608feb0e0c3fa88469f7b07f44354f7b9ef618ac7de51018d0e44028a9c59322a61f428e5c8a3223e1f428e4c341064d420e1ea855709b61ba484151c78e9a1dda8e2c359069e0e3a8e1c1210f161d428e0c08b017d46fe04580b8a37b1644222888a8b3316648ddc4e30b0546e626f91b78b2246a28dac6232367141c349c83510cd167e349859f0e5922662638898a363035405e45a58d26169439651af8b561a4c39951ad8d2646ae2d5872ca35311142b551a78482083a8bdc6ef0e2145ce26e915d888e15aa8a9c5072287202c424512181ea049a880c3d50c4543e61298314a1df1ac439f4823904645b429b50df81a602f285ec24f106112ee33b84baa13f0f14208507f8c7e1c423e8c4450fa121ae375886a99031c6c6404d038e36340a83dc72522f514ae38f852a9df71c6c87c4d598e3e42f269cc041234d20ee30a883a91630dec8b9489f8e4a41fa035c61500d52276380915291371c7c84f48998d3a41ea092c1251df5225e3928d388fdb1c7c3f6489580763562449c24721dd222e38e915c9113052c1834129808604a243fc697224121ee1bc91008fa3))) (q (q (ReplayFast.packedGroup 6 0x520621a84d68feb173c3fa51538dd2454aa3fc2a528fd46160219184a79704f49e553e1818e4f829f1c0c727c54f6e21293daa79b04e49e653ab845a4eaa9fbc13b02094af606192bca5e3092c978421b8462086a97fc23325fd489e2e09226a777051c9fb5297845a4a5a9d8c66b27614bbe0a892ee913b1a7444e52d3885e4b4a94ac241252948de2ea9236912b04cc44a487b8e3e21ea9bac0d327754b1621692c4a3e710dc9ba466d885a47ca146c66d051911ce2168472a1cb00cc872547f84a20df4186545b836a06e472251758556516a88cd11922ea05a4196547d8fe61d5c2b8547b889a16842c34313a2e20c4aa3cc359229d51de1f3801b014d51d66c087db05c951ce21784ab082551c603b807104ee4a5400c80a6a8df00ec09c8760a8db01dc038829c840307ac100408f81a602e49dd808ea8d7035425791bea8d308dc0a28760a8cf034c8ef54659a5650baa31c4af2361518600a83e6a8bf055c06f9148a867036ca1950b5849242d2048c09301221a12a2ec4770a2a5052a2dc2a90045516607084d6847307b411c53b9878a4ee2a2bc4af28ab035426b54538d5611243478684a30b05248c252078e4e481aa28d1d521b2513e0b68169222951363478d5f2897034c69c54498886119aa23c42f081d1cc63778730a88b161c2c484e90bcd510e98b87a7115642daa20c64b0e2d50ee30e83e883af50ec0eb543f81a246faa1ec4e90bb2160aa1dc7a5115150e612c8094a86f1b5438752cf81ca4b3a96cc13325b150d63108c10a86711ec0535431a72e0472a17c07d0186026a138c2710d09502e24b940aa85b00b42108762a85710c403c53e181024f82a14c70b21d5509e0e393e0a84b12d495d5423902e0162a10c0d501714b8697082f8a83f0ae417c541da5da0fe29ebc15727ad506e15590e2a7ab0fe49ea83daa83310e41f45417886610429c4c15928214b369c481e0908315649668840a82b0f1421683e4a82711ec26b5411886e1592a07c0cb08c2026aa06c07f01351d162ee8744a817106c1fa5409849601e2a03c59d280b138c2c4540381a2500625780bca72f1fa43c952cf82664b3c9cb53ff847a0c1a9fec07d018602ca9fdc43108194fe612290caa7ef03b409553f589c61612465c8cd119601e296fc03f25bd4fce37982a721cd002e005801100f10026004800f00f100066958000a7e3119404d53ef8876037c26b43c7878e0f9a8f2c43b095614fc20642cd807e0f048f242c3822a0b0c16686e4a7db036c23d83e700360f1c05382710d714fae09d92d4a7d3021c0448684a7cf15049ec53e5887605342a08564a7c7126c0de80b2a7c3126405953df83824a72979c02925e54f76014813f084e4bca9edc3c10c560fda9ecc14d24e14f5e01780d700f14f56402880e8e8b1ac43a253d386660d9c3f653d18bba43ba9e7c3c907d54f36299811ea797039c15c8102a79301b403a868f09ad4f1e01e841f0c561d7c3de821ca32f008400e83e900ea0452259c4b3232d4f1607a8d2ea16301c485853c3845a07ac10153c189c2156c3788526a5a304cc07281c525a14efe26b93bd8d1e12429ddc08d017142d607090b4a77310d423b851f07c91a5634a86d306be1cba9dbcc990c5632a29dac08b22294aa606292a8a76319f49d85399a732342c69e82bb19354ece0628c86a7634e7c14353af856e04f408153ad82664e5e072811c9a474e546c784211b4522169cb88851a454eae15d9296a7531e1408240cf819e4e9e04180b6a74b00cc0178286a74703249d0c07f01314e7e30f92b4a73b0aec57c539b85be2ae29ccd399193e0ad464b5399856e0ae46875397846a08c46835395885210946c347f78f061fda9c8d3910eb94e4e06480cd18c900063c08000a7231e04083538f85964d7a9c6c03d007231e29b7c43126dd4e2e654853319214e263d4878b02394d7e30f935ea70f188467b5385826a047a9c1c03f0076331a9c0c6df0c3618742a7854d0956103a9bfc50315f1366e6cd860b0c0a36926cdcd9d0c02366a9b9d36d26e54df6122820aa36b1a1c1ea91b4a6f74de467b50dd8c3a0fa42d290dca6f3183c6c353778c1e346a9bac61d0a2a0fa29b9ccfb0c1233f29b8c8550ebd4dbe30d861d0a7e10429b6c60d0c1e366a45ac70306da1fac10b88b4a6d711dc9b4c43507cd4d9e16f8cb687bb01643fe83dca6cb05641238078a6c7036c26b53618ca61b029afc24304154bd609d823125e94d7637586210579369e6758ce705723252667cd971b4e14cc667535b84960c1a9acc6d30e590c3e4279169061d4d5e0b7816b00454b5e0a692d6a6ab08f411250f7828e43da9a9c23b049218ea9a8c2ad04b60c9a8f3c63d23ce18da9a7c697050d4d3606c80e1091942160b885a121094d2e35e86b70d09446e371911aa6931a0c12d825d113d4c9e1ea9326a68f11342c153458486083a9a1c01d04154cb61a8934104764cb2939c6ef24e54d06353864b0d811e7629384830a491dee3bd879ca4b31a341a4c34924b1498e27092628fb307f43ec489d8c2a227299fc6ef229d4cf637185750afe4204197533b871a1d0234cc6990e814ce608d8ef8a66f052c096533580da049a88dc58b08b2446a999c40b0a954cc62bf90848b4b1bc42d2532f84820a72996c0e105394cae23384c50d814ab631686248fb3) (ReplayFast.packedGroup 6 0x1834307959120b2415421d80e10e86232aaccc0d328961aac05e55978d1a5656377872cab2710dc01a804101a64d92ac8c3a1075240440ac958f8c1a4162ac6c2af065d1f6619c87d8ab1711242658488ab13085c5e851e18e3a46f426f91e0ab0f04540d046f982261be416b5585872e49aaac1c171213156061a381130df2485aabfc4df0b8a4572abec3d3020214a2abdc883274543c68788106a26b0d7489a557981ca4bcaabbc445106155d651f81fd15c1434639290d0a84f0204a13553d8dfa54f2908c5a12421492637492488c631bec31854e98d1e53a2880c6e92201497e344925ea5e3010497844c185d613028a8c6d722a155ce3439448aa4b0a94a928924aae30a547e7556f86f626424c3c379130d20fe3ac883eaadb10ec26b556b86f655aa904c6d5241155ae1bc8990aad3094c1478924aacf132c25c51058d124412ab2c359235d558e19b8a6aaac30a941bd81ad062951261ea84c72891557e2ca8bf49c9f3e7c0da8e4eaaa70204aa9555d8efa049a492c2a512494b0e07292c2aab7094c186555984aa43d2aabc3c507cd497684a911f24b955563c192d8aaa7070495f55518d5612f291fc6ab247d553e2ce93f4a4bb49742b9554d886e14a23aad53f0b961d52aa5c3d30a515526239854eaa8f45a445587f30eae137c2e3873b0cba15caaa2c5b5236d550e29692beaa831a3437a55218d565482a9fc6a10b961ceaa9ec6a10ba21ceaa9bc6a32a6d54ee3f68a0caa7309ac13c8684aa6f1a8454d553581de526a96dc61525b61faa202c64d0d4e101431b54c38c260f54a61444f8142113c2475501aa0253c2a99c257053954c62298582aa5f0a9418a552d8d565132a95c01100be0452a94c6150d3e4412a93c40707a105ce15781730651549610b87ef0fba0b92a91c3590e6154862659144a95b1df40974d1190f634443f546c385d61b0a999c71f04a2110ca56440b88164ccc9e28552aa3f08fc113551d90c64652a8dc383263147c62e991f0a397173c8e5928489030d742405519911e450e424856a8a1314248a1856aaa2f1a3437b5515a15a217a37bc6f706ba1cbaa89c7410e861ac42f05511a13605fc84c53478b424d1aa87c16f08b2162a318c69b0c6152362d0948caa1b034405c550b82e24752a84c17129114e96341845708b24e9401155018cee5402a83c5d922815416346872caa07160c0c5858aaa0313a42ec858aa87b50f433b94f0a9ff00cc01882d6909b185434f821710994cae34383d5088a1aa434691410b5e1f44425862d1036440431f932aa9fb1d5c3e851738b9645ca330d11f0cc11d563aa915ca9f710cc2a854f984760a72a7bc5db21dd53d61a39084a9e71b4c39754f18bb21cfaa5cc68f099652e2a77c783279553b68b8924aa9d7394479381b51f4153a626594e788921232295c44702be0da42e6852aa9cb132c22491fea8a30d6c153825728a221fc1039118a9c710d41f6528b81ca04cc94554e1a97a1242a6fc15703cd536e2c794daa9bb10dc1f6518d8e9a04cc8c6547d84a20cd41b4947ca9b716cc8b954d98b6e454e26e9152a983110ca6054d7889a123aa6ac171068e069aa69c6150d3a111c41854d18cf61b928e9c6f3054e46848e954cfa2ea1b92a66c4db22191b2e33186cb0619474e15391d2a4d30a843829268a9970114023863ca99317348b954c787de18c2945d28b023949e6014802d0a15443630a910c910f45c493c4693803e008444346278d26189aa62c71f054a13e438280baa987141c3b3c8350ecd530630a869d1061376e27486e48fa744dc3e94dd987d2121a2b8cddb08be3762189c3130ae14436380888e8c5f0a2c886862ea9170aa4a4554bf81de0452147c28f22c515c62c98570a9170954a4554bd8cde1a0c1435495a92a05daa5dc0a3014202daa3ec4dd02be164c222947d211152e6224848ea96752cc4e08367131d52de00f8176a96b270419a897ca9670da41b98a84a037406c2308ddca1a31a3c8684e45815e173472254b180e601b414e54af81b2029aa56c68b106152ae123829c9ddf081c1434e2b9c56073c77754a99dea073c71854a79c4e3bac0e78f96a8b738cc77b81cf1f7d392e7258f21037a380a725c1b9036a392a902d2051f163ba40e78e24a40b516c78b81bd1c0137467368e97039e37ca6dfcdd11b62073c6df4345868a48129a4d34922360cb2a3ac6150e06085ca3a457189ba11142b854a5a3ae049c08782d2a94719a433b8488a94310dc1f4549f835603647e74e499c923e540da8f1ea93b212c3e8549b82a60452a4cd1050ae1525e1e784f2a27744ec3418586a92b006c27954938e3a13746c0549185ca0a2c87d87de811b470405f808d065913c6a4793570b0a161c27884590045523e27784570b05523622680a50d2e1242a45c20703f1522615391d4a90f425418a5485a5f6475410453ed8672093c8ca4325864a0d42899c69108a644ca0ebc6a30baa02bc0eb873aa69f4ad49a7531985460cdc98c53058ca64c1291ec7272479320630a8c809a07185468153c788764fb2420c13f10810b3620c82cca63f08c49e342c382a20b0a287c50f263d520e2178564a5f304f497c51a18e4e46828d2c047234951a62159468a7e71c9c9f95427818e509aa21c5d328854c060619300a62f174c98b47e18e061f82998c5752661)) (q (ReplayFast.packedGroup 6 0x83495755e9ac2e0a9430d95e90662556c3f891650fd63114335869524a658b2af4c6d30cd61cbcb0496170c36187c11486e1052a5814168962d042e57a4683562d8c36310453495151625585eb0486d320fd58564df8217150d5826b0b81592c5a5854369866b0e5e582433986c1004a10ec4b6917cac5b0edcb0a562b8c1a3622b14c07500ee0c1a9dbd3b719655896b128d90ac43588467c5627883e10746d4536b8c3a4daab12cda30c5634d2b11c61d0b3a16841f5562199d218ac682561f884a10ac6c4561d8c36187c9aa561b9b0a188468c561998c2319c27f8c4aac2b582433582472c221bdcb0b896d2c29585eb049198ac2b582433586730d824ba4070802526c9584e4818969042e2392b08c6d31aed583e39781970e594e1e9c38d04ac1b562454755ff8cfa1b84aff5589ab122c9ab05c14b0016475a4c8ca81151e0dbc4c85609ac1a5824386960b060219ac8c480dd0d2a25b4982560dac121c34125830702aa582e35f9372ac131c3435f83bd26e5545692f95152631581e6c786bf26f544b633d866b2259581630f959eac0731842318d86abd357a458a4cb598b6355c2308d6291ef07f447b4c73996a31cc0da8cd2a24708ec891406580d2019414e560194d62e6c19a8bd2abff513c19655fd80de01cc0f355fb8c1e358aafcc6d30e2557de23d83e6abeb36543028d9099bb187c019824119ba0822af9c61b0c3a150c20855f18a3657729c3d38719cd57be0c68179233d57b638091e0abd7164461e54f38cd653caaf4cc4303fa29aaaddc67b0cd656eaaf3c2b5134d577e30f861d2bbd579633586d30326065439a55e3832a1222af0c23f224556d630d861d2b69577e9ab9156abbb10dca1d55db830604340cc919e84eb187c13a959f84820822886d10d0fdd55ee33d86df0cd618743698435086e123c29283eaaae733dc6308cdf019204ecabd5547892a02f29dac0f5276953fe3698710a0e353fc307860d20e153fe7dc86091f6921ce37994ff10e554160649449827607825cec445088e2e728c4c0dd2955453621d91889caf111c48894da922f1c2c8734911ab5a212a487c55b0e1d24362db856e9217194c32a8078920b41d4734849920dd166e2cd89170e8e2454a3c89048b37166c8a0490789d2575245cc4532a8d166e48a89110b362424346883b120e1bd42cd89090b5e017c03185550aca242c2eb9153121d20ee3558047008211248a6459b922a1254031805d0b36135c2cfc68f2b3d166e48a89110b3e245c37786ad137e16bc34695050d521b0431f859b121651242d589068b371a742aa855b0b36243448784df1075167e45c8737122212542d780150082010c03185550bce1794377855b0b3e242c1f489070b2a131cab983d51cae206c79581b510b61842356c6ad29955766355866f094e1b02aebc64b0c6d4fe601993f8abab010c0238552a38f471c05955d38b5e43ba0ebc38b03ad57462a0812aab9f0b7c10e523381da48caa15c04728555736224847b078a12f2ae5c5952ae5530e3748595298535661528d58881713a42055031a0623afc27f904284cf229c3e2868904a20cdc133475ba7a61d6c9f655c98b4e06aa3e6c69f0f9948a605b91df2451571e0d78e52ab4b138c2ce95a4aa8f1ac426145c78b8e137caa3925d062a228c32f873aab8b10bc20855c38dfa174c39d51078e02441aae0d0ad1249533e37987250cf61164a6754d18e4a53442c555bf8df61ceaadec57f0e7d54963819524a3fb13748fe55bb814212423e6c379124a085c3e64245848a0822988c2ad04b60cba957c1fd1a25441e34e9106a15702140114ddb8e4a376a817c6f32622042c95790aa9d7b3af4281902eaacf38c40e68ef4a9c31124ab351458d524512a5dc69729c1076e0ed85728d9b17041bf815f088e52ec3f8884b0d9952ee1bf8253297556e60af844721761e7c88f90950d9b15cc36690f883b7213c3d381daab6f1a9c8f344a3815e53242e684a2ab6b10cc20755ad8c2656b2881c44d0d1e440aa24c68722021654a2455b38912067c24655b188da1b02ad7d4590d812c5e1c08387162d56b634490bcab575484a5c94e501b244a2ad4d05b037639a2a24d325289156862db8b9884c7199413147a38f4652ee87d9162a6e30e341105265899611243558d5f097252ec96294e8a4171bfc39d4b858b2a136c5c251ef89ba0f542c9850aa20716842444b858aae141a418c71b0d42110c41887f1114e482c1864469888a164c26e868707aa1c6c3098b730fa2454c42588490c5a206c418880b220211a4233869b0a1608d421480cb027e2e1205dc71b054a02ec88151ed89b6155c38f82a502361c148f64d59823635625cbc6bb0d09128e4258223094518c601f803d0c612e462038552971752c48b74b7d8de21c4a4dfc9bf172d098e1318468937f565c2d585a3137d2dae263844323dd26fe5b5858d137e56845be8b8b17222e663e8884b103611141ea868724ca454a5c2d3710c8d2dce3e89329249126fe4df85c10b7a170c5b98b991709569e2188410ab4b114c2ed858287c30f84a4655a38a42064429355a1972e1a3437a8b96a81310f4a04559f8dde46aaaced0b12ad951e6377947897334f445cc559b89c2156c2a641f3847607cc87a40b180fa02c2ac8c561285204521d0c3a107524044123874703be) (ReplayFast.packedGroup 6 0x143d882190002345c1168345007a02ac67b8d2b18c2087c6ab83b704860984ab992512c060d560c58d8a8487034ca5540018082091c0028d2b0c3e00cc9af8209252a0acc1308c6100024e840998cdf276a3312055c0050f6258746988d170156318410dc21b1aae087e13293aa8437318400287b12c3a34c410c8d2b02fa065c66f8d8b2c065032055c193240202ac6ab42199b0e187c06380cb019a320c6308cf703264a549008d571a2e02ae13093aa800b58743c68101005234c401e821f198a04cc9bd83550eba00146c380cb04363182002c0051a62087c662813326f600a401e878d06aa1d74072824301821e34407843b085e10f46c48d851b1e4f34299862b01560fecaa38c82800b34c410f8cc502664dec014803d0f1a0d543ae81010432318410d80051b0d086e370861f019a33dc1239295032605541de90c4800b1e3410f8355198a34c43dd880f048610ec217843d1b1236146c78533043618ac00283f8848734c410f8cc50f1a039437086d90c361b4c6858d89270246946c292dd04864f32685cd31043e33149bd878d06aa21dc37086d90c361b4c3868d8f1a1614b48d28d850c56191a685c0e502662254090824385c6090a1aaccc50c36187420b834506aa1c346c7841f1b0a103c20884ab095a14b46c68c83039e22521aac4170dc21b6430d86d31a16362210ccd31043e3314099937b007a00a437086d90c361b4c1aa821900ea05640aa8d8919ee03243ae83451a1710749c091aa86ab1ddc060875d068a035406f8c8319ee06d40584345868a361a10cc21f198a1ddc10c8c83018602c40e68243aad635d210cc21906aa35d210ccd31043e3314099937b007a1eec3c6802905c608649d681eb0386074468b8cdf1b1a00cc121946b29e61d721aac24707620c1c949838f23be52221a2c4271a461c346c4421f843e35d41d8839725d219cc39f421f829619f43708363043e342c64180d306aa4b4c480838707160e041a283b7064e26a21a2c24706c652ac1838345162d4b4e339874086ab0d8c1b6837504420d5210fc3630ce6087c39cc7411201087e1b18d310f7619f4370861b0c3a1ce46c692e9077a0edc67b832726f64de435f92d3043e363a974c247029634c401e887700520c1c9748d872b1257446c4813f084e4dec3ae55d1a6de1c346c28d8f1a4618ac1188646a5d3052c12386bf25d203848cc800b2ba1087e6c2862b043e0df44df55898dc2187c36980cd019633dc630929521814dee1188d8f0d7e4deaabac52d0c36187429885351b12569c6c2556b876255ac64180d323be337c0d6929b19ed55ae0da92ab19ed4e5601e82310eb94dee6c3870d2ad5090e30f824304124e546c786bf052e361c9fc937aa72b587c9ca841f01c250ac6c24d7d81ba35f416f82db198a35d48bfc14922fd35f617586d31afa1c428bfc3b503cd35f612486d31afa01d4033805f22fd35f6339867b2ac61afc02080471b0e320c25e8d7d1b0955ae3048d88aac7037433586d32c1e4c12a79c0cb1b0d4dee20d8d84a6cf57cc6c252af8dc21b4c13a82d3273d442e0bc80ed2215494e0c98d56a40319ec33595e32541477609d8102a39358141308098a35746946c2510b8086467a83fc37114ed342e30d861f051208a46984b138dd6298a561c0312bdd264683f81ad035e31c2480c90106aa2644561956b13852b0e480835513220dec1c28a869323264448083630cfa1b848e44991920226441aa8901070a0db44e9496786de0d944e14355969e2d5434a8a230d12585c4b3866b0da61cbc929833106860d545618b1f24be09444374a698da61c4438981531215259e5aa8b27169e582433586d30d2a288cb02872f12ce342c0fe835d1585259e1cf890192ce2d544b3866b0da61cb458986bf049224044818b4f2c121c4c32991f3230e4dec5348b3107aa550459e4a698da619ac8d54355969e1a541aa8a2303fa2b0a4b3c96714d1287650e8ceaa0ff32dc0e08c749a9f14642b24d258062187c30e808b01de008a557d0ad10d5259e692835d0d2a259cb04861f041a353c685907f155e07f4507507f92ce29d26a7c66b0da61cb4692834f1a4a58246a782ed161e47748bd85ab0b52065c86e863f15de2bf41ea96069a9f349434a96091a9e0d645b08bcd147e545431f917a9a9f34941ac8ae09a5b08fc3884d2592ce53cc5594d079736558c58a4cbb997633443158cc696275824a7f4a6992ce2aca50ed36719d1259e30d861f045248044b383911a5a583410b9615143a353c19a8c450d2a29a250ec61b0c3e08a49008967072234b410b96091a8258341768b1306ba31124b3c67d0dc2259c19682751a0e287410b861b18821b8433e832d2c120d1c8ea8b1314d20bb40fe8d0a943b341c370867d12ce0cb430d861f045258243698d2505da0d1c8ea8a1d1626093c34f828b0f96442c83f87ea9a0f480433e86e112ce0cb413a861b0c3e08a45e695891a0e0d1c8ea957492cf480430d861f0452259c1cb8d2c92cf186cb09821712ce513a900d2af0c36579cb09821712ce48041d695feabcf186c30f82290cfa1b8469683ad076a0cb4a338c7919d234a4b048d250dc21b4c38993c5052a32ecb0281b505a2579c68352afabd2186c30f82290cd61b4cb0a8d2d075a1cbc5cd52018c36310433e86e10c3e480419f8b1314d2)))) (q (q (q (ReplayFast.packedGroup 6 0xa066c985351995090e24d849d1b2100165f48b6d02be276a001d4650f5500060008ca7000a362400181910c1a33da001c001194e090c07681470006001445b80310dbe1b4c6c585212bbe1cb2121ccc5000a36241408d8b0002329c00188b70fca1b4c36f85210f66090a45bc6df0433010c023854e800b22dc67b8003043215046628281000922de00182190a8233141408d8b0002329c33d86df02f216242ad87b38cf619ac36988ce8e5b00c43359115022a56ec2408d3e868b307c2c78c3a80070d140008ca702a6000a1a2c001194e4eec66282811b1636243d9915702f2090e3008cf68007000465393bb198a0a0401883452bbe455c0318183030205e42b28d5718c233dc089800304864ec445b434584324dbc6c291231a62000465393bb198a0a046c586730cf619ac30d86d30bc2320c4688041097a1cb44b2862b0689320e33d866b0da6159421d84890e5a34fa468c001194e04340008ca7277633141408d8b0432181c3018cf71b0e500c56147b38002329c9dd8cc50502362c33d86df0cd61b4c29087b319ee233e0c6818f09221cd469f47b38002329c9dd8cc505021ecc6c442818002329c0c282808fcb000465380310c3e1874aef93570503064466f8cf704860a023d9c6011b150d56020923a850304d40758001194e06740cd8d5718c201fc064800327461db43b48d2b0f661e5c3d5816103c20ccc1d191231a8a34c49c792971a2d090e0008ca7035a06d466f81ff1905086e33593588433363410c8d8b0002329c33586d30486086c39a42438cf619ac10c8281092231846c68d8b0486337c2b486df0b060004653861f1a7e044c1aa820d1a2e17bc67b818f1aae099452f43558432000465381131b160a046c693b10437063c10d42819b1a08646c58001194e063410d42438002329c10c8d8b1b1a05e410dc5ef19ed08666c68001194e06442fd8cf683ff010469240678c361874ae2400384c20994b028d168003000c0008d45020208cc3f24003848600046a2813d0006331407281ff18c2086c081878500ce1ed410c421b8002351430f82b305720adc68b8d57050208320ffc003198a03941218d870002351409e81010196019c467810280cf039401d8d870002351409e80290c3618743bf87850f161d8c20b8d2308363614208852d02420b7caf08d308007090c6c380011a8a04f4014804311a235d43c28d7d00ce320c01c875d1a561ec410d8d1705724f2c0818cdf01c6000c0ff8d8f18c250bc132960306aa355a6c7c61f0c3a00bc85540679aea1e1402180011a8a04f408092af1a2e0ae49e5810319be038c03393b49afb030406380cb19064e9c6304d7584861ed46be8219843235d26bec2431b0e23440008d45027a00a43698763007e36146be843108661c526bec0290486361c46880011a8a04f43b18039190600fc6c2861b0c3a103caf984b51b1217c46c648d1882e109c20d93671b11090e6be8cf7000235141d480010486337c0738d45027a234408187870fd2363c17c4d7d800235146be8d75a24634c2468c0011a8a0404467c2b90fc9090e0008d451aea33dc12182b702fa355a121cd7519ee0004080867b0dbe1b84335861f0c3a1b4c8628c610436345c16a82431aae4ec413288d1119e05fc9ab8d8b0a52124450c8a170b262852121cd75048543166ba817b19ed35d60008d45027a04046ba80c9018a318464192af005e061c020946b276a4e646c68cc52aea06e49614d75800235141d48d749b1f08dc1a24d758002351409e8d7503c2519c64181bd036a363466293e72c5535d60008d45020202cc3f2d2af1a2d086e0008101255d02ce3d687e5011704f4119941e800b181c6c54001816600143c0861f000231840178085252a061c68b8d57057605ec67b813b0206038c072911500863312000cd75000a34ac0458c8300fa0264130800101c2091cb028d1704ca355c1db829c8117086c05980050f0201040458d0b19ee04ec08180e301ca4454662806780ce049a6bac0c919ee342e0aa83b9877a45ba121c17d19ed086e159935f1a2e0aec6ab83b70002091c35f96108167090c0598cf7000a34ac66f821b18c20ef40738781020601349d082612311090e0598cf705664d7c68b82bb1aae0ee410fc15523a102ce66f80e7000200143c0813b0486040c6ab82b30165086e66f821f04350d1635f8d8e8487039c002878102060acc15d935f1a2d087e000802f01ce00143c08247043e040c09f81331b12331421d9184843f187c94a8d170576494a10dc00119be039c002878119ee04ec08182b326be345c15d8d570167091c35f83b72c21000600287b12c3a34c410c8d2b0002320c10f8c6100fa02cc67b809904c2581410d8d1681670004641821f18c201f400287b12c3a34c410c803d068a361c69580290276472468b942f045a1d843bc80b30376090c6ba40b3898e02ca121d56b035e33148ec8cde843f091c06c821f076e09ec14e421f8c3e4a5468b82472c3a34c400287b10f02040437086d31aae0b5c15d93ab04c2087c0428cdf01ce040c09d813319ee33141de8888843f19ec33594af091206240ca8cdf19ee02ae07391dc800300143d8961d1a6208643c080410002345c0558cf70276087c0178083222a038c1218d570576040a121c67b0cd609ec0cf84892541087e014961d1a62) (ReplayFast.packedGroup 6 0x91484f84bd008242e40f34243a3e657c456195dd0ce619ec335861b04860914247855b01ae427c9d384bc84871c348f995f1158610dc06f90dd02ae090c33584cb260a010c020804518e231ec63c82df11f502d60009199016a4dacafc92f10f0502d621c867b0dbe19ac30e86d328760f9c97185a70169090e396919904864dac39687390f0732242ff8c8a8e7310d406f943b0dbe4dac3698525029e4374335804126091cb6121843521ba186c24a8473006a1afc169c0df0da60b4c321d3650e210b4e30d8041008a32146478c790c562592121c4950486091633591f32be22b0c33d848f2576321c3018c8a84871b7c30e86d3048650ec1f391990e264bc457892e2848710e48cc40b5831a123a04ac001012a02d400082430c3a5064aee919884870004054824515e2186c24a847304861cb436f861d0da60b4c29285a72c460f9c038807503ce17942fec673076a1d02169c61b092a11cc121872d0dbe19ac30e843707ce19ec8f9848f02f6162406b8157231e079c140c3b50441091600082450dbe4dac3698525086a037c0ab828105a6079a285c6d32325120e09992c285a70ef41dd80610dc219ac30f86d30e6a0b4c10583eba73223ca140c6df0da60a0429243b385be4be2140c157006a45f40f3424580021f94054803522160004af8861b092a11cc3f2936b048a0a0433d86df0b06153c054861f119e063c0898061129625349d8820b11d616cc46a81fd1a410916af8861b08e61b7c2a7936b0cf605e42c485e0816b186c24a847319f2126424e8cfb1a02187421a83e708ba1f94628942f0eda1e0ca1d84f526d61b7c36980b5192a14940d192d927ce32da05ac8430fca10d4a1d84f5006a57c467e841d016a32dc29981390ab102d608681110152010c890919e812b000430d861d012a02d467c8473085a0f9c22e824526d61f942558cff18a2340495e81cf196e57cc2f48cfc848b187421683e7258a186c84f8473015219cc33d8cfb097e4dbc2a48cfd196e091424185fd19fd091622e84f50cf619ac628848f285e147c3b69555192902d6000861d048a10d43f2943b07ce11741f58c63018601f4a1787690da202d43b68783257a13d406f80a90a16331c0218149119e32a439c81e71af20ecc1d78d471aba04f415b81068a1750bc3b6878326024b64670817919510fae21a943b0fca4dac05480350c36427c1f580470dbe1b8436c86d3233e043429295f323450fae36f86d302f2156c292424581520004339867b0dbe186c30e86d307d610e4a0c83e7048a11cc5788a4d097d091600083eb015219ec33984bd0c3a10e41f386e10c3e1b4c2858af123fe234465482450326579468c90c118c235721f5c0a915e21e7405486730cf61b7c30d8a99097a366465483eb032a2b0c22e817b2bca16246708c09181600a421480c70072190c264882d105604cc09f86d1198e364c94e81c9116e365a1f5c0a9153232a46cc867b0ce612f43ce80c7007200d430e8c6300fa220c1f38ac300c601dc21b8d93027e05fc0cb919f19c2038c1f584f50b524b54513878504c21dbc04c48838f3a10a433d8673015212f40638882953319cc33d86df0c3618743698473085a4b1425f83e7149b4dbc971479d815219cc33d86df0c3618743698d9108e610b484f92c5097e0f9c27a936f0a9211746648af119561e7496c8c650f0a1dbca1740958152000404a8a4d18b6320c54c8af1831a06444684a9998b6320c33d83ef0ce602a425e861b15e235ec89196251a6a0a2454c4af1995619ec33980a9097a1b8430d861f0da633141149625255635249578d1b05aa0ae45784cc58da60ecc3884c838dbe1b4c21a936b01be50ec662852502ae320c0f347398ce60d8c1c58738998b57c48cc4ca782924482649c1332af1317606f81c7038231748bf8c4c99070ef43884c5b87de02a4339867b0dc2187c36986bf0a162344af28193031a12f494a82d71ac632ac6308d1a949b187467d843526d61f94a1d83e718a21174013807d0186026c3b686bf0f06200427a80391a0a107c5268cfd2be2325496c8cb718b633ac09e82370ec1316eb0e8d05083e0fbcb1083fb0a5a4cda526c41f00721b7c369855528d21494675938f19ce08d4a379233196d025600084c50c06025467f91f326e5142e30e84392832169c1f340958c06025400043b989b6142a04ac67b07de19cc05484c5097a106c0638039006a19f4370861f0c3a1b4c64188d123e605fc0cb8191012a220c1f583e70b52018c03a80770872008c07183b9144f13d4370861b0c3e08249598a27149a34749ee8225844a2212526cc611ace35c411a93dc944f312c64f8c9704ca293a441c6e1015223440bf867d032e0cb4b11819123e6187c30e845d0b4e44b4a1d941900e201d403b8c5b0412220c6498c4b193e325c95e8265149a057c5134c5b8dc21b4c1dcd3b107720b4a441c0290072187c1048ca719b2316c6b38d711a1e020404d813f046a220a653c6d30dc20b5c57993990576335462992bd038e079c1d98d12990719ec370861f0da60654af28193031a35ac6578ac323fe4ac430f820d1a3e318615d8af295871b7c30e86d307d60f9c21b852491a319ec335861d091e0fac1f380632af6233e0868ac2916f15042f047e58c3a10d4afb472d9b3e12646cb4281999e0a042978531198d)) (q (ReplayFast.packedGroup 6 0x1b4c2488c6927de15a4633852109f6303a121c041006200041e9867b0dbe06449df95df0876153c2f0414783fe313c0e2940118d502a602880c10002032406280a92726312435f912318da31542e38c63078218ac0a38c4d0982313c07581ad048609d41fc92ed270909d62e38c6300020f4c33d852d0a6a14cc6358c67095e10ec0a98d4f277d090e05480c9028e31340289393018a31248918c550d7e31b42e38c630c56130462781ad048600041e0804101821b8430d86d3189609d42998c6708764d949578c5705aa314c15c82df157d130600085c718c60f040ff946b189631ac0dc853504eb507444a4147819202a49c986bf18da0314624912318aa171c631862b048601049da81468487000430d803304ea25620a3c0a901920314624912318aa4e4c35f8c6d0b8e318c315804100021b7c30d8c4f048600c40a393bb28c6152c635914d036609044ff82758c42314a121c0c90152313c0628c490182090c13a80b7015203240628c492726005c00086bf18da314c3108c4b0dc21b4ca3191d718d6315c16a81b305722682121c1dd034102a626080a90485130626085d18d7e4662260c0c501521cb464280010d7e323c30f929518ee188401780c10c3610ec2608c71224631e4315895b26ca31ec16f8b4a898310ec2608001018a02a43968c8507821afc647861f252a31dc310802f00a2030430d8043029a01e411d8c790c56301c39c880907b613d49f29141102a323448085d107f11ce6028804f10aa1912260c001018a02a43968c8507821afc647861f252a31dc310802f00a20304339867b092a130c39c8043098210ec9f2814d09ea01e41ed823b100631e440693da898300bc054861f252a031463b872d0e72010c24a8c8500021afc647862100a203041e986df0dc21b4c64484cf0ec231e411d961d00f231ec0a384c118dd1d8600083c10c424f6c40787b1100a4f0c1ed82b309ea13fc87b8c6e8e7312540628c8500021afc64786210dbe186c30f8c710e7210ec644854f0a6630ac315822918f11ce60628c7100021afc64786210c361ce464493810a6630ac315912318f11ce60628c710002188402780c10c36448c63c93db0c5620544ad87bd26ca4b1c63d4095809a014404a472d80021afc06280a9191e187c94a8c770c4203040238067085e02d4255872d018a02a421780b509563234af985f519111cb6646802f0dbe31c42a681b926ca31ec8918c7905be26d22e3c4ad01690fd615d92c285a71bfc15285c6816b186c30e94468153020c06080b6812b025408f409b87820fd204ac79110260fd2000c0a90002026c8f995f115861174aee84f5012a02d439c8c6901921cb46ca876105a6338a396c001013647cc0548c690cd657c4561867b091e117421b861b08e61cb49b795f3092a322c6d58ccd039e4af23b0c0950002026c8f980a90e7231a4064866b2be22b0c33d848f0d7e36b405a813b0052117420f8761191650bc3b68d2b25be4e5411b8d372c3a352a3b0c001013647cc33595f1158619ec054848f0d7e1ce46d68c69016a577427a8095006a010489193b51a6e4bd466647398c0e0252302c0c905a74fac93d940c816b000404d91f32be202543038cae8153000404d91f32be202543f282d3016a061c00087e50136577427a91f3012a1ce43ce86050bf2322c6718dab27d64dbc3bf95f50da202a239cc095027602d40c380d900021f9404d95dd09ea47cc21b95f1006a1b7c37080410106448c88a80e301fe0534af980790f0657d411582490ec24bcc20d841f1b4502d606c861f252a00043f2809b086e00d439c80b52b264d9433d8673008e12f4022803700860254121813b0002026caf886d30dc20b5c8f9861b2bea20ac68d8d63190e332415d81b5258623bc1f988e69057000404d95dd09ea47cc04a86050836347c6668d37045a324a05ac0950e7204ec000809b2be2187c94a80b52bba13d48f99399020e1e143b0879d0c0a17e468f8d4b1b5608cc9b78d95007e106c3b1479d812a000404d87e523e6181c6ce476181b200043f28095274e090a39cc001013657c43f291f3012a0b4e65786051955026e000809b26d64db404a4225ac3a1e0a054c1af27c1026e04a800101361f946cd409b81361874000843907ce19ec33586bf091d026e00086df0da61ce421a943b0a4a0444086812700021ce421a943b0dbe1b4c292921d0c3a0f9c3f280350cfa187c04d80a9044a083465095db269d089604a861b000210d49c0909f105a20ac9c187e5110600043f282d3012a031430e843507ce117430d861f285e1db43b0822b0449026e0008739086a50ec36f86d30a4a0434088809500021f9421a861b2702427c41688830f3a025406480270c36000421a9381213e4e0c30e83e708ba1f9401a861f00820354011807900f608ac415875d1a56026c441cc670c0231a2416d6271b2610ac6cc482b828604d4665479d991218046454783807e00f469947399b360252169c02b004e314a121c0cd276502d6014802b192d025604a8001016a31d412186bf0da60b4cac9871085a7090c9b58cff0bfe33f2122c24b219d090e67d937323e6180c67f40b5800200d430d80b5086e577486e8243048a156c84f82d28e5b12b42394245848619ac8f995f1158619ec24780d702ae577421b80350ce6186c369855b0e22) (ReplayFast.packedGroup 6 0x1d42478c4ad0171238628d8153086e1594a1482c309d60fa2333c4e10ccd235e006870f209a092c90142f78de21492091c22f05be0bdc9cb8122911b1bc4487488998420cdc60e81fd0d121bbc59e82a310d6570455143b384a20eca38cc14b11121bccaae464d8272047a321c00d00f24d94124871080d3003407090b50c85019616e93ac806b414c6ef84612095009634786a709a61934360400d801a223401240338d621d02012c8fb004a1a440324031a63207f4557400d91e200cc01a803127821bc4034800d21ea0d4447d80250d1e1c644a188fd12ba258c497894f12a60a84375870323c100ce47d80250d2223c446b88fb128a01a400690f506a223ec012868f006a00cc47088fd12ba258c49781fd042e0f547e348f191f623c2432c1fd10c92a3e54786090c1a3a42547cecf0c1e3a4a526c53f0ac91f3612987cc944f1bac9264a1d871e088240cd5cb1032536a4acc217220d25362c9932a89831a2426049438c26257247dd47921520192477d5b12b5d23ae35395d691d30a8441644698dd211a238cc031006a1c6246ac03b19252346325870e81771bfc05d48cf87aa07f47ef48b78076470a441d35d212120b63098c029057138c378852890270da40af8f468f8307240e08ef88f6738d40e28dfc8f3b1184a1747619e8e4a04776472d8b7a4ce22fec1710341172e0c59098861f0c3c2b645c785ba39fa2b4c1411d65154e1f990fe8a1709448ca44c18c2622043e0919487eb1ba48da43d7881e154a1d9d25f066e54721aac3d521210b5e16b85cf0baa24da16bc8bf0b96230a13ac42d2aad090e97f8193a5924f2a0a3c0b5151e0da454340b587060ddc54140a9818e50b204ac1ad026a4b32033c70325b501463439326805f02a400083d30dbe1b8430f86d3012a00bc65b8195031a05ec0c98ccd192214a407f8cbf0a06090c638805119a24a5465c90c10c424e72028c02f018e1afc664402f812a02a4060802f031a014467d80c7274e31d2028c0a9012a00bc0c6861f252a060466981990cd61b4c0cd873519fe00041e986bf270e014463a89910102019c30d861f187e08a4b1040678152013403380b5095614b49658d0080a3187c94a800107a6063435f9387033219ac369819b0e6a186c89185c72c4230fa017c095015200041e986df0da600bc0bd81870312325467f85290a0602a46778c95012a00041e986e10c3e1b4c94a827519ce0b5c1aa8c74805f014404a80a9009a00041e986df0dc2187c07f8243028e325463a8cd301ca031c4c88cfb08764a5435f912319ce4e1c674802f033e33bc15d810325924f0a017c0c1012a00bc89180a9192a00041e986df0da633fc294850312864b3c9b28a1c828f1b7c37080ff00a20254017804d00020f4c33d861f0da6055c0ca81932bca14a42c483b3018e051c21d85650a5a4a5435f912321820f5c6578ce31ad6347c0e083f487af00041e986d30dbe14a430d83451a7e1174add9115008e4edc023800101ca140c1eb88e91aba0aec68c43b38dbe065400083d30da614a4121861f18de4a540008243032a322c281819318fe579437086d32182142c63b4051812a00041e986df0dc2187c3698527252a09d41d984c1032657948608051191231bc63f8c7709fe142e15d8afa80a31b8404a8275076613040c986df032a1b4c30f92952182579400083d30a4e031c0a386bf00a236a46568d1d1ace369431082bb26fd051e36f867b0b1200041e9866b091234fc6ce40518c3e025494a86df00020f4c3698527028e019c35f8051195e325c9c58cb309f650d2028c00107a613fc0288d991aba3464b0d939c80a3039402844c1815201340008cfd192a31d466984ff01ca031c4c8810519f61dfc0a380670f164f3467c43b38c3e4a5436f800107a61b4c29380a90dc205ec0c38cfd192a339c63a8cef05ae13fc1aac2bb018e2be467d86bf270d09d604a80c10dbe1b8412191df01fd01462998050848700bc30f861d06a90146028800109fe210204ac095048617420ffc3b522dd051e36f81ff0a9d02561218095019602a40608cfb2bf205540a34243812a032c05480c1048633ec0ab81470da6025406582430186321c02080a919f6055cab187108487090c060850b02ae051a121c43b012a030c05480c100020f4c30d8c750082171c35f91232c4253fc9b28033270e25620ffc42f2701025604a8c63008e31340548c51009a00041e9867b0dbe186c30e86d303fe00c40c8817918d2162462787b30a4204349b78431222a31ac208807b0ad20714aa14095812a07fe62680a918a2448c62a81ff1896313400083d30dbe1b84369815502ae4abc62b96190a4e314c16a82b9273507fe62580e50152314402780c103ce0e6c1de83bb255e315c9cc83b2828f0ef40f34095989a02a46288051009e030400083d30cf6053c04a852d0a6a14cc6358c67028e31240638c6508761afc2b2912318da146462a862b277e12549ed90fd0c8d051e29680a918a2053c060867b0dbe07fc0c881e70b1217f42f14095812a31940548c510322180c63440958152314400083c1189a0134028809518921afc6368179189e03ac62e811f0f22204c1fc862b2246315204ac0a918a200041e083ef189a030436f86e10da607fc62780eb028e025424a824318d6154ca68819100020f4c33d86df0cd6))) (q (q (ReplayFast.packedGroup 6 0x192c33f8d7686b3159c1ac85ad0d1e132c364829506a64d0436546c9951a1b245e7435986621cac37b835906be4cb454587ed15b91b2612986a3064918d627a85b5115236ac2b389bf0c6a1cac7484357866213d42da87f30ace3d74364835906a60d5c31a87292a76286a394d31928fe2b02365ca6726322c42364c5b5115236ac3a38f5d06621fcc36489bf179e2ebc36585ab06be536c3508ba514764ccc42546c98b6a13d47ae85670d4e1b2431a87290e5616ac32593410e1e10ecad746c98e8e0cc426e858d0fe639fc5d887550d92556c5464e7f8e5639fa7aec8a90ace13d4767868f0e8e16d46d5834f06820d2c9968bce9e571bfc5a84ecf869e16b2748c3591cff0d7c99646358b5a22a46d589bf0f9e0096542828d004a1a9c34788eb0c960d4435183252a4223bc12686349b9f009434786a70e4e23ac32583512a4223bc0f986349b8316d46d5873b0dfe4cfc5a84dab8d3656fa6d4d3e9014d19fe124823b0cfd368e224934d01a6427c25e4d9b8e3a55da6cbc44b07a107960f281e3121536362c695968ba7174c08d91251b19364e875949a9b1f0bac38b4ca9870e32a26c6c5d3216d362e99290909b1303ac0e1816090470b7c945449f8e020fcc34e85c5088e137c411849e801b0034aed4a69801a29a26c3c00d289d361600695fe9afb0034aef490b801a242a6bdc00d299d35e6006942a9aeb00348fa4d71801a55c26b3c00d247d358e00693489abb00348e94d59801a53d26abc00d28a1353e006949e89e300342784d47801a46126a2c00d223134d600691749a6700348424d31801a4d5a692c00d2169348e00693649a3b003499e4d1b801a44aa68bc00d22353416006933099fb003491e44ed801a13b267cc00d22a133de00691a099c300347e74cdf801a468a66cc00d230d224e006889299ab00348404cd3801a41ea668c00d22f911560068454999f003488a489f801a227a665c00d21a9332600690d6804700340114079801a01e2663c00d217133162308dc4997303741da86f319724a6c3884cb9801a1bcc65c890b060232fe0ab871299730ed4659c05f03cd076e05781da9953085c65440938126116a656c6df2a960002655c00d0dba0abc1568257247d32a688391172a79325e30986eb0542360236dc6df0db61b54a564c93801a10ec8b54c9180ee323e23d83ec991b0dec6ac4c898b7a47b24a6c6e91299321e38e91fc812b03ac04a4873854e21ca642c37f2b71098e32b8262990700748174c7f8b1e56825ccc58f17312386af888e0815300e405440b5871602d24b3c37112cd102e2eb840a98f71ba48f74c798b92451a63bc3792a49143e28793ce985704cc6154c7581ce4eba478c0d511e1026e20c809a98e313aca9348b98bb622e2058c0c3016131be379921698db1bcc90342d18de60b42633c5d9120d31960a881530e2d318e37994a498c31bf48f84c5b8cde4e923f2c7e5278d0b3601682cc8a1f1b542874c49801a10fc124918698570394081492da96a2742331c66313a617045d946638b8616fc4e344818cca198c38e84dd23fa450a16bc041008e0b5c25d84810bc6114caa844818082011c16b8c0f09025654464448198b60b5c4968b3d213601040238c0f090231844aa4481a13600440078177213612044aa492d98b62cf461585910b1e24b2615cc5b167a0b5c84d8041008e303c008800f189205dc6158481126130ae00a806307ca318c240c05f00ba0044a9184810e66079c08a8c2b0345318e48a894702be318c7ae4c4985ae316c59e8c490082011c6078c611262251c47f86ff2396238a630c6ef18c1318e1ea895e98c30d3c39a4c5d835e383262dc83b05ad2cf62708b3c98a325542c78946989b13842ad82f69893312435582d69893010402382d7097616bc25e844908a6178c4ab89330b22011c0218c490a9e13844a48b9912c1312649985550ab625248a9896098570174007835f014d303e334866f09790b5e16b959712d90b5e62485c305ae011c00a80632b2e24fc35088eb12ca1bec61588e3015e4a144538223216624c42268489181e0fa2615c2d72b2e257c49f801500c619bc34783e71262131c615894709c62cf42f385829893565c4644c2b8b2a0f548304c1d837607347794c0f89c64d1c59e85e698171b542a74c079b9e3ed42308faa962f0dd458b4c03808e010c274854e967b011c021855b0a9d2be66e084631e552b0e0dd81b71c1d0b5e2f2805f00ba2be40f382d712ae25042d98ac30b2224ccab2896c85af017402f8af903ce179416b8047008a010ca91893f12aa2b0c1a8858f0c0625944a3906b1ed60fcc4a84af98bca2cf416b8c0315f222fa601c04100862bc483a860f28b52cf64ab89410b662be65618af18c0e180c7db4ac3808e01044824abf8fa24ca48804aafaa42132c34784490d56187430d8001282e0f4c25e94e9269a4e9a551c00d2a42092426586ab0892357c25c944d01a6432c36986df0abe374c2a64a99aa420924265868f0d561124a5c848901b20f4c00091110539090e07a933523bd07ae0f5824285ab1bcc16a49638a82488a4aec14b2ab9254e86f84b72895253e34788eb06a2186c1469341004a07cc870934a928b16fc2d989fc92870034a04492f835a047a487c13d016643b247ec3c108320f6a3afc02701961d7a47dc0270186) (ReplayFast.packedGroup 6 0x1bec37e8b409bcf3d7c3078f4c945f379c3078dcc9417282c517501981a601e27f0c60d0c1e3f82019c5e3006617827c2d0191f0e18247c250198c1e183480c47f58df61fd2616c737092a16fc2f28c2c83ef07dc12f801705611d9e2db815f29da493a11fc045047e01e2033c2a100cd0ee626d876707710c0e107932306061c5a825c1f1041900c615183370061362eae583d51b1540fe128952e8ccf4f0413a866698531ba43768b0e970302bc2504883866e220a536c60f0c1a41ca4fec2650c4228e24fac1fd08cd222657e8a5911122e024f8c9f10b8616f42db8c2893e327c44fe85b113e927c62dd85b513e1287ea7d870e941f283c536838b1325283e1c383891301282e5058387143d28265048a0e9bab00b401580271ba93e5e7cb903f0bf63e427cbc5f70c1e3e5a58fcfbd163e0e2c4d4502f950e26141c48a769fc70df4ab74fbd87020de41bf89b88007000ca824d8f8d123ef2418c5bf106123d62fd85f31f3d23b631f8d8e91070a8ca8a93190c7e1fc43f787170c5a1f5417588828c6323b431888f497fb17042de8bfc980b27844f485b913e927862e185bf0b7627825fccc0517f13b0676586211d81145628a94dc9f9f3e047b682b91d1d3ed600d802104bd19d633a860d0c1e41424f1c5bf0b6a170c4f14d819dc606d470f407380ee01cc2b24aaf914a36aa551c621084a4a62511ca6f07162652507ca2306f2283a504c38106fa2822532caa3155e54b2531cfd3200e0ae475c42098552082251cca65147251e45314a659b022992752c4e9218d36065318221238a4cfa188c25307020c426bdc2a306660c32696c5a32b2d29963a38a649863115c6bd4bf38dca14841e98000968b01b418347db86de0a8438e84df023636043ed926e903b3ae475482db1d4908f611e90f486870d0c99f423d847a34b2233c4dd088a0f549248b730e52219c2f8881d08cd1ca61ea91b324910cfe38e9498804b143426c86d50b4e16a42ce915f004a1ca45a28bf3067e30c45fa8b9b237a213c8b488490e1e1c4c6218fb512da0c045aa890b09f20a5c5354fb59f8e2c52618c0250b3a16a461e433f804a144c37185a917a630c419f8b14986300942d484d90e522d142ce8c3d0b4e2fd48de884922be2fcc5cd82a31f692fce5a2802509c2169c2d4859d12da2fd461e8b55186246f4424916d17e6281a7dac82d18852fce2f186db17e530c60cb817f1a352fce396860d18f12d1601284e10b5230ca394c0250a1a138436a8729168a1c0c4688c308e53009428686d50e1e1c04382864b16a50cfe1a990a2804b16742d4915f0a1a138426c86d50b4e309c3a38bf3067e1d1c3879235178e460432591b70c261a1c5e7884b0eae1a6c0128d9b06c636841269244867f16a42d386d509b21384286859d22be309c3a38bf3067e2c2438791b70c7e192c560884b162245943f58a72867f13d42d484e10e520cfc7da47298dfe423437e87289f6b16a42d386d509b214342ce915f0e8e2fcc28684e109b21b542d4859d0e1e18fc613864b186e2d3461f91b7109645943f58aac867f16a42d386d509b21384286859d22be1b8c613874717e6184c375833f177e2f1c38791b723c218fc4258757054618b40128b5f24be0d8c9358a3c867f16742d486d509b21b8c270850d1f6a1bac3098c2716922d0c38791b723c218fc425875718be18b40128b1d24be0d8c19f8a209f6b1bac30982a10eca20b431688492a8a2554389870f060a18fc7da890a97e72e9c38792350c7e192c5f78aed165e2fcc15086eb00ce2a5a7e3c2a31059309e2dd85b5184d3ed614b925f14bd3daeaa685249ebb10e41e483e89d2301fc0b040958192025273fc68d0d521b026e7c2d1055243d26e0c0e5275d35de19692fb0dc20abc6b3440b8816426232cc65d0cb2546253ccb1714f20df45414c81a81e1184975416381d607040b14baf86ae16d48fc4ba586ae16d4a7e4add957e47ec8a94ab182a6146ca084a8b81d614c4497472b87024a0a365c24105a118d637f855b1f96138444682eb0c7e0b9c08b8c8086af22a401283570d9618d41a8864b11d616d42b38737131e08e453f923715362ab48878409080654842f183e70e562a5a51dc42f095a515231ac6350d970d5c2da88a91b561a8c39d86ff0dfa1d1c5a8864b0d9628ec5a1910f166928ee38d8447164a2cec14a94db169a244451047cf8de61c42395c5911fc518d61ab85b5115236ac5584357ab2e00961ab87cf0e560094353888a804b1d1c1ab8635004a16d44548dab0b522ee2445c6ef0c964d04a65917b0e1e10ec0ac80688f9f4cfc1ab4635a8f20d5a1acc64f12250d5e01283590c6a0d5c394c64b16761b2e4468b4286af0d642c685b5115236ac2b386fd09be54f439d865d0d460d5a31ac3590b1a16d44548dab0ace1bfc39d953f0cba1a8c31a84df06af222c424916d06ae1bc429bc8eb0c960fbc38785550a6d18d654d910f15490d662da88a906b21bfc7c6873a86b316d44548dab16a10d5e2d68ab10c96548454d402589ea16d42b383590b5a009434783571f1a54dc265934086af22a46d587cf0e761bfc53f8b5104a60c92012c7cf0b6a22a46d5835706b2159c27a85ad0c6a00944df463589ea159c2d68dcf1f1a37021acd33f06af1d1c1ab84f50b6a22a46d587cf0fe63d741ac86348d93)) (q (ReplayFast.packedGroup 6 0x50c545492f826a24ba47dc03911f52bc62f68af0990708b496345cd8b9a3212289c347190512fe28984be840308b4100523d8d565382638c14903fd11462288c7080d310ec034523b80ea564267cc6e319f1355e34b8d569a8b1a0c6a24d839b0633940d88d00a4433c9c7ac81c520b5485e1c58383205d48360dc81bd1c19481ead48fbea38b47144f743d78bca0f5a4a2c9e312890d9e1b6836713512d868b8920c83eb07d411e437393ae16d44ee4147828e02d41bf837316c147b629d90a70bc9405680a8aa0858b1c1c98182c51b2512fe33d8673097d418e2c78c3c82c702040b1506185ba0b6c78550158b1e2aa272dc59f06c1395672d841f1ca937b66138c3c9bd71a0c0fc84549bcb178c2f384532809301e6f290751bda11848324571a0c2301a231c57108c6119480a4de5a0c6379422f8deaa0c7118c2329062a0c347b48305203828204d478a4229847208a415482d0a4030c841c951fd86420e628fcc24123f147ee4c28fe3130547e6104820ea0d303548ef4b7596ea2ec224ec49d20d147d6301893c96eb2dd41998af2a3e713741874e6382b2159224ec49d1cc547c621d8486a3df42c405b51ed88c6117c6e451dd9a6a430a8e9c43704ea0f1c25e51cf883236428e5c171071d445e0c383bea1d715fca4a4e4185820d8270dc44d24410ac618f82b09c13146c2434c738da61b8436f8cde932326446394c5d98ba38240d791169c13386c0d68e089c7b382472082df1c793fd61178ff49e771c4487582c29e1f0cdc5334f07926216444aa46439e1e2e9a118c0d90c85025601380c9012a1ebc79d82311e0d386637982c90e2125ae4b58e19035e06b470351c981a2537a8bfc0d30c85387633b80d91b5131767798e2f03823d2a49ed17f1c3a317449e46518ca201e28e2c58f13f5470e77b81cd1c6546de2c78bc6a36b3e7477981c31e9546ce22984490b5946ae04280a6a34757748cf51a18af216b28cfc66b0cf612228ccc66b0cf61242104d0e304120b3a667c6e10dbe333a8c7c255113d46265d385951775461e031805f0ac909c687182cf0dc209c28c2c2070045460601f803b1de145fe70e8ee084fb523c8ba426d84fa09b287ec24920313d3e77b8fa103863d3a289d36f0a253ade335867d050d09fe137827f0d0939b687e8e6c9d0b3a1416e8eb6a28710c4209496792ce26a41b589b8a05b002c00481769fcf115425e4f0f8b222f1a141cf0f200e0b8c7f34271850609c27eacfd520821884816512582761eba684cd09176109ee0d1827b03493a3600c91249b7700a401680271b7539360db81b51c9939b68a18e6d026e3a328bec5d902ed45d600d94b69fdb0c843724e279c4e08cc11b8fe4995b1b4c6564feb9e26402c79182df1ff53c4e7f58f1305b63c1a7f5c2dd05c63faa7bac2dd05c63fb24c3c2dd05c63dd23b0c9870ec1449600e81769dbb44947174ccf81fe333a349c61d0d2537fe01d8dfe9c3338640da8edca17306f46fd4c1d9c1230747914f0580763c123b0c761217238440e68ed49dcf0b6c773516b835a06dc0dc8f5aa1fb04ec87e4775a1da1dd49fe40918122008a825d04b041a187c37251518036104286ec233057243721eec02b0c4210941ee4fd18c562d2a782c03f007a3c126ffc03d007237fa713cfd1046a4082710ce21056a389a77fc045047601e2750cea11d6e08d474d4ea1846608dc7504df3856e0ae477f4a6d8bf629b26f8cdf31be1453601493908ad305142b4514780fa4f8a8a1c13d027604cc774512d88420f6a80cc04120313dae00480a69be737cc0d781ad1bdd37ce73681c11be5261e85c8987037606dc6fd4a819fc62a02294c5291ed6518403c4db78de60bfc38a4db19b6e36c4896511ba23638ba6d8c0cb018e36c2896cdcb018638ba6dbc0c9019a03146db512ba34a12f2892cef3039e3eda88dcc1d1f3943f60a081351ce543c609d90f103c137de87e8df71bdd446622e942e9d0f0b749454e6b8d62499a6f8cdf11d0e06d47355117836a3b7a87fc04521fd445617f8078a217005c05351018cda10341e68528a1ff34d401181ed21853a0e0de81b51d0543f60da81bb1ced37de0db8df6a1c3152409750dd827a4b8408350d78d1e562a46ac03b005223543a884f50f1615942968894a1ab225494492d885f70bec36549e988ba13d4a0a4945928a27a2867c7230e4a178a865c66b0cf61232862c49927c2124c04d4fcd84ee52ba640c07d19011fee15b82bb1f990cee1d182b706751b6e2a386da87f714cc9e692ed07f50bce3fd833a80cb04cc16e8065272e0bca860c4db0ba71bf42e94baf89ba2eba7a2ce271e8a070477549879db63d1c0da8e1686cb0d944c350b9a172071c0d881c31bf942e63b081af035a38123e0c7b30f8206b40d98e0e8f6742e43e087b2a173384476a81cf1ea1048e09b8122997f4a6c65f81e6a16b565c0cb933e8ecf163c3b350b38b224902855c6e92925428e26f91cf2afd42160aa80df1285051609f8143028a3a32289c67b0ce612f21e4c5130b5a13cca4b819b07921232840c0db086a504a83dc53301ca2102835c1570ac9221e1b4915b02be221a3e0c1af0f81282e0fb868490c707f48ca8863249128265048a0a9c3b045c49e81ad036a3872830cfa708ca372a768c60f1da13d7e84b947e8a4f41342934b418dfe) (ReplayFast.packedGroup 6 0xbca6f8d1f1a6e322c67f8ccd1b2a32bc1168135036a106446a439f8a120b1425e82230dbe0d2c36c86d3068e412c2ae855b2876157c6c383d722824f442a0839f22fe376469f8991119e27ba1ebc2c50446361c28484bd068e1b7c30d861d0da6157c2ad855d22fe37649068231097e068c87b83d6897b0d2c2ae855b044650ec33d866b1d9e487c29d84d500c20a72162c509044612f48a08541058a0104007801100ba05dca6f85ca858b1d6c28482230da6376490682c50f8336743078cfe8eb712f48a085410446065c0c5853b0082172e4c888c88a7715742ad8223287619ec33586d3241a487a284c3410446157c2ae85092a0e23344804509897a0eb411044bd84461f0448043a18af2241a1cfd1992b760664667437387423e8a189d44b09790c46020804709750b162af855b0aba314469f925106c21bcc90682310d1e4b9462b86c08447088c1a7831084470c4418984e90e4e156c2ae834106964c2c0b885cb1bb20dcc2ec8223288a19bc33b8e1d058a56ba111c3130ab60c4498585cb06e615dc1a081710bb2493c2a084e9073e437c6ec87270aaa1d8418c934b18ba183c111874710b50e7e2ad831106820c4c98585cb06e617645dc8a0686e70c440b884e90e4e15744838167248a345c3378677260623ba18ec56d11950c4e18887270ab615742aa834106960d1c6ec83130d5208848a093d1062e0c6c18c90df0b5e14ec2a0853f122e439c98188eb0dce469c85f831d06e627bc49e9307068a2eec57d8b3b1f82306a1b9c373127a4c1c1a291b70b1e2c2461b8fc116910dce35491c513a20e7c629868f228a1a142378441034604041b9439f93ee27e44cf897b1f8226ca1b9c4dd0a110c763938ecf0d1e23bc342431386220d046ec83470abe156c2aa8313221e0dcc2d7853b063a3b3c69f87f523a20e5c610915f164e30f44ee81df1f420e7c7c4431d8e4e514ca90831d26050dce189910f06220d1c1a08dd906961c9c2ad85552a5a0e5c3fa8d3f1d9e30848af8b27187a0dcc1d08fbe86270c441a383410abe47446ec855b0bca437c18983970eb61d1c4f18bbb236e481c4e8475b97a62acc61e8b55162a303450382ed1c890c4e1888341068e156c767868f10261d6c1a083470ab63b3c34788130316157c86f91d1069617946ec83130a861ecc5034313a34e42fc18948138abe19fc35394cb19264d023fac74722e62eea3add1ed1e561d1c8db8bd0862731145aa8a6b17a62c547e08c42861b556c186825112dd0c461888221075a0e3a188c31106be0c4a2b6c74711750c4e18895970b460c4c18886ef28f2156c198835d0b3e1b242b687470fea2ed22b6c5550ab615b43a3875b146e27345e28bc315b2170c133c38304cd1d6e2da875b07062e945d7475b938a454c4e7456d8ada1d1c5ad85b524990c4e1889597032e156c2aa959703161634a3c833106ba317c2cf89d70626275c1ca881318722984555875b1615204e1b989dd03be204a189c9d3147e2b845e48ba904a20a8c0af831293af270c5c78b6f29b22e522b6c74716b10c462af855d0ada2334188925110631d1c49343118ada1d1c2ae855f119a1f042ad83311b4227445af8a3d1796170c18882510c261a242e58ba710622ec23e0c55d0abe23342ad91ed23361d1c5e389d123161f02466c3310536334477f859b06a223242e18353189515b62af855b0aba15542b688cd24822f4c4eb896d24a1275e1b086f31bb639041b086f312da281c4eb81df0bae088c2d08c570e2123364b68cd08adb23346ec8b610ada30825b0c293052e494480c8395205a232c02187608adb23345e99063173630f45358a0709ba057c2db836916c215b2466c3bb075a0a6c6688299205a010c020876111994946149829700f1312e62588e293af13a49288360919f314c4fb897b133e233c4eb4c5398a6279a928cc312489493e8f68c20a483156c610485b98da2b7c5d38bb1069628f46c58bca86230cc492092430a7e05744758bcf1b56228c84a83111519088e5fa8c0d0b2a1704263861110b6088c9138ab297731d1c4e847f593922d645dc869b0fe949365ab915316b927d61c18b5e93bb27748a98a0286e730a42db8373134e25fc4fa8a02a3db1d1c5dd5173964a2f1c5d38a8d070e2e92795c74717612f465e3917310922c945e78adf0dfe18541508c86964f2c9c5e48ae117522f445e682a109ba1c0ca614c5f86ba0d7c44449f58d1627d262bc68f12161354051844a98ab1ba49174abb854a0a8c55d4c5393b620645004c4fa12e1caa625cc5f0702556c8b488ab1b563cac39540318d1200c22e5c5cb2135099e1338daa83d7315c6278c4b18a607ac62a444b8896123a70ec5e5034647b470e9444a2ff01048bf4dd982ae45ba225c44b1bb1492684c85aca48b13a4a81524189d21134a81520d8abe01a2734d45b241a3cfc0da8e68a47f07247144db5819203146da5049884a107c824521fab6616b285cc379070e40ba6c0c3c108320fe25d7cba317522e7c5ab87c182be2eba3d9c7c10f6636040dc90b8a3e7057c8f945cb8b9616b2497c0eb125d282e36e8a0a9fc726b42df89b89c9713a48534cab8dc232aa642ce4b294d08a690f82288ad304ec2b44baf8b1e2eba3e0c15d0f810dee38e94d286cb0dec1b24bfd8b862ff21bcc3791fc5222e346888a9517))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c14152888e8fdb0e0462787ec9c1b1cac84b876a9c0704ec4eb4df9889a4ef26f6d0111e520b7c7ff4de58cde19dc3604db78daa1c425d9d5d92aa12dfe5bf8bb31f4536a662f8f4703a23b526d2c60f1cc1368634690c89b3f09b414e498580020f4c865436786ce26141b289829b0f044408983069a3b34742c44d379f123a5415c8f7281fb03f48754cb380ba32ca0dbc1b72369230e46189d094db29b46c34c6b9a6e33fc0e18e0e989718346254a6d94da31aa6c3ca6d1f7617dc7d94d83866a4e826b9d2fb063e097407f80229a9b1af435b944a9a6f071c67f4d218daa464268cc6ab0c9644aa4e0c9c11349340637895a296ff2ecc5bf4cff9ca63d6c0e08f2899cb148c21a921a93a73d9c79f81c32441259e4a385951261051e0a3896714f2274a66fd1df0975332e21c823e963f0e1458f4aab9556559a0ddc00f0026029412f846e836306ec0d895c683773d6c0dd8e1e97672ecc8b58ee3037e3b6a658c7090dc931ae30485f31f6d317e0e281cb1dd9315e3048ef298a718247174c4b8c123d2a613cfcd04ee00641064bc195f6155c58041b7836e06c40d68f22836f3d5c0db8ede96c31adc5b04bb3836206b4794477b835e06b4701416382c61dec9ef46638e4a114c8c787f48b73198c5e085b917652fce06c827f1b5127064be833713812f467418df89773394c79481b51f452eae5d59030897b12f48e194ea975f4c8438b4bab9d7a13ec27e8eba96ff3d440e18ef896c31af414a88c083c304d40f04b279ef63eba3b5c38121f11cc6876876b274517a62f4873095c3138c17b4aab836e06ec70545e9955617d42f48fa09557415c2f78f9e95032a048174aa3aabe3082042c08505a613942f38a99899e134466388ce8e6b35cc4e0838b150918163028d3e810b021448086d30cd61cd454c87470da61b7c37086d917e615b467f860d1b492a666be8084947f3bdc7d885331f7127de38f8fc68e633e8c82c860120b502163988084925b06d4730491794ae0cd45bf48c393820ccc4d244e5922e41c2169c8c309c902161698d75010922ee1809114905b0c0417f88d487bf170c68342d3905a22ec1ef882d05a50f7e41688bb105a1394416907107be4a9c49685e693bb242c387492d8996133c2688ce1021e01e432a8db6905b02146ba882d1185235626a84d300f120b6416891707be02144ee882d122e179c49684cb099e13442558ce103be245c46788eb048a054466588d493bb4a9c98791890996179a4b7c075258107be0f7959e87bf02141ef91330bce139404283df2266179c46143df92de0f7c45d44e589ca17cc2fd8fb893af08d455146638b7e16ec5d543df92de0b4c1ef896f010a275c2f3866293af1a4422986ab052e334c8ef839513ba183473289d720ad278e12a802293bb0e547dc8fa1028e27242ab89ca87bf021427183df237619dc34882f70de214840889251086a4d821efc08509c61bc4290858505ee1c942f385810fea09540888d3107be4942331c66309c9275e0a3918313a516162718de50b0925be1ca896f1367181c2ff8f9e92df051ca5989d0922f180c30385ff1f6523562ff8faf0e8e3dec62248cf8d7e1c5a461c5ed118523364ed859513dd2316392913e810b02144f885e309c9230606d8da889cb41dc3068fbe810b20b4460864309ca021454c85df118717fc3038fba9183139c2c884e5010a1d1c5fa8a990bbe17fc1d38fba917b46f41cec75706ad0216042839d1175139661384e518650e761ce8bc709cf1d1c61e439d85a62f4c5df907109ce55fc8de839c89cf1d5c6d08356873b2ec42658ba685a70e9c1ce83911f4102160428b5f0e8e2e6a042c82d05a60ccc3a3960120c62c540428c2089cb16c46f64085a43a044c85286e309ce13940d590c3010a4612416c5ff0c0e3e4a169cbc7177e2f4c2dd856d22be137c37e8bcb105a42940ae8da105a62c92416cadf05462a3441688a50e5522ee821860d1f29229e3298c5690b73b2480882b91fb5204e71a81cd1df11fd6348912687bb00041ee82cd1a311d6e35584cb0625181600083d3014a466215fc8a50faa229c31681fd212255f415f40f59caa109420c8e5e81233a348ba80f50121113e347844f19f115b68db8bba8a773b5c70981b51e850f5e1eb8f4e8a1312f48e19176897b12f40db81b51ca112f679381bb1c190f5e1eb81b7035a3d621ebcee103623c9a1cfc6ab09850b1621b91f08447000421284191b31086e0008c6b1a0232c46728d9f08c218120c3c55d0ab6088c36f943b058a0e7caea821b18ce175c2d1818684370b14111821b04461b7c1cf95d50b5e010402182c50ab615540cb818b0b56264445e88c31182454c462439f84460b141cf85a31af90e7e16282230436088c36f86e10db21b4c0ce818b033e0e7c2af855d228215048bf8cde873f06740cb82c50316067c11186df0d2a1b64369835d20960d3ca3c86730dc219ac2af855d120245fc9068cdf0d8212fc2a083930e1a278c6908c6b1962353468087471b06243a162c5090aba156c111867b0abe0b14a8392450a82175ca1d839f030f455c6be818700ba0b5c8cc84d6873f240436f86e10db21b4c0ce81970316067c8bf89910ada337a162c2230dbe0b141a586d90da60d1c82585090002157c2ad855d097a0e7c0218041008a011c02e8c512a56) (ReplayFast.packedGroup 6 0x1b4c0ac870d048e1cbc005938f044a3d0c21d80e12c3a01a46bc960b110a00dc1118c3f005e0e8409a87630ea21e4440680090226461c296892f013646640c0915718a2338a04dd56d092a00048c3852d12ce026c6ca4009801a1744386822500164e3c0ac8f430876587433586d30e5e091c0708d79187e01a4b0583a1026a2214a95800908ba0b32004c5d102b23d0c005824701c21c349c7843b2c3a1b4c6bc800d044a19ac3978c3f00120f7414a94af0c0e08b21d0c60719990896005938f001a1b4c2e8824702b214647a180e100d254ac0cd82fd1d6e0a72019d2492ad9002e00686e10c3e002c86192950356187c00686e10016430c94a861b26aa0bf433586d30ba2091c386815900020f4c33d8033269a1234034866b02b235e4369872f044a249a019c61f001a002c30d935505fa0acc12385d10e1a056400083d30da63d0c21d80e100d2582c6bc8033005e13d49e0822511f2248c48e88df2c4232ec10b811b21e23262112c66b0da61cbc30d88ff11c6259410b9621074e34a2019c00d0cd61b4c2e8872f0c3e1b8400590c3252a00cc1d08e62806700342e880630ac20192005c00d0cd61b4c2e8872f048e1c340ac800107a619ec9cf800b00664d348cf8d7908765874b058c3f005e091c0ac8d79044a4e7c30386d88067002c00686951a9d002e12385d102b2003400083d30cf619f4370866b00664d347a1843b08fe002c00483dd07620c9c2d08177034100ce2e8815900020f4c339867b0c361874369890127821584ad3917f1e860384ab684c307ba0ec42ce803292031a54006866b0da61744397824702b23d0c21d80e11cc63dac1d04695852a17441eec15923a10b3601780010c36187427a855b059a569c6cc938307b908b61168d6a874316b4006806507420682116c0011b5a347c4fe8c6880cb187c30e85ad1a620682006c00107a601941168695045a17440a986d3001a1afc480400d845a17440a986d3001a24063888e19076e4742006c5d1030e01943359595045a054c21f90fd0aca1f040c1800d22ae3c1a463c001083210846c8422d80ca17440c386d3195a08b48d186bf0e2210ec731422d80ca32b42e881870cd61b4caca9187118e1c440ac80691afa34fc11648c780ca32b42e88187230e19acaca86bf0f0735f469f87c08db300040168d1f195e380c6d6469583324662116c0650f81086e3e086070c0633ea032c19d0da6231c8c9806483d716842ef4065918e1b4c0328710813304ec0a08c9a80cb231c957818b0ba210fc0c3806528f21a54aa094b10ac9019630d861d0ba2061cad38783118e10fc369809907360d041d69123044207ac2b1917f19a2010c736899100c907ae480861b0c3a569c2b28131029a01940db860f0e6a33ca032c065045a4ddc30782331a9101960178001005a019430791cf0f5d02660cf85d1030e10fc33986d301321cfc0f585630b3a45fc25f85e083d700041e9867b0cd642c490f86d90bb602f204cc19f0ba2061c12488c7087e1b4c04c84f50ac616748bf84bf0bbe2fe410d40998aca461c36c814d199e448c017807b25262404130834b03d6026453c83910eda328c6898cdb29de350236cc6d90aca461c0a68c72918f17440ac8f4301c2091c1db88c723a13d0e2e8870d1e5719cc33586c08f07448c3c145d18ba24dca790c549025933a64c889c099cf4a9c95192a4845b339c1168ce8987f00041e9861b2c424e1c61f4ed784ee4cba1c8c29507212e5e355944a8a8f151c63649bb8d6a2e5a29dd0cf0a7526ae11b822f04663f221b3c4271dad0d961b389ab06ca26ea774c72521a538962f28e4b0bcd380616f8f7c8a77178c89e85e6835f14ec0d78e2503823ba20d7c1af035a38026f3cf211f01312e6258de69e430b7c7bb4d678032003c00b82591acd3c7649e896b08be317270aced9036a385278dd0a712dd3c6623f93629e2b114c4b74f018d1e535a779c61b0e4a114c9434ee7a9d2112484f875a9dc3223432584e12782156caa44edf8dde495c0c3871299d711eca0a428399d60a0c78c82df1fe13a4e826854e9cbb0ae47eb4da7846e3fd2290c54f04ea1482675c28305ba0b6c78047158ab61c5265bcf7520c23c5264ace731d460b8c755428589c2153a032ccb7192a33ac6798da700c909ce13982850d092e4615780fe893b008c2768b9089371b542a64497893a125c24d8e5c8ad315a47d984231f4d15a621384211f5105162b481451f0e04f40a08e929daf1074211905c8ca3157c2ae80788c9f193c3284ed59dce3ba2767cfd520663fcc7e890409c831fec74e82b51d5529e67208a789d7b41142998f20968b01bc5a24e558e061a7c72a4c8785420bb464345538e02154a172c2a505c9222e353888a857f1bac15f4ebb888e55fc851884b0c124c6a20ad143082939467288bd28a5f14bc29a8f1c9ccb44a43604e61a6b61c3a72fc6150d3e366a5a9c7010e0a2d4a72ac21706da0a84176949091d31c1447447158de21c5220ad17908293946546838716490b1e1b6869f058d100e357840323d1391637988bb0e252c5e0a592fc94f32c5c83f8a789c830dac53c4e2fa07240d42988f1a9c3b0f2c0494c878e0a085c1b69167220d21be34481fd2a4218fc437925e8cc322944518661190d23b64769474867f1a2c19f4e1385da0a841b69474989f)) (q (ReplayFast.packedGroup 6 0xcaa4eac9d528f22f82035c2a51a221f840e0806a93ab27543798be115cf0d748a749d597c236345738ba113aa2f5c5b2834f869e4cfa5ebc33305462f5c6968bde97af0da42db91f32a822f5a654c1a7034a033c919893c99471bc427086d28ecf094415183370ecd2dfe2ae855f19a10bd609b943105e9081e1548206963f08e46e743e1a23a05ac1f0825893c71bcc17e92350e22157c485425984b2278a23cc47908d61a12540c6a12181119e5408fbd163e270a0e3cb7f038e119a650c6910dbd327e30986eb0741081e10382d091db0d1c6374067854223b40334c9b92ba1c4a64ccdd31201323627687da991707f40054c819ebe36aa474c4db11d114be717852f1d7931ce08d8b2497030e2c5c04c6daa661e0a635c6f30e260b044914c6981aa46fa62fc3b1076e0c9a000c0011dd12e5e0008b968a8f00042a34c3f8002359a4ddc00113752fce0008ee68a77000429d4273800209ca58bc001162d2f460008da0976700045f941bb800206ea331c0010cc52d860008d9e96a700046584a698002353250fc00116c11d6e000875a84ff000413f48c180022302462c00111891fd600087f4812300040484a0b8002282a136c00104d927f60008f3a93eb000497e49d780023a924c8c0011b251c66000871892bb00044ae49538002254a4c2c0012a71259e00090c6924700046ed491d800248ea480c0012ab923be000959891af000488848c78002512a44bc00121a122160009132811f000404748018002514a3edc00118d91f0600093f2858700041614791800250a23c1c00126951df600092628ef300043be40f9800203e23b1c00126111ae600086b888eb000423a472f80024c0a237c00108dd1ca60008d388e13000444b46e580024332370c00121cd1b7e00090d88db3000486d468580021a12369c0010dc91a560578253191919f64d682a1133519ee1e083f88cc3198485b431380021aac3388683062519ce33886790d810cf619e8c6e8cd700043918fec8cb70ddc4fa44cd899a281a32ccdf109fe25aa30fd0ff291518765e88dd08c370dbc84e46058c0a52a40de81b91c1518167338fba8ba3437c62e45cb8e6e485a2e2c37707122c92233cb7f08ce36a48b58eda838f06fc6d441b39f7a26a20d8c1b30362072c0df81d31c2106c60d981b11ea2071c71a41b38b8a06cc91f8f46836706cc0de8e168b8b06c47d145278dae1c4a266c9e713e6263c4db8ca91409130e000870912b912fe5d984ba8923057463544839a3a44ea10dc58f0435026e2d3809a88cf06cc62f400d8aba00321fdc5bd225d0f263488caa84d71bf45a941ef84d607ba079c0f307910fae33788ee87431c143ed42cd8056275a116c4cd1b4508963938d768447196c32c421b8dd2119a050c6d511ad026e1558cf8813310741fd40838b8a428a01bc6f10a4d00be20e907a801b126c50f400b8dd21ca2004c0e10876348a000c00b001a002400083d30cf619acaca80a10922086c0bc91571e0e028401b821b005e044c9d8800d1942002c33595951ad631a468f826511b100be0058009043605e48ab867b001a017400083d30106026403180a1277e125433584912b2a010c01780470082026c628880119c63334645877927bd086e33d800d00020f4c04c866b0016017404180090142124401b9595008e010c656809b29be259c40783bd1ad6333465787811b82352a050c083001200dc005866b2b2a0034020804300c606340bd8cad22ae41ac628852d1ad6338c6668c8b195e070424182b30576328468f4099806e002c3359595001a002400083d3233e028410d817922ae026427a8f07001a011c463800b008200046ca8c8b1b3a31a41e08c808133002c8ab8083001a011c020804300c60024000906b18a2026210dc00b0106003402e8011001e018c00486730dbe32b40d4906b2baa537c16b933b22f90286005800107a6467c041800d00ba011c00780410086018c004818d02f6029c65691570c0a41ac04ccce31b2a33346458d9d0a5a070486240378106061c005800d00c600dc004400b801200340c886e10cd61b4c005872f0132342c0044099a1c64abc1f5408380121b4c6858712801b002404186d3001a055c0344083801a00246248f2a80cb2bec57683d5161900de0c78cad20d50036369871300121b4c06e815513b9002e0cb800980120034370866b0c3e1b4c39787110d7e002c01b90e305a24a544c280650226259c3e04065801a002437080370da6438c0058041008619ac39781850b9500de36980090e221afc00585d1002200dca4d8519043500de9cf80090016003433593990da61cbc479400b8da6002438886bf0ba210fc006866b0e5e0194005808302a649446688d8519ce00da041c00107a6467c33586d30e5e32b43c140658dc2438c168815319b9002e36980090e221afc006866b0e5e174400083d30cf6002c9a6848d14d24c140a680a10312333a005c6d300121c4435f800d0cd61cbc2e8861f0c3a002c2b18153029a16b40328d851a62333c04f808319d200deafd8cee80174e7c36980090e221afc2e8843f001a19ac397800107a6242c8bf925119a208c406084bf2bc256d49c688c7001614640c28d8521ee26446738cb513b5002e032939909ea36146738cef193e34f4687809904664532004c00d0ba2000401683d30cd6) (ReplayFast.packedGroup 6 0x179470d8067136d121e12b834b10fe19740f88c5f25f6519cb148b451a461834307892d1e6910ce12b834b10fe19740f88c5f22825612054c34b0cba122c00c825725f619f434b86d902a2077405281ab08e2519c236887f03da09041308309015210cc70d41db95aa2b6456b8a7109ba076a219c1dd06770cec0ad87171d2610cc928433b852e1942054c5fb03ba39b47688f970cee121c19d8f0d1c1e3ce479787f9045e02a233bc60f2039121e19d87f71b8105461a592fb014a19f40c2811502a2465ca4d88cf090d0f8e1f18486891719dc1a5865d25f6008469980a50d6e47fc24585a702fe528435486ab0bca29b233ec2af02d2475232ec0a50696095c9a74639842e093ca4842bb8fa221244058b73057631ea31bc93d06363922317c70306191746499894912ae2afc4b045819242247c48d8abf123115e635a827e8a17036476b44758616362222dcd831d21019e033858d2b2e11d2033d1410b5e541c35493d100ca1c8c1b1838f00ce192c468867f0e2e2d14a55869108b61b02033c50b0af2019c38e84dd054219f48ae89811342111c42595ad12e249cc4d2450b9392277c4c5899d13da22d43528703042e18fc41c87170e1e1f7c123871922ca531c60540678af21c7426e850b131227944cd86ed00cd15e64c6899f13f2273472a824f12f649cc4fd450b8e3a13748ae88490a16268462a89a28a17137438e86ed245e27fc40c8a050b3e2762032c29500c911d641f91c4861b1a7c10b862e80cb01943e4897305d20ec41d6838d06c651e4152829b053218e44e0830d0fe21f14500897d0a162692178c2f10c1e3e2c77c82df1efd0bc679c901d05be400a147c9c11f2d019617483b10c6e450432e83ad071a0ed4391873d0bb20194919829508e9019632e85d929ee28b4a3c87c912e60ec41da836300ca1c4c38b86e70d7e0bc42c08aa5051e02bc2bc81ad18a638c22c0d4f70e2e1afc08d857989ca15e42e886090a2b183c77a42f197ee2fec60486131911019632e85d90b5e1604a7b94790f9225cc38f836300ca057434a82f110f60a3c3f78bf717f645b41fd42f1954a2a8438283fb09b620dc64b8aac851f094c147887a80cb19742ec90b10e7a16bc2c094f7145a51e43e4897307620eb41da839b0e461cdc1b181af0e9222b4457878110de019417889911be2145415b8c750d2b2bcc539869516011456508811b154a55a45fd42f1a4121972032c1af2ada17448fa851512d6019417782f10152183c7108985234d21be8588e1b0aee21e449e86030ba1160632e8a2d05d20ec41d683b50e461bcc91a89bd0b0254043d9873d10de15f461845818e4648d437989bd075a0ec458f865d145a1f2417483b511621cf42ec858110dd22c637987110d7e22c447489251dba17dc77c4925837a183c79c48e99c7a183c6fe48b1a40a0b7c4588e3d0c1e388a458c1b5039e3dfa44dc6770aee1cfa437d0b100e61c8c3798711087e15940a982cf130a18e2432c8650e2d19764b987c905d20ec41d6838d076a0d8ca3c82a5052a0a6c14c91410c7216bc47488b104a6226c3f890fb22c6197469f858f260e2fdc60d8afb066e21ba32ec2a511361fcc3ab87f121f6057c8ad924b0cba4424108821706a2307a458d015141a094445884dd154123a6a3c8aa928f20a5414d82990c722e348a086a90e3e1f3449295690fde29bc9e88a9912c623a41a88cad21e63a344a78ac78b5a34fc49e48e9960e305461288e918692a6654c903a94df17846008651288128b6a7b90de94233b643bd8eea937b1de469747c992e60ba41d883ad06c626f48f1829905360a5453f89b71442094c8a085db166a458c3e49095263218e456049bd875a0ec4174897305320a6c14a94790c7218dc4db8a2116922b043b38b3a92e70e3414594791639219635f84e4907f1634a1e428b85d20ec41d6829505360a6414586398de648d4104871102a6242a145c29505d2469c1c683b5075a0ec431c89bf217e18dc14c829b28f21c8c14587170ca620fc919886512e64f44749919d195e103a4b9c97314de2b2c56482170236155c784483f85360ba41d8871712161c4c1da8f4907621c5c31f838d076a0eb41748639137e0a5435494790e460d8c08b847527a226f441f8994937b0a843f08a84907f29bc91c8ac688eb44c409781a1034a007400b94af04be11d2145d4790ca2488c432897314de2b2c5088ac9042e1a7c12783fb107e0a2a4b9ca2d150a2e4c5c3821703fa046c77e486592e626f44ca89c110c918e68a0829905360a54354864b0c7223aca2090f3086235e43288153004200644a7840d014e176c74681a0995f3ed44dd4b1f84762c7a656d0df01a602dc25a801923cd0ba61c682e928f22452174c3b1075a0ed41b182e90f9751e447f42e9854a1ab4022804128f2259446488e30e06085c34f825305161f2c3e487dd212a0ba487c95610382388a31bd09323b6334222dc7230c6e18e4845842f095608e4aac90f30d0a008400c887108b60e3c052834b29750ac69a086a9114208848a08723096210448d28685003e00841584b8d971a297c19b8b0899570394281810485170efc1b1828a97c31de409747d786724fb43eb8a2697bf0e5c8474bd789961a3c226934114ca1d6c88185d7213d2e86a3d85a11c4919860ce82d48447088c3304b65872e))) (q (q (ReplayFast.packedGroup 6 0x1042d784bb07f716bc8a083fb128118f649889550fa2251a250c5ab0b4624ac3e8893685af0b5c2f18b3d0b5908662708218892f38ec7fc84991ff5102e0238045128225a4357863c88130fcc4b243fb8b8622fa1f2c5b322b90f8624b8904873f069ca9a81aa866738ac0de81b91c0d0c968de871d088a093ca9442598de634d436941d98cc20b420b5c6ed299900063e48ce702d60ccc47982590b3a230c1b481df064a1aa4ad28b7500021a5c9fa8aed0bb229cc58085c1015e489c41487a703b2046c56040018b8205740008599073d00060ae85c111e61a4400083e1073f29cc576922724fe42ea12cc8c304b2541c192c16b0e8e1de212cc25916ea17040b581df0f920da41998afb11e6339c5808bc1064a179c354839f15da1a5c44b815d14e609343d190ba873f17042ca84c70c2221648b683fb15810c963e4832502d50dfe3548896864b0ccc3a39141162909663e4816b066653dc3b9416b8f92339c56f82a30816230c12c815d02de0c94229877109a22e9c05b8a8d06fe43e43f79169101622ac1f28bbb0dda05ac1e99415170a0e7c2eb8bbe87cb1f241bf859d2b4a426c3bc8bbf0d46570a192c2590816249c67384a1174e1684a4686b7112e09541f0832509e1096612c8ce7124e1f2434b8759174d09664938adf19ce1a443e48725187e1aac33185db151a1de41ca8d150cb505ae3e48ce7291a2e9c4618adf0546249c0ae816b0942114c4628259151a13bc1e8837f21f20f94228840922d21de45df8f8d1156570a250c8c30f922b7c15187f916e90f963e4815d11862b7c15184a129ee2dd2192cadf17761bb42d788c308161f2415189270e3e339c1988a8d06fe0c942ed85d907ca2efc336815d09b623ac87c910d179d0c9646187c9151a0dfc1298adf05461de4351882102ba1dac70687f10df643ec1928bce9043339c20583950ef2230c3e48a8d06fe249c56f869106620f94355865a87cb10d434b896f21020f94989801f2b0d102e67387c924222e9c205875996ea230c5468253244e0dfc414875922c51fe60ae8a8d0943489c1bf8821212a43e2205d4f719ce1f243bc84a10d221dcc35583330546345454688c3072a170c32d815d1c1a1bf437d8bbf08162f3a32dc8c30b861a8c3e48333124e0a8c229871f19ce42646698bbf0b3a1bf4ae18bbb1c1a229437684db0aae45b44478c6119e21f846bf44a191861de42e1865b19ce48445ba882f0d221fe4221874726822a345e780af0df61282417c4c70ff31f245d383330ee51de63bc8b148f932b445af8a1d0f911fde0aa83068fc342c4a6f47df82f22b823e4c7470ef11a5e2d0844d0d2e484435b8cd28ef32e6c1998bd28ee72b7c3a38b148ee31684a72473d8de214640888e6116f90ac634786f122821c8c2f08e1b09960ac43ad43138e4216ac86b880109964b1418946d989ba11144194695854a1bfc706467f9f5a39640da8f2e8cef446c7268c1c8cbb3264acd45698b96119a2acd171216515164ae8fca8a43486491984e10a4114f67a98f11038238fa28bc18718d5088e37684dd0dfe0a8411145118ef24852264c28d0bc62f5c2f3448b8862293221ec43d00da21c435c433b81da0cec0954487845e0b7c45b44798d6e2d82238c03d2399116e3c6878b1a561e643d480c908b643b2225d2ed125d10ce28886d287d70564b14856487bb052c9ff43a385be0e3609a929e867714f416141f1887a08fa0f6c4ab0cd9076e010937c82a3145c286866a828b027c95b406780ce169c24588d7069619749a88d33014a05441c683b5028a17940d58e0905a50546033834b0cba4bec34b80190e4e122c12b887f03e219f436c95850e7e328c70d414580ce169c245834b04ae21fc12080a50e4e11e40a28523022223520a2c5a7058a324c0a98cd92b9102763018f3880cf197400c825706964bec33e869709161b6422088d726a20d8ca33815d1a66029422e826102a2019c08b91d718e206ac236847103da16bc2f28e1b27ce15241c6852d028a076c04e42f385421f820edcf8520760e8c54782b703b6265a0f6c65d0032095c1a592fb0cfa1a5c24586d9014a05449a8806718e206ac2368c7101534f145364067869619749a892fb0d2e006439394670916235c03380a504ae21fc33e86d902a20cec0f6817f07ba04c403a8471015207c422e826107d60bcc70d852d0abe056c5a98545013b36c4219809d1b9618246e644338ad21db43b98843105e10cc3048fa70ab213fc54744339f6638c47d7849909910bce052834b0cba4beca338db108ba09841848dbf190a3744219809d240a1dc415b83a505e50f76928834b0cba095c9a892fb0d2e0064245867d0db2054419d869726c10cee052834b0675019e1a5865d0916006412b92fb0cfa1a5c36c815126a20294033833b88da1afc0d58d0b076a4c5438b40678696197434b815126a2029403381ed8356112c1da807522dd019e05486970696197497d801904ae21fc0f68d33091619f436c8151048205fc03388d7067617944a28e971f163e5c77c82f1056e4a2a19dc73f0676386a033c6970696197497d801902fe095c33e848b0db216ac699935110fe07c412b8c5f11ae019a054c34b1a66197424588d70032095c97d867d0d2e1b640a8935110fe07c405281dd035616ac23680a918be121c033c3dd14da) (ReplayFast.packedGroup 6 0x1bec26e80410b5a132c49f875506ea238a020c04700861544022906f1e7e401431590790e1a407c16f88fe8023241c007c00f0cc623240ee801503762cf44b286fb0022155402085d705d224fc0ae81d711c501062d780150e6e004c26285e518a220ec30888450c79004602f8663002a2cf44a388c90b5e300c91a895518a223cc11188fe801f01040ae85af00be005433181bb001e05c4601859b049a0a541c1896511b236ac4519095207e23fa007c0150e6e004c00784cb0bc9003e59e80130232017403184d7094e010400780110bae05dc650805f06821c9c33191a119c254ac37982a70dc248d2020c2e9049a2cf402042e98026017403185d72486135a020c01500be51e402080430e6e2b1c41d85e485af169c90e424d861a017e25d805e843316ec2da894a8377011c475411980ba018c35584d6815b102449f4061ab2e062c99f405f9062005603080ad06d6155408c80150daa004caa08567037620ec8a084a704321c8c38786b9049a550435682e912ca257c8de86871096397c47140158026155408c8567037620ec00a93692456017c378870f16fa0c749ad4219843225420ddd1410432178208cc01300ba018caa0811909ae169c4aa911d18ce17fc3068555008e010c4a887df147d0466aa095a512a902b6030801300ba018c16b838b2a8202b426b95a51e0d02b603082d7071606ecaa089550026018416b838b0376132c22e95410c0e13d49868597127e232448a885110a6224463389510d5a25941f988b30d52225c126911d02ba011c0228041008608843a4870906c6257c1cd829f062a32cc3f88e2d1de23de48b280ad02322274320847083771ab400984c50b220ba42d28965107624fc24f81ba87170dac03042d780c20b5caa0838b12d90ebe0098047008a010c7858f310c561afc7a043a78026017403184d70bce16621c5d541008e010402186ad12ca255445c8c670b3a24fc4a888c907e63cc408d88fe85af0184aa0836b167a254416b865b05d10daeaa0896c85d3550449842d78d5a004c26285a512ca127c41d893e83772cf437889d5235a25420d4c6870db10186009805d008e010403182e906d6018426b9597035222e487785af128e257c4aa8b99126106a6009959700ba018c26b8495008e01144a489331546102c4b083d520be400431586bf20cd01861b582e90b3e25b42cf80130e461ab435484cb00c211bc05281bb049a32cc49f81a912aa319c8c3804712ca251c493895111920fcc2ab81df1f5d06a61d3871d088e25944a3895f11b21a7488294da80c3004c265859f1bf231440308cb30d5a011446482d7124e077c7be40619bf2088402f805d00c2018c9b8902d035254ac91a859b127e232423e89548353068c1d781a883771c8c009933b03750dae00a806307d10ba6174894912da168c2cf895712661a3485489610dee236c34388f704350ba61b5838b04420ba41fd447d8d9a238a1fdc36b002601742b385ad08da11f439186a90d0a0184a998a1c86d7004c02f805d00c6167c37784d7229e4f441ae918706d50e2e0238041071622e441d85ac8717004c02e806309ae16844aa436ba8f249549ad9274863b0ba41104311826e121a16bc2d711c50c36a3c88c885af1abc4b2401380260b5c02e80470082018418e838b06d60c4449f89270cc212fc35595510c7e1a0c14e830d11c6245445a834b21d223ca188c04700821a3411083fb097e0c44aa8863f0b5e114c2c043fb92820fec250438b863a51e40238041127e238c41d9551052a24c4220845311b22554345824f0e3a0e2c4b686ad12ca23241c2884c87170104023955108a6255438e8441070e23ac4268964863b1f2c02f805d0082010c030806311fe1a34110933f2b2a065c0c587610639004e16b8013071616fc24b89268cc3011c47589648b7f0884346805f00ba011c020804300c2018c99f95950b46065c0c58761185a232a24bc2210cc1004e16b838b28f223fca3c88e3092e011c00982172b6e259224bc047008a010424b438b86d651e447188ff070a23221bac38b11910dae2df82210d2e0dac46f838711f10dae34b8375069e0daa34bc8e512520db448145bf91c6249c1b688fe86d7237c472836b11b90e9e309861512b50b5e16b83a70d2e51e44b6804711d651e44b2829511b2238c12785bf06c61bec77d86af842e23fa34bc3a7097619844934663a8f212ea1d3c04711d60b5c02e80450082198c17484bb12ca249c47f8697122a0d1c47188c9042e02bc71c83a5074e38dc94d8e228d2f1aa417484bb11fe011c475896506c60c36381805d00c2238c14e82530d221b0431f830c8cc70ba425d8927097623cc02388eb12ca017c022804100c2238c18388ff119202bc17682171c6d12ee02e806121520a7216bc36309760b5c2508941127224fc34686f7069e42a473f88e71212234c31f83b28943011c475893b1b56228c88f893f2a82565c25089348ba3093c72f42d7897601040238c0f062212fc31f955108a616042e883110082011caa8845310760b5a330c74712d9174602080472aa2114c41d831100be177403281ff126217444aa465b92a223248de884922da31e447f45d1924e010c4a888c9237a077c424916d11fe31e408d8c568b0320ec02f80632a821bdca3c86ef0b021d1c2e885dd0aca474438944bb808e)) (q (ReplayFast.packedGroup 6 0xfea024c04919da04d465e813b193a03b40a08d3b0286359402a8131188e185c30a861327760cec96b852d09ea146c6ad93d51aa901260248ca7197a04cc0bc8c9c8093012469d813d026e32749198cbc8093335c0268c9d026632f409f8d6501ce012c02486190c2e04e462c80d700a621d43a580810e9231f2029c70d1ade015402986150c26191209cccd7009a327409f8d650e1a35bc073804b0092015402986190c2e1854309807f0e9a21dc322404d809a012c0248c470c32185c0c8818d1ad2316403f9233197a04e40758d650e961da49f888e11aa91d560bc8cd68e9302dc00b8d2e8e7b37dc74746e58196518c7ce46b199fe199633281c9038a3812332ce17039e3b6a2a2c6f10a8911ce3ed8392880f47ac239828487eb13f496c43e59ce60ad4737430f8d62235a0ddc30f052a01441f2830f0ace06ecab283f505790c4e1468a64861f01441f283130ace01441f281bb0996112415e858f0d1e0c3c2d7923d258a452ca7495b3032a1de47cb430f940e1de426e8b9b02be2c541518bd306d20c3a0ddc4490d1e1c9c93285e30eb61c9c400825d04b606ec265868f258a101c2a4914b29d2008c0cd8189172115ae26586ab0d1e39921f2c0510b3e303422382bd0b1e137402886130e3a0f94425884f22d215ac5358689217a2aca2b5cb1500ce2e6c14a8bd327a62aca1facb151736281c3b38a6a80a30af4372805107ea1bac2c98650800f001c9d443f5a1522fd215ec3f51841014602886e50ad619945258b6f066e09448ca8337054607f431f86eb0f861f5415e82eb22f62fd2332c56b11121b9437587030cc917c60c3870e8ad715ac2f8470383fa086e343821a8ccb164452c86518ca217dc5cc45f1869e2fd22b5c56b069e30822b5c56b069e29aa2b5c6870dca07f410d405180a2308402883f5869e42a4444405180a20fd43728bf50b1e13748548a4b24be217c43491370f8e15ac3329195067251e45d443f58dca16c45f185f317ea42a452581fd0bf642a4346933f216a3b7c0c393451ee1014626e86e50dd611142c98abf07ea17c402846e595fa1b945778c290b26454c2fb81a88dcb17cc57e8b9915dd1b6612888628d9b0a843eb42238b9e088a357c4490d1e1a12356c4e92a1e003a287c5250a1e148a34bc59700ea131233cc54f04ea4f04331c1130e790a2e542828b150e51e43a38a828517088453b828b071d189e50e89730441095612a8eee8a0f1ba431385068adf492c2b78445069119465cc85f3035118e60a4916e8aa725bc989436d8bc617942a4955086bf45b42a9434d82924c4a1a4c349173e51e45ed434986be2f64594870315220db434f865116c62f6c3468349267e2b941a682a105da18e452146518ca20e6c330c3091439196e1a383ae8ca31d1c5ee464191d6192c37988d10e2214fc03990b1060235e21afc88b17b50d7660b9479176a19045bc89eb06d21bbc328835f14a60d7457b803118250d7e1af8651a67e305a320cc170c824cfa327c6a91941190654e8341068e0d2c5da8af714a62cdc15082ed0fae304a032c6a900ca1d0231ec6790ce20354394462b85360fea308c14d08dd16fe19b87ec84b34cfc445818713da49d431f9517133a26bc45a898a801f003c12c4067801e019a2d2c00f16fd166e00789e28b33003c6464009801e00222cbc00f1c89160600790848aa3003c7f34547801e193a28ac00f0ca11276007849c89e3003c6b94483801e120a276c00f1059131600789dc8977003c45d4085801e0212250c00f11a902460078090892f003c453444f801e113a243c00f24a111f60078dea8463003c1184471801e47720f2c00f03c9089600782248143003c05043c9801e0f22237c00f1925115600793d68817003c6244069801e01a2204c00f12850916007824487f7003c48543e9801e30c21d7c00f1ae90e9e0078d628717003c62d4383801e35721bac00f1ab10dae0078d5686cf003c278431d801e517a18ac00f1a890c360078d2285d3003c69842e3801e3492126c00f10e508a60078d1a8433003c68b41dd801e34120ebc00f229107360078cfc8377003c276409b801e026a0bbc00f19ed04660078cd8815b003c44940a3801e335203cc00f19a1018e007845480bf003c44f4023801e008a02ec00f00f1011e0078cc6808b0b7c17190108087010c4c38de680873b547764015868e003c15386f305661a3c22e86a90e46005429691410442151c3be896719fa1b9446386e100ca355ca58916f13ba1c3c6908f5d0146229c0c28a8f0082039461587850ede010c1b3884109fe1834629942f1b91010e517942f1b4a38c2020c0410c1a315a020c5151e69005600782a70de61a3c8a0894f0fb6386c1148d050e4645041a885e1114246943ad4013839a3b8a008c1b91c51003e00780150022086412680130f96017a009c00f00be51e44a8805f28f206ec4b280150086003c00887370bc6046c0228f0d042e017ca3c88e2802306ec02f947912ca004c2298015002216ec46480410b3a501c0b88915070636ac45487a50f96057400a93170236181c1d74041802a06ec02f947912ca1a6c4a384db0aae174c3e54013802a00442dd805f28f206ec0078737008e0e9c8c38947015a155c2f3906c8023017ca3c8951001f004400780150026198c4aa81bb167a16d44b2894718a2) (ReplayFast.packedGroup 6 0xf6464e80cd005a359430986170072108c1ed84fb1ad20cec64e802b197a18540c28cd701d60644676804f00b200cc6ad4059a79a4bb40994033806600e40168d650c2e184c21183d908ba01562179458806700e40168d650676327430b861308460f6422e83db09f635a40c88ced009e00ac65e818519ae03ac30a84950132356c51d84ab18fa35b429892a8805b00e430b861300aa327402c8d61087600b4676815701be03141ec83db08ba13d428185651ad24cfc0bf8032818b01646b0843b005a33b40ab80df00ba08ac02a8c9d084a10640738d6f1ab61eec2c093f90f6234ec1018d0c805b01646b0802d009f00ac0278cbc805b01646b0802d0157002469d402d80aa327401c802b197a185c309802d1ad2140c1ed88fd259e43542128d5b05be14b46b786331a4d00b60628c59019201646b08055193a00b405540c580aa327402c8d61087600b423f8f19018a02ae055842501f102ae055823701f31afc6b740c58d56311c0628c7d0d7a12a45d940ab805632f401d83a92249016602a8c9d0072185c3098421225a0f6428184611ad231640ca860f19d9015601c86170c2601546b7842507b2016469d80090199016630b8613007201546b7842507b2054c0158cbd0c2a08dc0558d61087603842378eff0482349c6868c830c8a21f43df405582a6016402a40ed830a335a02cc6130c2e00e402c80ab07b103366b080ab88c2117c62c819b1ad101660a9842100ab0b8c6b0404f835a06d40dc8cd718fa51ac6b6403f805632f430c861502a6091411f8d3b2b9e349a01cc039084a35bc21086bf1ac100e601c8ced10061e2c0158cbd007e359409d804f193a054c02c80cd00aa03e46b08d2719ae00241d18d3a80b300ac65e803b00921ff40168059045600fc6b2804f193a054c402846f1ac202ac63e9019087e35bc9ca8235027d02ae01f8d65009e32740a988070eda200c406802d0156356c07680d90f3a3162055c6170c2a064a027c02d0ffa00e4676803f1aca20143d588030f1620340158cbd0076012430c86170c2a03943a5804f00b202ac63e807d18b203640a08d3b00120c346b084311ab6064e24c83f6828308cc117813f9a1a08e4693404f807233b43fe878910121edc0158cbd0092013c06480cd18b235840048c2b195634ec1598d69040611fc6138d0c815700ac65e813b112a14b49d687890076012402c946719ae02ac9f5944905660bbc27a839b07d634ea09dc02b197a06b40da8cd728ce31f201fc03919da1ff43c4802b197a00fc64e80e509fe4fda099c5331b0103e6064818118b100fe0168803007233b401f8cd7007233b40c2804d8c0235a201fc78b005632f401d86190c2e24bc0758a8b0a661d2c6b68d5b00f6020403f8c7d18b212d495c4039900600b401f804d1aca13fc01c8c9c809b03740268d6102ae20243de80e71006203401686170c2a03b46ad83f7092a12649468c7c81db1ff4404802b197a00ec02486150c2610c46bc822b00b2031c63e90fd0e7235ba026c15710121ef4073803f09ea200c4068855005632f430a861301be10ec02e906b045614b43228d811ade356c2c0823f0099039e0158cbd0c2a108c2108425083235946b08d6f1ab6055c06f81f10b0201369fc804b9a4e34ec6418d0c807f1ff43c4802b197a00fc96c8c9c807f200c0168039805632f401d86190c2e06340bc8c5919ae01fc075874a805703e401c8ca719ae039c0158d5500921854947852d007e203c6c08d5b0a86359427f92e7067500fe01c8ca719ae039c0158d55005a186430b8805067635942a1804b1ab6140c01f8d690e9a01fc0ca8c58807333b49198c9d0056355430a80391aca108c2fa84ff027e35b440187fd101a1e249f593f719ae038c89890e10a5a19ec6ad403992c617ec6b6402b805610d401c8d3b01da33b40a48d4705c608ac1208d6f1a1a01346b2814110ee1ec410180f9a4663272026c04d244503b601580391a7603b49dd8c9d0c1a359430893d90456090466b81931a1903b6015804d0c1a3592026c14d0c220b8c11582411ade01346864039848e10aa015c13319da3584015860b1ac900ae0998ced027634ec6b08c47029a10dc0158d6f049243f40eb8c7d01b2316401c80f9025500e630b852d0a82150c6b68d5b228e124ca05402b829a033402486190c2e08dc214802b1a1a090402e901901b231f462c8039004e4bdc03e80ed0e96038c095402b846e00ac07693d92776335c64e81938326080a099c13b1a76109c6b28437081604640998d6f1b4e09046869223009b00ac30a8613009a03b439c8814884f03740a4813b1a7635840248427085a3bfc02e8d2704560924120803d1ade34340a0802b10fa215402c875f018e31649d38c7c885b109c0a486170c2a10e42168d6f1ab6050443a880d07f214b4096413b988e091c09d960b086e17e467683bd0e3117e63a48d648277358406e8ced0bf204ec6b245f98bf2258c6b647498c163582215c43501c2582a19dc423027d080e30c86130572080a0a1c60119d9050630a8613046e10ac322413f8c2e184c27f83da8277358406e860b19d904e621d8564826708ec08c40ed8a86356c01f8049009a107ca114055819a358411d846e80a7183c6b0404d8c2e185429685431ab6107c1fc404b829a185c30983db225a10946b08d6f01be)))) (q (q (q (ReplayFast.packedGroup 6 0x36e40ca8e8080f7037416e8e9b1d5a3abc310864910ea02c436887971d16509c23a8df500f602da058c60302fe3ad2055c3bd076a014c03e85550c12026438b81e305c5026675882dd1cf901f60f9823b07760ef41da839b1d5639dc65281370472013c74e823305f21f9c42e807d1d8a1c5c30485ff0be63b0c7638ec9087a0b8a03ec119081610dc20b8ecb1d82192202cc3bb077a2c7a02bcea91d720b7473a4053992a014c75382df1ced014e16e82db1ce100fe65b803e809f3904531404da466506c90a404b9386280c4bf83b3134d01262ee87230a8a3b8201fcffd196e3c9c16f900e80730b7417a4033819e0682016c79125dd00ae38589bc804f00fc0198c9d00723594026804b009e33b40168d6909fa009c62c817b01f2335a013c0391aca00cc64e802d1ad213f401f804b009e33b406f804d005632f407280270076012430c86170c2a0fd4003877f00f601f44068c7d11e2039c05c402d807e00b46aa84350096013c676847701be135c24a80391aca01340158cbd0066327407280270076186430b8615032a31640298d5b07fa203c3a6807f02fe335a029c03f0956014c6b6404b8c2e18640158cbd006632740728027007600e46b2804d0c9a1e343a6802d1aaa00fc30a804b092a02646ad83c5095612b46b68c7d00a6020462c8cd708f633ac0c48ce48097185c30c802b197a00cc64e80e5004e00ec3a68781007235940168d55007e10d48408c5907ea01f46b48c7d08ee515201cc04b007231f48d8803e809700fc01c8c7d00b2356c0258c59005632f40198c9d01ca009c01d86190c2e185424a84af1ada14d41fe880f0e9a01fc8348cd6807301646ad804b18b200ac65e8033193a0394013803f005a355401d86190c2e1854061807d0ea61d343de880f0156125401c83fd018a0fdc027811b1ade015c676821d02ae037c6658d268157185c30c802b197a00cc64e80e5004e00ec0258c5900fa1d343c687770e9601646ad803f009203040638895275a02c41f888fb0426349c11c8d0d046602aa063c03f005632f40138033193a03940258c590076185c30c807d0e9e1db40278ced22324fba060c6170c3200ac65e8033193a0394013803b0096316403e874d101e030c02c8d5b007e00b46aa8039018a013c6b78ced0caa0c7202cc04b18b200ac65e8033193a0394013803f005a355401d86190c2e0f148f28d6d00a64fec296805918fa01f40e7918c80b303040168d55078a012c62c803f23ca35b402993fb0a5a51746b4802b197a0354a40845d00b207146348cd68183012c62c803f005a35541e291e51ada014c62380c10186520463e846b26ea1e0a02cc033193a00ac65e88950f1a17bc6958ced281a50fc66b4053805632f40198c9d01ca009c01f803b092a12b463e80c300fa073c01c404b805632f40198c9d01ca00b46aa803f086a012423d80db00a613d4840849528ee027c082804b0efe35bc4068059018b185c30a841f07ed016613a8d5a80a700fc01680591aa9012e01f802d1aaa50cc13080db006632740158cbd188e1f94686804b0f6a1e1461582b91a760564204404b8066327430c861304024bfc6938cc91a7500ce0168d55007e10d4019851b0096323c62c404b805a3554019851b02a600fc21a802b197a0124309805300120384171846f1dfe09040258d3b1ade349c68687bb0f7a107c16f87b10f26356c9e19483056614b408a80e30241014e02987b9009700cc0a9802d1aaa00fc21a802b197a185400480e108de3bfc120804a80a7014c0198027005632f401d80490c2a184c43a8751019233b420586451add014e0198153007e08ac2374033807e00b46aa802b197a3594026805318b203146b493b91ab610740198191102e33b43ca892f01d9014e029804d007e00b46aa802b197a33ac0c681811ab633b466b841d089600ca062c601018a33b2029c02d1aaa147c6b4814300a63164062c755009a009c01f802b197a00ec30c861701d601fc3a6878d0c9a07140e08d6d28c631f2029c02d1aaa147c6b48601031a33b2026c52d007e00b46aa802b018e32f2013c03f005a35540148027193a31640c68ced00a63594062851f0099031e29885331ada07b46ad40c5805a355401f802718b2016623d94e280a7036c21a81530a36324402e403f807e014c676403f805a35540628d65086e35840158cbd0076012430c861702ae031c66b80eb019a316401380cb00fe1d343a5877f0ed2016463e80d100ba08ac01f875d193a106ca0692d513d2356a02cc02b197a03ac0e08058807f185c30c802b197a031c66b80eb019a3164013803b00fe1d343dd8d61019600b46aa80c51aca10dc024806f04561d7401f84291add0336066818d193903360158cbd018e335c075803b0092186430b8029019a13d4003807b010231f406b80b681f300ac65e803b0092186407580290c2e001c0408c7d020a1dfc406807b0c2a4b446b6950d284a039e24a83fd1ab503360168d55018a3594a6e802d1aaa03146b281951ad210dc22a80c70c2a1214066906b1c9614fc3999353068903366b085eb1ad9031e0bf8d610c0635a2062c6091ac10166063802d1aaa00ac65e803b0092186430b874d00721e3424a8499023e356c296866c8073186430b91c68067185c30a853307f100b630b8613007200b46b284230676) (ReplayFast.packedGroup 6 0x1e4402c4063876e001c0d5829b008e194c02786731bca0c1417e83b1076e012c146829528f2001c03188010d1e123421b807b83d629b2031c5ad00a606842bd950f24e202dc14785690cee17dc5dc404f8536011c329830505fa0ec41db804b051a0a6414a9479000e11bc26786bd0d6e12842178085011e2304475804f1226018c02981a1224201ec68389c113c21cd45dc407b8a5e32144f94063810a06149dd87610999013e48985ad02e605c4ac3404b851a0a6414a829b28f2001c2cd851500960edc02383050ca61314a1b888d009e1af435b84a1085e23048578c0b21ee014e0d091a10355013e14d82990a2a012c18284c50dae011c20290bf0ca650dc1d883b7052a166c1819479000e19cc19381f9009e312c33a903b1a0e014c18583870515016633a8057813233d2027d1d90a9e15341ff840105d21792025c00700ae0a5414d80590532145438b86bf0b361c5c31f804b0ad219d2025c04b0cea42e40278a0913520ecc4da4059800e496c02bc29b0532145438b86bf000e29b414c829b0a2a510438b951f07f6149c14a859b06060a3402b8125073201641918171137607e403185e480b30a6c14c85150e2e0fec82680571b5e0e6409286bb051a1ad439483ad0d7e149c7e5832d25f61a0c12e836d00460f449078bae80af0a6414d85150e2e1aec14686b50e520fec09894412a3e194c35f8fcb052a166c181852d000e0e6c962854902b6015c207919d003600844dd825f064617940518567033636c46ea8059035e31744b5842118ba312c020860f01d607041888e2280b3312c7c280412aa6048c95f807f1b65015e96284b108a20e644dd825b04ba0424011403d988606ec61e4007877a037414c803d00fa0ed41109479052a01ec00383bb217e078c0f28079008a1c5c33985a51af210dc1938053234e3b3c53f8ac114422d548468b1d0bee16fa029ca21163a0cdc560404f8b96288c1c08980809b18ac38b4007876a0ef406e8007246606440a783bb009a00fc58f8052809b013c14c804c809f013c06e8007029e014e77f90bf21e600741ac8114809f0eec1de804f163e01360039233029e0ef41da804c809f0eec1de807d05f501363018feb008b0b8c2378716800f0ef403e8007077a01141dd83b526a20c9c12e80230d06078c0f280790e2e36dc7724045876a0eec15781690651001ea3c8045077a0ed400383bb200e013402790bf1fd2085c14a89bf00f63c3c588404f877a037414c803da88223ac0ab8d78800f0134022805307760ef41da839b00ae016404582a52ab61f343f887ef21f61f74003803d042208e485f9109009e1a8c4d3915516061694a20403d81ba0a0c7f88149194e4a3c90a82e11eaa14b400b80e3016e391c01e9029081615042a1902b039218ec502403d9aa2009c01e8501242500f686e88411fa6105c120805c800f35446a98027027a00a442b90bf05063fc40a48ca7251e4854288803d05c208547aa87450e86005c07186e72a1a1504790888f1c8e40a481284f701020f0c003408b81ba2b44027824104720a0c7f88149251e085c4df85150a8e1c5a02bc05300ae01ec15b8ad080af01ec02982b7027a01141da839b00ae485400e80e321e6040c3c387e9027a0be4045822b045e082c7e24057809a01ec1298045076a015c10890bf10ae0a544e08d070dfe170c77d4057809a014c02283b50736015c16f8dc10f0e1fa40458fc507760ef414a91f880af0a9438f82b7027a3304781822f05c20be43f1878118ea040c08390f91db603a48b4817f0d9e1414793404d80a60134a3c805700f60adc5394057808a0eec1de83b500b229cc027824104720a0c9a19214809b51e4145804d00ae01141de83b51e220eec06e807b14e6013c0bf8241131e403c08d85ff154a14548064057808a0ef41da83bb28f2015c539807b877a1f3c205923480af3d4c7888d43200e013c19b8a0d131e09e40e2853d12a64042026c04507760ed41de900700a64854026801d052a08343fd947914e501161dd83b5008a329c90a80f70652015a022c07b076a0eec055805701ba48a41408299077a03741da81e303ca1c5c28a8d7908de3c4c25f85f70bce3fbc0228f16815743cc85f935110ae026685c846680b30eec1de83b5009a0164141407d8a4e1b5c205871080f70b6c16e805307760ef41da807b05660adc15c807d1be608e4141407d8776485400e90f3256a3f0a03dc3bd076a015c19e8a0f00f60e1411089a680f7088453a4057876a015c110837880af0ed41458385070e08844e1405387760ef41da8053194e015c40e807b242a013407b832900fa3a2475180990616090474c828b056a0e144ca407d876a014c65383bb242a03dc194801700f60ef402b881d01ba0b6c745830b016e01f41454099876a014c65383bb242a03dc194801d077a013403d8057103a3a24751830b05160e144ca82b504163a6203ec2db051237d203dc3bd076a015c1dd881d00a60ed465383bb242a03dc194928f077a01340a4807b1d8a1c5c17186091d8501eea3c80dd076a150428a8ec90e860a441ef89c080af014c90a801d21e5014e1de83b500a601f41dd8057047202ac03d85c71d6501ee029823b0232055c237840b086e10c420b80991d423a1403d8e6f07ca39e473d86210782192443b87b1100a08141ec826508be)) (q (ReplayFast.packedGroup 6 0x488c02785a117f1013e902861d05e20adc5604045a8f21332021c037075a00d414d801f0096001c14c80470992030400d80390076054c0c2862b018500de023834100f500d6146801f00960a6402384c914ca253c00d86bf094211dc23684d3018e36dc38b80cb0f06104c0a6825b04ba365c011804f01fe062c03d401f8182006c025800705360a640238295051a51e401a801f0d7e287c0228db70e2e04c44b7803b029a010c24a91b30b5a469c3c181f3011e015c1a88037075a17f41cc40379bfe36ec1cd807b0316540c3b09473006e01e46da87af209203d43ba8de280f3444c4d59012803f00d4060801b00960a6c14c8047052a0a34a3c801f00f218ac6db8de50e2e19cc772803b1af210dc2d688eb044e083c06581f905d2035c1d6819f05320a5410780070536015c0968e6d019a029a06bc04700f60cb41cc40cb8dae1c4200fc0350036012c0038299052a51e403a801f0b5a032c1d6839902e24bec0d083a721ea4a84a5785770bce0d448a8955081970a5406091a70196001c14d804728f2006c00f807b0316067c02b813100ea012c14683ed019b19d49118761036e071c05e84b70e5212d430786bb2302371c7d28f6d0dca0b347cc40cb800e0a640239479052a015c01a80c1041e029e4d28fcf0c1e3b0c72e900a80af0d8c03d834100ad00de7c08f771d1e3f3c4118eec803f01d401a804b000e0a6c14c8047007600dc0ad83e7003e04ba01ac29b0532011c06380a7007600d2063c6bf18ca0112053c0c10036001c14c804728f2067402581850b5a01ec1cc83a70bce125497d90f50612159c0cd93bb051a0e6c06186bb0c56029c09881531b6201047c28c4b01d6058c06381650f361e643c787ab023a078416f8e22818f312c0208c5d018b06b43048e3081873194339811501e20cb2060c3530532011c14a820901821c5c087862a81830a64023829504121bcc0a9862b0e2102e63798696816f1b5c0fa40b38e3e313a058c7250d5902ae2c981a8809f0c64027404d85560132053c4b7118d02560038638811f1a0431e408b835a0e32044c0071bb1021e33e85128103001c8b7407d86d6019a03dc007077d01662d98eba809f0c8c278404d8b4e113a01fc27304e100e64678a6c806b0444026401b808e001c00d804f00720a6c14c803b073e00fc14a91f9000e0a6c14c80470096006c027803900760e7c01f81a5077e0e64a338d710992357c19191fd22620a5401a8351051a51e40fc83150f0613345788e68807f0a6c14c803b052a054ca4d807b221500e6023801b05360a64027803b051a0a54379820902a618ac6db89fc805300a430386031f2100a67ca860f2079006e027804700960a5414d80290036053403d910b0255006e01c829b052a012c014803506a2011c00383ad222e0d4c1a083310532013c01d828d007e0f5c02c80a72542287c00d80892b4e26c44d489831372264caa88fe304d61fb202cc3d728f2016486b84cc80b30f5c23d82d9213e016495d85e707c226b202cc68f06a60d0414686ab2a42282c7ae872e80730a6c14a8029008e001c1d6911706a60d0402c8299009e00ec1469479007201ec0a6807d0d56435ca9086af0e0e3d740fb86d280fb4aec3b08ba1238901ee347829900f20114031c43729464d8201dc5610ac6017201cc28d014e021c04489bb1b6e162469f86f10ac614a201ad0f3217e00644a780a6805301641d6804f000e0a6c023804b28f20e6c0d193d9006a01d42b18029047243cc85f81f3004218a4475894f0c960fb420680391a7e3bcc8ef88cd0d7a018a01cce6d034601ec01d803900fa45dc7c48d371d0e3bda01ccddf1b8a375c6ee80e5057200e203ece272a0a01f481080b31fc901f63d688110c8e109480b80b31fbd00ee7408e951b7a3a7c7668ed3007603241664029809e016402380070096068c9ec835306820eb414d829528f20e6c014803f00f6469c67a900f1f423f646ef890f1d8d01ee8ef85088053013c01a85630096016400381a327b20d041d6829b005201f42b491df00f501f63478047009651e48e284c9268e535c35f8db680f713242f68bb880530d4402780350ac601d402c8047000e012c0d193d906820eb414d94791a7e05bc05b88cd0ad200a48a1841100c612ac13e40438ac65372014c0070e7a00a4a3c8d3f1cda0a3414a80630d7e25bc229878304be07a43038f771c523e947cd8dc70086030c98f40638c0619da01ac04b009e016400381a327b20d4c1a083ad06620a6c14c804728f201e431580451af2158421b82c51b6e379447590bf006a34fc0b78583016e020201ac03f00c633d401a4059875a0cc4027800705360a64023804b28f20e6c9dd8153156201e431580451af2105c2b08db71bca23ac0c18199277a162485f8d3f1e0a00fc1a0835300b2018e5988a7b156e2c645a087ed0b76275202cc3d7007e15c4901860f1bd202547b0404f800e2194023c29b008e194c02786731bca0c141d883b700b24d44193832b0dae1b8c07d84c51dca05b401140598536011c3298913009e0a6c0238653060a0bf41d883b700960a54a3c800700fa018c03d91ab014e4a8400b812b0ec20a3c02c848b010312fc2f3407b8ca619cc6f2828d10021a3c95d807b0e1610dc4fa848903121d842f3828e80f701ec042407d860a0bf41469479022a) (ReplayFast.packedGroup 6 0x136c55d94c282c7063c8548d2d0dde222c1a79597044255042c6836306ba058c5b38a4500622f920b1c4db0aae1bbc0c0871f0546058c26d8557215234b451c8a5d0e02530a0c7cd2d2a2e2c2c6968beb1a5a42a45308339056630e41a79541171e1b6444441838e8e05da0c0c34f215234b45158c8b171105d6382817482ef167c6969479006e545c56c85b12a822b5c2ab8ad322a62b6a0bac6eb0fb105ce222888682cb0d7c4524163806204ca0afc171028d04eea3c813a82b723d4ac78fa28167136c37480b282871d1c01b41419f9622341258d86827f16f40ea410383be040a09ec3af2a1605c42bb8218826f1854af641338242167c1a78131a282565c44585af16d226fc345828b2a82168c30a869f049e2dec5c48d9b2939048613082b328f20c240908e5b235d048612880370672565c8a08221111616bc1b18d7b0b52168c3f9875701be0bb40908c7717da30643e88c3482432a5454f87d1154d00deaa081210dde42a4a3c8131026604dc09e93d129ee544c01b8a36827b04cc09b86ef235a42a4a3c95970b4628dc5d1835d1b162eb209bd4791a5a2f0a099c131215251e40998a39176e1d9c066413382620a8c38f86ef024246b485494790c2604cc5ce813704a20cdc34481fd006221ac1b18699110104de5188a35103228ca099c56702621bbc09091ad215251e49e890ef2a2616bc1b180311462049451a41318dde04848d690a928f204cc0988a39146228d440c8add2ba628ca08ec11d209504c637791ad28f204c4a3c834f16ba1c0c5ac41219a5a167c09e813f28f203340908bc30b860d3c4458b5b04ce2f12090d479019a04fc2e7813d069e565c99f858d0b520cc40908b59026e2d7209ec13f28f242a451c8d2d146e565c2d485ab027904fea3c82b3027734b409d8bc8827b42a4a3c8a31146a16d4092413bab2e16a40914137a8f207f45b9859f16ad04cea3c834f1a5a2d6a098c34f16ad04ae24087ef1af504963778adc824706ec5e6412182be173c42391710add04260848b04823f118c80d9016823b4d149918db6822351b41f64109820e2e241b482a30e3e0acc1cd826104a24c643f887ef267e222cacb8e5b186a16a45f2874706ba1a2c61c816b2282308c2ee94c117fd041e8548a3880b31c0402c85ff093d04160c781970a49040e152836f09be17240af925d0f3e186a01dc03b05ed03fe089922b004a148a07dc0a52b91004e24886b10026387a07cc6f305821b4a078c18301e103de83b860920e903ce51c81bb14c103be07782c281c71ba432840df969a1a340718b3f215228e406f8b4f2a0e55049e886f7168e26d459c8b33157a536c3b3884b163643ec1a18b2324da29f206fc0df28f22d32071cb4d11162d2c38086152b2e1a34aa086f70b4616ac1a78b39157a2d1c5968b1b0dda0a8c8f040df8e8e2c8a024d1410ab61bc402486630a41030e07b811301ee000c07c82a701be4964071872701860cb497d86710d060974a99867301b207bc1688b5301e6069a061c0f700060a9c07d80ff072e43a49a881ef05a21c3406140ff81f6000c0718673072e43a207dc0f7000603e40b880ef01c61bcc39386a90e7e0884a33866b064613cc1e78685079a303c2f040f9854e1bcc39389230da605dc0e684eb01f200548a093d101261b844dd870e81f30e5c1264047854e05d43798727065a4bec34180470da503ce02380f281ef0a9c87190c301ee07bc62f40f7854e03dc35490e301be038c07c829d09761a449b040f981ee1aa415380f921c603ec87486f30e7e19acade84d9002a038c861823906a24764a33836302ba142c0fd82eb24b20acc3938071052e06ac2c691a109c205442f0870f1a3218fc220810301fe2d44510861514fe2d24597869f049e0cfa07fc10701fe041461740ff8c5e1fac91880ff0cae21b43638a3910c21892083caa5020b046c020410386c60104547928b131e25f450280ff849e18ba07dc323044103e615390c303de0cb207bc2a721860e5c0f790e881eb31cc5df40f1830a0212076c4a70125038e07180e98602043c63740e381c61bcc07084c481cf077436940e3854e038c00490e281c7044c0718153000604e43e080e5a2820e5a071c153087643a49a8825d0b3247da06fc2470d95036e39186f116fa257446880db0b4e4f4420340dba282178434786a90de20ac4468822d01710336066954113a1035e2708966819b274406b89cf215225d406689c513920d540fe8d8b10ce086c4e38835139a420c2d1909b1395035ea8b8996819b167c4e840cb83b64c72063c66503a2074c0e58dfa818706140b6859901090306a4d851d0865029e6e88e831bde06e430e40638d1e018a047c68f091901eeaf58bf480a301445f8402f9d7e410c78f9037175600ba03cc691050d0196309861517d9017e7278f2480af36dc2c5404f86fa3202025d0ad1b1d011e2ba805e808b2734590811b1779010e06f9315014100e68c48747154500de1b18030806b02f43558728803f007c82a85f320a1007e30485f720b1006e27783d080070194003829b051a51e41cd80470096006c00f845d006a13241cc8a6500f602f40cf818b033a168402b81b113e23e8c7298ec90006378201ac2990096007c4a782270182006c003829b008e0a342648a65006a00dc1d68043008a02f4a3c8f970072))) (q (q (ReplayFast.packedGroup 6 0x44049fd81130d2503ce079820485d33cdc6628f2c85c72fe460341cf875e0002030c20500c207d2008c1cf00210b860a9846e85bf153c2a885e085bb0ccc33f42c98032007430f40ef8e4a535407782c901f215fc0d140f58afa0fa2018c03101e900e60188038807b00c401e40538062014a16dc0310ef10006018800085b300c456342cd80621712162c0311ca10b0e0188d14858300c467342bd806215b215cc0310c850ade0188d0880f700c403d42b5806246da158c03123110abe0189600853700c458940058062001214cc0312a6d0a460188d3e851f00c4983428b80624582144c03122bd0a1e0188cc2850700c45e542818062310a13ec031147909e60188ba684e700c45a8427180622c92135c0311691099e0188b4284c700c4554425f80622a3212dc03114e5096601889f284a700c4552424f8062279a125c03115e50916018898e848300c44db423f806227ea11dc031187508de0188c20846b00c44f7423380622a82117c031179d08ae0188a7e844f00c459a421d80622d5210dc031140908660188b5e842b00c45d8421380622a6a106c0311565082e0188c2e840b00c4619420380622efa100c031173507e60188c4483ef00c45e941f5806230320f8c03117e907b60188a6a83d700c461e41e980622f1a0f2c03106c1078e0188ac083bb00c458a41db806226920ebc031160107560188b08839b00c450d41cb80622b7a0e4c0310b5907160188bd4837700c454b41b98062276a0dbc03117d106d60188b2e835f00c457641ad80622db20d4c031149106960188a0c833b00c452f41998062293a0c9c03112f9063e0188a66830700c461b4181806228020bbc031155905ce0188c0882c700c45f7414380622c3209dc031167504de0188bba826700c457d41318062295a051c0a32622120c197845708b204ae1578022824b06c40e39233006503f60a7808081df069c0d580fd01dd048631b84bc823b00c451041118062245c5dd41098062170c2de8c32820f06440bc858881e700c4503811b16a900de34786ab006d01860188ab316aa256462240518062139a025c0310e8e281a01bc22d0ad500c62cf804b00a24f4485a86ef006242a469694790e421a34354914104420124acb834f267e0184a8b8edf0b5e16344ae8187147204445e892750c7e03cc01b8107148a29045128977088e221a083c037006242a4696810706ba28a40b98978820f012c01890a91a5a25341ea896b12f503ce8548d2d142a285c55f8a1880a300c485481071a5a296c025868d0dea29442cf8a39129a2752025c031215251e4025803700a1012e3a3804a80b70e74a6d4051aa2e284a025c0312152012c27a8d2d2a2e03ca025d0a92a822962018c04b00b600c402891350566063a028c04b00b600c4aa082bc806355040258107069e01445bb86ef0442545c608836300622bd2028c04b00a24f44696835d0e3a0d3c0848b710dde111c145824f0d4a04745738ac8823b0ce42608132821334b41ae833504a2167c1a4822106c609642ac908880a3012c028405b80961d1c028c03728f25504a8b8ad68097167c0258107069e34b427a868d0dee42a4a3c8111267e42d402d899f00a20cc43778109023a1b641d989d50c7e17c208ecd2d02421d1c61c41098dde42a4696872116ce2e0c5c483d5030e07f408e8fdd0c1a3dba02dcd2d09ea1a3437b8051215251e408890b5267e1bbc39081df0212016c0fe812516ce0f5408e8f6e824b0cc41b486d91106061c4ea405b89ea34b4acb868d0dee014408481df215251e4088933f033a018485a86ef0e422ba457f83d5030e3b7c7d4895d0c1219645348fa680a334b4a3c803715b1012ea8b8051028601440258ba528f2016c26e95451092202c4259165103616d439b85910dd20f5410d927904c611a4445863080b72b6c1b880de80a3012ca3c8051006e04ec4a68ada80a3012c02884f5034a25341a7813128fa2682028c04b09ba1c74376870302660d3c44580df172a310427c927d0fdd012e02d80510e8e012ca3c812480b7012ca3c805b024b545c569405b869e012c26e805b2a2e2b1202dc10713aa4f4419a82512a2e2b8c295899880a3012ca8b8aee80970d3c01b82b309ea016c025874700a1012e1518037067208841b193190dde012c099405b820e275401b805b02661d1c5b7405b8dde00dc99f81870e1e18fc02d8b18820f05dc0c181630e3a137c0c081070326167c377888b069e08841b1812502ea00c458c91bd0332212a092c34f111605dc0c181630302041c2cf95410dd642a4092834914aa04dc514412582ee060c0c0819304420d8cacb858d069e222c0b181070b3e137c2d890a9024a291c5128701054627dc0954193820e0acc0b195410375041e0c981070b3e2fc2083c133020d064e8548193147104de1518136832704cc0c941998d1626fc2e8828a8327058c8de884f22d22d3c1a7819882eb184c0ba418182ee060c2cf81932a2e058c26f90a911160d3c0c08a1500ca2b1457586e9298a2ada0d2c1bb161d06062ab85b1237a454c4278a39159e45a40c089a0833313e45ca4193aa8205dc0c181630b3e0d24a8b91bd109e45a41a790a9142e2b2427c8ab883030cd40c0418faa2e2bf20c0c25122b1058e2cf81631a5a222c1a795172a822c1c5828ae9159a0d74380871f0aae) (ReplayFast.packedGroup 6 0x31611d81d505420bb4918826280cb1a4445084871cd6450401b864f01d2576431f804700ca03145d18b2b15262ba445a8be6818b00dc8a085dd13aa03a402581b5018a09e41d081ae819309dc33e847c806f45042ee8723129e548422480370af20782062c04b023643bc2d7822106c614e442487a10cc24f4431391b9018a253c1878036818b058c13c86e90dd604fc1a481af02ba1f6c1a38228817b0c2418640478006287400fc171061a450400180470bb6007c29380bd21be031205ed50b05f9011e00191410bb628740238b45253602f4062c2212282012c2ed801f019203442d0804b008201dc1c740418082317462581c1018903268a085db0bb2007c36d812d01923c6c27240c9a2821764096889b04421aa41c78ca129610046008822480e7225c78a8684803f007c354872329e201cc85880032282537c075837f089a039c8a282e103b60a740b5826f0191039e075837f044245043918707061a0c6418f80e681d7007c35494f129ee42c4ab680eb02570d449a08691047103ae00f86a929e242c4a7b956d29ba450c00d801f0d5253c400190b1044245040398723053a1a44360838f194211642be812b0e5d034649e8607127a17fc0758e3103823d3200fc01f052a03440c9819702e22872014c203045e085444c8278803f007c06881930b3a065c0e1816f038e06aca198003039e00a20e3c01f01a2064c0cb8171000607920dfc003037e07946a741c381a2167441541bf84da09fc0d541978b3a4474a038459034609eca57419381a216740448ae081a3000c11091cb0096569407e801f0e46501caa784590bb24eec00181cf032603441828709062e0e3a0c9c04b017e1d82068c66f12a5007e27187db0619004e02581c7003e004a04ed09f097248f41e3401f81a2007c98a929b119d007e8e4809d0096007c0e881c31ec618247b2409d8442034404e81972452051c79485f71e4502760258193013a274a0c9c22101a2537c94d904f209a064a0dec393038d064e2d789f12a62064a063c1e5058240aa008c1bf0021017e555805e8023004470281bd1dd9004e063801285bf012c4f885e3044b0bd45dc41458d2200d209ec13d06961a4412b822523aa1b8c97d82970cfa4854a6f855305be0f2c0a2812a806b1c9c01a42f78326179c17482f59586204a174c5e703262ee2168c3170da50b2e39383230d710ab684d829083a703040d541c7838e012a012c025039106fe00881bf03a637f214cc5b703d509960b88bde802b0a9c379801513ae035c0e4406788a6501a025c30b00ce012a12cc1b505da06ba127c1d503d20bb413541cf866216740e7412b855a04aa09fc36f027d016634e8058848b17545c0418988920622008c1d10021090e2c882fa8093000c02440638876018a003c0070fc101ae1c2806a81571ba405540e9868e03a209ec34b027908e600194f88037115c00d41e18d1e2fca0edc00308f106ce378850e83131a3c3ad40b7854a02da0c0c171060505f62ce811482c3022481441358b4e0452092d02b031605f40c385e881d73bdc2ff8ef481a70e2498b94430f3e197ca4340cf85321cea064c39f0b42014a04cc2a705a1022e0c494e7039101661f9805880ff097c1c28270806700cc0699228806700cca338125019a0d941b940338066519c1cd80cf024a068404c8f291bc23d6c7d1902b011604d4064807f01d6078413287a90f563f6c3cb8d2b047205849d18ded066e0b2c0ed4099824a1d0c04c81b30301022e0928f291bc23d6c7d1902b026a022c075845a806748cc12180328247048c0f542418e8e00f211fc0d305ed08d63a382b883fb072c13e81fd0505086e14081ed03fa07720dcccdf032505d60ba82e883272ff460241818ad247ea0bacaf908ca117c6e1416b8de602e4388843b097503c638d85bb02d62aba070c17901e102de382876480cf000c50e80b700ce076c00a81b90de605d411a824f047e2b740c040b78b5e4502033c175046a1bb4159824f047e13749b880cd0e3a1aa40c082450482384c17682a104361f5c1a888eb032602dc34880670dbe4754070934082eb093c11f831104b2137c8a085e126e2033438e8241062a064c17a81db02ea060217ad1410622096412785e1062a064c11f801502260d1c41281b9048a08e417a835104350c56120824f047e1aa418786910dbe06e425391bd048a212caec91650c7e1fac9a0821a86234dc406d824f861a4dc4066950729ee09640c0824f048a090418a823516d606e400a894f0622076a18ac241048a138c38487db016e076c1a88311990e086a186c00314390c2e00180cc860b3d143bd8e14816742c405943038b3a161206dc0490ab6036a0a0c171248d011e32d8347008d049e7c48e011ded04560a08c4c81db05c40e440e1894a387203bc72312de038426b956d228201dc2178c6d01da15dc0e485e1210e049c14240ed81c2135c03b829d0cfa1c8c07084d700ee31b43548741228225bc0ff829d085e55b409380c30696045409e827b0bc203b41e7854e85fb001c5c541158cfa019c253813d09ae25bc2f0842f050a0452132c2650e6102ce039829c80eb184c059406d80ea01b42af859685f71114486409ba23a05bc04d42f9a3b256348eb42f7a25219ca061c34701850bd6345832485e3051c1c98f8e85df23ac378855b0ac2)) (q (ReplayFast.packedGroup 6 0x491c10d800a80c70a0c3a38280805b019400380090aaa165401682190e8e0802016c3d5005a019438f806303ee080c26d86fd0016530c0fd829f054607640e5406387aa0194025836900c60ea41c98f9880c7012c0ef8f82805b012c80b8fab005a077c10c402d80961ba430983a904063224138400f83920a442f190648013056400191d10e1a00240ac8139271242c4731800300ca379403181c9048e35e400d80710ce60274146870b0112003c03c802c801f15ec0b7800e80e30564001819b033e51c4038809f08e24742038c0032955018e001808f014a51b2004c0090e1a3794031813b000a19cc001828d271201940598e6300e210c404e80c10b0e06e460340c1801204ec04480ef0a76247433481be81674e2414680090e1a3794031867302b215940018065001204ec002807101661fd4a5540b38bbe0b8a031c063013b0564044809c80c7002404480d9048e056402e8063000a000c03280a10b2a02cc1c881471f42183c82940b380060364a5540a1826e1d1c11b409d8006030c8e84079860e2c5c07c8575037900b68588003051a02240d0802d00f252aa032c0650441024e26983e280cb011c032838e80fb192c4759341085e56ba03bc5630ac2121a034ccb900650196019802f05f900de0bf8397002500ce02280330bc2178c03b8037052100ce025806903be01148a089f1006607241488fbe8067450403e803300d20d1c0324069808a0af403b8017228201a404281c900fa00ce025816b072e02fc01982f680fb1c9c5324069808a0af40348077808a012c00b802f0e4e17842f18221006e072406184e528c6129c268807706620c6409086b9266e1c5a03bcca919c20b2c63294be80d301148a089f10096005c15e820303ee07a400a84df1f7641dc0c582cd1eca0d5c41e8c6080cb450402282408067012c0948032808b00bc00b86f10e26030c5a294aa806744c40d84017805e019400b8221008a158c2b092230bc627c4009808105be41a43938a652542001403b8c07031600ca029c23d06a1005e0258065005e376400b84cf09a2132c07294572446014c378856300d1014e2b282d902a60c6c8d58052802f005c07240778d5609d4475809c802f3764032802f0bc600dc00b807703921bc42b18561046101de35592a123a60014911804b1e3a05b4a57401780ca178c01b800524463764061872700ee005c0b483210636074a00bc04b0e4e069c0d183171562030478e8017021a47ba03bc7270392146428681510de20b440d040658bc2039402285e12446158c025806501020042032d2230bc247040094045805e02ca01ac1cb058a216a017c34b052e1a4406291410c9e1aa4025803500fa001403b812b26c2121c1e38045027a03f404a929b02f605fca6f80a11a02024c0ba811f052241f401783a50061011606291410d5201f4327872700ee19f406491d5008a34bc898854501ad011606491d502ba03148a086a900fa193c14b872700ee1a449b0848701d21b0431f822102560d8c33e80930bc2011403286d30e5e1bc406bc1c909c9019611083630882012c8a085af09b2525c2b990931096212442782eb22ca1f743d3806501b609c493480d681b7012c05e927701af094c3f5820a80cb012c03281cb027e075a032c0651569024e2ee919d01260f3c6d740c9818a4504354807d0c9e0a5c03b869126c2121c01a804b04421b5c1e483211ba6178406d82d8818b095c14b804b2b0a1b5c1e485e5018a2f7c90091bf0a4e32fc17c8010818b0a5c33e8d2f29be012c14b8145015f0e5c008408d8dc60fa42c4401f840646f40f440158406155c09b4005803e06b400a819703e2000c13c80bd00960dbc08189d5008e06dc00285b7244a1fcc3ab8049052215ba00fc19703e2000c13c80bd011a06bc12c82a1003e0d2c0d481630fae06ea00fc19703e2040c4ea8049000609e40cb81f1011a096400f80150096077c0e480c50522087c804408d832e07c400a800304f2012c0ef810313aa1bcc1a382a70192035c65c80c4802b065c0f8810313aa4f440cb81f10006040c4ea81c3035a06ec025801f066209e40ef81c5015e071c37982a7002a032406b808d052232e471941c7832e07c40e181ad0006007c13c804b03be040c4ea81af04b20ce40d4864f052e450402484b303920a447198e4305261fda0e1c1bb0612065c0f8800304f2012c0ef810313aa0e3c3a281c50b9a011c0db4103800609e40cb81f1008e06dc02580bd020606b41108163193e06bc0e0c0c301d207fa03bc4a700ed06d6378859d09c61c9432582ef0e1d065e3a3800304f1064e20192610ac905ae0b6825d16c904ee347848e80e71c94039402180420b2208dc4ef0045015e6f2805681d7061c5b240e780960a2c14c40df86ee0dbc10e40d180964eec0c281910f6503261a3824c817b01941cd86a9008e45042f080df017a189c13582270e3a111c11580c902762064a6d81b5109656b403e811c8193011c06d40c5808e07241488f9480cb0e6c0239141006e177406f8065023a099c0da826b0cc246f4313884b0f8a08ac17e93ed0186078a032c69111420a5c06f822106c645042ee85af0736011c2438e6b0c9e0f2425395d9025618fca8f806501921a1c074834b297a07ec02282672372078c42586eb2559011613580c515122b645e2804505e5) (q (ReplayFast.packedGroup 6 0x822034c04b00f2016403a808301c2057409f404780a200fc053802b0c2601e4023805900d2020c37484db298a015c06f8057006703a4040803280d3011c01f802b00e2015c1539581068e0bfc37c92b3290a4d440b8806880e301e402c870500a213e406287f10fde43ec3ee82e504220d4402a82c700b5011e028803f005601e402384e10ab61f6c91582d700ae003c13a84f9054a23ac2a787ef00aa045c3ee80af05cd008e03c94db09ba00dc9178022808f029c04186e900a200fc379802b00f2011c02b80bf0e3e13e415287ef00e2145c0c3801911a21374917805480e3011c0078083014e0044379900700e213b4813860f0c1205847c74071800a4284811403f814e004c03c82a10056000c02882ed0fae016a01cc0950019008e88780548013163415640078006001c2c68009000a027400dc0a506b6044c07d809301ba0a4c0568119209a00ea004c00708ba08d403d40078072001c2c695090de6000c00489230022003c04682a902f200fc4d940098d22042c075950906b601c40048085031a09541c5928d0b1250e408d40098216043c075835b01122ac42b28009034e10c4103809f0036008a038d3bb02f20364008800f216201c201cc007021e0122003c58d000e03ac00194e50071001e2c6835b00420d9c05480030b1a001c07586f30e1e00e40368496800f0d6c010836701ea001c01fc3670152157c2ae8486800f0d6c010836701d61c942eb8007001206ac355803e81d70d6c089930f00420d9c6268563009202a201ac0dd05a500b6016803481cf00b40734025805a0092072c02d04c90386016830281bf00b40a04061805a018206dc02d05e1036601680e081af00b407f4039805a00e201ec02d00790356016847281a300b416d40c9805a0b12062c02d0585030601685b8810b00b4042407b805a01ea05fc02d055d02f60169584816700b494840b1805a0a22057c02d050d02a601685e6814f00b414040a1805a0e5a04ac02d0bbd024601685e2811f00b42f24083805a08da03cc02d0439016e016820c80b300b41024057805a080202ac02d03f1014601681f6806f00b40fa402b805a07b200cc02d03d5004e01681dc801f00b40a3400d805a00640068037001d00460168392801f0034016804b21be02ba006c02d001a012c00c828d001e168404a8a6d0ec619cc86f80a903620e540758032801f0254006801914da003c0e4855b2445003e0068a6d051a053401587632242015a006c019001e003421d9315030e3c640089233278a0682008c02d001a46c498a80af009500360078013001a0042009c01312de003c14689010daa01542a54013801e00642c685a10b4e13542698011002601e402540139ba61312008c49b11a23da2007c02d0032014401b801100a2003c00c801308ee46c402c40138022014400780190392004c36a950f29c6508402cc02d0096034430282dd014e13fc0504013805a004400c896f00a2003c02580130f660bdc0768392802703542624011805a014402580190b4e16742a9803307260044634801280a300b41a6800f0096006414691b1025a052c9e4896f0e2e1684359803301220e5c0d8400f805a4c548d8800f00320164ace85a100a1016601693150b3a01460198392803b03dc30185ff20e50066016804b003217042e181f4803301441b38019003a02fc02d812f00b2020c0474059805a012c0c080590726051c174405b805a059c0af805a811f00b4050804b005a080c10a81f704e200545404083805a0d9c00e804b03be1d1c10e80df00b604bc04780f3040a1cb42ff80891e79016e016948f02ce02c40b8800107260492028c04b00a2045404e807900b6077c7df80dd197d016e01681150142012c01681e9042a07dc166805a80f300b405086f30482048c0f482710446072a02cc6f11a1602243894051805a0a3403c86f117c2012c041860301661d1c028807b040a07d44a7805903f102ce37882b9129e00c415b84151e65020e14686f117c2012c04780311e7d01e603c83ef013a023c0168015040607a410a81f70dfa020a047c02d011e012a04ec02d0142027415e4079805a028403c82b5013b163c0284079805a012c03c808f83be1d1c7df80f3012a3cfa03cc8eb056e41ba039c3d307aa52340024071805a012c2f382e9237e004a032c55b261d018e34886a711d60d449a081f3085e01cc24340498d2222842434047868e0704126402d8006011c016804900c9011e01685a7022a0192016c063000600b405e8270805b012c0238a1d044200b40e080710e3a01e415e813704fa0a0c10a825f011e532203cc09d05da01e204ec71d039a092c099809d04b501e638e822106c6011c03c8199039a04c40d2828f05420a6c26e84a328ea0fbc475818e80f301e412d8213046605dc150833929b61f4c513407983be1c7403c824b0266027672b8142811f111c488407985420ce43eb83ab02e61ffc87d926c80e307a40ce818304c6093c36681d480c7000c023802f061900b68a085dd00c9003e025801127b206c2005c0650016001400785e30625003e265868f0d561c942d08f0111de435cae694a080171174032804b02121554a6e806307aa1a1c016800f110a05040388595001501c6158820303fa136c283400b8aaa0194025806302121174a6e83d5001e05c43a3820509b6) (ReplayFast.packedGroup 6 0x60a3400685550002002c0028a650312024409a8019258a006a002c28d001a155400780050de204542708c9b0cf10016000800b001e001400380090e8e07a414180e3026d003e0068007001e1d1c00a400f8002024400580e7001a155400782d3003a00d4afe84cf2626010c0a7803a801f1bc40008091001a1554012800f008a037494d810502fe149c059400f800e012c007800d0aaa00040738025059a0044063815b052e4a6c68081910e8e00b40658716801b0004003804b01ce002c00681e900260a3400b8a65000a0ae483b81c9003e080c16688bc803f1bc4146865c802f0a34009800f001a072c00081e90016039c0258a65000a0ae400b855b030e04dc0e4904705760a0a00bc1e9000e080c00b80b51179004e006800103d2002c0738091002614fc146855b031204dc14191530009004e000800d0016003c009806f09a20a5c0fe820f1fc203747b84013800202440108549002600340f4800b001e007c146910f09860f742a28189045e0a0c5938137000a183c055402180020244009800d03d2002c073804b051a0a0c01084b50142017a010c189050a00145cc8136803f0004048800d03d2002c0258fcb050604dc00c8c7f0009004e000800d03d2002c025929b03ce05248498e9305064b1409b8c7f00360012007c00f0186001c3a38a79000e00040f485b5001e030c10c83570eae004c01c82150d42536c138920b026e1bfc15288a502263f2c3ee86c31dc1004e003800103d216d400780c30432004c887806d045e012413886150df636ac13e8283054a013c45288a3215604443ee863480271aac0f4800706ae20f43ab85b5051a1bcc101801f0dfa137c29b8005045e1a3ca9084cb08922004450822d049218fc0f7805d1a06004c11f400f801e02040aa81570e2d003e0078081021e05544768010801f012c000800d03d2002c31f800700fe0d5c3ab800f0c9648b41178271043201ac12f400f82ba05fc0bd8243004100363a380068017023c0064001800e1d1c0018001000e072c3798027026e008c0078203002a002c26d88d1045e09c434d85d30095003e37984e92b06248ca8890990bae035400782a90556056c0b793c50939008e0138023000a00040e58007001a085432084c7088608bc37d804b048a097a013c0230002072c00380650b3a080c32d800f004e08540da8029104e54f2013c0010396167432d821904e20a94007806504064c3c00380670096488c008815d0062034c3038f26804700040e586f30e4a008c271809b0da5008e00081cb06ea0864003802302ba03342e182710d2a097a011c1370002072c1ba82190b42001c725947b0406005412f95ab0b5e190437e872b042a05941174001800600ac13082b30046000410c81e5004e00cc09b802f0dda09c4128800728fe02ec8b484d909b622ac9a382030096175c91b82148067000c01182190566000401580070de2167408a82030b7609c402786c9045d00be00280030056008c10c8007026e0a0c1aa885f215a546c0254023800609c4001802f00460a0a017c2a102e2001c985911d129e080c064813701e208ba011c00300560014017885f10ce207c41a8023026e420c6c582032b060852011c17102fa019ca03866f004500be15080070dfe05c4001802b0566497c1aa863f026e223437881cf09c6167403380c1057e028c1b180ce8047008c014402b8006001c02585c3056600ac13e80e5000208643f6825e8057001c37f86fb023a018c13940238d4e01f2010d4b90009006e86b819529d1006602584cb0d1e0a340c484e5172e1524962808b0081004e180810f06b60b3a003c0030046001c072802e800f001c068805700a201e400982ed0046006401e807900b6018c63b80548033001c068805700a201e400982ed004601dc378807911a2015463b805a800f008c00380190b3a006c14b80b88037156c00d40198032044c07581150366006e01c8563009100662d3801a800f029c04186e9004600ac1ad86f30d22001c00c84dd0066522c12a8021217e029408786a70c9623440c9807c806701e402b82a50e3e003c028805b002208f40298055042e51d41d28ff0800f008c0158083001e015c00386f3014e01e403980330552016c008823d00a6015410b8ffd1fee16848504033814e008c03986e900f20a9438f835b000e1bcc309892300b21c1426d83b9016e04048b290e300420c04024805300c100ae15380bc8047000c01f802b014e184c03c8051008e0bac03480190046016426f803300ae13e4a6287f10fe61ba48b287570106044c8de80050b4e00dc16a86dd0dc6013489c84cb05de018201bc0a70c2601e4015802300b20144034801909be00fc0198057298a1ba404184f90fe61d5c8de80050b4e1fc43e28251017e1a240fd90e504d20d4404b805529720dec01b402380d2006402382eb00a200fc03c802300ae0a9c04383832b020d1c04c8c6f18c6020c02590e5030a05e42c781df024d008e0348019008e0bac028803f0de6029c015868900f213e415287f10fde1fcc31687570046020c270855b02261c5406b852505ae199c31f83d30b1a00142d786230d8a46a2011c01901621ba40114069808e0bac028803f0de600ac05380790096037c02b80bf09f21fbc3f987a500d213a41f481df0e26061c06d95fd020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31451 : (runProg 6 (evenMask 217) (s31451,get4 s31451 0) p31451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h62 h64 h78 h79 h87 h88 h91 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31451 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7608,(R u1 Z12 1)⟩,⟨Z887,(R (R (R Z5045 u62 62) u79 79) u114 114),Z887,Z887⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u48 Z2467 48),Z6906,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,(R (R Z5221 u87 87) u91 91),Z1119,Z1119⟩,⟨Z1966,Z6068,Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z7049,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,(R Z4366 u91 91),Z440,Z440⟩,⟨(R u124 Z1436 124),(R Z5388 u62 62),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2152,Z6338,Z2152,Z2152⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4921 u79 79) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1568,Z5550,Z1568,Z1568⟩,⟨Z2336,Z6584,Z2336,Z2336⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3682,Z7728,(R u65 Z33 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5100 u62 62) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u4 Z1831 4),(R Z5788 u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2576,Z6932,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3881,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R (R Z5275 u62 62) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2001,Z6132,Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z7093,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z517,(R Z4448 u114 114),Z517,Z517⟩,⟨Z1485,(R Z5435 u91 91),Z1485,Z1485⟩,⟨Z2183,Z6390,Z2183,Z2183⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7254,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4946 u79 79) u114 114),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u64 Z1616 64),Z5589,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u78 Z2383 78),Z6664,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3463,Z7457,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7757,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R u68 Z1008 68) 88),Z5127,(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1871,(R Z5856 u114 114),Z1871,Z1871⟩,⟨Z2669,Z6986,Z2669,Z2669⟩⟩,⟨⟨Z334,(R Z4084 u79 79),Z334,Z334⟩,⟨Z1315,(R (R Z5325 u62 62) u91 91),Z1315,Z1315⟩,⟨Z2028,Z6197,Z2028,Z2028⟩,⟨(R (R u120 Z2906 120) u128 128),Z7137,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4552,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1529 78),(R Z5476 u91 91),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R (R Z3259 u123 123) u128 128),Z7288,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z716,(R (R Z4977 u62 62) u79 79),Z716,Z716⟩,⟨(R u1 Z1663 1),Z5624,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2410 48),Z6756,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3527,Z7490,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,Z7804,(R u68 Z162 68)⟩,⟨Z1076,Z5171,Z1076,Z1076⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z7022,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),(R (R Z4246 u62 62) u87 87),(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨Z1350,Z5351,Z1350,Z1350⟩,⟨(R u121 Z2112 121),Z6266,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2943 121),Z7184,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4692 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1548,Z5520,Z1548,Z1548⟩,⟨(R u124 Z2282 124),Z6545,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3353,Z7384,Z3353,Z3353⟩⟩,⟨⟨(R Z779 u14 14),(R Z5003 u79 79),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1743,(R Z5678 u62 62),Z1743,Z1743⟩,⟨(R (R Z2449 u79 79) u112 112),Z6853,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3579,Z7552,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7693,(R u65 Z20 65)⟩,⟨(R Z913 u114 114),(R (R Z5058 u87 87) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1803,(R (R Z5741 u62 62) u114 114),Z1803,Z1803⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6911,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3823,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R Z5239 u87 87),Z1146,Z1146⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z7055,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4380,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1447,(R Z5395 u62 62),Z1447,Z1447⟩,⟨Z2159,Z6351,Z2159,Z2159⟩,⟨(R u124 Z3093 124),Z7222,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4926 u79 79) u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1572,(R Z5560 u114 114),Z1572,Z1572⟩,⟨Z2346,Z6610,Z2346,Z2346⟩,⟨Z3420,Z7440,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3688,Z7736,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),Z5105,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u4 Z1837 4),Z5795,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6937,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R u121 Z1270 121),(R (R Z5290 u62 62) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2007,Z6142,Z2007,Z2007⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7118,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z541 u79 79),Z4468,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1496,(R Z5444 u91 91),Z1496,Z1496⟩,⟨Z2187,Z6410,Z2187,Z2187⟩,⟨Z3203,Z7262,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4952 u79 79) u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u64 Z1625 64),Z5597,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u78 Z2393 78),Z6682,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3469,Z7463,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,Z7769,(R u4 Z145 4)⟩,⟨(R u88 (R u68 Z1015 68) 88),(R Z5136 u62 62),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨(R u117 Z1900 117),Z5954,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6997,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4116 u62 62) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,Z5330,Z1326,Z1326⟩,⟨(R Z2053 u56 56),Z6210,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2922 57),Z7142,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4588,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,(R (R Z5486 u62 62) u91 91),Z1533,Z1533⟩,⟨Z2233,Z6510,Z2233,Z2233⟩,⟨(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64),Z7299,(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64),(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64)⟩⟩,⟨⟨Z720,(R Z4981 u79 79),Z720,Z720⟩,⟨(R u65 Z1694 65),Z5631,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2414,Z6785,Z2414,Z2414⟩,⟨Z3538,Z7499,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,Z7819,(R u68 Z166 68)⟩,⟨Z1101,Z5186,Z1101,Z1101⟩,⟨Z1949,Z6014,Z1949,Z1949⟩,⟨(R u117 Z2737 117),Z7031,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4276,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1367,Z5355,Z1367,Z1367⟩,⟨(R u121 Z2121 121),Z6298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),Z7191,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4708,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1556,(R Z5526 u114 114),Z1556,Z1556⟩,⟨Z2299,Z6553,Z2299,Z2299⟩,⟨Z3372,Z7398,Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z5011 u79 79),Z811,Z811⟩,⟨(R Z1762 u114 114),(R Z5685 u62 62),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2455 48),Z6870,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3586,Z7579,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7702,(R u65 Z25 65)⟩,⟨Z917,Z5074,Z917,Z917⟩,⟨Z1815,(R Z5755 u114 114),Z1815,Z1815⟩,⟨(R u48 Z2476 48),Z6917,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u88 Z1219 88),(R Z5248 u87 87),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7076,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4400 u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1471,(R Z5410 u62 62),Z1471,Z1471⟩,⟨Z2166,Z6364,Z2166,Z2166⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7239,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4936 u79 79) u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5572 u114 114),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u48 Z2350 48),Z6630,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,Z7447,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,Z7744,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z5115,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5810,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6941,Z2639,Z2639⟩⟩,⟨⟨Z302,Z3891,Z302,Z302⟩,⟨(R Z1282 u91 91),(R (R Z5305 u62 62) u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2014,Z6158,Z2014,Z2014⟩,⟨(R u117 Z2846 117),Z7122,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,(R Z4508 u62 62),Z546,Z546⟩,⟨Z1500,(R Z5453 u91 91),Z1500,Z1500⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨(R Z3207 u128 128),Z7274,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z708,(R (R Z4957 u79 79) u91 91),Z708,Z708⟩,⟨(R u88 Z1637 88),(R Z5606 u62 62),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u48 Z2402 48),Z6716,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,Z7470,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3745,Z7782,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z5148,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5970,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2701 124),Z7005,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4128,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z5338 u62 62),Z1336,Z1336⟩,⟨(R u120 Z2066 120),Z6226,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),Z7160,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4616 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1537,(R (R Z5501 u62 62) u91 91),Z1537,Z1537⟩,⟨(R Z2240 u123 123),Z6535,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3323,Z7304,Z3323,Z3323⟩⟩,⟨⟨Z724,(R (R Z4989 u62 62) u79 79),Z724,Z724⟩,⟨Z1706,Z5646,Z1706,Z1706⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,⟨Z3543,Z7518,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3789,Z7833,(R u68 Z170 68)⟩,⟨Z1108,(R Z5195 u87 87),Z1108,Z1108⟩,⟨Z1955,Z6034,Z1955,Z1955⟩,⟨(R u117 Z2741 117),Z7040,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4306 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1397,Z5368,Z1397,Z1397⟩,⟨(R u121 Z2128 121),Z6313,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7195,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4905 u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1560,Z5532,Z1560,Z1560⟩,⟨Z2320,Z6562,Z2320,Z2320⟩,⟨Z3378,Z7406,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z5021 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5697 u114 114),Z1770,Z1770⟩,⟨(R u48 Z2459 48),Z6885,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3594,Z7588,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7718,(R u65 Z29 65)⟩,⟨Z938,Z5080,Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z5774 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6924,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3861,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u120 (R u88 Z1226 88) 120),(R Z5263 u87 87),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨Z2806,Z7082,Z2806,Z2806⟩⟩,⟨⟨Z500,Z4424,Z500,Z500⟩,⟨Z1475,(R Z5419 u91 91),Z1475,Z1475⟩,⟨Z2175,Z6374,Z2175,Z2175⟩,⟨Z3105,Z7248,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z695 78),(R Z4940 u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5580,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2379,Z6646,Z2379,Z2379⟩,⟨Z3443,Z7453,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,Z7751,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z5121 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z5827 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u123 123),Z6961,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4068 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R Z5317 u91 91),Z1302,Z1302⟩,⟨Z2024,Z6178,Z2024,Z2024⟩,⟨(R u120 Z2897 120),Z7128,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4532 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1511,(R (R Z5467 u91 91) u114 114),Z1511,Z1511⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨(R u64 Z3221 64),Z7280,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z712,(R (R Z4965 u79 79) u91 91),Z712,Z712⟩,⟨Z1644,Z5612,Z1644,Z1644⟩,⟨(R u48 Z2406 48),Z6731,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,Z7479,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,Z7788,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5156,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z5989,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7013,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),(R Z4184 u62 62),(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1340,Z5344,Z1340,Z1340⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z7178,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4674 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1542 78),Z5511,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2266 u60 60),Z6540,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,Z7366,Z3339,Z3339⟩⟩,⟨⟨Z730,(R Z4997 u79 79),Z730,Z730⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨Z2439,Z6831,Z2439,Z2439⟩,⟨Z3570,Z7535,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3795,Z7849,(R u68 Z174 68)⟩,⟨(R u88 Z1115 88),(R (R Z5209 u87 87) u91 91),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z1962,Z6050,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z7045,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4320 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u60 60),(R Z5376 u114 114),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨(R u121 Z2982 121),Z7199,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4911 u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,Z5543,Z1564,Z1564⟩,⟨Z2325,Z6574,Z2325,Z2325⟩,⟨Z3385,Z7416,Z3385,Z3385⟩⟩,⟨⟨Z859,(R Z5031 u79 79),Z859,Z859⟩,⟨Z1789,Z5717,Z1789,Z1789⟩,⟨(R u48 Z2463 48),Z6898,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3602,Z7598,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7620,(R u1 Z15 1)⟩,⟨Z888,(R (R Z5046 u79 79) u114 114),Z888,Z888⟩,⟨Z1797,(R Z5730 u62 62),Z1797,Z1797⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6907,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3803,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,(R Z5222 u87 87),Z1121,Z1121⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z7050,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4368 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1438 124),Z5389,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2154,Z6340,Z2154,Z2154⟩,⟨(R u57 Z3014 57),Z7218,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4922 u79 79) u87 87) u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1569,Z5551,Z1569,Z1569⟩,⟨Z2342,Z6590,Z2342,Z2342⟩,⟨Z3415,Z7436,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,Z7733,(R u65 Z34 65)⟩,⟨(R Z966 u87 87),(R Z5101 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1833 4),(R Z5790 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6933,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z269 78),Z3882,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R Z5276 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2003,Z6134,Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7096,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z518,Z4452,Z518,Z518⟩,⟨Z1487,(R (R Z5437 u91 91) u114 114),Z1487,Z1487⟩,⟨Z2184,Z6394,Z2184,Z2184⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7259,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4947 u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1618,Z5590,Z1618,Z1618⟩,⟨(R u78 Z2384 78),Z6666,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3464,Z7458,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,Z7759,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5128,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R (R Z5862 u62 62) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,Z6988,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z335 4),(R Z4092 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z5326 u91 91),Z1317,Z1317⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨(R u57 Z2914 57),Z7139,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4568 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1530,(R (R Z5479 u62 62) u91 91),Z1530,Z1530⟩,⟨Z2224,Z6500,Z2224,Z2224⟩,⟨(R (R Z3260 u123 123) u128 128),Z7296,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z717,(R Z4978 u79 79),Z717,Z717⟩,⟨(R u1 Z1674 1),(R Z5626 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u48 Z2411 48),Z6758,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3530,Z7491,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,Z7805,(R u68 Z163 68)⟩,⟨Z1082,(R (R Z5181 u62 62) u114 114),Z1082,Z1082⟩,⟨Z1939,Z6002,Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z7023,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,(R (R Z4248 u62 62) u87 87),Z387,Z387⟩,⟨Z1358,Z5352,Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6278,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2944 121),Z7185,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4702 u62 62),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u124 Z2284 124),Z6546,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3355,Z7385,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z796 78),(R Z5004 u79 79),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1749,Z5679,Z1749,Z1749⟩,⟨(R (R Z2450 u79 79) u112 112),Z6854,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3582,Z7561,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7699,(R u65 Z21 65)⟩,⟨(R Z914 u114 114),(R Z5059 u87 87),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1808,(R Z5745 u62 62),Z1808,Z1808⟩,⟨(R u48 Z2472 48),Z6912,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1151 u24 24),(R Z5242 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z7057,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4384,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1450,Z5396,Z1450,Z1450⟩,⟨Z2161,Z6358,Z2161,Z2161⟩,⟨(R u124 Z3094 124),Z7223,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4927 u79 79) u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1573,Z5561,Z1573,Z1573⟩,⟨Z2347,Z6614,Z2347,Z2347⟩,⟨Z3422,Z7441,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3689,Z7738,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5802 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u121 Z1271 121),(R Z5291 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2008,Z6146,Z2008,Z2008⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7119,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4472,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1497,(R Z5446 u91 91),Z1497,Z1497⟩,⟨Z2188,Z6412,Z2188,Z2188⟩,⟨Z3204,Z7266,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4953 u79 79) u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1627 u24 24),Z5599,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u78 Z2394 78),Z6690,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3470,Z7464,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3738,Z7772,(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z5137,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5958,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6998,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4118 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z5331,Z1328,Z1328⟩,⟨(R u120 Z2059 120),Z6214,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2927 57),Z7143,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4592,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1534 78),(R (R Z5494 u91 91) u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2236 u123 123),Z6518,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨Z721,(R Z4982 u79 79),Z721,Z721⟩,⟨(R u65 Z1698 65),(R (R Z5641 u62 62) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2415,Z6787,Z2415,Z2415⟩,⟨Z3539,Z7512,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,Z7820,(R u68 Z167 68)⟩,⟨(R u88 Z1103 88),(R Z5192 u62 62),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z1951,Z6018,Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z7037,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4280,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z5357 u114 114),Z1394,Z1394⟩,⟨(R u121 Z2123 121),Z6306,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z7192,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4730 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1557,Z5527,Z1557,Z1557⟩,⟨Z2316,Z6554,Z2316,Z2316⟩,⟨Z3373,Z7400,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R Z5013 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),Z5686,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2456 48),Z6871,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3589,Z7582,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7703,(R u65 Z26 65)⟩,⟨Z922,Z5075,Z922,Z922⟩,⟨Z1816,(R Z5762 u114 114),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6921,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u120 (R u88 Z1221 88) 120),(R Z5250 u87 87),(R u120 (R u88 Z1221 88) 120),(R u120 (R u88 Z1221 88) 120)⟩,⟨Z1976,Z6106,Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z7077,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4414 u62 62),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1472,Z5411,Z1472,Z1472⟩,⟨Z2169,Z6366,Z2169,Z2169⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7242,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4937 u79 79) u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5575 u62 62) u114 114),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2353,Z6634,Z2353,Z2353⟩,⟨Z3428,Z7448,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,Z7748,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z5116,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5816 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6942,Z2649,Z2649⟩⟩,⟨⟨Z303,(R Z3966 u62 62),Z303,Z303⟩,⟨Z1288,(R (R Z5312 u62 62) u87 87),Z1288,Z1288⟩,⟨Z2018,Z6162,Z2018,Z2018⟩,⟨(R u120 Z2891 120),Z7123,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1501,(R (R Z5458 u91 91) u114 114),Z1501,Z1501⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R Z3208 u128 128),Z7275,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z709,(R (R Z4958 u79 79) u91 91),Z709,Z709⟩,⟨Z1638,Z5607,Z1638,Z1638⟩,⟨(R u48 Z2403 48),Z6718,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,Z7474,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3747,Z7783,(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5149,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),Z5974,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7006,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z4148,(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨Z1337,Z5340,Z1337,Z1337⟩,⟨(R u120 Z2068 120),Z6234,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),Z7168,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4642 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1538 78),(R Z5502 u91 91),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2241 u123 123),Z6536,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3325,Z7344,Z3325,Z3325⟩⟩,⟨⟨Z725,(R Z4990 u79 79),Z725,Z725⟩,⟨Z1712,(R Z5652 u62 62),Z1712,Z1712⟩,⟨Z2420,Z6791,Z2420,Z2420⟩,⟨Z3563,Z7522,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3792,Z7834,(R u68 Z171 68)⟩,⟨Z1110,(R (R Z5206 u62 62) u87 87),Z1110,Z1110⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1415,(R Z5371 u62 62),Z1415,Z1415⟩,⟨Z2131,Z6314,Z2131,Z2131⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7196,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z644,(R Z4907 u79 79),Z644,Z644⟩,⟨Z1561,Z5537,Z1561,Z1561⟩,⟨Z2321,Z6564,Z2321,Z2321⟩,⟨Z3380,Z7407,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5027 u62 62) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5700 u62 62),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6886,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3595,Z7591,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,Z7719,(R u65 Z30 65)⟩,⟨Z940,(R Z5086 u62 62),Z940,Z940⟩,⟨(R u4 Z1825 4),(R (R Z5777 u62 62) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3866,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5266 u62 62) u87 87),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z7084,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨Z1476,(R (R Z5425 u91 91) u114 114),Z1476,Z1476⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7250,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4941 u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1606,(R Z5586 u62 62),Z1606,Z1606⟩,⟨Z2380,Z6654,Z2380,Z2380⟩,⟨Z3445,Z7454,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,Z7754,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u88 (R u68 Z1002 68) 88),Z5122,(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨(R u68 Z1862 68),(R Z5830 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2663 u123 123),Z6962,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4072 u79 79),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1305,(R Z5319 u91 91),Z1305,Z1305⟩,⟨Z2025,Z6182,Z2025,Z2025⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7129,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4536,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1521 u14 14),(R (R Z5471 u62 62) u91 91),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2216,Z6493,Z2216,Z2216⟩,⟨Z3237,Z7281,Z3237,Z3237⟩⟩,⟨⟨Z713,(R Z4966 u79 79),Z713,Z713⟩,⟨(R u88 Z1646 88),(R Z5615 u62 62),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,Z7480,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3761,Z7791,(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),Z5157,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z5990,Z1919,Z1919⟩,⟨(R u53 Z2727 53),Z7014,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4188,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5346 u114 114),Z1346,Z1346⟩,⟨(R u57 Z2086 57),Z6258,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z7179,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z595,(R Z4676 u114 114),Z595,Z595⟩,⟨(R u78 Z1543 78),Z5513,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u124 Z2271 124),Z6541,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨Z731,(R (R Z5000 u62 62) u79 79),Z731,Z731⟩,⟨Z1736,(R Z5670 u62 62),Z1736,Z1736⟩,⟨Z2441,Z6833,Z2441,Z2441⟩,⟨Z3574,Z7536,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,Z3797,Z175,Z175⟩,⟨(R u88 Z1116 88),(R (R Z5210 u87 87) u91 91),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z1963,Z6058,Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z7046,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1431,(R Z5380 u62 62),Z1431,Z1431⟩,⟨Z2147,Z6326,Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z7200,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4913 u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1565,(R Z5545 u114 114),Z1565,Z1565⟩,⟨Z2328,Z6578,Z2328,Z2328⟩,⟨Z3386,Z7418,Z3386,Z3386⟩⟩,⟨⟨Z864,(R (R Z5034 u62 62) u79 79),Z864,Z864⟩,⟨Z1790,(R Z5723 u62 62),Z1790,Z1790⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6901,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3603,Z7599,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7627,(R u1 Z17 1)⟩,⟨Z890,(R (R Z5049 u62 62) u79 79),Z890,Z890⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨(R u48 Z2469 48),Z6908,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3805,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1122,(R (R Z5233 u62 62) u87 87),Z1122,Z1122⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u117 Z2752 117),Z7051,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4372,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1439 124),(R Z5391 u114 114),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2155,Z6342,Z2155,Z2155⟩,⟨(R u57 Z3015 57),Z7220,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4923 u79 79) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1570,Z5554,Z1570,Z1570⟩,⟨Z2344,Z6602,Z2344,Z2344⟩,⟨Z3417,Z7438,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7734,Z35⟩,⟨(R Z967 u91 91),Z5103,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),Z5791,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z6935,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z274 78),Z3883,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),(R (R Z5283 u62 62) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2004,Z6136,Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z7097,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z523,(R Z4462 u62 62),Z523,Z523⟩,⟨Z1490,(R (R Z5441 u62 62) u91 91),Z1490,Z1490⟩,⟨Z2185,Z6406,Z2185,Z2185⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7260,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4950 u62 62) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u64 Z1619 64),Z5593,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2391,Z6674,Z2391,Z2391⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,Z7760,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5130,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5868 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2690 u60 60),Z6989,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4100 u79 79) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1320,Z5328,Z1320,Z1320⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7140,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4582 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1531,(R Z5480 u91 91),Z1531,Z1531⟩,⟨Z2226,Z6502,Z2226,Z2226⟩,⟨(R Z3263 u123 123),Z7297,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z718,(R Z4979 u79 79),Z718,Z718⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,Z6760,Z2412,Z2412⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,Z7812,(R u68 Z164 68)⟩,⟨Z1093,(R Z5182 u114 114),Z1093,Z1093⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z7027,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4252 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z5353,Z1363,Z1363⟩,⟨(R u121 Z2117 121),Z6282,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7188,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4704 u62 62),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1554,Z5523,Z1554,Z1554⟩,⟨(R Z2290 u112 112),Z6549,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3357,Z7389,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z798 78),(R Z5007 u79 79),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1760,(R Z5681 u114 114),Z1760,Z1760⟩,⟨(R (R Z2451 u79 79) u112 112),Z6860,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3583,Z7562,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7700,(R u65 Z22 65)⟩,⟨(R Z915 u114 114),(R (R Z5071 u62 62) u87 87),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1813,(R Z5752 u62 62),Z1813,Z1813⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6913,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1153 u24 24),(R (R Z5245 u62 62) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7071,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u78 Z473 78),Z4388,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1469,(R (R Z5406 u62 62) u114 114),Z1469,Z1469⟩,⟨Z2163,Z6361,Z2163,Z2163⟩,⟨(R u124 Z3098 124),Z7224,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4929 u79 79) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1583,(R Z5564 u62 62),Z1583,Z1583⟩,⟨Z2348,Z6618,Z2348,Z2348⟩,⟨Z3424,Z7442,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7742,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R Z5113 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z5805 u62 62) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6939,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3888,Z290,Z290⟩,⟨(R u121 Z1279 121),(R (R (R Z5301 u62 62) u87 87) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2010,Z6150,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z7120,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4476,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1498,(R (R Z5448 u91 91) u114 114),Z1498,Z1498⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R Z3205 u128 128),Z7268,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z706,(R (R Z4955 u79 79) u91 91),Z706,Z706⟩,⟨(R u88 Z1634 88),Z5600,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2395 u112 112),Z6694,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3471,Z7465,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,Z7773,(R u4 Z152 4)⟩,⟨Z1023,Z5140,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5962,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2698 120),Z7003,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4120 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,Z5332,Z1330,Z1330⟩,⟨Z2060,Z6218,Z2060,Z2060⟩,⟨(R u57 Z2928 57),Z7148,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4600 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,(R (R (R Z5497 u62 62) u91 91) u114 114),Z1535,Z1535⟩,⟨(R Z2238 u123 123),Z6522,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩,⟨⟨Z722,(R Z4983 u79 79),Z722,Z722⟩,⟨(R u65 Z1700 65),(R Z5642 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2416,Z6788,Z2416,Z2416⟩,⟨Z3540,Z7513,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,Z7824,(R u68 Z168 68)⟩,⟨(R u88 Z1104 88),(R (R Z5193 u87 87) u91 91),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z1952,Z6022,Z1952,Z1952⟩,⟨(R u117 Z2739 117),Z7038,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4295,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1395,(R Z5361 u62 62),Z1395,Z1395⟩,⟨(R u121 Z2125 121),Z6309,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z7193,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4732 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1558,(R Z5530 u62 62),Z1558,Z1558⟩,⟨Z2318,Z6557,Z2318,Z2318⟩,⟨Z3375,Z7402,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z5016 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u114 114),(R Z5693 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6878,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3591,Z7584,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7706,(R u65 Z27 65)⟩,⟨Z928,Z5076,Z928,Z928⟩,⟨Z1817,Z5763,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6922,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3841,Z225,Z225⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5252 u87 87) u114 114),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z7078,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z490,(R Z4416 u62 62),Z490,Z490⟩,⟨Z1473,(R Z5417 u62 62),Z1473,Z1473⟩,⟨Z2173,Z6368,Z2173,Z2173⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7244,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4938 u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5576 u114 114),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u48 Z2359 48),Z6638,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3430,Z7449,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,Z7749,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z5117,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5823 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩⟩,⟨⟨Z304,(R Z3967 u62 62),Z304,Z304⟩,⟨Z1299,(R Z5314 u91 91),Z1299,Z1299⟩,⟨Z2021,Z6170,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7124,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4516,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1502,(R (R Z5462 u62 62) u91 91),Z1502,Z1502⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,⟨Z3209,Z7278,Z3209,Z3209⟩⟩,⟨⟨Z710,(R (R (R Z4960 u79 79) u91 91) u114 114),Z710,Z710⟩,⟨(R u88 Z1640 88),Z5609,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u48 Z2404 48),Z6722,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,Z7475,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,Z7784,(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5152,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7009,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4156,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,Z5341,Z1338,Z1338⟩,⟨(R u120 Z2072 120),Z6238,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4644 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1539,(R (R Z5508 u62 62) u91 91),Z1539,Z1539⟩,⟨Z2242,Z6537,Z2242,Z2242⟩,⟨Z3331,Z7353,Z3331,Z3331⟩⟩,⟨⟨Z728,(R Z4993 u79 79),Z728,Z728⟩,⟨Z1729,(R Z5661 u62 62),Z1729,Z1729⟩,⟨Z2421,Z6798,Z2421,Z2421⟩,⟨Z3566,Z7525,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3793,Z7837,(R u68 Z172 68)⟩,⟨(R u88 Z1113 88),(R Z5207 u87 87),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z7043,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4311,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1417 u60 60),Z5373,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨(R u121 Z2978 121),Z7197,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,(R Z4908 u79 79),Z645,Z645⟩,⟨Z1562,(R Z5540 u62 62),Z1562,Z1562⟩,⟨Z2322,Z6570,Z2322,Z2322⟩,⟨Z3382,Z7412,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z5028 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5707 u62 62),Z1787,Z1787⟩,⟨(R u48 Z2461 48),Z6890,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3596,Z7595,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,Z7720,(R u65 Z31 65)⟩,⟨Z941,Z5087,Z941,Z941⟩,⟨(R u4 Z1827 4),(R Z5778 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6928,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R Z5269 u87 87),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z1995,Z6129,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z7086,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z514,Z4436,Z514,Z514⟩,⟨Z1478,(R (R Z5429 u62 62) u91 91),Z1478,Z1478⟩,⟨Z2178,Z6382,Z2178,Z2178⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7252,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4942 u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u64 Z1610 64),Z5587,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u78 Z2381 78),Z6658,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3446,Z7455,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,Z7755,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5125 u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z5837 u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2665 u123 123),Z6965,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4076 u79 79),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1310,(R (R Z5321 u91 91) u114 114),Z1310,Z1310⟩,⟨Z2026,Z6193,Z2026,Z2026⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7132,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4546 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1527,(R Z5472 u91 91),Z1527,Z1527⟩,⟨Z2219,Z6494,Z2219,Z2219⟩,⟨Z3257,Z7284,Z3257,Z3257⟩⟩,⟨⟨Z714,(R (R Z4973 u79 79) u114 114),Z714,Z714⟩,⟨(R u88 Z1649 88),Z5617,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2408 48),Z6744,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z7481,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,Z7797,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5167,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z7018,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),(R Z4200 u87 87),(R u88 (R u68 Z377 68) 88),(R u88 (R u68 Z377 68) 88)⟩,⟨Z1347,Z5347,Z1347,Z1347⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z7180,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R (R Z4686 u62 62) u114 114),Z599,Z599⟩,⟨(R u78 Z1545 78),(R Z5515 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 Z2276 124),Z6542,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3351,Z7373,Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z5001 u79 79),Z758,Z758⟩,⟨Z1738,Z5671,Z1738,Z1738⟩,⟨Z2444,Z6835,Z2444,Z2444⟩,⟨Z3575,Z7541,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3799,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u88 Z1117 88),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨Z1964,Z6061,Z1964,Z1964⟩,⟨(R u117 Z2748 117),Z7047,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4362 u62 62) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1433 124),Z5381,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2149,Z6330,Z2149,Z2149⟩,⟨(R u57 Z3011 57),Z7202,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4919 u62 62) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1566,Z5546,Z1566,Z1566⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,⟨Z3390,Z7419,Z3390,Z3390⟩⟩,⟨⟨Z882,(R Z5035 u79 79),Z882,Z882⟩,⟨Z1791,Z5724,Z1791,Z1791⟩,⟨(R u48 Z2465 48),Z6902,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7688,(R u1 Z18 1)⟩,⟨Z895,(R (R Z5056 u62 62) u79 79),Z895,Z895⟩,⟨Z1802,(R Z5738 u114 114),Z1802,Z1802⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6909,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3806,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R Z5234 u87 87),Z1127,Z1127⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z7053,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4376,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1441 u91 91),Z5392,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u124 Z3092 124),Z7221,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4924 u79 79) u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1571,(R Z5557 u62 62),Z1571,Z1571⟩,⟨Z2345,Z6606,Z2345,Z2345⟩,⟨Z3418,Z7439,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,Z7735,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),Z5104,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u4 Z1836 4),(R Z5794 u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z6936,Z2585,Z2585⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨(R u121 Z1268 121),(R (R Z5286 u87 87) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2005,Z6138,Z2005,Z2005⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7098,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4464 u62 62),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1495,(R Z5442 u91 91),Z1495,Z1495⟩,⟨Z2186,Z6409,Z2186,Z2186⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7261,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4951 u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u64 Z1622 64),(R Z5596 u62 62),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u78 Z2392 78),Z6678,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3467,Z7462,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,Z7763,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R u68 Z1013 68) 88),Z5133,(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨(R u53 Z1885 53),Z5914,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6992,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4114 u62 62) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z5329,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z6206,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2918 57),Z7141,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4584 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1532 78),(R (R Z5482 u91 91) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2228,Z6506,Z2228,Z2228⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7298,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨Z719,(R Z4980 u79 79),Z719,Z719⟩,⟨(R u65 Z1692 65),(R Z5630 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6784,Z2413,Z2413⟩,⟨Z3534,Z7493,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3782,Z7813,(R u68 Z165 68)⟩,⟨(R Z1098 u24 24),(R Z5185 u62 62),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1945,Z6010,Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z7028,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,Z5354,Z1364,Z1364⟩,⟨(R u121 Z2119 121),Z6294,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2946,Z7189,Z2946,Z2946⟩⟩,⟨⟨(R Z623 u14 14),Z4706,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1555,Z5524,Z1555,Z1555⟩,⟨Z2295,Z6550,Z2295,Z2295⟩,⟨Z3359,Z7392,Z3359,Z3359⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R Z5010 u62 62) u79 79),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R Z1761 u114 114),Z5682,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6869,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3585,Z7578,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7701,(R u65 Z24 65)⟩,⟨(R Z916 u114 114),(R Z5072 u87 87),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1814,Z5753,Z1814,Z1814⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6914,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1154 u24 24),(R Z5246 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1974,Z6094,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7073,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4392,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1470,(R Z5407 u114 114),Z1470,Z1470⟩,⟨Z2164,Z6362,Z2164,Z2164⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7238,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4935 u62 62) u79 79) u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z5565,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u48 Z2349 48),Z6622,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3425,Z7444,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,Z7743,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z5114,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5809 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z6940,Z2635,Z2635⟩⟩,⟨⟨Z301,Z3890,Z301,Z301⟩,⟨(R u121 Z1280 121),(R (R Z5302 u87 87) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2012,Z6154,Z2012,Z2012⟩,⟨(R u117 Z2844 117),Z7121,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4506 u62 62),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1499,(R (R Z5452 u62 62) u91 91),Z1499,Z1499⟩,⟨Z2194,Z6416,Z2194,Z2194⟩,⟨(R Z3206 u128 128),Z7269,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z707,(R (R Z4956 u79 79) u91 91),Z707,Z707⟩,⟨Z1635,Z5603,Z1635,Z1635⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,⟨Z3472,Z7469,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,Z7779,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5146 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5966,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2700 124),Z7004,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4126,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R Z5334 u114 114),Z1335,Z1335⟩,⟨(R u120 Z2062 120),Z6222,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2929 57),Z7158,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4614 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1536 78),(R (R Z5498 u91 91) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2239 u123 123),Z6534,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3321,Z7303,Z3321,Z3321⟩⟩,⟨⟨Z723,(R (R Z4985 u79 79) u114 114),Z723,Z723⟩,⟨(R u65 Z1703 65),(R Z5645 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2417,Z6789,Z2417,Z2417⟩,⟨Z3542,Z7515,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3787,Z7827,(R u68 Z169 68)⟩,⟨(R u88 Z1105 88),(R Z5194 u87 87),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z7039,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4296,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1396,Z5362,Z1396,Z1396⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7194,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4904 u79 79) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1559,Z5531,Z1559,Z1559⟩,⟨Z2319,Z6561,Z2319,Z2319⟩,⟨Z3376,Z7403,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5019 u62 62) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z5696 u62 62) u114 114),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6884,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3593,Z7585,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7708,(R u65 Z28 65)⟩,⟨Z935,Z5078,Z935,Z935⟩,⟨Z1818,(R Z5766 u62 62),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6923,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3854,Z228,Z228⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5256 u62 62) u87 87),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨(R u117 Z2789 117),Z7079,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,Z4420,Z493,Z493⟩,⟨Z1474,(R Z5418 u91 91),Z1474,Z1474⟩,⟨Z2174,Z6370,Z2174,Z2174⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7245,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4939 u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5579 u62 62),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2373 u14 14) u62 62),Z6642,(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,⟨Z3441,Z7450,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7750,Z88⟩,⟨(R u4 Z990 4),Z5119,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R (R Z5826 u62 62) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u123 123),Z6960,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4052 u79 79),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R Z5315 u91 91),Z1300,Z1300⟩,⟨Z2023,Z6174,Z2023,Z2023⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7126,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4524,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R Z5465 u91 91),Z1505,Z1505⟩,⟨Z2210,Z6434,Z2210,Z2210⟩,⟨Z3211,Z7279,Z3211,Z3211⟩⟩,⟨⟨Z711,(R (R (R Z4964 u62 62) u79 79) u91 91),Z711,Z711⟩,⟨(R u88 Z1643 88),(R Z5611 u114 114),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u48 Z2405 48),Z6725,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,Z7476,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,Z7787,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5155 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5986,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z7010,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4182 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,Z5342,Z1339,Z1339⟩,⟨(R Z2078 u112 112),Z6253,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2934 121),Z7177,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4648,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1540 78),Z5509,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u48 Z2243 48),Z6538,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩,⟨⟨Z729,(R Z4994 u79 79),Z729,Z729⟩,⟨Z1734,Z5663,Z1734,Z1734⟩,⟨Z2438,Z6802,Z2438,Z2438⟩,⟨Z3568,Z7533,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3794,Z7843,(R u68 Z173 68)⟩,⟨(R u88 Z1114 88),(R (R Z5208 u87 87) u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z7044,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4312,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1419 u60 60),Z5374,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2140,Z6318,Z2140,Z2140⟩,⟨(R u121 Z2979 121),Z7198,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4909 u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1563,Z5542,Z1563,Z1563⟩,⟨Z2323,Z6572,Z2323,Z2323⟩,⟨Z3384,Z7414,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5030 u79 79) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5715 u62 62),Z1788,Z1788⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6892,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3601,Z7597,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,Z7727,(R u65 Z32 65)⟩,⟨Z942,(R Z5088 u91 91),Z942,Z942⟩,⟨(R u4 Z1828 4),(R Z5781 u62 62),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6929,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3875,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,(R (R Z5271 u87 87) u114 114),Z1235,Z1235⟩,⟨Z1998,Z6130,Z1998,Z1998⟩,⟨(R u53 Z2819 53),Z7091,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z515,Z4440,Z515,Z515⟩,⟨Z1484,(R Z5430 u91 91),Z1484,Z1484⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7253,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4944 u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u64 Z1613 64),Z5588,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2382,Z6662,Z2382,Z2382⟩,⟨Z3462,Z7456,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3724,Z7756,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5126,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z5855 u62 62) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6983,Z2666,Z2666⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4080 u79 79),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1313,(R Z5322 u91 91),Z1313,Z1313⟩,⟨Z2027,Z6194,Z2027,Z2027⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7133,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4548 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1528,(R (R Z5475 u91 91) u114 114),Z1528,Z1528⟩,⟨Z2220,Z6496,Z2220,Z2220⟩,⟨(R (R Z3258 u123 123) u128 128),Z7287,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z715,(R Z4974 u79 79),Z715,Z715⟩,⟨(R Z1655 u128 128),(R Z5623 u62 62),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u48 Z2409 48),Z6749,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,Z7483,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,Z7799,(R u68 Z161 68)⟩,⟨(R Z1070 u87 87),(R Z5170 u62 62),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1935,Z5996,Z1935,Z1935⟩,⟨(R u53 Z2729 53),Z7020,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4204 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R Z5350 u62 62),Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,(R (R Z4688 u62 62) u114 114),Z615,Z615⟩,⟨(R u78 Z1546 78),(R Z5519 u62 62),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2278 124),Z6544,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3352,Z7383,Z3352,Z3352⟩⟩,⟨⟨(R u48 Z768 48),(R Z5002 u79 79),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1740,Z5672,Z1740,Z1740⟩,⟨(R Z2448 u112 112),Z6852,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3577,Z7542,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3800,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u88 Z1118 88),(R (R (R Z5220 u62 62) u87 87) u91 91),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1965,Z6062,Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z7048,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,(R (R Z4364 u62 62) u91 91),Z436,Z436⟩,⟨(R u124 Z1435 124),Z5382,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z7205,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4920 u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1567,(R Z5549 u62 62),Z1567,Z1567⟩,⟨Z2334,Z6581,Z2334,Z2334⟩,⟨Z3412,Z7420,Z3412,Z3412⟩⟩,⟨⟨Z885,(R (R Z5042 u79 79) u114 114),Z885,Z885⟩,⟨Z1793,(R Z5726 u114 114),Z1793,Z1793⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6904,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3617,Z7602,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31451 ok31451)
