import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s30158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86870344810526) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 8412490003615593103390) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 1026938369496236110) (lf 6107603027) (lf 6107603027)) (node (lf 208915598835820) (lf 855762000834707470) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 42334217805837) (lf 1135006071204577332) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 9298194927933650157598) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232909840411) (lf 140752723230734) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7010483406417541988374) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 1144031961552699397) (lf 1253401) (lf 1253401)) (node (lf 170427658059798) (lf 9371783754641110941742) (lf 170427658059798) (lf 170427658059798)) (node (lf 7047258153) (lf 1044959920871243838) (lf 7047258153) (lf 7047258153)) (node (lf 3457359) (lf 1044956070164627482) (lf 3457359) (lf 3457359))) (node (node (lf 86441664369572614550798358) (lf 1135002771930857500) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139650796044446) (lf 963872580610654266) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248886961) (lf 855785093665898508) (lf 17248886961) (lf 17248886961)) (node (lf 3416479) (lf 855780692532379696) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 94566926090284) (lf 1335443) (lf 1335443)) (node (lf 3020251171) (lf 810734799580200990) (lf 3020251171) (lf 3020251171)) (node (lf 46734814781461) (lf 1026937269984641108) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884831944766) (lf 990876590349172756) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 7896044227642150830124) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 1130491477735243802) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 972880883672088598) (lf 3162407) (lf 3162407))) (node (node (lf 14564139161) (lf 1135032459483644004) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 8412670156396781273134) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007659) (lf 17181728988) (lf 1007659) (lf 1007659)) (node (lf 3342681) (lf 972880884343177248) (lf 3342681) (lf 3342681))) (node (node (lf 1318945) (lf 102260621656092) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8486457139288823463994) (lf 14161633475) (lf 14161633475)) (node (lf 2056439) (lf 990910674673270796) (lf 2056439) (lf 2056439)) (node (lf 86870344319004) (lf 1044939579503476798) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 319495) (lf 1135001673158066220) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 86866653708318) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 9298194958719975735382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 990888684977258516) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 116557158711374) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 1135001672419491884) (lf 483379) (lf 483379)) (node (lf 1892579) (lf 124809335046180) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 6493974574551758274586) (lf 3375413) (lf 3375413))) (node (node (lf 102265185853578) (lf 783713199668314140) (lf 102265185853578) (lf 102265185853578)) (node (lf 139100906021037) (lf 837768491972378676) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389501029) (lf 990873291277369356) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 103366442385444) (lf 3408231) (lf 3408231))) (node (node (lf 1351717) (lf 126450682937372) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9371981919621785370682) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389566549) (lf 990874390923231246) (lf 8389566549) (lf 8389566549)) (node (lf 117656670355484) (lf 140750240579646) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 1138699) (lf 1135002771930857479) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 8412670147600688250910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972895731106496662) (lf 1022405085738827788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 990910675210141716) (lf 3260685) (lf 3260685))) (node (node (lf 117110136316053) (lf 1135023662652096517) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 9298185928430976794668) (lf 103916265447589) (lf 103916265447589)) (node (lf 13208364209916567371846) (lf 124807321944126) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3350935) (lf 972878684917268506) (lf 3350935) (lf 3350935))) (node (node (lf 18144022421519) (lf 954857684640038940) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 8523735119) (lf 1153006176397639692) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 120958896881702) (lf 3424627) (lf 3424627))) (node (node (lf 8412526040113757855876) (lf 138546787336220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 1035945568885194828) (lf 6107537483) (lf 6107537483)) (node (lf 25233883224) (lf 720654012013346830) (lf 25233883224) (lf 25233883224)) (node (lf 139647037456412) (lf 120959433162820) (lf 139647037456412) (lf 139647037456412))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035914784640122910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 6641611579735509680158) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 125351037190222) (lf 6107586627) (lf 6107586627)) (node (lf 139104664527069) (lf 140752253468686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9463480452) (lf 102263507484730) (lf 9463480452) (lf 9463480452)) (node (lf 131404458762415) (lf 783720899202629676) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696388194831515674) (lf 101165002678292) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440925) (lf 1153009475603660822) (lf 3440925) (lf 3440925))) (node (node (lf 2214797333) (lf 138546787336197) (lf 2214797333) (lf 2214797333)) (node (lf 12416614568) (lf 1035923578652557358) (lf 12416614568) (lf 12416614568)) (node (lf 15638241449) (lf 140750642700356) (lf 15638241449) (lf 15638241449)) (node (lf 3391829) (lf 846773497706709024) (lf 3391829) (lf 3391829))) (node (node (lf 88521357582479) (lf 98961281417244) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926021586976) (lf 1135009369000869946) (lf 175926021586976) (lf 175926021586976)) (node (lf 958563) (lf 140749837533196) (lf 958563) (lf 958563)) (node (lf 3539325) (lf 140752253747248) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1089541) (lf 954857684640038917) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 8486313008707584557086) (lf 3959808043) (lf 3959808043)) (node (lf 12544308434414017740820) (lf 8486529211176512684116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358887615) (lf 6493974571253223391252) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3288473613) (lf 8926117964) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 94563235102764) (lf 3288703017) (lf 3288703017)) (node (lf 14832836769) (lf 138003474497562) (lf 14832836769) (lf 14832836769)) (node (lf 3375405) (lf 1153025968278323222) (lf 3375405) (lf 3375405))) (node (node (lf 50029859676187) (lf 1144039658738401380) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648923) (lf 8486466139891008454702) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941731) (lf 5903597691702104670220) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 990896382364074016) (lf 3473755) (lf 3473755))) (node (node (lf 2214830097) (lf 1144016568389681180) (lf 2214830097) (lf 2214830097)) (node (lf 55530505183301) (lf 8412679170193105797178) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056419) (lf 140746884366348) (lf 2056419) (lf 2056419)) (node (lf 95666571690012) (lf 1044942878038360132) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1368199) (lf 837765197262700590) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 1035914782559535134) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721031) (lf 1135032458745249882) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 972878684514615316) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 117653516173319) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8412670155297269645356) (lf 12148170915) (lf 12148170915)) (node (lf 59930430971941) (lf 1022421580158320678) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522869) (lf 7231844337501482516506) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 86866653331484) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198964) (lf 9371783757939645825076) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 103365099634724) (lf 3309929) (lf 3309929))) (node (node (lf 88253503491431971867082756) (lf 116554273030172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117661100425350) (lf 6040436812) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852433461) (lf 828747003361181710) (lf 7852433461) (lf 7852433461)) (node (lf 6040027143) (lf 118759873036376) (lf 6040027143) (lf 6040027143)))) (node (node (node (lf 9597722763) (lf 837768495663366196) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 963857187716382750) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777753) (lf 101164465807372) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 5903651740395191353366) (lf 3293455) (lf 3293455))) (node (node (lf 954862087250813060) (lf 1144030862511161428) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 9372080991117006307372) (lf 103915996881045) (lf 103915996881045)) (node (lf 128108608413863) (lf 16846127288) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473729) (lf 855787293628678170) (lf 3473729) (lf 3473729))) (node (node (lf 52229017165839) (lf 1035922479140667420) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 9371900851529957670964) (lf 8523341883) (lf 8523341883)) (node (lf 2089199) (lf 7969714092754625363980) (lf 2089199) (lf 2089199)) (node (lf 3252619) (lf 1153030367398641702) (lf 3252619) (lf 3252619))) (node (node (lf 88859811084653856798556166) (lf 1144039658134208540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254455082893380) (lf 139646433181772) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1040507) (lf 1153012773601722382) (lf 1040507) (lf 1040507)) (node (lf 837756401035460638) (lf 990910678565584966) (lf 837756401035460638) (lf 837756401035460638))))) (node (node (node (node (lf 1597573) (lf 1134993976576671774) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 7822203200455068467230) (lf 12416524453) (lf 12416524453)) (node (lf 14295916739) (lf 1035953265466703950) (lf 14295916739) (lf 14295916739)) (node (lf 9445872513900345131196) (lf 828744804740546580) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 43433863667727) (lf 102263641718842) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 9371729710346070769708) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232909938767) (lf 140752723279892) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408159) (lf 792716004097916950) (lf 3408159) (lf 3408159))) (node (node (lf 10805780631) (lf 139646433181701) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 963865983540903982) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007725) (lf 140752723689542) (lf 1007725) (lf 1007725)) (node (lf 3539285) (lf 1153018272367902752) (lf 3539285) (lf 3539285))) (node (node (lf 105014032031895) (lf 1026919677798285340) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021586976) (lf 102260621819962) (lf 175926021586976) (lf 175926021586976)) (node (lf 811059) (lf 103363489021964) (lf 811059) (lf 811059)) (node (lf 3441023) (lf 14765490360) (lf 3441023) (lf 3441023)))) (node (node (node (lf 565253) (lf 94566926204972) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 837756397344473118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 134704738771093) (lf 9371981933915436531796) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153061709118619838) (lf 990879888884105236) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1812111379) (lf 8926216268) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1026915279751970860) (lf 11879702701) (lf 11879702701)) (node (lf 2105561) (lf 101165807984672) (lf 2105561) (lf 2105561)) (node (lf 3522861) (lf 891795195900248086) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 1144040757645852677) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 1135002771931217966) (lf 105015911211163) (lf 105015911211163)) (node (lf 1958115) (lf 990869992742436876) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 1153030366995988512) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 6040420380) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 1026922976333479994) (lf 125357547602052) (lf 125357547602052)) (node (lf 1728691) (lf 990873291411587086) (lf 1728691) (lf 1728691)) (node (lf 102263641554972) (lf 140751985377368) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 79791760605869320014184452) (lf 963865986695086126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 963857187447881758) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641372183) (lf 1144052852273938522) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 120958896734228) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 9060433998) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 107598678076771388835266596) (lf 140748629434406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 1153009475872096282) (lf 3473719) (lf 3473719))) (node (node (lf 1279039888305635340) (lf 1026907583170199580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 516155) (lf 98962086920244) (lf 516155) (lf 516155)) (node (lf 1941677) (lf 990874390789013516) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 990888686185218086) (lf 3441003) (lf 3441003))) (node (node (lf 125906229436579) (lf 1144030862041055260) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 963886874261880908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547861) (lf 990876589946519566) (lf 16443547861) (lf 16443547861)) (node (lf 126450682527749) (lf 127555966140510) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 10403045515) (lf 954862085975212084) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060967) (lf 9371909846634584522782) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973385289) (lf 1022425976460066828) (lf 5973385289) (lf 5973385289)) (node (lf 3326229) (lf 7231817313704694988822) (lf 3326229) (lf 3326229))) (node (node (lf 118207768879251) (lf 117653784674311) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 837765193303277614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076870068535266394278) (lf 17181376611) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 140750106083354) (lf 3342663) (lf 3342663))) (node (node (lf 52228882915351) (lf 837765192095219740) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341855) (lf 1026919677798596660) (lf 8523341855) (lf 8523341855)) (node (lf 17114718383) (lf 828752500785184780) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 972878686393663536) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 6420241643651337650206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 1144052852273938508) (lf 52232104501263) (lf 52232104501263)) (node (lf 2089211) (lf 103366442205198) (lf 2089211) (lf 2089211)) (node (lf 86866653331461) (lf 140752254074968) (lf 86866653331461) (lf 86866653331461))))) (node (node (node (node (lf 1597575) (lf 1144001175831429150) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 9297942726354516951070) (lf 15637881001) (lf 15637881001)) (node (lf 963886882651390098) (lf 1144052852273938510) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2089087) (lf 5903651739295679725588) (lf 2089087) (lf 2089087))) (node (node (lf 783713206178758790) (lf 963872583899070522) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 810742496966901804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232909873183) (lf 1022435872735952918) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244321) (lf 120958628315158) (lf 3244321) (lf 3244321))) (node (node (lf 12416393365) (lf 1035953265466703877) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909018) (lf 1135002771931119662) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 909387) (lf 140752723837016) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 120958628397088) (lf 3178841) (lf 3178841))) (node (node (lf 855771900802187414) (lf 102259682131996) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 1144016568389845050) (lf 13356277955) (lf 13356277955)) (node (lf 2056437) (lf 1153025967607234572) (lf 2056437) (lf 2056437)) (node (lf 102263507337223) (lf 891817192172601406) (lf 102263507337223) (lf 102263507337223)))) (node (node (node (lf 1613957) (lf 1035922479140667397) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 8412553054010376405022) (lf 12550791339) (lf 12550791339)) (node (lf 8117540287063797563540) (lf 1135024762163773526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249067261) (lf 1153011674492731412) (lf 17249067261) (lf 17249067261))) (node (node (lf 10134659219) (lf 139646433067013) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 963864884029276204) (lf 1466419) (lf 1466419)) (node (lf 140752254075040) (lf 124809335013408) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178801) (lf 140752253534230) (lf 3178801) (lf 3178801))) (node (node (lf 102815008776331) (lf 1144052852743716988) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 9371972905825460846638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056363) (lf 828743704692031500) (lf 2056363) (lf 2056363)) (node (lf 3457381) (lf 140752253616160) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 139646433067036) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 8486529196882861523002) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 846759202847375374) (lf 958565) (lf 958565)) (node (lf 116553869918213) (lf 17181376606) (lf 116553869918213) (lf 116553869918213)))) (node (node (node (lf 1253509) (lf 1035923580733145134) (lf 1253509) (lf 1253509)) (node (lf 130304812884109) (lf 1134993975838097438) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441748119) (lf 1022395190134030348) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))) (node (node (lf 83417800140907063963435012) (lf 963886877416013908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 1026915279752085548) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 990888685379911706) (lf 3440955) (lf 3440955))) (node (node (lf 18144022454295) (lf 783720896249823260) (lf 18144022454295) (lf 18144022454295)) (node (lf 516143) (lf 98962086936628) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 846761401736445964) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 120958628446246) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 1135024762163740700) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 1135023662652096588) (lf 7047028805) (lf 7047028805)) (node (lf 17114783959) (lf 828750301896114190) (lf 17114783959) (lf 17114783959)) (node (lf 138547525812252) (lf 990910678028714046) (lf 138547525812252) (lf 138547525812252)))) (node (node (node (lf 13624369291) (lf 1035926877187244037) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1144001175227154462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564384921) (lf 1022405085873045518) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 1153006177068728342) (lf 3277079) (lf 3277079))) (node (node (lf 7895918115861830975622) (lf 1135024762163740677) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228276247) (lf 837765194242801710) (lf 4228276247) (lf 4228276247)) (node (lf 7047274597) (lf 16846127292) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 1153030366593335322) (lf 3490125) (lf 3490125))) (node (node (lf 34636696838159) (lf 963865983540641820) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866527) (lf 9371981916323250487348) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941737) (lf 846773496364531724) (lf 1941737) (lf 1941737)) (node (lf 3187075) (lf 120958896963632) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 774706002561171486) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 1035944469373550670) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1711436586065756268) (lf 140749837549582) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 954849991347306526))))) (node (node (node (node (node (lf 548869) (lf 86870479028254) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 8486276979910565527582) (lf 7046766629) (lf 7046766629)) (node (lf 5704933443) (lf 1035945568885194830) (lf 5704933443) (lf 5704933443)) (node (lf 141304224719069) (lf 1153025967741452302) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 80999653353768227677749252) (lf 1144013269854748677) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155303) (lf 9371981904228622581790) (lf 105015240155303) (lf 105015240155303)) (node (lf 12765696389844703002698) (lf 140747018821646) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 7231844335302459260950) (lf 3277083) (lf 3277083))) (node (node (lf 1677910037) (lf 1144031961552699399) (lf 1677910037) (lf 1677910037)) (node (lf 170428463366166) (lf 954858784151928878) (lf 170428463366166) (lf 170428463366166)) (node (lf 13282128667113555558440) (lf 124809335308356) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490127) (lf 140752253567002) (lf 3490127) (lf 3490127))) (node (node (lf 88521357615255) (lf 1144009971319816220) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 102260621803578) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908913) (lf 891813890684928012) (lf 1908913) (lf 1908913)) (node (lf 3441021) (lf 1153025970023153712) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597587) (lf 94563234840581) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 7822230222052832739358) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 1035944469373599828) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544365527102) (lf 693635712783958036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214731791) (lf 1135009369739460666) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 837764094731173932) (lf 3288719405) (lf 3288719405)) (node (lf 69825364353055) (lf 101165405331482) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227943) (lf 103364160110614) (lf 3227943) (lf 3227943))) (node (node (lf 7969822190145161576596) (lf 1144039658134208517) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 9298113871936450363438) (lf 105016045559979) (lf 105016045559979)) (node (lf 614443) (lf 17181671547) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 120958896832544) (lf 3359067) (lf 3359067))) (node (node (lf 2214846493) (lf 1026922976333217820) (lf 2214846493) (lf 2214846493)) (node (lf 1613893) (lf 9298113878533520130106) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 1153040261258608652) (lf 2023651) (lf 2023651)) (node (lf 86870478536732) (lf 140750240546878) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 581639) (lf 1144008872278605868) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 954849988058906654) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 9371981935014948159574) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 103366442254356) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 116553870327815) (lf 12013723795) (lf 12013723795)) (node (lf 417827) (lf 1144008871808450604) (lf 417827) (lf 417827)) (node (lf 1859779) (lf 1044959919126413348) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 828750302701420570) (lf 3391797) (lf 3391797))) (node (node (lf 102264984453258) (lf 810734797835190300) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 7896044232040197341236) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693645) (lf 666609716973174796) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 120958628429860) (lf 3424615) (lf 3424615))) (node (node (lf 55528894275619) (lf 138546787237916) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 9372080998813587701818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389566517) (lf 675618015739559950) (lf 8389566517) (lf 8389566517)) (node (lf 117656804573212) (lf 107764756758596) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1812045835) (lf 1135002772669693998) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 8486457123895660675102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108004270019068054) (lf 1022407284762116108) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 120956211937300) (lf 3162383) (lf 3162383))) (node (node (lf 810731505810817156) (lf 1135023663256404052) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9371972904725949218860) (lf 103916265447573) (lf 103916265447573)) (node (lf 13208364209916567371814) (lf 14765457507) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3375425) (lf 120958628347930) (lf 3375425) (lf 3375425))) (node (node (lf 34636831121431) (lf 963864884028997660) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341855) (lf 954862083089530932) (lf 8523341855) (lf 8523341855)) (node (lf 8523735087) (lf 6493974566855176880140) (lf 8523735087) (lf 8523735087)) (node (lf 3473779) (lf 140750106181670) (lf 3473779) (lf 3473779))) (node (node (lf 1368103) (lf 139646433181724) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1135024762163740748) (lf 6107553867) (lf 6107553867)) (node (lf 206715971502168) (lf 1153009475066789902) (lf 206715971502168) (lf 206715971502168)) (node (lf 774706006386376734) (lf 140752253911108) (lf 774706006386376734) (lf 774706006386376734))))) (node (node (node (node (lf 1138821) (lf 1035914784774340638) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 6862972508620426952734) (lf 12416524455) (lf 12416524455)) (node (lf 6107586579) (lf 126450683035726) (lf 6107586579) (lf 6107586579)) (node (lf 139104664395965) (lf 140747018584078) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11543879812) (lf 102263641702458) (lf 11543879812) (lf 11543879812)) (node (lf 96218744414351) (lf 8412499018511429255212) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825607806998102042) (lf 124806918995988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 738672808569372694) (lf 3473693) (lf 3473693))) (node (node (lf 5972893717) (lf 138547391594586) (lf 5972893717) (lf 5972893717)) (node (lf 12416614552) (lf 1135002771931103278) (lf 12416614552) (lf 12416614552)) (node (lf 128108541542568) (lf 1022435875957178438) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424597) (lf 7010555469509138186272) (lf 3424597) (lf 3424597))) (node (node (lf 105014166282391) (lf 954862082686615580) (lf 105014166282391) (lf 105014166282391)) (node (lf 21475344432) (lf 1144016568389828666) (lf 21475344432) (lf 21475344432)) (node (lf 958547) (lf 855787292689154060) (lf 958547) (lf 958547)) (node (lf 3359103) (lf 140749300285488) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106501) (lf 954857687928700972) (lf 106501) (lf 106501)) (node (lf 3154468875) (lf 9297969747952281223198) (lf 3154468875) (lf 3154468875)) (node (lf 119311307530389) (lf 9298185950421209350228) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 828750302298767380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288604689) (lf 116557158711372) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 954857684640301100) (lf 3288702993) (lf 3288702993)) (node (lf 2105565) (lf 137999044821018) (lf 2105565) (lf 2105565)) (node (lf 3391789) (lf 990899680227917846) (lf 3391789) (lf 3391789))) (node (node (lf 32437539397651) (lf 1135033558256893957) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 9298122879135705120814) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056429) (lf 6493893502061884063756) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 855771896439357472) (lf 3490139) (lf 3490139))) (node (node (lf 10625473221738958618640) (lf 5235114012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 8486466146488078221370) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056403) (lf 5534689832924518449166) (lf 2056403) (lf 2056403)) (node (lf 98964972404764) (lf 140750643200068) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1630343) (lf 95666437718062) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 1134993975838081054) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 1144039658134208602) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 120958628298772) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 117656804573262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 57731139018789) (lf 1044959919260631078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 7969714100451206758426) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 954849988058529820) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 98961281613876) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315497005) (lf 846759202713157644) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 990896382632509476) (lf 3342697) (lf 3342697))) (node (node (lf 88255274378863047984037892) (lf 1026937269984591900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457193447558) (lf 126450682937420) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980549861) (lf 846761401870663694) (lf 16980549861) (lf 16980549861)) (node (lf 9060433948) (lf 140751985410136) (lf 9060433948) (lf 9060433948)))) (node (node (node (lf 10403029131) (lf 98964972601396) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 8412679154799943008286) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973401685) (lf 124806918930444) (lf 5973401685) (lf 5973401685)) (node (lf 3195157) (lf 828747003898052630) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1144030862041055239) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 7822230230848925761582) (lf 134702859460757) (lf 134702859460757)) (node (lf 131407143297191) (lf 12348842078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 972880883940524058) (lf 3522881) (lf 3522881))) (node (node (lf 52231030448159) (lf 1135001672419213340) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216705583) (lf 963869282344288308) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958063) (lf 990879888347234316) (lf 1958063) (lf 1958063)) (node (lf 3375481) (lf 140748629196838) (lf 3375481) (lf 3375481))) (node (node (lf 127005338443943) (lf 1135033558256893980) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495254455082893324) (lf 1144039658134208588) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1007707) (lf 846773496498749454) (lf 1007707) (lf 1007707)) (node (lf 837756401169678366) (lf 120959567380550) (lf 837756401169678366) (lf 837756401169678366))))) (node (node (node (node (lf 1138823) (lf 1144001175226662917) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 7895990176750040891422) (lf 15637749925) (lf 15637749925)) (node (lf 14295916691) (lf 1135032458745249870) (lf 14295916691) (lf 14295916691)) (node (lf 9445872513900345000124) (lf 846759203250028564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 81604190059559036492267526) (lf 954865384510095418) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 810742496161595436) (lf 131404458745999) (lf 131404458745999)) (node (lf 69825364451415) (lf 1022405086409916438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522847) (lf 1153018271696814102) (lf 3522847) (lf 3522847))) (node (node (lf 12416393367) (lf 139646903238746) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 95663552053294) (lf 1531963) (lf 1531963)) (node (lf 893003) (lf 124809335472216) (lf 893003) (lf 893003)) (node (lf 3359063) (lf 103366442352672) (lf 3359063) (lf 3359063))) (node (node (lf 105014032031887) (lf 1035926877187244060) (lf 105014032031887) (lf 105014032031887)) (node (lf 21475229728) (lf 1026922976333381690) (lf 21475229728) (lf 21475229728)) (node (lf 679987) (lf 140750105968652) (lf 679987) (lf 679987)) (node (lf 3473791) (lf 12617973854) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155205) (lf 1026915279751708677) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 7822257243650597011486) (lf 11745468587) (lf 11745468587)) (node (lf 121510330671253) (lf 9372081013107238862932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153061709118554302) (lf 720657310548230164) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1812127763) (lf 125353251864652) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 1135001672419475500) (lf 11879702697) (lf 11879702697)) (node (lf 1777825) (lf 124806919094304) (lf 1777825) (lf 1777825)) (node (lf 3408175) (lf 1153030366324899862) (lf 3408175) (lf 3408175))) (node (node (lf 85231410240267290920763402) (lf 1144040758115811430) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1144009971320176686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1958091) (lf 5682263784414951669772) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 990910676015448096) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 125351037075484) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1035930175722438714) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224480056518695862450) (lf 5682272792713718054926) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 8926101532) (lf 14765457502) (lf 8926101532) (lf 8926101532)))) (node (node (node (lf 1106053) (lf 95666437832750) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 86867459031070) (lf 103915728511141) (lf 103915728511141)) (node (lf 12617996333166656897094) (lf 9371981942711529554020) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211529) (lf 140750106034196) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 126450682937349) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 8486466138791496826924) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003074085041039229124) (lf 124806919225392) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 990882088310046746) (lf 3522871) (lf 3522871))) (node (node (lf 1279038238836817932) (lf 1035914782559158300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341807) (lf 1144013269854945332) (lf 4228341807) (lf 4228341807)) (node (lf 16980484325) (lf 675616916227932172) (lf 16980484325) (lf 16980484325)) (node (lf 3457387) (lf 1153018272770555942) (lf 3457387) (lf 3457387))) (node (node (lf 99517413531813) (lf 117653784674332) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 116554273030220) (lf 5973286983) (lf 5973286983)) (node (lf 16443547829) (lf 693632414249074702) (lf 16443547829) (lf 16443547829)) (node (lf 126452897726492) (lf 17181409374) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 11476787339) (lf 954862082686615559) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 1026907583170691102) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973385241) (lf 138003474382860) (lf 5973385241) (lf 5973385241)) (node (lf 3162391) (lf 7969687076654419230742) (lf 3162391) (lf 3162391))) (node (node (lf 118208171548823) (lf 1026938371710943318) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 837765193437495342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8781695141208057757862) (lf 17181728952) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 990896381961420826) (lf 3375437) (lf 3375437))) (node (node (lf 34636696870927) (lf 95662612267036) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216607263) (lf 1135006070466101300) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958121) (lf 846766899294666764) (lf 1958121) (lf 1958121)) (node (lf 3473785) (lf 120958628528176) (lf 3473785) (lf 3473785))) (node (node (lf 1035920284480454790) (lf 6641602572536254922782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920488879339946054) (lf 963886874261880910) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056379) (lf 855785093800116238) (lf 2056379) (lf 2056379)) (node (lf 86870344712222) (lf 140751984640088) (lf 86870344712222) (lf 86870344712222))))) (node (node (node (node (lf 1204363) (lf 783720902088310828) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9371729702649489375262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 963886874530332756) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 828747003763834900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871016292486) (lf 102263507599418) (lf 86871016292486) (lf 86871016292486)) (node (lf 8781505959783715651726) (lf 8412526040109193527340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 69825364451359) (lf 124804636852246) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 101165136855062) (lf 3277089) (lf 3277089))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957843482) (lf 1144009971320078382) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 909355) (lf 15235514462) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 101165807943712) (lf 3227993) (lf 3227993))) (node (node (lf 855771900802187406) (lf 102259816349724) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 7896161328929044070458) (lf 13624713411) (lf 13624713411)) (node (lf 2007267) (lf 990899679556829196) (lf 2007267) (lf 2007267)) (node (lf 8926117895) (lf 972881985465417790) (lf 8926117895) (lf 8926117895)))) (node (node (node (lf 1105927) (lf 1035922481221517356) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 8486340030305348829214) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834406036) (lf 1144031961552732246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105599) (lf 990883187419037716) (lf 2105599) (lf 2105599))) (node (node (lf 10403094675) (lf 139646903238732) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 94564040425516) (lf 434227) (lf 434227)) (node (lf 827491) (lf 138003474546720) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 1044917583902130198) (lf 3244337) (lf 3244337))) (node (node (lf 837756402512576650) (lf 1144052852273938439) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 9298194936729743179822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663147) (lf 846758103201513484) (lf 1663147) (lf 1663147)) (node (lf 3506533) (lf 140748226543648) (lf 3506533) (lf 3506533))) (node (node (lf 12013838499) (lf 116553870327836) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 9298185936127558189114) (lf 56630151028807) (lf 56630151028807)) (node (lf 958549) (lf 7010438366023221690382) (lf 958549) (lf 958549)) (node (lf 116557158711324) (lf 140753059119208) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1384581) (lf 1035923578652311559) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 1144001175227056158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441649815) (lf 1022398488668962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 990899680093700116) (lf 3326217) (lf 3326217))) (node (node (lf 83418980732527781374738436) (lf 116557158760532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387172460461588500) (lf 1135001672419590188) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003074083391570215076) (lf 12617973859) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 1153018271965249562) (lf 3473723) (lf 3473723))) (node (node (lf 18144022454287) (lf 810742494416699420) (lf 18144022454287) (lf 18144022454287)) (node (lf 516127) (lf 1026919677798498356) (lf 516127) (lf 516127)) (node (lf 8523735143) (lf 7969687071156861091852) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 1044936279760633894) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 1144031961552699420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 1144030862041055308) (lf 7047159881) (lf 7047159881)) (node (lf 16577781975) (lf 7010483402019495477262) (lf 16577781975) (lf 16577781975)) (node (lf 139646432673797) (lf 140752253861950) (lf 139646432673797) (lf 139646432673797)))) (node (node (node (lf 1155085) (lf 1035926879268028468) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8486529181489698734110) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564368537) (lf 1022413881966198798) (lf 14564368537) (lf 14564368537)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463))) (node (node (lf 963853893275631750) (lf 1135024762768031830) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228177943) (lf 8412553062806469427246) (lf 4228177943) (lf 4228177943)) (node (lf 7047274569) (lf 127558584074344) (lf 7047274569) (lf 7047274569)) (node (lf 3539277) (lf 990910675612794906) (lf 3539277) (lf 3539277))) (node (node (lf 52228882882575) (lf 95663551791132) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551768223) (lf 9372080995515052818484) (lf 140200551768223) (lf 140200551768223)) (node (lf 2105581) (lf 7010555458514021908492) (lf 2105581) (lf 2105581)) (node (lf 3219847) (lf 103365904941104) (lf 3219847) (lf 3219847))) (node (node (lf 2751782949) (lf 7822194193255813709854) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644899552838074382) (lf 1135023662652096590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 208915598884980) (lf 120958896685070) (lf 208915598884980) (lf 208915598884980)) (lf 954849991481524254))))) (node (node (node (node (node (lf 286731) (lf 1026907583170199557) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 9297933719155262193694) (lf 7046832169) (lf 7046832169)) (node (lf 5704933395) (lf 1135024762163740750) (lf 5704933395) (lf 5704933395)) (node (lf 141304224719037) (lf 990899679691046926) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 81000833945388945089052676) (lf 1144013270325116980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 9372080983420424912926) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696389844703002650) (lf 1022401787740766228) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375389) (lf 990879889018322966) (lf 3375389) (lf 3375389))) (node (node (lf 2214797335) (lf 1144031962157006934) (lf 2214797335) (lf 2214797335)) (node (lf 1396149972701069334) (lf 963865983540887598) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 15638257893) (lf 1044959921273897028) (lf 15638257893) (lf 15638257893)) (node (lf 3162451) (lf 140747823890458) (lf 3162451) (lf 3162451))) (node (node (lf 88521357615247) (lf 837768490630152220) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 1026922976333365306) (lf 139650795946142) (lf 139650795946142)) (node (lf 2105521) (lf 972878683977744396) (lf 2105521) (lf 2105521)) (node (lf 3473789) (lf 1153029268558086192) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597603) (lf 94566926106668) (lf 1597603) (lf 1597603)) (node (lf 3020251147) (lf 810734800385507358) (lf 3020251147) (lf 3020251147)) (node (lf 12544308436063486623812) (lf 1135023662652145748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544365527102) (lf 1153006176934510612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 3288719401) (lf 8412553061706957799468) (lf 3288719401) (lf 3288719401)) (node (lf 1810649) (lf 124806919045146) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 140750106050582) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 9371900848231422787630) (lf 105016045559963) (lf 105016045559963)) (node (lf 109412288176133264657432618) (lf 17181925596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 103364831199264) (lf 3391835) (lf 3391835))) (node (node (lf 2214846481) (lf 1035930175722176540) (lf 2214846481) (lf 2214846481)) (node (lf 55530505150531) (lf 9371900854828492554298) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023635) (lf 120955675066380) (lf 2023635) (lf 2023635)) (node (lf 94567060045852) (lf 972885284000301124) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 1171591) (lf 810743599364210734) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 963857187447865374) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721043) (lf 9372081014206750490710) (lf 52232775721043) (lf 52232775721043)) (node (lf 3326211) (lf 855785094202769428) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 117653516173317) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 7896161321232462676012) (lf 417811) (lf 417811)) (node (lf 1859747) (lf 124806919143462) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 846764701210902554) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 837756396002066460) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916332548268) (lf 837768492777685044) (lf 103916332548268) (lf 103916332548268)) (node (lf 7315693613) (lf 8559955859918876213260) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 140749837729828) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 139646433083420) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 116553870327884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564565) (lf 1153003977508569102) (lf 7852564565) (lf 7852564565)) (node (lf 6040027141) (lf 972886383780364358) (lf 6040027141) (lf 6040027141)))) (node (node (node (lf 2885787659) (lf 1144009971790233646) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 9298113863140357341214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108004270018969750) (lf 1022408384273760268) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244303) (lf 140752253517844) (lf 3244303) (lf 3244303))) (node (node (lf 954846693886673028) (lf 1135023662652096519) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859493557) (lf 9298194935630231552044) (lf 134702859493557) (lf 134702859493557)) (node (lf 13208364209366475784230) (lf 15235514552) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3408193) (lf 101165405290522) (lf 3408193) (lf 3408193))) (node (node (lf 52229017165847) (lf 94564040146972) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341807) (lf 8412670159695316156468) (lf 4228341807) (lf 4228341807)) (node (lf 7449731119) (lf 828750301761896460) (lf 7449731119) (lf 7449731119)) (node (lf 3506547) (lf 990896382766727206) (lf 3506547) (lf 3506547))) (node (node (lf 3154436131) (lf 1035953265466703900) (lf 3154436131) (lf 3154436131)) (node (lf 6107521035) (lf 1144031961552699468) (lf 6107521035) (lf 6107521035)) (node (lf 25233784920) (lf 7305658328797149446158) (lf 25233784920) (lf 25233784920)) (node (lf 783713205641134110) (lf 140750642462788) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 1204357) (lf 1134993975837704197) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 783713201681711134) (lf 15637749927) (lf 15637749927)) (node (lf 102157552558725185994768402) (lf 138546787336270) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104127525053) (lf 5682272796012252938260) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1171471) (lf 102259816349701) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 8486285994806401679404) (lf 105015105904783) (lf 105015105904783)) (node (lf 16980353237) (lf 138003474448404) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 747680007824130070) (lf 3490077) (lf 3490077))) (node (node (lf 5972959257) (lf 138546787336199) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 1144009971320061998) (lf 101716906541208) (lf 101716906541208)) (node (lf 909421) (lf 124809335324742) (lf 909421) (lf 909421)) (node (lf 3473749) (lf 990888685782564896) (lf 3473749) (lf 3473749))) (node (node (lf 105014166282383) (lf 963869282075574300) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475344416) (lf 954865381221711930) (lf 21475344416) (lf 21475344416)) (node (lf 958515) (lf 972880883000999948) (lf 958515) (lf 958515)) (node (lf 3383707) (lf 104466222612542) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 954857684640038919) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 9371756724247253647390) (lf 3959775267) (lf 3959775267)) (node (lf 134704738771141) (lf 9371972926716181774420) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118619886) (lf 846764700808249364) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1204243) (lf 117656670355532) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 963864884029259820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810593) (lf 1022407286104293408) (lf 1810593) (lf 1810593)) (node (lf 3440941) (lf 882787996645490710) (lf 3440941) (lf 3440941))) (node (node (lf 32437539397643) (lf 1135033558861054054) (lf 32437539397643) (lf 32437539397643)) (node (lf 105015911276715) (lf 9371909855430677545006) (lf 105015911276715) (lf 105015911276715)) (node (lf 1941707) (lf 828740406157099020) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 1153025968949411872) (lf 3539291) (lf 3539291))) (node (node (lf 10805829785) (lf 116553870311452) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 9298122885732774887482) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859795) (lf 5682263785514463297550) (lf 1859795) (lf 1859795)) (node (lf 98965106622492) (lf 140750777417798) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 139271) (lf 95666437734446) (lf 139271) (lf 139271)) (node (lf 11068532857727317475340) (lf 1144001175227039774) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 1135033558256894042) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 140749837598740) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 6040436741) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 107598678076773038304280644) (lf 140748629237798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 990879889286758426) (lf 3408183) (lf 3408183))) (node (node (lf 10477894764999764770828) (lf 963857187447488540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551150149804) (lf 954862082686812212) (lf 138551150149804) (lf 138551150149804)) (node (lf 1941733) (lf 7010438364923710062604) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 140752253648932) (lf 3359083) (lf 3359083))) (node (node (lf 88255274414894044227608580) (lf 1035944469373550620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575395639430) (lf 138546787237964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549845) (lf 7010456380421731205134) (lf 16980549845) (lf 16980549845)) (node (lf 125353251864604) (lf 14765490270) (lf 125353251864604) (lf 125353251864604)))) (node (node (node (lf 11476770955) (lf 98964972617780) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 8486466131094915432478) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973401673) (lf 124807187365900) (lf 5973401673) (lf 5973401673)) (node (lf 3227925) (lf 846761402407534614) (lf 3227925) (lf 3227925))) (node (node (lf 5838725143) (lf 117653784674309) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 810743596478529582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135805189808295) (lf 15235219550) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 120958896783386) (lf 3547567) (lf 3547567))) (node (node (lf 17044242358287) (lf 1144008871808172060) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 9298122882434240004148) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114718439) (lf 720652912501719052) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 103366442483760) (lf 3408249) (lf 3408249))) (node (node (lf 127005338427555) (lf 1144040757645852700) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124496039062568972) (lf 1135033558256894028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007675) (lf 990888684574605326) (lf 1007675) (lf 1007675)) (node (lf 86870344695838) (lf 140750776680518) (lf 86870344695838) (lf 86870344695838))))) (node (node (node (node (lf 1204359) (lf 1144001175697211422) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 783713202621235230) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1144039658134208590) (lf 14430134467) (lf 14430134467)) (node (lf 9445872513899808129212) (lf 7969669061156398088212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 81605370651179753903570950) (lf 954865384644313146) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 7822230229749414133804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232909938719) (lf 124806919012374) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178785) (lf 103366442270742) (lf 3178785) (lf 3178785))) (node (node (lf 14563877015) (lf 139646433181703) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 1026916379263615022) (lf 32439015923739) (lf 32439015923739)) (node (lf 892971) (lf 124809066037336) (lf 892971) (lf 892971)) (node (lf 3408215) (lf 855785095008075808) (lf 3408215) (lf 3408215))) (node (node (lf 105014031999119) (lf 1135006070465789980) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 1035930175722340410) (lf 1597507) (lf 1597507)) (node (lf 13651140117477859147826) (lf 990896381021896716) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 3506559) (lf 127555966795880) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1220741) (lf 1026915281966759980) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 7896044219945569435678) (lf 11611234467) (lf 11611234467)) (node (lf 134705007206549) (lf 1026938369496268886) (lf 134705007206549) (lf 134705007206549)) (node (lf 1148555360443678910) (lf 1153009475469443092) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5570224147) (lf 126450682920965) (lf 5570224147) (lf 5570224147)) (node (lf 11879686313) (lf 1144008871808434220) (lf 11879686313) (lf 11879686313)) (node (lf 17248755873) (lf 124807187529760) (lf 17248755873) (lf 17248755873)) (node (lf 3440943) (lf 990910675344359446) (lf 3440943) (lf 3440943))) (node (node (lf 85232590831888008332066826) (lf 1144040758250029158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 8486529190285791756334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 1153040262600785952) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 126450682920988) (lf 2885984291) (lf 2885984291)) (node (lf 125358554259588) (lf 1135009369000984634) (lf 125358554259588) (lf 125358554259588)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157)) (node (lf 9060319260) (lf 127558114279528) (lf 9060319260) (lf 9060319260)))) (node (node (node (lf 1253511) (lf 1026916381478387758) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 1026907583170592798) (lf 103915728511117) (lf 103915728511117)) (node (lf 12617996333166656897046) (lf 9372081021903331885156) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227913) (lf 990896381558767636) (lf 3227913) (lf 3227913))) (node (node (lf 46732801155093) (lf 138547525812302) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461703204) (lf 9298122878036193493036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003074085041039229092) (lf 120958091026480) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 990883187821690906) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305586188) (lf 1134993975837704220) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228341791) (lf 954862082686828596) (lf 4228341791) (lf 4228341791)) (node (lf 15906676909) (lf 1153003977374351372) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 855785095410728998) (lf 3506539) (lf 3506539))) (node (node (lf 125905692598437) (lf 1026938369496236060) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 1026937269984591948) (lf 7047028807) (lf 7047028807)) (node (lf 16443416757) (lf 1153006176531857422) (lf 16443416757) (lf 16443416757)) (node (lf 138546786828293) (lf 140753059151976) (lf 138546786828293) (lf 138546786828293)))) (node (node (node (lf 13624270987) (lf 98964972716084) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 1035914782559649822) (lf 61026184060943) (lf 61026184060943)) (node (lf 12691760790363645214744) (lf 124803965763596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211543) (lf 990876590483390486) (lf 3211543) (lf 3211543))) (node (node (lf 118208171532435) (lf 1035945568885194757) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 7822257252446690033710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076870067985174806694) (lf 17181376635) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 855768597904474138) (lf 3440973) (lf 3440973))) (node (node (lf 52228882915343) (lf 95662746484764) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911243935) (lf 1144013269855060020) (lf 105015911243935) (lf 105015911243935)) (node (lf 2105583) (lf 7231862344203410636812) (lf 2105583) (lf 2105583)) (node (lf 3506553) (lf 1044936280431722544) (lf 3506553) (lf 3506553))) (node (node (lf 1035923583082487942) (lf 6862963501421172195358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322848423038629232654) (lf 116554273030222) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2072701) (lf 120958628249614) (lf 2072701) (lf 2072701)) (node (lf 86866653331463) (lf 17181671518) (lf 86866653331463) (lf 86866653331463))))) (node (node (node (node (lf 1335435) (lf 810742499852582956) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 6862999530218191224862) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 8486466160781729382484) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884832075870) (lf 846761402273316884) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 95667109314694) (lf 102263641817146) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 9371756731943835041836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825364418639) (lf 137998776385558) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 140749837615126) (lf 3227941) (lf 3227941))) (node (node (lf 12416458905) (lf 1135032458745249797) (lf 12416458905) (lf 12416458905)) (node (lf 11585104749883086422042) (lf 7896161322331974303790) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811083) (lf 127558584336488) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 140749837697056) (lf 3277145) (lf 3277145))) (node (node (lf 855771900802154638) (lf 954865381221548060) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 954865381624414266) (lf 13624729795) (lf 13624729795)) (node (lf 2007251) (lf 1153029266142167052) (lf 2007251) (lf 2007251)) (node (lf 126452897726469) (lf 120959031246910) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 122887) (lf 1135001672419213317) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 9297996769550045495326) (lf 12550758563) (lf 12550758563)) (node (lf 9002984002601856041108) (lf 9298185951520720978006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105597) (lf 846773496901402644) (lf 2105597) (lf 2105597))) (node (node (lf 12013707411) (lf 139646433067015) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1026915279751987244) (lf 3959857203) (lf 3959857203)) (node (lf 843875) (lf 137999447474208) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 140747555454998) (lf 3260721) (lf 3260721))) (node (node (lf 86871821664394) (lf 1144052852877934716) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399665325) (lf 9371981913024715604014) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224444023323630321834) (lf 7231790286609372577804) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539301) (lf 828753601907441700) (lf 3539301) (lf 3539301))) (node (node (lf 11476983971) (lf 117653516173340) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 9371972912422530613306) (lf 47834057990211) (lf 47834057990211)) (node (lf 958517) (lf 7231799294908138962958) (lf 958517) (lf 958517)) (node (lf 116553869918215) (lf 120959031279678) (lf 116553869918215) (lf 116553869918215)))) (node (node (node (lf 1384601) (lf 1135002771930857477) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 7896161313535881281566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804250415255) (lf 1022399588180606988) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 882786897133862932) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840614172431630340) (lf 1026937272199315540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447603) (lf 1144008871808548908) (lf 103916265447603) (lf 103916265447603)) (node (lf 1892455) (lf 15235252408) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 103366442303514) (lf 3506491) (lf 3506491))) (node (node (lf 34636831121435) (lf 94563100622876) (lf 34636831121435) (lf 34636831121435)) (node (lf 1040447) (lf 1135006070466002996) (lf 1040447) (lf 1040447)) (node (lf 7449927759) (lf 990876589812301836) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 140749837746214) (lf 3359091) (lf 3359091))) (node (node (lf 8412490009117514285188) (lf 125351037190172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 117653784674380) (lf 1663051) (lf 1663051)) (node (lf 206715971502168) (lf 7231844330904412749838) (lf 206715971502168) (lf 206715971502168)) (node (lf 139646903238684) (lf 140750239809598) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 42333143932939) (lf 1135006070465789957) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 9298185920734395400222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311374647448) (lf 124806918946830) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326231) (lf 828750302432985110) (lf 3326231) (lf 3326231))) (node (node (lf 963857191877664902) (lf 1135024762163740679) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 170428463464486) (lf 8486340039101441851438) (lf 170428463464486) (lf 170428463464486)) (node (lf 7047274537) (lf 120959030550590) (lf 7047274537) (lf 7047274537)) (node (lf 3359055) (lf 1153040262198132762) (lf 3359055) (lf 3359055))) (node (node (lf 52231030431767) (lf 1026916379263352860) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015844126878) (lf 102259816497210) (lf 105015844126878) (lf 105015844126878)) (node (lf 1941681) (lf 990888684440387596) (lf 1941681) (lf 1941681)) (node (lf 3375485) (lf 140750106263600) (lf 3375485) (lf 3375485))) (node (node (lf 3288670247) (lf 7895981169550786134046) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 1144030862041055310) (lf 1728595) (lf 1728595)) (node (lf 208915598884972) (lf 103363623239694) (lf 208915598884972) (lf 208915598884972)) (lf 963857190602063902))))) (node (node (node (node (node (lf 548875) (lf 1035914782559158277) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 9371720695450234617886) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1144031961552699470) (lf 6107619411) (lf 6107619411)) (node (lf 141304224522429) (lf 120955809284110) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 94567463469188) (lf 1144013269854748679) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 7895990184446622285868) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844702937114) (lf 1022405086275698708) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391773) (lf 720658410059857942) (lf 3391773) (lf 3391773))) (node (node (lf 5972893719) (lf 126450683035653) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 95663552036910) (lf 101716906541208) (lf 101716906541208)) (node (lf 15638257833) (lf 140752723673156) (lf 15638257833) (lf 15638257833)) (node (lf 3375445) (lf 990882088712699936) (lf 3375445) (lf 3375445))) (node (node (lf 105014166282395) (lf 98961147199516) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 1035930175722324026) (lf 4228259873) (lf 4228259873)) (node (lf 1153052362330144944) (lf 120958628233228) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 3506557) (lf 1153040263674527792) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 94563234840583) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468899) (lf 8412526032412612132894) (lf 3154468899) (lf 3154468899)) (node (lf 12544308436063486623764) (lf 1144030862041104468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304358953151) (lf 6051252713483388846100) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214731789) (lf 1144016568994218042) (lf 2214731789) (lf 2214731789)) (node (lf 3288719377) (lf 9371783753541599313964) (lf 3288719377) (lf 3288719377)) (node (lf 17248788697) (lf 1130507970409906202) (lf 17248788697) (lf 17248788697)) (node (lf 3244331) (lf 855766398881218582) (lf 3244331) (lf 3244331))) (node (node (lf 32437673631771) (lf 1144039658134208519) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648939) (lf 963865983809404974) (lf 103916399648939) (lf 103916399648939)) (node (lf 1958125) (lf 140753059471464) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 140750106132512) (lf 3440987) (lf 3440987))) (node (node (lf 2214830105) (lf 1135009369000722460) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 963872580879171642) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023603) (lf 140752253452300) (lf 2023603) (lf 2023603)) (node (lf 95666437472284) (lf 120959433900100) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1237127) (lf 837765197128482862) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 86867459014686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106587159) (lf 1035953265466703962) (lf 48934106587159) (lf 48934106587159)) (node (lf 3416479) (lf 882806691967041556) (lf 3416479) (lf 3416479))) (node (node (lf 12013756563) (lf 117656670355534) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 954857685043019820) (lf 12550840499) (lf 12550840499)) (node (lf 1876069) (lf 124807187578918) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7010483408616565243930) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 86866519113756) (lf 18143888236557) (lf 18143888236557)) (node (lf 1135011022429913260) (lf 8412553066105004310580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389501005) (lf 1153002877862707212) (lf 8389501005) (lf 8389501005)) (node (lf 3539303) (lf 120958896865316) (lf 3539303) (lf 3539303))) (node (node (lf 55528894341157) (lf 963886874261880860) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 117653516173388) (lf 127008023044291) (lf 127008023044291)) (node (lf 7852564533) (lf 5903651735997144842254) (lf 7852564533) (lf 7852564533)) (node (lf 8926216220) (lf 108864268386374) (lf 8926216220) (lf 8926216220)))) (node (node (node (lf 1812062219) (lf 1144009971924451374) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 9371900839435329765406) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1022413881831981068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260687) (lf 140747421237268) (lf 3260687) (lf 3260687))) (node (node (lf 954862087049461892) (lf 1144030862041055237) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 9371981911925203976236) (lf 101716973625493) (lf 101716973625493)) (node (lf 135805324288167) (lf 14765457531) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 140749837647898) (lf 3440961) (lf 3440961))) (node (node (lf 34636831121423) (lf 1026915279751708700) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341791) (lf 8486457135990288580660) (lf 4228341791) (lf 4228341791)) (node (lf 1958119) (lf 846764700271378444) (lf 1958119) (lf 1958119)) (node (lf 3539315) (lf 1153025969352065062) (lf 3539315) (lf 3539315))) (node (node (lf 6912598055) (lf 1135032458745249820) (lf 6912598055) (lf 6912598055)) (node (lf 13624688778) (lf 138546787336268) (lf 13624688778) (lf 13624688778)) (node (lf 1024123) (lf 990883187016384526) (lf 1024123) (lf 1024123)) (node (lf 810734803405406238) (lf 1153049061109858372) (lf 810734803405406238) (lf 810734803405406238))))) (node (node (node (node (lf 1335429) (lf 1134993976442454046) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 783713201815928862) (lf 11879653541) (lf 11879653541)) (node (lf 14430150867) (lf 139646433181774) (lf 14430150867) (lf 14430150867)) (node (lf 9445872513900345131228) (lf 5903633724897170210836) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 43433863553039) (lf 102259816349703) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 9297942734051098345516) (lf 105015105872015) (lf 105015105872015)) (node (lf 16913244372) (lf 1044959918052671508) (lf 16913244372) (lf 16913244372)) (node (lf 3522845) (lf 1153012774138593302) (lf 3522845) (lf 3522845))) (node (node (lf 10268893333) (lf 138547525812314) (lf 10268893333) (lf 10268893333)) (node (lf 12416516248) (lf 954858784151945262) (lf 12416516248) (lf 12416516248)) (node (lf 893027) (lf 124807858077766) (lf 893027) (lf 893027)) (node (lf 3490133) (lf 792721501656055840) (lf 3490133) (lf 3490133))) (node (node (lf 87421577519247) (lf 98962086723612) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926021586976) (lf 963872580610670650) (lf 175926021586976) (lf 175926021586976)) (node (lf 811091) (lf 120958896668684) (lf 811091) (lf 811091)) (node (lf 3408255) (lf 107764757495876) (lf 3408255) (lf 3408255)))) (node (node (node (lf 303109) (lf 963864887183458348) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 837756397210255390) (lf 3959775243) (lf 3959775243)) (node (lf 119311307415701) (lf 9298194957620464107604) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445881521099734106302) (lf 7969714097152671875092) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1543675923) (lf 117656804573260) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 94564040409132) (lf 97318524526761) (lf 97318524526761)) (node (lf 17248788641) (lf 1022413883174158368) (lf 17248788641) (lf 17248788641)) (node (lf 3457325) (lf 990900779739562006) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 1135033558995271782) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 1035923578652672046) (lf 105015911276699) (lf 105015911276699)) (node (lf 1941675) (lf 846754804666581004) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 990899680899006496) (lf 3318163) (lf 3318163))) (node (node (lf 10805821592) (lf 117653516156956) (lf 10805821592) (lf 10805821592)) (node (lf 116561454579844) (lf 9371909862027747311674) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859763) (lf 5903624714399380570126) (lf 1859763) (lf 1859763)) (node (lf 102263507337244) (lf 120960776077400) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 598033) (lf 954858787440328750) (lf 598033) (lf 598033)) (node (lf 11068532859376786243596) (lf 954849988058923038) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641470487) (lf 1144040757645852762) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 855787293226024980) (lf 3383707) (lf 3383707))) (node (node (lf 29139004465171) (lf 8926216270) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 963864884297777196) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076773038304280612) (lf 140752723427366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 720660609083113498) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 86867458637852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 963869282075770932) (lf 1564735) (lf 1564735)) (node (lf 2072813) (lf 7969669056758351577100) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 828759099599880230) (lf 3391851) (lf 3391851))) (node (node (lf 99517413499043) (lf 1135023662652096540) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200121478) (lf 139646433083468) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980549813) (lf 7231817309306648477710) (lf 16980549813) (lf 16980549813)) (node (lf 125353386082332) (lf 17181671612) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 13624254603) (lf 954862082686615557) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 9298122870339612098590) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401625) (lf 1022421578413490188) (lf 5973401625) (lf 5973401625)) (node (lf 3277077) (lf 7010456384819777716246) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 117656670388310) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076870068535266394310) (lf 127558584041576) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 103364428546074) (lf 3260743) (lf 3260743))) (node (node (lf 34636696870935) (lf 810743593928343580) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 9371909858729212428340) (lf 8523341871) (lf 8523341871)) (node (lf 16040911023) (lf 1153009474932572172) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 855785096081817648) (lf 3424633) (lf 3424633))) (node (node (lf 783718705347707014) (lf 1144052852273938460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1495254455082844172) (lf 1144040757645852748) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2072827) (lf 1153018271159943182) (lf 2072827) (lf 2072827)) (node (lf 86870478913566) (lf 120960775340120) (lf 86870478913566) (lf 86870478913566))))) (node (node (node (node (lf 1335431) (lf 1144001175226662919) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 8412499010814847860766) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 1135033558256894030) (lf 14430134419) (lf 14430134419)) (node (lf 9335178535360133824700) (lf 990874391325884436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96217938911371) (lf 963872583764852794) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 7896017206044386557996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825364451407) (lf 1022425977131155478) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 855785094336987158) (lf 3211553) (lf 3211553))) (node (node (lf 10805780629) (lf 139647037456474) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 1035923578652573742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411)) (node (lf 3424599) (lf 972878685319921696) (lf 3424599) (lf 3424599))) (node (node (lf 720663361889681550) (lf 1144013269854748700) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4765294659) (lf 1135009369000886330) (lf 4765294659) (lf 4765294659)) (node (lf 2023669) (lf 855760901323079692) (lf 2023669) (lf 2023669)) (node (lf 3539327) (lf 17181409464) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1351813) (lf 1026915279751708679) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 837756398149779486) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834406084) (lf 1035945568885227606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249067261) (lf 990882087907393556) (lf 17249067261) (lf 17249067261))) (node (node (lf 5570256915) (lf 138547391594572) (lf 5570256915) (lf 5570256915)) (node (lf 97318457409704) (lf 954857684640317484) (lf 97318457409704) (lf 97318457409704)) (node (lf 2105505) (lf 1130507970812559392) (lf 2105505) (lf 2105505)) (node (lf 3457327) (lf 120956346155030) (lf 3457327) (lf 3457327))) (node (node (lf 102815008776339) (lf 1144052852273938437) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 9298185929530488422446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859755) (lf 6051198665889813790732) (lf 1859755) (lf 1859755)) (node (lf 3424613) (lf 120957017243680) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 138546787221532) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1144016568389943354) (lf 1630279) (lf 1630279)) (node (lf 1024117) (lf 828744804337893390) (lf 1024117) (lf 1024117)) (node (lf 9060335644) (lf 17181671608) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1384583) (lf 1035923578652311557) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 1035914782559551518) (lf 103915460010125) (lf 103915460010125)) (node (lf 12617996332616565440534) (lf 9372081023002843512934) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3260681) (lf 1153025968144105492) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 139646903238734) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 9371909854331165917228) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8707908163813707907236) (lf 124809335144496) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391803) (lf 7010555466210603302938) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 1144001175226662940) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 963869282075787316) (lf 8523341883) (lf 8523341883)) (node (lf 16980484269) (lf 828747003226963980) (lf 16980484269) (lf 16980484269)) (node (lf 3539307) (lf 882806693175001126) (lf 3539307) (lf 3539307))) (node (node (lf 125906229469349) (lf 1035945568885194780) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 1035944469373550668) (lf 5973286981) (lf 5973286981)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975)) (node (lf 138547391594524) (lf 990899682912272446) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 1134993975838195742) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384981) (lf 1044959917515800588) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 693636812295585814) (lf 3227927) (lf 3227927))) (node (node (lf 711652314142883974) (lf 1035945571099918422) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424645268) (lf 7896044228741662457902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1908841) (lf 15235514556) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 1153025968546758682) (lf 3457357) (lf 3457357))) (node (node (lf 52231030431771) (lf 954858784151683100) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551866543) (lf 9371972909123995729972) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958065) (lf 990883186882166796) (lf 1958065) (lf 1958065)) (node (lf 3539321) (lf 140749837828144) (lf 3539321) (lf 3539321))) (node (node (lf 1035923583015338118) (lf 774706002426953758) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920480632667160590) (lf 1026937269984591950) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1711436586065756268) (lf 101164599984142) (lf 1711436586065756268) (lf 1711436586065756268)) (node (lf 86870478929950) (lf 140753058463838) (lf 86870478929950) (lf 86870478929950))))) (node (node (node (node (lf 1597579) (lf 837764097616855084) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 810734799445983262) (lf 3154485291) (lf 3154485291)) (node (lf 48933972369429) (lf 9371909876321398472788) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884832075838) (lf 7969687075554907602964) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 95668115988614) (lf 1026922978548154426) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781505959233624260750) (lf 837764093925867564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641437727) (lf 1022405086678351898) (lf 52232641437727) (lf 52232641437727)) (node (lf 3309861) (lf 891816090379272214) (lf 3309861) (lf 3309861))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 954858784554647598) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811051) (lf 17181671523) (lf 811051) (lf 811051)) (node (lf 3293529) (lf 855787294031331360) (lf 3293529) (lf 3293529))) (node (node (lf 855771350710796430) (lf 963872580610506780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 8412670162993851039802) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 1153030365653811212) (lf 2007219) (lf 2007219)) (node (lf 139646903238663) (lf 104465953439806) (lf 139646903238663) (lf 139646903238663)))) (node (node (node (lf 188423) (lf 1135001673023848492) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 9371783745845017919518) (lf 12550758539) (lf 12550758539)) (node (lf 9003002017000365523092) (lf 9371972927815693402198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 7010555462912068419604) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 116553870327813) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 1035922479140945964) (lf 3557187603) (lf 3557187603)) (node (lf 1876195) (lf 124806919127076) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 6051252716781923729434) (lf 3309873) (lf 3309873))) (node (node (lf 102265185853586) (lf 774706000279355420) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021045) (lf 9372080992216517935150) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 828759099465662500) (lf 3359079) (lf 3359079))) (node (node (lf 8338730055520019054755) (lf 6040436764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 9298194943326812946490) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389566565) (lf 7305586271203111387150) (lf 8389566565) (lf 8389566565)) (node (lf 116557292929052) (lf 104466221875262) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 92369178378372) (lf 1135002772535476270) (lf 92369178378372) (lf 92369178378372)) (node (lf 8707655931444491223180) (lf 954849988461625374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108004270019068102) (lf 1022401787203895308) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 1153029266679037972) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283283) (lf 1035944471454072916) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 8486529189186280128556) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731273252903) (lf 104465953480766) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 891813891624452122) (lf 3522875) (lf 3522875))) (node (node (lf 52229017165851) (lf 94563234840604) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 1144013269854961716) (lf 4228243487) (lf 4228243487)) (node (lf 7449927727) (lf 693631314737446924) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 891816091453014054) (lf 3391859) (lf 3391859))) (node (node (lf 8412526037914533249156) (lf 126450683035676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 1026938369496236108) (lf 5302231115) (lf 5302231115)) (node (lf 25233883240) (lf 990879888481452046) (lf 25233883240) (lf 25233883240)) (node (lf 139646432673799) (lf 990900782826569796) (lf 139646432673799) (lf 139646432673799)))) (node (node (node (lf 42333143965709) (lf 1135006071070359604) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 9371972897029367824414) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232909905947) (lf 140747018625038) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 846764700942467094) (lf 3195163) (lf 3195163))) (node (node (lf 963857191810515078) (lf 1135024762902249558) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 170428463464470) (lf 9297996778346138517550) (lf 170428463464470) (lf 170428463464470)) (node (lf 7047258185) (lf 138001460740158) (lf 7047258185) (lf 7047258185)) (node (lf 3440975) (lf 120956614590490) (lf 3440975) (lf 3440975))) (node (node (lf 52231030431759) (lf 1035923578652311580) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650796044462) (lf 954865381221695546) (lf 139650796044462) (lf 139650796044462)) (node (lf 2105577) (lf 103366442188812) (lf 2105577) (lf 2105577)) (node (lf 3391869) (lf 990896383437815856) (lf 3391869) (lf 3391869))) (node (node (lf 7046766631) (lf 774706003366477854) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 117653784674382) (lf 5839167571) (lf 5839167571)) (node (lf 1711436586065756268) (lf 990896381156114446) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 963857190736281630))))))
set_option maxRecDepth 524288 in
private def p30158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138a836c5e720d944ae2df85410bf3179c2fc5129846e097a893c4f70542161a892c6c70d5f1d6c35751238d9e1e0a890c3e3200d447e6438c61193f052464f511d877e3da2714ce290292358a800d00107193cf61ac82bb0976157c0f38f3d05fa13dc36984e30dda1d1a88dc22921a117ee2f385faa02f08a480b51199c6a05246b751179c6a35bc0a48ed0a22b159c2c35113880e124c242506d8bf21e2e836878a8e031d6c3804d6786c20d5c4234d598926187236ac6d51ace052476246d5828a052c6ac45ff8bfe1b52888c7890c9a0e2a39cc1c70e71443e15e82d4a21b435c88147398a8a12ec2e382bb099e0b5439c875b0d8d442e11190d0a21300cc01b82b10466097a883c7370ee21ab2882c6c105a943e615190f8a2070aec17e5037a06e1652880c281050e0cea7abc0d70fad351601980370b0e14d412f4d3d806a00cc01c8d45099634f279ec03700723cf47ad84cb1ead43fe2b384f0a1fb3eec7a284cb1f5543ee81986e2a1f3087c13c50f78eb61ce287ac55b09c119563b4865500a143ce39b87710f0543c638c86738ef219ca877c7450e511d7e3c0875f0b291a660d586990ced19ae3bd866a8cd31afc3978668a1db02bc077465d822a03da05fc0bf0cb943ae17f87910d9f1dc436750e58b8e1d863b887610b291b0e3c086c28d2b1a54331c7790cc51c6e38d86998ed21a6238ec71d21ca30e238ec493093a303232bc0510cae1c72874c045053d1a763b4869c92532494494805ea1cf40041c541418242017a09fc141003604fa872c4971809438e15890e18ad60a6a823d0070b82411a86fc31b0dbe122a220c201039110e621c859d08810e7e1cf8399086d43762a485fca14b17c42b890a48dbf1b7c376872ca1b717b41b48620a0e717bc83947178ee21c5a822c5ed025e411286cc6ed0dbd435e36887458eb61d1283bc5ed06d241da86ac5ed05820d9c18b478b8f16420a869d0330ef943462f6835120ed410e2f683550262434418c8523208543461aa9004a19f17cc308859f06651bf63c686fca0fb12f483e50cd8ab61872859c3bf09c1412682490b2a19702041d583eca1931a6c863c65700a143163c7861ca187101c22a50b788ee42da860c5f306ee18ca3a9c7530a4942fe2b4862ca17b15ac14b50bb8bb218b283cc3bf1fd91dfe2f386208c8f191c3bf464f8bd61e2c3c7864f0c8e1df439290790a2617f2842c5eb07c2151c84250b9847214f285bc40f08c542d62f9823906ee15c419985a70c691c8e3c68722a16717ac24390b18a321872311c5e90c4542be2b08622a15b15a431950ab8efe1e0437250498bce1e2c3c7864f0c8e1df43929048a153030407f44118822104c01344658be60de431a446188ca1694230461f8ac617a41b7861e8bef17a42fb907f214f17a42ad861e89cb12f427246018a8e170430050a586ee18ba851c20d040e13520f8c4c1098a07c23a6c64f0e9a14923a7c52504f21d3c3c086b28e5714943be878d0e99192e325872aa143151c84fc4970bd242742fb877d0c9e1e2c812509d892e0f8c2b085e90b1618748188482a1371e0439250998c3a40c68188724a12f008c09e509580f20e840648026a1270d042ab825ca1231d0c3c8508f89861314013508d893a187237bc75b0ded422e1ef908981020faa843c1370272009a842c78f0c8e1c943c5864f0efa17dc2c58482a10717a430f5081897e172c2a984d49caf3cb472b814b1b3141fe836878aa0f717a410f907a8d6b1ad43a1c7710e8541f61df84e4a0f70d84151862520d609e283cc5eb0906162c2fd507785820c5a83ac26b07f118762f4861ca0e712342e6860ea0e3120c1f587230f1a1bca837c72320db1e343be46b78eb61ada835c6b70eb61e4a32bc7590cad41a61cc83ca85ef00dc10381b703bd0bb6176859f05ed021e0198255010d419e33580bf8ef61a5a05ec0bf017a16ca832c2c70665418e01a811900bd13ae26084eb0a7941860db81dca0bf17cc11b853ca0bb0124105805ea0b702ec071505986fa15c41c05057823a06ba82ac04b00bd414e26085f10bae16ca183c2e1060d4146192813aa09f00cc043504d8a4a138c3a787810e81412e1038049036e07ca36bc049041207d2348c6d70f021a422ffc64f0efa17fa824c485090e162c823c5130bfd411618e90438b261222820c23704c60ce40358088a07f071c324503d8bde154c2e58610a07740e42ff877d0c9e1b543ae83170a3e165281cc50f0a2a165418b90378ec21dc436c46498756171404084bb09a21cdc32486ad0dea40d680c852307d940ce3c686d4a063191c3c7502f87be0faa816c0811b3140662a59018a02b12ec2e38545202940ae16382f4a0530664143819689a712fc269502783820a8412450258bd2158430e50238bd20db409386eb84460c6a326c64d0dd506060768180a04317f428a8316a03f170c2a485f8a0230c642c69010a03b1e3c80dc7810dad4066040824ca02f0af418b5015838e1342809c3091e39404618d85150bf1403e2f487230e4a193c323877d0f1e17dc286861ca01b187c185c5250f1e1e043a7430986160174184500b8b6e151c2fc50098b7a1782803c5eb0802120a802c5eb02620c6a801c2a30ac60d841c5861f20031b8c7ffc78d0f153ff62e686169ff7192c3ca4ff9810205421e8c39d07a1) (ReplayFast.packedGroup 6 0x16528efc20b03e9477629a8332a3b710ec21c85d107614766151838aa3af11dc8eac40f0875474e08e830e9fd711347f551d1824e0c628e7c2c705e14736192813ea15f128c85751cb822203da8bec3ff22f919463358650a39307642aa84daa38f144c2fc51c58e921b628e1c3ff0849470616385b2a37f08e41c251bd8e9217828ddc64b0f2a18828dcc5bf0bf146de0398098a36b08dc83251b380da413a8d8c1cf04b946be20090b0a35b1e1c8d5c68d02a142be1b190aea353175c2b6862ca34f13dc27751a58b6e468e80784830a2614648d0c5f920fe1872858c5c10ece403c241878f2161467e1b18620a33b3ffc8588482a33743dc266519988d617828cbcfad089a3a728cac0911c05464e329872f0a0546463878786a31f17e48c6d0d30631462e1d5842507d21bdc38651758b72101c2359174a313103c21b51878dbe453a8c2c3b1086d460e10681eea303108c733517fa136120a8bec46b08a545ee2a985cb0c1d45e6389876aa2ef192c3a851518aa645428bac3ab208145ce323876ca2e30844187516f818245b608980f6a2d716e48b4c4f90bbd459e22987170e4d459608c80e2a2c708e4199516180e2026280bc543202d4106820878ca2bf0764177515d8f1e456e84d878ca2b315242fc515787563f8a3b3d09b0c8e1d9a8aac6730c89454e2e884d2a2a3172c269514d80e2026a889c571217544062b88632a1eb1334212870f0e7543b62a385f8a1bf16dc86ec54720e241ee83785f8a0e3101c823c3e1090541161f18482a083109481cc70b0e4d408606080f6a02f0eac2665011843e1d2a803c63f0c89400e23585dc8f1b0f8480347818bda437a3bdc5eb20e11de62f990408ee3179c810476f808a45323b4c3e120891d9e2f390468a23144481c47658bce40423b1c5e920051d762b1907a8c93152c324475b892e4092381c4bd0e051d662f991008eaf17b480b4755807e43b23a9c4bd21e91cfe2f491128dd717b43754441805e110239ac5e721b90c1e1088306863717b418d44cd8976133206cc02d01b1138625e84e0839700bc0e541c9805e0722041c02b01050216015808481df00fc07740dd805a0372049c03d0125025601e809483d301040f441cd805e073206dc02d01b50f0e02183c2878b010c1e243c180860f02310c5e90c41138e25e84e28d571e0435546878f021a1a384c7810e111cc63c087348d4f1e3435347138f1a1cfa377c78d0e251b2e3c686ca8c871d6432146618eb2198235ec7590d79199e3ac86668ddb1d6437746a38ed21a8a33bc7690ced19b63b4866c8da71bb436946c98dda1b22358c6ed0d611a4e37686928d1f1bb4347470f8e621c3a37cc7310df11a36398868c8e971d6c3a947498ee21dba362c7710d891c2e3b8870a8e6f1dc439b46e18dc21d2a390c6e10e411bc637086f08e5f1cbc3a446bf8e5e1afa352c72f0d491a7e397869e8c831dec320467f8ef619fa206c779081918fe3bc863e8d431de435045958ece16523a8c7650b291c163b185948d4f1d742ca45258eae149232dc7550a4919663a88524881b1c1420642318d4e08c2028c65b00a1194e32c80508ca3194c02846458ca20142004c6450011190e32180088c831904004514f89360db409883190b2617a418d85230a36188c392c78f0f021c9424550af8bd242ba18bc5ed062d0c7e2f6831e863317b418c431d8bda0c722fec5e70bf9402e2f3900a890f17ac243448b8bd6122a241c5eb090512162f58484891317ac24444cf8976133a268c4bb09a140fe2a5903ea28f012c8a3465d808e197287fc4c121fd438e11990e2a15b17c485650bf8be242fa860c571218142ee2f890ba9ffb17bc7fe50a3897e428a834c04b20d1424e11b9092a153011c854508d8ac24232832c5f320c941861039060a0b700d482d41ef809207ba0f9c04903e507de02481f6879b012c1e643cb80960f2a1e4c04b07910f3e02583ce87a3012c1e846318be218c2317c5f10c5d18ce2f886328c5b17c431646358be218d20fac04903e9077601b81dc867717cc19d46138bde184a044c033011106fe26281be81cf00d407340e5806a0392071c03501c50276022809c89eb130427a40f9808e03e207dc04701f503fe02380fe81fb011c07e409f808a027a04cc0450131026e022809a811700cc04540f7808e03da074c03501d1135625f84d489b312fc26c44f3898213ca278c4c109e113be26084ee83b700dc0ed41e1806e07820efc03703bd0ec601c83b0875f00e41d743b380720eca1dac03907690cce2f98332866b17cc19a43378be60cda19cc5f30671407e2f3901e89af12fc26b44db897e136a30bc5ef0c2d18562f786148c2317bc308460f8bde183a8a2c045228944fe2f3913ea213154488441f1809207c231fc63f0011453604c8073229701d429e51498a6e08fc11e85b3082b105420b80269ff7008c00d83e68e07156c27146258bd215841fc86251ff61c0a8a3c39d0795451603a809aa28701140248298a28315140e38248a27f17ac2f48c50a27b012c2304f679c0609bc7b3513b9c9a051477351398ac6156c59d5137881e10f289acd951caa052c7944e83828a052c6ae4da59cc6052c6d24ddd9bba3a0c0b68ec8a2673b34742816d1bbd44c60098015027917fe2f385fea25b12f42af912ca25f13dc2c3512d83ce)) (q (ReplayFast.packedGroup 6 0x1c143105315880e122a985c35d0c424c268de8790928325d44bc863b215a0de44a080ed253a12544bd4975a61225d2858c401092e42c2984d3131306114c4c0930b0efa3ffc98452dfa5be1daa989c63b25f54c461c6930f8dca191c2fd530d84220782985d2eb0bf54c263ad897aa46b13042ed9234a60f153c19f9228a46b103c91a53058916192c3ca908ca5eb071c97a530386c6483a859c4bd21654c068378488a5ff17e48379044a5fb45cc2ee529d9d7a3ee48c0c11301f945e68b985e08e271c4c3be4ff780d60cda691cfe523023fca4bec1311cf125de86c8797210525be31b86108ef30d748414705892625ea304c20f056d18168bc84e088a718f430286c70e0a25c422985cb12fa17344bb860512e60eac2a184bb0b9e25bc2cf92eb0c1225ec2f584010ef213444acd2ed0e651de63d381c1038e1de44ac470588a6173c4b782bd0bda172c4be85cd12ee25cc4bd840107c21c12363c54f0c29181622986050c16172c4be85cf12de17344bb85971fee25c41a0897d12b2071c2a292eb057612ec16a86c70d821b2487b877709a2178420e8d230d4d3fde15e8ff70db21e4485f898306ae4336841851b062d3fde15e85ed09764bac4bfc6c50e921d8416b85e3883e1782229c63d08a514462ed84ee862b147c18a875e88a7153c22984f712ea25cc4bd83e120e625dc30885e312e214441a189590a96088c8668ff712fa13e44bf91a9130615848064ff787c2100497584d307463fdc3868729084a120c235849712f24bec4c150cd869e0d5c85689829fef152c820451192e60f844bb84010bd614444b74705a5d612ec2a187048a230af427b92eb06a214447fb81c109aa25f425d870587561c14820c6f707d13fde95192f50d82147c81990d08bc713dc4bb84010bd6153c30892eb24820cfc4ac896f0612178c67892f48bc707040e384d512f9114e4b9854f20e625dc4bd92fd12fa0f8420085e30906192c3ca845312f24bec4c18ff7219a14144bf445392e6153c4bd83e120e625dc20092fd12fa178c24187270e2e4bac235904108a60e8c269850512fe0efc4ba45e3880217ac97592ff130642b48d492fb12fe25e425e849508d625041bc897105824a742f152ff892e25d297ec3e125d64bc62a183ab25e11be637c83e8a5f715a485d52f98e9a1aa297bd28121054bd695182bb23c14bce87b8728a5df4bbc1f652f1899a0fa4977c6f90e754bb615d86a6a5d74bac2db89810aa618f483985bb12ed4bae2dc897ca5d30d4488590fba1f60e2a973c223062d4b9610c830ea5c70b1c81582ef02320392970c1d90aaa0972398c5df0e621db28cdd19b0ee54b7e7ff861ca3ff15548ff52198be64862078c021003603c494540c5818a030c2d952dd80d2022296dc1ed0ade0a5a96cc185035d4b5e166823d06714b5608b80e4a5a7155426a52d18226082c18652cf804200740a152cd8af215cc29e52cb8ba6136a33ec6f10cf93ac6021803f1d614b262b686348d7f194c35f82aca58f165c2d2843aa58b15c41bd8632a58740cc960c6e307194afe060865ca57b14b429d825c8cdb007c04446658cda1992063c0c70b6506ee0dd81dea577081c0f752b988b603ea95bc0bb01c94ad60358088a56701dc09e526d81b249b407752b1816604d407786770d014abe034809aa55b1b8c955cfff210540362f6900d25531644953d083203b407418b52a584220772951c2bb05a94a8624991a4a53f1434841529d8d4e1daa94dc06701294a6608c82f4a52f1a7c3295295880e0ffc61352938b6e177c3b9876d0e8a191c270850d0bf14a46089830ea51f16ec2de8b68a51b45cc2fd528b882a118a944d0a721221d4a943c5a70b62118a942c0cb004d4a0e853916b25031d243c8527f858e49f619c91bf066949e611b9279248149ee08d80e8a4f3167c19c5277a0fe17f293ac08102a949ce1678338a4e341fc2fd526f822203f2936c66b0ce949ae035813ca4d31b2c360526780e204f2932c16d1bb5498e36282d6a4c3173c19f82c70c2214bc19c525f8b92497615d925b81ae0b5a921c35b2485496619d82cf01fd495e10190c6a4ab0ddc11c90a50b4e0cea929c5b70bf511561ff8454a4a3150c90d524f857a0c62926c1a307023b1a925c239067549261f083eca48f035c21452458e461a12921c0ed247d337e1848cdea483155c1a08610a47f0aec17f427b86be087c13d523d8a6a0cea3c0c2290f0148ee0408152a473070416d52378aae184291ac5d50b6548ce04083eca463071c2e384cea45f0aec3b0522d86e6158c311522b8b8217ea914c5cf0c21489e28a85f8a44b08cc1305223846614f2910c1c705a9487e2008484a43b15c41bb8634a4370eac2685219858e452483252178b6e178290acf2d064a3b42909d031090d48463698594a2bf174c8af520f8bf241fc31047098e121e3a8eec6310c66169c8ee520d8982176c2d9520b8ba6134a904c51d0905481e2e185f888ab03b42358454a40b11ac2125203821e03da900c2c7067147fe0ec84d4a3fb079c13c51fba12244b28fcc5db09e147de0f3912d21af435c17e51f5858e0cd2808c565202147ce11f8336a3e3170c2fd50d58446435213dc0910aca09ea8f7c6a70ef947b636f8486a3d714ec13051e981da430a8f3c2c10631479608a80fca3c71a4c39651e18d92) (ReplayFast.packedGroup 6 0x425e00f90969e1f0e6c1d74f0b86ea4fda760cf0b095e3dfa73dc48907ba14f2714ca8513de106ca0f84af1e1e3b040b881751cf6375c9ae80691c51507e5428c5102523b62a0ec4f703821352a0dcf0d1c82051476c541983460b5c1c694178d861b92a0acee31e32051472554139c963ebe77181491b0d0f1e02583c7004d181630285de99cf339c67186a69f4f3ebc72584231f4d3dc67b883871e2d50462008488a81f011c022819ca81b0e8420c540b8bd610043af5409861e0bca7bdc05d0416039417941db89b63dec0ed540786b62a12a02c36309421dfaa01c23906ea0cea9e9c36327a514961f085250e9643643948768a8033564203849327ff45fc3c753fd9b264e5c77852a5858e4ff405d902b254a0bc29fec2c725c6077402e821101ca0bc29fdc2290582079c368c2fd04f21adc36851b1846a46c21b3c36714cd4fe61a8835d17494fde11c906481f302e407c53f5a30203f408782f0a7e73ffc81990830a3643429f8c5410b7e133a9f7c7970c9a1e44367838d020a0bfa9f6c5b70dca1b8c9f5c6471ffe4a7e94f85f8a7d300dc02d803500b20c3c17653e7a52e0bba9f2c1cf037d4f8e24d812920914f862a893df846e097296bd37925ad4f260e392e7267a4f229eec2292256434c86853db83ce435c9ecc4f922594f5e2fc877d20660d5c868851b20d94f5611985510a794f4e24d8620a79b41fc8cf5379803a008409e4d73810235ca7fbd04f00da3fda867c557046e433a3abd20721a61d5a8e8c2bd23a14b9e15e92e6a0cf042483351498be645223bdc3e10ef5470e2e091c28d3302cc34c520380ce4de205fc147017d03c602c80f08a4302e490143158a420c52954c51725514e9e16093cc87b3011c9d343c387b20f0a9a1c10526854cc62a89330a77b04549de53d18bb24872859c55d216549e61a092788eab040c3aa49718e0a25c214ec63d053901a6034904ea79f045c95b466b807a19aa964c5d7259147262e991c8a0c300dc830497786d225dc83b53cd84460da418b4df782c205946fb53cb8dba192c24453c98b7a443a06dc10b01b543ee1a990fb24ad48961589224a78f43643c485faa78b068c1c65229868648a29e1d38509dd4f0624b8486a77f0d5c097897706350dce2868515254d09fe048856506e6128c31187930d6e1c0413f852307f5050610a8140a77b117407d53bb8ebe1b3417e44d98ba213629dcc03f020e19529dbc1db241607729dac23b0522452a9d9c5270a6a097210bc21700bd01de03c80770a794ec62e89390a75f01e41f350a3a14607ca95dc1b725754eb615e9257267a0b5a9d5c54727530f841f453a78222017a8e0c5f323814e968959173a2e645aa9d1c3df07d14e8690382bb23dd4e7e26184c10b5a168c1e5845ea73b4e745388a5b092229e29ced39d180e126461d539d893e1254607539b822e06ba14ec54f20e50a5614e853505294e662978616a72f01ac82753958b6e46829c9c0e5246a038a9c8c54d09a94e3e2a684d6818f0324063538d814235e29c5c05d035d0996863869b0355096e12d852f04c94e2633e83c4a6e7047c9b953878a9a134a06cc0d90355077e0ed932303bd4e161cc83ae8d3304140ac869901dd4e0e10c805ea7034abc1ba9352a0ab084c82a48199032205402f537f801a005402f537d8016004c02f40bd817a03928b2c2e322c94dee036806f0a794c76103931ca6f305b41378092a6c300b49b043c3872e137c1e1537783264582309c48d0b9a184a9bac949129e125c4ab53738066017a92bc3530ead093e1ae90e72105091e1238515049d13a627491468e3706ac38d84748ce300bc083803f07b6495a06dc67101b54dc600f809ca6df086410884d4850301cc140809ca0cf06ac83380daa6db10cc1d7536b80ce024a9b4c5cf0b96077a9b3c08904c54d961ba813ca6c701c48475361a18e19bc06d535f806e00cc131408380c6020a9aec10f0172039294cc4c1097e0864285529786124a6418741cda52e07329add281214d4d362ab859b269a18f4308535982320c3a9abc215061d4d5699d80e4a6a701a404e53518cf203ba05fc0a700c602fa9a7c6f707d54d361a1830926814d2e088818b035d4d2608b80e8a68f0c640a7868d0db943c607790f108e94d069a08cf2a68b02ec0735343828e4d0a390c10f0e414d0e053806302b202fe04180bf03554d063038ce4a67f181c68e533da0661b0299dc01b01114ce608280eea66f0c742918488a66b12fc262821303bd43d62a183ab21e9346668384231a3144361ac912d03ce44323d6c7ab0f5a017a999c7a70f52017a998c2b50432161a993c035264d4cbe08c80e8a65b1e3c80d83188d431a84322532b8b8e132c16a4d1585620dfa687cd0f1a2a113464d53298562161a15fc0cf057e0b5a993c0bb00d6423a992c637217d47fe2e991fe8cd700fc3358dc48caf195c23a53238aaa134a95cc11525711c8605c80e28ce319c43908474a6430e641d9466b808237a433592911bf119ae1058df881b31a5c33580d8a63f02e408780faa63b06dc0ed531b83be0bdc10984f0a6330b3411e8332a62f045c071518389ea460c2774f7b89b6084c2694d918236416a4b9cd911e9209147bd45778afa15dc29e4941808e01140cf47059282260c1ae8453130225d44bc92eb12e6151c2fc877d1ffe))) (q (q (ReplayFast.packedGroup 6 0x4f12a4ac4992241524e05586bea61f4c3c9e2549187c20faaa47c2bb12fd52360d18129029d522ea14815f0f1952265a091ff17251a8623181e301d60c0a161c2ff06060b0c02086a103d1521e23485e0a90b010418140d98162042406c5483805a00c42145481a3fe268aa3fc12f0dcd5176184945d1c9604949a480e72676509aa3ec14707d551ee09894290dbe493aa3cc12f28e551de28c8488a8e70d4c114831a9e67108c7995471a21647142ef45e38c7a178aa31c2231e120204375838702a11b9e1a891e6862b16ec160835107161b9c37286cf0e92406c17f85e128d643448f38473045a08bc093812b062a03bc20186e98c8619e22f1c41b091e18f4374863b0836178ca319472996b0d44a1e838a8bc732d42f14cd586a608a48cd45e38c761ba4a3885ed0b760b041a892e915d20e2c2f186e705621d247bc8cd51ee617843b082e3083e390265ac63d0dd218ec65a94730836518e1a489ef01ae518a65ac63d1969466e09794670dbe0c6a65ac63b17e227bc3748cb515d20d2c040808b1b1d32d631d86e928e227bc2f182a108361544119919b03b232d4336825ea33718ec5f88937127616ec20d8c550756150ca3b919b0bbd51de12082670a0213fc25b83b51e5e069c67ec1a90d7d178e1a882c10bda16ec1bf8b3f19fa3ef47ce822905c6434472a86d90e92178aa3ac55d0e9951ce31e8b7aa8e318f45e150038b76400aa37c48928db148c18d546b8b764662902c3ff2409514e2dd9452a66f4cdc3605469857a496aa33c12f28514cde3919033266d031e0638142a8cb50a49228152a8c73e449978e50a8c31c8c244431fa3ce0c7c36c848928bf14743b0545d9dc64d14725545b83b232d400f9366a8b304bc53c5457a68a4d740cc545588022eda35ac149085109e613c86b509c5196639b8658a8a712f4a05545189ee47fa11ac2c90469513e2b685d709e151362358426863f17b4393872d0ec2436428f831ea87b0af42f686e70dca25fc80d851f21a125fe2dd897e8bc7178c3b053e588020f8c2444235846a4f92a1cc52d0a76098aa0cc1a32586479aa03c0370066096a97ac12702622782802c40102620f849e59004a5e715b42784ebf83c613c2722c3af259532d61d791c88dd318f431d86e9196a39145bd8c51083630641f18ebf28060c2416789ef01ce035c2478e4a9d8312ec97a4ebf880216ec09289ef01ae122439386c51c51391631d863d196a1ba42c2823906ea0b1c19d813918a204948da84010ad6106c14d8c1900d20f8c244872d0d1e391273dc4f70bbd39164f78ae917e2123c760808102a20e1c6ca4cb58b0a18ec31e8a8513de32d45bd835b05765062714c2bb05ad32d631d863d18a218ec31e8a8513de068c0948cb51c523b8c2578ec29c5318f431d86e913de2a140948e29034632d42b58239287a0c9414d806900e204f405d835b1c8a3602714c239287132d631d863d13de2a1409482c703461ba411c8cb5286e38a419d833915d20d3c1709057071a3afc37282450d0e054265ac9ef150a04a4200856b0472425ca1c92f3196a0c948a6829a996b27bc5428129034608e42f99407071a415c3728cb5213639ea979cae913de15ac20d854d25e62fc424783b318aa0d3c04083ab053601a46cd5439950a068c2a8833d04c2501c03d838d02a21a1c372542b99ce1b02979c4010a7e15349798bf118aa0f841d584890e521cb437b864d07da09141c552f38a9a4bcc5f8541ba70a135a8afc1691e291ba631d863d0dd22dec59f89ef01ae16ec1ac82bb05ae1b0436486cb0eee440c2ef85e103c6079c27b846b18ae31146bcc5db21fd1ba631d863d167e0b1c6bc94370b0a18ec31e8ae9043e0a8c4f78ae908362fc478486af0dd2457c19d823f1d81457e1a7838a9e1302042a5824a9daf017415b4e3f810235fa6bcc63b0c7a2cfc6bc85850c7618f44f7841b1c7e0cf41928ae905463c2454281391d832ba4a0d89ee9c7f18ec31e8e3f15d20a8c7b64e3f858e457c9f08c55024a2fc42a1942b18a135ee1ef83ec9af318ec31e8b3f1af246d47609449058e0cd4171833b047e18ec31e91b513de2ba41518359209e38fc76b81491af53b0631e863b1af246d459f94491d8150c67288d8f02963c8a760d1b51d81506e5f8848f28613b0620d94390c7618f44f78ae905460d649cb8ec11c7e052c6bd4f0986be068c7604e3d8a9a4b2a6bccd790c7618f459f944715d20a8c4f794491c7a0b8c25584b7283538f62558f789af318f431d944715d227bc59f82a308360c94a1c8385030e4e5ca248d791e12052c71e544b8a961d2aa24c215056d511e2c29437067a1544a22c237256a0982a21c39b07cd50662e480d7283151062478f9c9e37377c742817b1e6d37de6fb8f1b1cfa05ec6ec4df79bee3a6c0b48db6a87f3b0c78d81711cf950f6789943b895e3e42a1cc119256d50de11b82c7067a0ce2722ce451f3a052c2578f14a36b0cf48da543587c6122aa19c37704720cdaa18c081209e35f2a17ce411db205246be524b86ee492aa16c4bd03ce4eeaa15c1c103b24bce62a85c507564bcca14c4012849505ea0b82d6a84f3b8c78c81471b0d50961f08488a8474dec044406ba6ce01ac13152f3a5e61342714c9ef28062a140d18e288e7b1cf436492a2a7334e6419c542183a2009aa0fc3af03b5) (ReplayFast.packedGroup 6 0x553e03b8142a0070ffc801533d857a088c0e3831d267a0b621f7c0810756151437b83eeaa9b0a8488a52a786d6158c11492a6aa97049c1b6932d210540e621390390905517ea2f848aaa9314142c355478aca0f7c3a6549f87c6527aaa1c0d72a8555162a8825eaa871e0c3858426a19b3ffc81990ccaa8315441305475897a51d28e3d09b0c8e471ca08553f8f0e47c2a9ed07b224154ee9c28460aa73172c26a553786c6128c90755358ac253ea7b8cf711f353916a108e44a3fb087c15191fcaa673ffc35455318102362a806c56107be4032a97d0ab23b103e608780f8aa5b0bfc0758462aa5745743105529a7a6126c8ae5527a91e1e0a13dc2a304f5549632390eca787159c9e1474f897a157c0f3874e8c2f153c30b55238ad2536a84cd0990f1954862499174a78714149e184d2aa3f153c308547b86aa51eaa8ec3b52a3739947f884231fc554668189510aa2f0dd4a8acfa30c0e3e72a89c3b703ce1392a88c4972241543e78181451cc9482684d9208a9c710042f485bb28164eec3b681e329c6177a2cac5e90b2954361b993d6a9e70ffca7954e58b761004a72541986a2049ca0c54f3a9e653762f6901b29b9542e24991aeaa13124c8dd873ea9a7158c8414e39a9a638c271bce390c0e38daa83d031208925fe1ab85e9057a4aa44bf95058db254122cad2a90b2a1d8486c95058f224332954c51f2551540e24d93d3025240c490f5501833a0664038809ca9ff158c1b094fda4e2420a85cc56b217153ee2a4906ca7ab15ac9ea54f984120adaa7bc46b1c9153d62f88571217153ce3b6946aa9e3035ca77cfb7265e3992a76c1a302523b42a75cf391cca052c6d354e992fe1e0aa73c72322415396097831ea9c713dc87f54e18346049c768531183460d6c98854cfa99e0ceaa34c3ff08d651a2a6fc32b0a795376a65875ea9b7176423254d98dbe487aa6bd1790bf553560989428a8d316ec06b84270e1e1dd42f05337825e10042dd82bd266e51a2a69c3871c8145568aa80eea9630cfca58431f8bda0d44160831ea38b471437340c780ee031a92ed1e124b947168e285e0a9a31ac439654c3a9722b3aa60c5e125da1daaa5fc37722c552f62b684eea447155c9a692228dd31ba407754b98bb25132a59c5cb0aa6136a802c22306aa4012a10c039006e136a722d4211c8952c61bb93f6a89b15c41bd86348d6b0ffca2640d9828a03622f1c5e30b821ad4a5885fb28ba1ad42f185c10bf61df4819911aa963178c2e086b5080240eaa51c4bd0aba0f8c3a5545d86a2528a813d02709a9400e23590032966109290dc5fb0d921e228ecc35923b14326a5c93c514f13c262b5838499cf087c1518f0899c74dec82746b58bc618ec2e085e70bea106c86486b50612123c7c88ce30bf60d243c186c529621004673922f16a5339e3be8723061210043c6942902ee04941ac8ce6a41711c4239826499cf1df43c18ce319ce48bc15c8a2d28062bba35ad0c9069e178c31d85c10bea17ec3be87230d6a2e2c5f494bd236a08e4a62812527ca2f3a35ac5e30b8218ec2fd87870d1a1e0c3a487850d5e1bdc20d85f5091e43241a785470d6a2edc4f194b9058e46d41ac8add166617840409403024a054c0a88423070e0fb42918f088d6b178c2a385c10bf61df439187830e921c2c3c286f70c761004a14921b1352177c27b920b0d6a492290dc5e30b8217ec3be8723285204942a387850d5e1bdc1a7863b0bea0b1c8da94c5066a0874297823f0472413ca6094bf2986020415190192492361c0e083a307560b9426d8b38a4170e8c1d58bbd0a9a482a864c5e30c7617042fa841b24360c2424794411f2217ec1a483250f061df43c48ee30e921c8c326838d28ba278c3ed90c9137151760a2945ca9174e14269521b8bc618ec2e085fb0f0a1df43c486f70e46193490d8bb7171626a41f094290a8e522a90dc5c10bf61e24326877d0e460b1c90d8be913724f141c58a4d179e4f9409294372806516e55a82a31619486e16385c10bf61df4391878521ee106c2fa848f0a8e486ca2d85c10bf61e2432694d113c62b749e2838b14f20a8ca018b32a9a3151c2e085fb0f1219343be87230f061d2438587850dee10041f0942929064324a45d47d071943262ef838d071617841ed948b0156081423990c8a8b704949cb942913c62b740408d8f064a365290dc41b0aa208dca1b833d00d6516c09281c12852486a81dc5e706a20b0481d54cf846e0d32a66c1270dcd532e28f8591062d5326098812713c5531e2578fcca96352c44f154c586760cdc163834ca987178c2e085f90f0a1abc10e8f09297953061ac8a90a97f0d644b854bd86b22c32a5dc359166552e61ad8a789ad705246b554b787564e8aa5ac0d71109486e90d8c4aa96713dc1d184d2a96349745ba54af870a46d2a56c23906ea0cdaa55c2c7280543260d587df219152a68699158a94f0f7c3a554a582da381aa51c7890c9a1df481987830e921b3c2e082c1045e526c2ef910b0dce0bfc17e946b0bc20e341c5812b020e03bc0ff81a929430ab435e8678a93f15943a5549da0661c8c200812f28dd526e3be90430f1219342e093c5045d410e819872320855266024804b09e94ac629d825e845f1e24326877d20661e0c3a486cf05821b9c868946b071a178417f822f08e60564958549786b6)) (q (ReplayFast.packedGroup 6 0x19343c7901b0e92442c17e80b5000620f456592a707164fbc1c685bb03fa02ac2ef85e107b61afa001c0b525c2000c2dc85bb1855000e3c887490d9e0da416082fd03c602d49708cfd0f2e19341c6838b015607f417f878f2036479c05993ef255219cc8ae82d1060a1e4c87b85ed0bbe17843b084f707b6111c001841d10f933f64f389cf0b7245aca3585df13d6276427b8d78816b1e3c80d910b016a55f44b540b58f221b3c1b482c105fa078c3c7901b016a4b8433989e70b721d242ef84f7058217b44f384bb22d61d8467e840713b102d605a85b918924b868ae80db0f2e19343c7901b06d241dc970838a816b1e44367836905820bf40f1915d08360bfc3a485ed0bbe178427b83db23fe312425d916b0ec202d4223932926462762994c44319fa4c8ea0c8b64a2bb1e5c326878f20361e4436780db06d21864160831306124e9c17f82fd03c641dc8f38f8d07164fbc1c6821d06fe0a840ac856b017e0a6496e8d7e8cf7177c17f82fd03fe19ea1ccc399076144be2e89322a1e315442b59328a05f15ac2c3500786123ee267ecd7913d52fe62828c1696cf1db49f5876a96cb041c8784305808200fc182467b8f221d242f0878f20361b148e892a705aa165416b81cb088e19ec3aa49778a8e529a414c46909711ba62de85de83cb0bf417f85e103ca041c374469b8e92541233ac12527f919068ae8622877b55ec24b95068773011c079805e872b13dc11ac5b90a86133a116c5572451072e0d981ca83d3128461c40db86d20b04a8286cf0d7a07a406d897715d61e3c80d91e7045a4bd41b487970c9a0b04a8286cf254e4fbc17e838b071a02ac34d422d81b607a435e8369058254143678aeb0f1e406c83b822d0a46146c8f381250f2e19343c9870116ca4a9c189834b025a04bc093812b16624fbc17f82fd07160e340f181fd035208d40d080eb14ee2424486890f1216065c04680970772110c414933901be19d401383950c810ee66068909121a1c7461c83fb077a0ee48034aeb86d20b0484190db214e158438e8aeb182d2d9606d8313069125de1b482c12a0a1b3c35e81e901b6088c9d3897721b2156c2b08797182e436c38e8aeb881e11dca96491d81d60bfa34dc69b03552396119856b05620a5a470d0d90f2e1b7432584070926188c28c848a90e702042a5902e90df118c2ed9068905b15ac14c4829881e11dc23084630b2e176c834843c8d4711dc25c41e981b6247416092a70d7a238447283692a0a1d0c36793f305fe0bf4371838b071a07f408280ab10520ab435f86bb0d462fec2b08977045a07a41dd84fb0ea520a606d891d0d7a088c4bb856117f5194632880dc8d7b16dcabb46a585c6509a34dc1fd0d361af41564673825e479a06dc29d0ce6036c2de891d06d21a942b090830f1e406c8f38829068625840978ac690530da448e80db0b7a19cc352856121061e5c32685b90582541436792a70bde0c24439886f15d655fc5b2838b071a4fbc31e934d27aa0ac417e80ab2a92451c0fe86bf16ce0eec7d646a5956e0d0c5aa4673923a036c2dc92e90542088c4bb85610ab6156414e867317f214145fb46738a9e103631e8586800711d432b87190006103206dc29d01b50dce99c80ab2941072e352869f03d245ac0e540db81b60da41608373123a20a411189770a3215845e28673137520a61b482c12a0a1d2436792a7123a44bc1a18961105220b49f985e10bbe0bfc17e86e307b607fc083838b19fa0e32897c54f123a0c2454a863d225d19ce9d386db0dee422206dc36905821654a8287490d9e1b14953891d0bbe0b5c16a85e105fe0bf40ff80af02060f6c22381b308ea036c38f87190d4a19cc0f480ef0ab6552aabfcb552afe2a52919c3e10a9648caac0c12f284924761b482c1062616ecac093f30b2a54144bf87330dc61dac367838d071617842ef82ff020a02ac238841d09ee0d2c43ec2c106d2541436782ff007e0bf40fe8373254e55dc12086bf005e21f426891ff1239560e2dd85e1083e3edc1718e64ab0356041a1854f0b760da4160863d27e6165495386e30ed610041c585df054213dc2c385590ad625dc1118a88ab030c242a785bb0c7a5604897c3690c320c4c9f98fa30ed60dfc2ef856b056244baac0c313068955fe111856112ed55f61b491e7274e04bc56d557b8ac2125c31155798ac21274311556d8ac655b2abbc2c12a1b0da4a86557584660a62ab9c52d0a66161a8d5d1ab0db955c62ed856f09e155be23e84b8aadb158458c44f38ace13ca970c21d05424b82a96c5db2a59400e2dd9002a2b7559424a915b0e2955ae11b82b69c8b15342e98e449f4b11ac7d2556988024a7aab3c1291e0514462b78510a0ff41fc895556588d647a624a91e8aac7030c07f55618aa2161a86ac5ff21a955262b39548a53f4a7c287851720d94bce27b81e325e53afe2b685d71d7d557e36282d489eb0f1c27a46b58b761ad2aaec7232821556e10a9062a5c70b1c17a80bb25c547be25d91ef2255522e2a685052915498e9318782aab3088c4bb53b384224ecc998555783ce1b6436782fca917522c27953c38a9e172c9e15555a1da41fc8465553a5ba097aaa8d01b0c8e489c18b55498a9a5522a25c5ed04460f7ca2541f5841a07d294fc5e70ebe1d843c78783253d40c639f90311ab148662e7833f2431) (ReplayFast.packedGroup 6 0x3e5a05ac55701691b0e324829d16d1192618483050b76471493686c316920d0432484f70bbe1dcc87b8997153a106c5a98081202e2ddc2a985cb1912413c00f801d283d32266c486071b0d1926361926d238a0c145a483090c923eec3038fb48c93265c1a08c89194619242e5855309a64c7420d8cf516f24e142f18f5d09be3eb267ad31d0ace522a324ca9d16ee19245a94ca39e8a181c7a14c89838242045bb84cb0836178c3bbc3b51f551b0e93691c50b760c2418282bb0d8613dc64483410eee496c951896d0382071c84089e88eef0aec2dd86c10d921ddc2f085e319ea33c4353841f24623eda644c2bb0b7626a492d86c10bc633d467894550d4d1b0e2dd85df0eda1b0c95181c10576496c18289a9068225b439c89e90aa6172c26a850513da514c4f14c69883617ac2008c890d4e4d240739345194632c400d8147011231a2936c5e308360c24928c48f1f6d322620085eb01ae496c64491e0a46316ec20d8cf519e239342f092ed01ce1074011936d1f55471618485e31f2d40d68279397047e0ce27b6c38520c91f7e80f81c72abe1e0a3edc49521b91796040854d0ba6141426984d50746070481a44e1880e1244822431f87ae4eaa182c35100060c4c2708309063e0d247c6837f060a16f42db8b7a860b000c2f28305238a31422f2c26706a2000c16087db13de48c48c6915d24460ac436686e50eda3db417f82fd071a177c05581fd055a0f6c9dc86ba863f0a7418f44e1863e000c2ea829d0fbe1384936800324620c1462844e180060d4416080db24a2162c2dc85b718aa27bc49d8ae90a9a5064339812f04464ba415486db0db21b7481982ab0d5e1d1436787490c961b8c17f838d020a4b8427b85050bca315c991800107a651dc270532388961134245851909c14b8626a81c120322fc2928c003238a48c64b6922313dd1f7e001831f053a1f7c9188c510b6e0c16a0c83510582036c8c6915d0d9a1b943b6830505fe0bf41c6838b0bbe04140fe81a907b6494400047df8482000c1a882c10fb61f7c4f785b7231a457436686e50eda0bfc17e838d0716177c08281fd015613dc1ed86bf23fe4f744f4526d8b6e3142918c351000619cc09791c50dba162c2db864b284a2fc28e2d41906a20b0406d85ed0ce604bc36c86dd2066471436787490c961b8c18282ff05fa177c1c6810507b607fc0d48001080e112ca2f400196ca000432b431f81b6000c4e8926d186648c45b4928f184e4b840978407063d4b86a0c83510582036c339812f0db2471436286cf0e920afc17f812b0dd149b600180db11d6239c1a882c10b6e45748c686cd0dca1db417f82fd071a0e2c2ef810503fa06a41ed865724a3111c81d524f825e309a918c00301b627449148acd22161b6c37b8bdb10e62ff2914c63d0459489e24890dca04f1534aa48505204d488ea54910aa407101c81d51bd8dee4eaa8c6c5b70bc21db48aed01b0c8e489c8685127856a4eca85cc5f321714356052920281e3015407850cf8b8a494282cc5d90c6140be2f79222a02f171480b4ffd8a8a48c26d2c341219d33f62de91bc996b170c9d04aeb89ee13e42778c56922b369479b49118582555c88d48f18b2e4c92476c5d727851c4e2eb94bc8a3f1c9c396876121b2147c18e467b8bb219ea34cc54921a919ee31690590c6110160de81f688071c2c3a49002872b154ca1043158102364a117c50509ad04b6895871327b1036e34c82c106a20e5409680030bc64bec06d841b1872123c33d40db8d320b041a88395025a18dc2a7856925f646a44e980db11e223b461b8315224e47da0f2c0af24d904b6575869905820d441ca85bb0006314448a8911207617ecaa8883d080a100ca4d822f28ba1b343b6812d03c92bae2a786990006178c2dd8aeb054232d41519471166613dc8174cb58a9e17bc34c80030bc60d442f683130a2e2b74168943d269a0c241c68cf11f46523c1bf86d913c615ac8f3814728463622575c6990006178c9748cb50a2d2b2e11483168d331004a7283510b760b041ca94dd0d9a1b9417f838d071602ac34c831e907b46342fd467b86a216ec160903b2aa23edc7e7876d2b060c2230bc96d045a265a28bcadd045a2dd21cac5bb29e5036e59389d3258a506453440038006036c2a7863d0c22173c1b9c3091f2d04ae1ed8b6480071af409583690006420c2b08517214e436c1608c0d0e3a305c2ed94e282571af40018369210615845fd86bd00060da41608aeb0d9e541205bc1c10729000e1b482c10f221e3c36787492036000c41e910b05fe0bf407581e3016e106c2dd897f28d6177c2f084f708d204ac4ad89630c2e173c2a9953b09a504ae3c886cf06d20b0417e8749016e16ec2ef81ff28d60bfc3c7901b22161e5c3269419254e479c1c5838d02560dca30bc5bb0bbe13dca35896712c612ec27c8d792816277a05bc78f2036442c41e800306d202dc24689610ce62b1a05bc00301b6185c3c7901b221620f400185b50b9a173c05b867b152902de3c886cf06d20b0417e82ff0f1e406c885883d00060c143cb864d0e921b142da85cd0b9e177c2f08a9507b607fc08380b690fb153c31e8614907b000c2ab915d0c7a48a233dc7910e921b3c1b482c10cf502de927838b071a165416b80b701564d8205ac48d1ff9000e35e82c106d21e4436783050f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x2eee1ae862097673de46fd826f1ec1148ea22813e8487148c1214ba186da0c6a5cfc35d214e1d9a5cac551286e417c09283dd28212cde114949e81fb3b5c07e4b218c7642fa214c401075610a257dd4d9229d28ee325921e934b17a4160903720ed18be9908fe6854b28ec2e985d50b6a165c152862f16420d644d28c2d15f62e7c160915d12221b343b68c2905fa4bcc2ef4afb8ba60a942ea85b5147618bc5908b1515f62b2258ad52f22b12bee2ea82a50ba626946168a3b0b6a46d41bc8a612622272a4d2c5d5054a174c3178afb164118be2ea85d3054a30842e982a50baa18bc53089a5185a126c8cf87970c9a525c4e549a58b3e17542e982a50c5e29844d28597166e1df4819921d0dce2e7a4d2c1250262492c5cf462f854a28ec2e985d50b2e18bca268c2c8c5f000c5cf8f0b067a2b242a4909f17ed0a9659b877d1ffe18bc1528a3b0ba626948588b14934b269459b4b158c3e2c52317c62f166d248e28c87788c5f174c51d82a50c5e1df47ff87230b3e248c4d290b10936295457ed403024a0d74a08851921052696152877d1ffe269450bc5610ef126962e98c08924746bc30e8561181118be1528a3b0ba62ecc8588922854b18bc15289278bc646a2491c0db17610a962e989a5142e0d3c49189270c5e137451d85b515fa0dd459c85fb0f061e243a4864d0bbe17841c5847108e60a9c152919295fb28ec2e985b515f9285e51d85d30b6a285c57eca7f262227a250bc5d3134a28ec2e985b50b3e46d457191590efa1c8c50b9403024a312ca148bea942f2b8c8ac87850d5e27a45718b3919ce2faa317c62f142e2bee51d85b529fd1e2e3c5922a942f2e542e9862f18a628ec2da85fb0f0a1d1450b846908d630fc2af859d0b2e544c22f4a178b6a535c51d47158bc6165c85f462f8ba61c543178b390bc6174c2cb8a3b0b6a036c57d8afd142e4c444b849e5a156525a317c9e50e2a174c2e785d50b3e18bc4d2916305ca178c928462f8e2a165c2b885e30c5d27962da85d314761c544f287150ba626942b88597134a2e162f1862c93cb0d3c1bb837514fe4c3c4f4471597422e141a78a3b0ba616d44f28bc118221c54915877d1ffe52745dd4bc181b6268a4f2c34f1476174c1ba8bc113ca429c3c786470c0226ca5e0c5b51782304693890a6978329ec0d18bbfa7da0e325c2cba11476174c2da835d170a17ec3be8fff1777429c6234b8581b628ec8d7849b0ba616d45c28a7b147217dc8da854914012e1651d91af092e174c2da859f1776429c2fb878f0a8e471c092940317092eee2e98c109767036c5c94bab891e2eea5d0ca3b0ba62cd41ae855b0b6a53f259bca3b0b6a17ea51dc5d30b9e17546158a3b0b9e174c2ea8c2b13ce2e8462a8b372a06312259bc5d30b9e2e8462a85d51856167c53e8bab166e500c0928c491766192c3ca875b18252eee0408d8697674f946094bab8ba6173c5d08c550c3e1e443a485d5185616d45d5919918792eae2e985cf1742315430f87910e9229f42da859d0b2e17843b1846915c2118c8da8191286d2e862e785d30baa30ac5cac5970c32178c85f4afd86f218c251dc0db1775269606d8bbc8487090c1f6476795fa28ec38a8bbf172a18f45d989a5027e2ee238ad08917562bf451d936117662f045d0908917561d9c38a8bc117422bf4ab28a3aa113422457e93a114754ece1b193a7a0021882991c5d1110d2f069918afd14760a7431d8bbf17824e865d993d30f1e426c9f189a4a6db04fc781532395fa28ec5d989a5027e04a49918f04972b2bf451d8b9509322eca9b0c49517654c8e24c8b94977304a47824b879c16058475e4afda646154c14e8ba08eeb0f84a004553970e2bf45d583ff264611ac2dd8775176610941d58bb90aa6172c801876d213613845ca47758e1e1dd42dd8afd23322eaa994c54b01021dea991d323177d4bfe203849125fd4c8e5ca85b715fa2eac5c3922717654a8620392a0a62f0f8c2b0940095fb2e549898bc117662bf45df90a1170d2bf614e8afca5db153c3074afd95fa2e549898bc117422e1c9188bb2a5d31e3c970c64724a549b615d85c90ebd48c624b9098a38b3ffc30f50819ffe1de257ed08115fa158c844d31317814206a5c8bc10ac22e5282dc36313513eee12a9396910f16f436287492546507437446c387c2152c84444358d862dec2db8b53086a0c145a483090956221a7dac3db0a8e17e43c4864d0efa1c8c3c286f7071a0e2c0d381a9040a195c203947d0911221e5bd89970a8e17e43c4864d0f0a1bdc4438f91069a3ed41ac8aef05623dcc1c384b71e313ed67c8838d1f3a0c94a3e8ee299eb045c82d488787c22dd23b9c1711d3110d63618b530c920c145a48309086a36243b98a9d0102265a3b9cb5316f6151c2db82370bfa3e5c3c1877d0f121d24391864d132e177c2f083db0ee63b9c0a481471c9a3c741c69317069e220e167833a8ee72d4c4cb8125064a3e8c1ad8a2d16ea5094203840b16ca3a7439081831c9a052c78e44358d862dec1828b490c920c243b98f9700f62d4c2a385b7110e220c5b4825504b2095c2fe899725ba3ddc7a287830f0e37e405282010e921a347db85df0bc20f6c21a8e4d0ca23b9c0a8832519130e1c7d1443589ee3d1421a843309aa3eac2658b768ca3042c05886508cdf19bc06e4773869a) (ReplayFast.packedGroup 6 0x1bd627c8bef18621a861d58601237a1e12288c2a509f209f462786a1011e08c413e8511181d1a8613e85d5184d1a7e24c8487025227422e9c27d0baa23a42cb84f721fe08242b3949900be14062ce859708f203cc23141c987c607241fbc30517490726a1b9403159a404459241b181b62f0a047c27d0b9e175461985e3011d040614294f8811f0a9413e85cf17e2150c60c85d30baa165c350932109ee13e462b8c330976023ca5b86f3020206c459f821f2a8d06c615285d504fa173c6198bf10a863064a5b86f50e921c2c1d5859721fe24e449e85b50b3a07ac02f81b1084a51ac7d58469188a044c23141b18baa09f42e78c3308023142080c3ab1a11023e13e85cf054a2fc460c85d51866150c2cb84f709f2315c87f8567127224f4574855121e2161c104805f296e04042e7827d167e15941ef8597054a13dc27c8c5721fe1a841db85d5186624dc49d850109fe0b4437a86f30e6e1bf486783f7011e194c34f81c9036207ba350c4f918ae159c575456f830a4532288c2a50487150489587850dee52da118c27d048617545ed823105d7036c5c5424384620a942ea851104860bac5bf8a4325920dec9ee8b0285d746a413e85e2848708c412182eb01b62e0a175c2430a2208c4152912b0efa1c8ca4a904316f9090e2ea8bd30baa08c45bf81310ade1df439182430baa0baa2b7c2a52256144611885cf0baa2f6406d8b88846309f42e785d50b2e08c45f88bd90ada2e12118c51104fa08c452685b5262226e2118c23104fa14442ea8bdb054a16d42cd8375161a44ac58a877d0ace2ad43918b9517d108c613e8511179e09f428885d517b60a945f483e30ade1264526912b04621df4092955c8adf09f42ea8bdb054a15042da953c8a23144413e87148a2317545e9856d054a17542da859b25920de41bb8a4316062c548958aab0efa154482f94370e460f74092848705d712645e24243890e0f8c5e242318b3e0a9413e91b5156a44ac3c286af0a82173c2ea940306760cd4586821d05d6123c4dc82a30bc639947818149049506d6088846280cb1bdc87b854109760eac1ef8977202e433c1f681b50486140403281c90d3a08c2172c4f90ea509f628888bf0ac6186413e83850d420b94251849b0b9e16d460684f1236a15ba288c6a105ca128c24d85cf0a22303245fc6a105ca128c24d8b128a230a942a082e50d42126c1b188bf094616d428888c30a322f241d5860120821e12461d0830f1e191c30094fb155d15be55d837129f514461728511067a1a84251849b117e0a946098bc88a231a8417284a3093613c60018b9085cb09f415285cf0b6a0b9453b835d0a8241b413e84f088e711ac23944f18ac2294a172c27d0d420a942e7849705ca158c1b7903714b10b96350849704fa173c52c835d054a16d400188bf0d42124c24b827d0c32174c2e785d50b3e150489590370bee2d9c3be85190bbe1784391941109ee11a40928a0f14a228c452b851124fa4c8417282eb091e3e9a239c3ab0c0246448e1427d8006173c2ea859f04fa11cc2788bb516623c2ca0182e5067a2b6c4f08be7272e2eaa2a9c35d26b6177a278c27d08e613c435084970b9e17544618b1889e31a8424b85cf172d11ce13e88bf054a167c47c912b0efa1c8c7ff855315fa055c58382a50ade140427f84f7117e16d4200912b0f061c2ca4187890c9a1df439187490d9e17a48f786a1092616742cb835d0bc20b1481b846908e614642ac941109e204940f19437060603ac01f80ef08c619e454390c705560e2a583c2a50ade13e43508497162d15be152912b188e1e0a2a9c6a1092e2bcc15288bf22561e0c3a48c3d09f2154c2cb856f054a44ac3c185b50e921b3c3508493092e167427b84f106ba17840f18469060603ac2318b8e91f316d447c85fb0efa3ffc1ae90830ac22e4247ed0f30c0123e6152854104fa22fc47c83ab0c021df47ff87850dee0d74841851907d123e62e785d5160e230e785837506ba230a1c8c35d2a6909f61528bfb18561a842498497117e10042b181570bd20a9425d85cf0b6a16742cb861f06c21e4c3c887970d6e1d1436787490ec219342ef85e127b20b1427b84ff0a0211a42398fe708c623e447e8c4121fe078c18180ef0cf2431c1538391014609f27f3c0eb0606078c87f8c16985722fc2da861f0f221d248cc861f0f221d2436787930e8a0d8415285cf0b6a177c2f093d909ee11a46154fb58ac640da5fdd07f0c3d230e1729440917f0a945fd85410baa16d41ae8fe7178a22fc4618bf507c22d9c4dd85df1f6a17825fdc6a10b9e17545fd8497184941de2b1836120d940de83f90829fcf15848364f61849a02a41244ed786ba0e2a623c749187b16d42ef4c2f80062ed25e0c72323391a865e086a1054a173c2ea85b50b2e0d7431087910f1e1b3c3a4909b0bbe45ac27b8c2f21fe078c17e859317b2411c61246a197820a942e785b50b3a165c1ae930b0c4211a423587910d9e1d242ef916b09ee30aca958bed0d422f8a615c59d0b2e313461c86a18d4243fa277c003172d09fe2b38d7909de078c13f4c298ac2158c5794c138756150c2a8859b0b324f54158823307ba4af413081c100f64bbc8674c118aa250dc2cc859b0ace01dc19e82a50b6a165c9f091b103820f1c8d384ce97830a942da854106ba483a13fc3b704fd)) (q (ReplayFast.packedGroup 6 0x13140fb8933126a090419e898315de0aec6708cd3198a0e1419281fd194a322c64a8cd91966063463e80a521aa19a41564cd9828a222a645c18b0e4232cc0a28c8a999f0c145de4cc9926a33ca663c933126a4d02629c4c1098a08340f94933926a3372240c2670902219e1bf893519c1120649a85370b5e12fc260848110ce0ce466781e718a627b4499934d04aa50dc62b8b790b7e150415d8ca518d60524445493390ce12042d785370672094c66781e7098212fc629893515ce24cc5bc833f098212fc0f38c5318ae16fc58a8ae69267071c65f48678982131413381f710ce33241928cc690cf099c49a84c110ce079c4998cd88903099c49a84c1199e219c0f3893309023366a00838519c1120649a8cd3098212fc0f38c53126a09c413482a315ce4d3462b85e7194a33b42408c4e999f1304262826703ee24d4662448189021caa0d8c1b11865330e2af836527f524d69f08934986330c46934935998624d42d6859b199e178c66584ab086d333e6618935253214c42d685290b36161c9ab8119087a3244665c4bf09824c2c6164cc3a5320484298852926ae12c42c34c31999e137c6884935a532349c2588c311269323ea00940298634a6467d92990416332c10a8cd90422330c6828d171a4e14c429b84c11a324594a048c8f08462b34618824525722c928b2c5ad0b3610f421b82e30c0e0d3268cc529253208541088d171a4e34142d685370b36097c68c843d2676459268cd2991a3250246474d19a69a346249ad359253224d468b8d271a0a16b42cd8c8f087a34662118d19186524d694c8d270b5e12fc262859b269a077499f929690cf24d40f38866a8130b8c9975401826e04e484753fd85320e12618c1e71861286e1ad8a1aa10f14dc2d784c50986219443383511602421c19d42eb85d62f6a643cc87190b052c0a38c84a7df14c42948587253233ca9adc4bf09824d6c57153eb897e131493953e58c8e44aa9f0c4bf09860ec28b9c4bf09822b8c9d28ae69a3312fc26085e3185a4e946184c919a323242656c545167e32b459e4cafa212210a656d1730bf9327e6308caf048a32b2643cc9f190d4f7602d82b6a7af178c61953c199a632fc1228c6aa7770e8c21e518387c6460a9dcc5310a524e8625b8586a61f14a429885870b5a12fc261859b0bc64c3a9b1c111035d4d8627b85290a62161c2d684bf0982130c2cd84ab0962178c1d8843726154d6e27c8ae6a61f12ac258918518594c2e27c8c30a5e7444489552ef98aa071c57452bd8216195a95ccc7700d20a6293bcc1f17fa12446134253897e13141299273841e0772660ccc10996340a938c0c126c5498ea5a87dca4bb27a427c89eca38b14bc29a8586a347468c3c74fed8b6e53fa71cc0d71c713f5e2118fd68d571aac359489d9f1222747ed48a7a99e0cd244ec3871e7122663a28702912347143b5488ba4c617e224fc49f00aa222c14e847c911711dc44a8891113a4c4c4538849aa321d6a24fc8a31092229c31d849e9093222c44890a11139127e0258891009215b485692fb0ece22641df8fed1ed2127c0f387eb06f621222b6c56d0bae526292dc3e328010236871808d07f1415601b905488b74ae422d80230791440e1ae9102a4a31524925c36124ee534a233c0470096119a922c35d214d489615d929ea437170c90d925aa41f0224045855126f547be0f38b370e82406c88d51ab810246ac37550efa1de2cda8e8c35725cd471e06b948ca3870aec2e493baa03b158c80e51bb86123e8a8dcc5eb0802172492e51af8b92496a8d6c1252061469e32391f0a347426c583519d813245848f94e0182b638028ccc4072869464e3629504a3231414a9c50b389ee42ca470c3570926101c097848b11c251b28c1c499090d1cae25d85410e5644aa863c4c1097e142a844c547292141fe2df93d6a03b41b4841858d203941f61aa91d0a023150c8dc465b8976150c1ef865a9fcf192c3ca90da9ef7023c95d81ef04160bba6f8c21303b934263c786470e692e161f08b84988f46b480f4c3d8a9a4c6485c91630736167c0ed4c2b811e0bd4178821123a5304e6f881611d29304618495149757087c151874e972b1c8c7ff84870a32188a5c2c487248a3fe259bc55d20f92c5e203849323452c1e1f193c095fb039c9a2927295d7151c90348fda376121a47cc56306c2188a461c5930b16543245fc19900e206723a9c08f006e00d41794737811e016c01b803500b25022398c2071ef51c561ee84828dfb036c51b46f5971a13845cd46a18c8a1b9a34fc4f9216519161aa82c105fe05641c645d5880e04c424545cf8b26122a047c08f04fb165c590408f811e175413e85cf0c8a30ca152c567230508c62a89224811f1a7c047827d054a44ac3c2878321ee1d2480b823122d62fba34fc5cf04fa16d4152808f17e21cc480b46458b6a0a9404785d3a25614463c185018e92177a0e4c8fd202d023e13e85d50b6a0a9404785110dea08c435088e907c2165c2b384f7293243fc2a085e7097644ac3c2877d21ee1c8c3229227183e1a7c53385d30a02072437e8b25166e40445d28acd026e304237ec1eb00bd07262ea827d054a023c28886f504621a8432284bb0bce15041f0912b0f0a1df4391869f14ce167c0e44645854a175413e808f0a221bd411886a117f901fe31f807f0c89) (ReplayFast.packedGroup 6 0x370c0208e8d1d62327401d809d003e01cc03a84eb079500ee01e8dc300823a34758803b193a326c1458285051e0a449da8ea70a7a026c1ee84e9073a161c8a383c909da07b496483690f3e12c494543699d620e5c3cd8369078e0ccc4474397807a010c1fa87010f264092199c137059e500a143d3710795094e0b9936a84130d8c1aa8b0083e349ec04780bc834b17bc2f98348826b10ac21885b2816704d405989a703e2268c2e8899d133642c44d040b3834a267c09a808f130a16d42ce85970b9a172c059899d134608242f0916b0bbe11a43b384f708be118c99087211af24b447d34209897626843b685e9080249b20d2c1350bd2023c4c285b5034a269c2e685cb133a268c1ff846b097653020d2c13503e2268c2e881a5133907c604789850b6a165c9d2912b0ece1e0c36787490bbe13dc87f81b383c6440a0d2d50b134104d613e89a8816717344ce85cb134626641d589a10c0616742cb80b3094a069409a862f08bd06964ce89a313320eac27c8767235226a41da899b092e3f92059c5cd016504d62e6899d0b96268c2da899f07fe11ac87a89988167267427b85cb134612ec04789850b6a26844cc85eb0802256480b406184aa0d32027c81507463242026c4b7095a3482004c04f102a029c051833318ce31642c181f118ee31942618c71072e137c0048c5d009a317c059815900c20f1433e933880c3130c638845118e9013640a84c318e20e5c1048c5b18ea059422893890ea900260538c670666160c63b80a318b207c463284c318e2137c026804524e20022026c815097e130401b804d1235002663380a7001231b2026c4cb18c5002600480350eb2319c0538333014631640f88c650b0631dc2618c7109be205425f84c104a6318c265804d032a069453d404d98be168c29885370b5e12fc2608c6f067605743b38a7b012e18d44998b348013029c6338c5f0666028c62c81f118ca160c63b84c318e2137c2d185310a6e16bc2608c6d04a600241438c6f06761d9c31a8c308013319c0538333014631640f88c6518c606cc40a858318ee316c0588145098631c426f8397009a013c018801b00c231ac637815d0012190c378868307860f1409a849118e931ae0ca916d18d5319e19980a325ba161464044c38982130c1e54287832a0a1c04c433386664b746334c958162056c8334759808e1d62649c057218d319e05580a718cd323e001899e98fb08648314c7b80061ec2618c36903e5079608181e491ef30c447b4c53823e06ba49ac5410b7e17da499c36b03e5219e68788670892112c64b48679a16114464c4815a7c2340c2558d068eb302e48474209808a32b20f8c209050a07c2334c28726ed10d600d809a8667028c0558c7a83e70ccc62981f319d90cce21a834f0a6214dc334833314360a7c3ac89350b5e0d6c2c08815067649c464a82fb19891d66298853709030114024829e86670ccc2408cc7126a0d2466e43338cd210d41a790870902331c29b85af0666322c884834c8cd30d6421a4481886a0d642408435069e421c50d4481886a0d3c298853709821204825829705624faa240c935086a0d3c298853709020ac414b8c5319a5120649a85af0b360bcc1778cc7086a0d3c2988537090201240f9829b195a0cec1a54481926a16bc2cd82f305de331c21a834f0a6214dc14b829f008a12022c0c35b06a228fa240ccad0eb20d2a21accc90cd224cc1508cc7090224d425f886718fa33841c58375064a1b946528647126a094c65f85e3097e16041588cef26b6332c6478435203e4bba647c253126a16bc25f84c10b360bcc0708521035e32546598159150613e453f41f38982131410481f29917323c02485310a6e0dd48748c8e98fb0a8459c92f3167d219e240886718f30c145804867926619a466382b1069519a66638933126a14c42d685370b5e13142618669228631f46498c8b10ce31e41c08c9f0532064c04b819519e6329401380cb0bc60d2406f8ba5249e274264fc93518a633ba63cc9330cd2322c29b8531126a31f463c84bf098a10d419e8cef18a637c414c8069126a4f048b94c8f8b5e323a649c7531109322e27b8c8a98f3331c63e8b7b0cd224cc49a8cfb18f20c946704c79867a2ba44f789350a6214dc2d784bf098213142cd9403150a068c63c82f32096077414c805d00d206bc88f4c7985d2148463c80692736327a63cc5310a6e1304262829903e601740d78ca5192605b463c4cfb8a6e14c43349143198e31f45bd89350b5e166c499893919f60bcc294834b04be2f0c99389ef126a31440978ca499f714dc29891430b5a16bc26084c50986412c1748299052e0e0404b819503264a12676c93519a733bc645d361261d31f626084c50a6e14c43348cfb053207cc02e8933198e0b446768cd319160aec0d785370a6219a414c81e3198e24d425f8c7d19660bf40ad86cd150a4f9453f4cfb991633ec25f84c11a02497449a8cb3028e4b746354d0189ee4ee267dc2d1198e24cc1a682d1126a14dc2948cef266a554a676cc8b024a0b4466389330a6e16bc19d834899a70dd41a44cad806a131426180710176009a645c2d1198e24cc49a8ce1194a2bbe192834893075324a2c895690cf14c429b829718a63402334c4810cd2331c54884bf16721304656466990ce12046638b3f097e2ce42a085bf0982))) (q (q (ReplayFast.packedGroup 6 0xa3c3b1884e851f1524028843f109622cc2d7856308ee0a3c9ca441f90e210fc43b422f8a9a08ba20ec051108e25fc42243c589ee34f469b422f806e00e4117430d83ce440a17cc55110410a1614282f910ea0aec90d87c685f30d742e080512ad20aeca7f8844850b1704028828509da53fc42342858b8255da07bc7b301ae21aa039c83f03da20d2032c54b2195014607b828500e616dc032805105f2000c44984ed09d221c217cc05100e603dc89587830e9217a403284bb052216dc2f0829f0ec20ae417c875310ea42c443642f980b2016c187429f80b200d401c805b083e10741878e468523549c80f41c991ba036c44f405181ee01cc03285b722b21e2432687830e921b3c2a4826700520d742ef85e11dae17dc1c683db021a0814155850305861b8401f805080cb442407b80730b6e00dc01c8065039220d426b84f70a0a154c41d41c980e6150425d910905f203dc2db85e901b6207c276881d057653a42fc4065a2120be407b80730bd2099c2a6829f1042180423981c90f0a1e0c41784f709f21b3c41d95710522078c06d85612206019217cc285221220aa14fd109106901ce18682f9053e0f140398820878b0be41e29109103d0f1600180f687870cfc1a18003103d0be607b83c3050a238c12082f9114225fc301887e85f30f0c17c84ed10fd0be61e1828511c6090402c805b05a20c441a685bb01ee17a401a803905f10f0e18683c300b601641e282d10622071c01b8f41006e328a210c0d71c6d0f161e293e910d50f1607b886b067e000c44443c383da0c3445942f999b63e3c17c8e42861b0a7c18681ed00b2016c18783c5078613b443b8073106a1f3401a80330102035c69c43c5861a0eac02d8059061e00e431e8faa861b07b414280f700b200dc02d88dd0006224c2768871061a44244158369838e328c7a043479fce1e3217cc4210846530214fc28511c60f14276805b00b20c3414f803500723e9c2588fb6853f0a1447183c509da016c02c830d10fe00d47ab84ab1c990a1632284d9050a0da42e8829d123e071c04782f90fae020402c8033006e016c1868d70850b19f407b84d9011e16d417c86450a96090414e805900b60c441a385f90efa40cc377829f050a12ac7cb46ef9136474443a467d89b2023c2cf864504820a741a68239001a002c8b1936506710a7e07b92a1053d136626c85b70c8a1bbc8ac44d98cfa0a7417c80f7121623ec249840709b222847f395810fad136607b829d121619f447d849309b213b41ae887f0c424a0437446ef8a22136633e8645053a03dc26c88ef121616dc8ac877d1ffe423446744d9807200dc27b84d9053a03dc17c85e90dde124c20390df123e12ec2dc800306ba228431084ed0f2248bc43f46ef853a0be407b88fb2142231a33ec0350072103c23b843c8c8b0a7417c80f70c8a442441f90a110491916884883085f30be421f88b285f316e425d80f70b5e11a423b82f90efa442414e8821116e15142fc42f9915a03dc2f48fff0dde22c414784072186188417c86a68b5f00d401c8439091a22c445b8541213e22a2276c2c70e6d0da604785cd10fd0a7e00188968523442441240f786d203dc45d836901ee32bc02c805b09da24e414f8885061a0a42276c36901ee13b414f888489db0da407b843f124a16e465784e985761f7a21fc0370072174426d44318976439207bc43f0b5e1fcc276864501ee0a143fe880107c6124420387a10862122c39690d909d103de02c800d091a20043f6880f0b6e489c3fe80f7216d191602c800d0016004402d85d70bb220241e687fd061e0efc3d0813d100210c476f45af806a00e4962944d0b2e169429b85ae89b7153426d460386964fa22b8ce2f1ad20524765443f82ae01640d7843f0ae2055c27686028c6b05d40b68e868c5f37840b88db48c074fa4884834a887f123421f457182ae13b421f857110d216c4246887e8b630b041ad85b72aa220f436686e50c8915c60ab84ed087e003402c80f700b60c442de848d02ae00cc006800b02760d2478981a30f5e1f5c34c8e951afe4d0c76e443f80b60164187843f02ae003407b85af0ae218b401a8039087213b431c84b506923c4c7c981651d2910fe01a8039011e1d4c2d8843e89db13b490e85af806a00e42bcc5970b4a10fa29bc4a7087913b61bb8035007213b42cf85370b6210f229bc5a7094e4292276c239001a002c09e833a89d73b1c9328e8089d31b9c3f44431825e04a43f4442b9c6235ac76643c99e5e3ccc7184397825e4cf21b4c39707920da21facd3b1c5a051c70e43c9872e0f24006800b02850f261cb863b0792224c02c800d22264b1407d88d90ff203b44be88da87930164889847d258a036c02c800d01f600d401988970fd211ac0768e151a9e39cc0a487ae878b036c45043c381b607ee44f81ed1141072e0fd81ca872f0e5c1bb91010c6e442490e90b50b4e1cdc1a64073868201ca1cbc8e9072b0a7c324436991d2036c452429f8e6e0c1416388a4852300cc01b81ed124a1f740e380811ae10a3e456849311610a2e1d59014850b00d401c8477087107b62e5839480e708cc2ab935e80d30124022853b0a660a7a01dc0411d1a01cc01d854d20c23a2c0348d531d6215f42bc83991d223aec7568245099620da039c551007501a601d8551007a01a46e1403b807a) (ReplayFast.packedGroup 6 0xbd201bc10701dd00d60458da680671b7486c864b0f12122428985fc805319cc36f9424801f170483d9410801b446c869900a80170144006800b00662152005c00f00a2003442382c10052002c2a085bf231e10743d34029801e01440068351108d00361ac8037001e00e40068035103e472444f800b22561e2432687830e921b3c3be85bf09761e642f380290e6e0ae417f82fd0bbe1784353838b020e07f41ed8447053e0a9c32b4037801600341a985b70e6e0ae49e38aca806b0d64151800b0a9244442fe4033806e00e471e800c801f13b4006400b801a13b400588a100a2217c11480d912720034029891f21a21b642dc81ec801b002c006887f0b6e003c288800d001617ec43f400f801a13dc01a887701b22214028800f00b613e40e4887a801b002c06c805100b2016c188800d10ca24e407d84f7006a24a4147912b10861df42a8903324ae229401982a106b24bca17cc407091103ee00580d91272170c07d422f8b86174a07dc0d9001624e494685de806700cc01b9128806b00dc01c938e801b016c02c831105f2016c00684c701f6003401b80390c7643f2006c037007200349c785c30bce00d401b863b26263d146788e4d11e622cc169900b0f061d243b09009088a3ee2006c05b0c764c4c00680fb8a1600462eb8b20801b00d472680391f5601640068011087e08bc23e83cd1f62108c07d919711b10be60058051006e00e442f82f9123e153411784d7125a13dc88642f980b6016418882f883db1d24005916b125a39ec0f642f98c76002c028885f001e016c0f78f3d235224b2147c051006e090415181c727ba3cfa0fdc351122107b6028800f00b607260f7944e81ef171c910407383ce2cda005c1ed0bea036402c803500b618f400589290f9a0a7498988b311ba23cc23e846b01ee0204039822d10ee0c4406b8e4881ef07b446e8035006634fc06b8877260e0722005c00b00a2036443288530b720a74989884b109e2144992840108d6175c87a84f910b1002e31e80d900a2016401a805b00164f7414e822d062207ec45d88ab01ee4c4c23e94f7115907ee02d80590c7a014400593dd045a0c4414e80d9007207ec3ee87bb26260eac23e8fa50f8107ee31e805100164f749a6829d0a9e0364019803703f60a3c47488930ad20d04a1c905e851f016c02c822d062207b401c83ab051e4c942cb85d72482142c3b384f91f510a3e06c839483f7150c31e805100164f74116829d0b7212ec02c803500720d4c0fd88db07560a3c989887508fa23bc06b846b1cb10a3e06c888524c64eb20fdc22901b2466c18d88e90abe46a446f400b897618f4019803703f60a8c005854f053a183c047828f10561eec45588c12126097c2a1856511b60be410e831b8bd61492147c1fb0546153c31e800b0c1e023c2cb80d9051e4c9493142f981b2016445284d9262611f2147c0351cc9002e1478815091a12ec31e81ed0bde0364005801100b6153c1f382f909ee142c1278567117623a446b89130a7a150c80b856507be17ac10e865885f303642c38d450ad2210a147c48d0c7a07b402d828e849f18f48d441fb8c7a07b402d81fb091a093c147c54f051e15a42c391a90a150a3e06c88bb075623a2127c63d00723e120fdc63d00b2016c2a7860f011e0c447b940f781ee22aa06cc0d90ec60a3a06cc28f01b207ec210940683f70364127828f03f6153c02880730b724f7417c41fb907e501c2a882a126be4fa411b887f21f6228206cc24f03f620fc2a8828f049e00cc01b80d9114208dc210825e81b30a3c2b1824f006a00cc01b803906d608a495392ab255a534c2c682bd0ed61e3c43f901b23920c6c48f87d7024e0e2c1c685df054e051c06c83c483f70f0c206863d03f5136602d8059062200d401c8fa7112507ee1a0828f03f61086150836121ce534a0fdc54f051e158c019803704be351410e84f703f610843d593bf10e91086147841f857a4a9a0fdc28f049e07ec2dc88910bbd1036147805127ba093c03983c3103a171c2a782f98c3e1e443a485df22d613dc41d856708190a3e127805110be0be49f483431036093c028885f05f20cfc423955900a20a3a20ec12f10a50be60288845049e217c01a841d053a213c31e82f91ca510760288845049e217c02c805b083a206c999841f053a213a20fc05103da21540e38035006e108220ec051049e217c1a0841d109e093c028829d10bd0be606b87a6850b035c35a424f849e151c142805109d2107c17c843f20ee213a17cc4e905f2093c02884d9108a206c42a81c700a2206c2fa8033006e1e9c1a68d7289b30be426c44e985f213a4029c053001a002c008843f1c8913a6127805109b2206c42a87a706ba44ac3c286f7010216fc2a394fb0a320faa26cc4d90ec620d226cc3610ac6093c2a384e885f300d401b82f9011e136419e902a89b30be401c91c9049e151c02884d9108e227c2b1836109d316fc83644d980724724127854700a2359c26c907f10a90be6142841f05f2158c1ae824f0a8e41b220fc5bf0b86107a17cc35d050a0144427843f10aa44ac3be8fff21060a3e2b0884c849f0a14028828f09d20be4425886b10420d84455843f11661504028884b0ac600cc01b8757111208dc12f82a1049d13a61478051006e00e417c92cb10962fec45944d984524072147c28500a2)) (q (ReplayFast.packedGroup 6 0x169c1ac835d12e251344d4483b86a20b1c1ad89449073101c8b384e0906f172492341f1823a07c241ac407092a1212419c233097e155429e4831a3f6187a417c0bb24d520ae31b822c800f0284003482582160434715482187b6043432b471b821a1c6a40fcfe711c118d60ad8634903b071c8a09107219d206e249878c901f3ca472a81451de520267eb8e54900f03ac899815902c23742400c983147d0836024820d00bd1ff6203840115891fe69ba849b094626fa3f9c493092e26f23f6c4cb0cb103665b48acd01b22e92240c52f0a4e12023f4c031005e00ac6ba47dfa6fa4dfc0a147d19cee05846e9431b8446152c18d474785762d12360c28d228a14f21cbc0d7072d19664b3865915c21f4455286c10f562a6a360cad90e8e2b2416885c90576497c360830918d11f7604782c7067e4e623a3c659053a2b8232ccab10cb22b8c56c87d1154a1d1c2a387dd14020dd49258a8a8fbb1964571849b210a467a3ebc1a327651f4632c800315c51f3627b86e88f670b240ee478ba1523aa23a3c78b0cb22b8c3a3835d06120d347c6478b95b2259c3c5829d15911e2e3a38a9b05761964571835d19be46e23a3c9670e8e1964571835d106620dc3d58ae10f1616dc9f68ed7071a069c0558ad9162e2d9c2ef87b30bc11e2e32c8ae306ba1e2c2b08abc8e8f196457180031549196631d865889bb03b417f426784ce13740f391df013e37a232cc659154a46a456f90ad0e8e28041bd81fb15151d1ea0c89668cb32af48608a8b0cb21ac4500465986b246a456f81e725f62b4459b80ed0cb21d1a3e3cbc10e0d1f0639387bb8d8a497a3d9c3db0f5f081432b47ab8c7a4c1a3d3c49b06c6471c0948b950d091d7e1ad82bb0bd6101c076875f0d9a48fa19ac2cf026e0cd23d0c0bb027914062dc85008f3f4184220904a8d77084c10c82f28d730d74912469d97821df2331c2bd08611106282938681270b8c3904005814a1aec35c869d0cc6110400280928f3b0ebc1d885d10875020e05080828f370d749d34799893612123b8c37923b91d8610782ee8633164c18c475787c24c048764687825e51cc86c80330f121a1a206c54708191b866aa8da3089a367a36dc35721061e3c80d86470bf616343b846b186f242b2303c35d077914560d6805e86df0dbc370440d805600c4924414d920e1f44015802d081a1454289814d0ece04bc0a986850e4640cc244859306390536206814d0c0e20e20a6c6b1046e05344958341006200b41848e431f1e3e442198afc8d631034289850d029a24ac2f78031102a00ac016808f058e181c41c9437236a04941a781530d0a1c8c7ff848907fa101c2d9908311ea176449846078a9622d2206c40d0b1600ac01888b507c20fb437986fb0e461ac42449581024a1d9c30385bd10f1181e0a6892b005e0cfca1b82c710720ce410e9018881b00ac018802d081a054c303868a881b234c2068931005600c41ae957b0c0e1e4a206c12f0ece04a44038125029a24ac3ce8379081a215c36d84e111ea1764a6d87570a6a0cdc1ac8c108db700ac01887290c0f1bdc92488b4881b0534495802f005a500ca58943324aa52e415c88790c0e23d416c8309080e50aa0a6c02b005e00b4469814d107215243e885b70bf21e143c386af0d1a093410f8857120e4bfc84f815311ea24c409494b9100d0c5e2fe906f09c1053645a814d0ece134448c822910f2170c46985470bf21e1437b87608453155411b833d286e0764035414d91a6053442b856504520d4c3cc85890b1a0c5c20686da8f33053442b83530452234c2b2879b29961e643c2840d881a22d23cdd0d90f121e662fc8547116905360a6876711a6241c1f187d1005600b409781530d0a1a3c391878909121a1e2c585fa89a3150489590f309a10536469802b005a1e6443c833d1e160b1ca1b94bf100e049449890af0f1e1a1c3e881a302991e6601785c323e21e0c36292a28ec300ac0188d7a89a300bc01885bf09a1002e0058c8a8eb3002ca0043b980160ee227ac00b09e91d5e0059218878f002c1e343d980160f620a0c00b0281085e00582168ea7002c94544158016105239bc00b22911cc600590948823002c208472b80164172013c00b004d017e005805e8de317cc09f46ef893a4e72376cb0505462ab2370c1e70ce519f62b48f088ce72cdc84895788ccf03cc0ce46598da60c0a322d3690c21180e2e09310872f171c1cb45d38bce1caa2d7c5c30fbd16060478730812b051404a45258b86443a288c35d0b0113b62dd920489d3186449344298b8a10a226cc08f239d135e04791c085df023c17742f5811e0bd2178c08f05e100ee01f803a888b023c952443f8bce32d2210c5c12ad1107604793f4881b179c4bb43cd811e4b8a1e2c5eb293d0f0e2de922e815f0d749f9400782f6040c0578451000e4d421e0c15b1b810e5600187ea86d704342f0432986960d3419482f3811e0bca153c507222907c60059382826b046c09a81f0812b028c64a40078cce1bb404a8007078106ae0b481aa853f451c2bb428f8be60b1c91a41ed893a128c53441c98e921b3c37482fd09ee3afa07dc27304de3d92077cded1bce09b46ff40d9862630b40e380d90d8240cc9fc92e681b330b42e392a280b70aec07b40599ca6052c6c94053803e008c0a1405199123c7201cc08f0596) (ReplayFast.packedGroup 6 0x1474a3046ab9f963a942258fd28bdb339c35591fc8a3f17b428f4c6d825e4662635c4072b012446236844b05850b9689585410f0a1e0c8d087450e920b92442c91107190b9627c82e508921772166c885059931a6203802898cf00942a683e70a7931962db92fd24a5318e11c956a8c6b18d488c4c61857650b262fc01b0112233a62ec2bd235d316e1ab932d0c45316647c953319cd0b367158d6502923b0a0dfc23d059a06fa61ecee91c9e05246c54c319afe390c0a48edc97573b140b88e7e82df05bc5d58f2a98232f04763817d1cd1302e2cd85ad277620520eac39903aa214a5fdc50900bd05be5d5816e82bb2fec0ae8e0097f73bd40b38dd297572eac0b18e7702d639ba5e0c17102ee3a025d5c15d02b23a9a34ac69525352e562db930282df3b3c0b78e86970f0f8c9824b358b4a10da0dec20b037920c6547883115c92b8e297829895c34b7c2ef46638bda198a56fca3314720eac517472587c61c94abd4ad992a213e44a9497d8aea25f2568c00314792b2e48a939711ad2b261828bb6957b399c6d4814b1e752ac66548cbb028e31ca43dc87b1d09213e4278dde954f395477981491b292a961b090010c3d2a6e2ed82a495172a2c7198d6d02923b3a545ca8b1c46051c6a14a8b829605146af489191223c62500c9d101b626a234dc357057a1a6c80449a39d6e529477f497d8af614f2448c8911ee525de7358dc902c23b0a4b3cc2f18a125661828bc292730d7415d84209267100481c49318566017a15ac2b500bd24b609f94e092570d5c1b08a0a925349146054927833a0c940cb4925a13a17ec3be8fff0eb5247e1ae929e8c5f18bc72648f39e3623cc75b81611c0d246e0ba8dda84db3d9c13682731bd120fe0be817f1b891f464e28003133518be0a58d8885bb18bc16e87d102ca20fa47ac8f5197a32840bb8cb68edf1dbc460c8c1170d24664ab8003128906ae05181aa8593477c164447d826e11f2436c10910d918be092862e922717aca5141ed892e07b22f2c54f2321041e2a585e48003041c00049118b863362485c4bf187909fe2ed827e8ca300b4328488b8b86222a483c359175513d62ed84f491f7382479c815b1e0523d647a815f02d6329a47accff02ba32aa46ecc8d11ba32ea479c16502d2370236fc6df0dd508261af820891df0d5482d48e9864a0dfa028c0511eed238e63d87e091c30c1455348df91be1fcc4df849d13a5237e4ed89e30922271246ec145195107560ea83d4855f0abc02f48db808e065c3d148d99ca23c8c0a28eec91af3bfc73181451e6d0b2695d81f705920bba469cdb11a6205246e848ab91a622ac0af81651ce9234e7668e8502e23cda459c8b31da23a240b88f3a916722cc0ac815f1d79233e79c8da7028e3c0a463d33b25a923060b481651b8922ee95a81968edf3a2479d817b1bc518ce360876e8c6318cc318405980b23c9a090c8bb02420bc245dc2f122e20bd245bc1d709a9224e88b863511263892319c6330b4e48f2426cc1707c63132053c84d014d22d60848e4c916739e40b28f04910b22140a381451a7122c67818e650292369a23ec139059a009a217c42f08f9226e4a580db128906f60de81ee909b02ac426489382963582444c08b07e921c66ee887102b605646de486584aa022a403c865100e37540b08e78900f056c0ac8dc48857222421543c19126201c1e0913281f7399479c81451e0503be07d80ef11363dfa456d4c5069522ae77f81591d6d22a61639034914b3c8c6c781471dd9228645f8143033121167868d7d02963902176c2ed05e11ece98c833510890bb63d982ec913f0c941a5489b84ee3d4244bc11b256d210e01f884285e70b241794893900e39d2448c3871f3922267418e21028e3502442cd570296386a43fcc8718c2321462d814518bd21ee6a8814b1c2d03ee07d80ee90f30ba412f452d8a5a47aa232c05f26fe44c42328142820b0de40ce4103820a040a427cdb1029634c21eac5d125a50eb629692b0800f0f5400341df8086010401e8de48377077c0dd83ac9087010c4274103820638aa197c32f0b6513ae42184ea90ef4c7443ad12f05ed21c66e781611ce120fe0b48db289d713ac41f8dc702f239a20b1c15902c6059477a486b9d36057c7354105821204121d6c4c50b6507461d681d1004d215e435885690db209472441038212040c73e486b90d6056c0ac8daa90d7383c0b68dae908720fc421816702c636ca434c20f042a0bb2053c0a71bae02846b148659da2378c0b68e88820b0414708485f841e085417940a7814e028c69546d38da61cb242cce9d1dce05b46fc48579b5a38640b08e0c90ab08ec8a5829890a7012c02f48518bb6412a427c03d1b7d213605280a91a51212e0c890a8908f3dcc1008f4283ff07fc10281fd1eb507fe7a781ff1ee921168f980268dab0bfc08385e087eb1b541fa48439cde3b1c0b08dcc907f20fc0b9815d02de36d241fc4eb02b605646dd4635828e05146a3462f85ba18d40ac815f1b850b7616e86350c5d0b766e38e6902f63b3a003c3f1000d07961638843134e20ec16882b90b3e18f42a7829d107e2664308899d13520b7c16e85bb1c9a33c44d0940b2a5654a4366849303ca0bfa421c2c7107e26a441d88430efa3ffc84185611335210e163900b133120fe31d85a7217d20ee16383511076))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34417f830108ea0d640e5871e840712242c986e920120b5416b83db0406034432b81a902a202a41c9444fa3e21e0c3a486c50b8617ac4158c07080e1ba427b82bb254610c40e083d5182911060148425124a11049508b56888300a42128925046e170c8f88b170f0a1e0c3be86f70d8a1d247ff85510dd2402430f84f708d22c4400583750562438c47290b925ba025ca2184ab096e2f1c1d69089112221dc465932f07922fca212c441069a109456d8c510ec6113c5984425884a2dd456e884d16660dd41848ff71c7e2fa2426d01f0f0a19ce3578ce717d110963398561109a2a645b58549084921362b085c3109a423456788a78a9221d61ae906c909b469c3c7467395764944589844f86ea0d741848f8c888311045b98c51181a30e438e8be718a242343c886cf227e0fec5988375036706cc47243fba11a1e443a4900908da11bc37483df0f2e19343c987010ac224244868361154a0e2c0d482050ca61cbc1fd85030976150c83a874a87f715841df867304de0fea220c44f08822fa45ba85e30a8e0f7c57585c3184e1e143c186f70d8a1d2495181c10dd213dc1ea8c4b09960fa2220c237109a113c2f988390aa20ac42b5800b06ea500c870853d052e31dc2cf920f012e510c1d6844105ed213622782370be6049409c884d03e62fa45ba85e315d6309c3c18749114e2ccc1ba82b121c64f5447286e925ba510c1d684f710e9229e5f483df06b22dd457587830e92402423485510f1219343c3868d0d8a1e1437b85c30a8e0e341c582a11196054c1f680cd0746229a465c07b029648e412f48a78bc6309c2558438909b04e422785f31072002c9ea944306ea0ac487192dd030a21342479345226a245424e8b6b1c72306a426c8e50562438c96e800b0be64f541d682f710ee141463b48398b222dac59386f58b8653fa227cbc9181e2d645ff900b0b861e0c3be94ff0d9e3ffc58983750dea229c15c835d177648fc227929e8deb303c5ac85c329fe2c4c1ba800b1792402c3c187490e1608dc2f981390562154487193d511ca1bd437492dd288613dc43b825e9057178c5fe474788d624ca37ac28517e917b65e480811575147e2038317162e1d5c5e744ed919623fc4928904884b12749ca4365a9a2339a18dc3e10a3e0c6a18cd03f189501669a292b500b100a618c802906ca18e496291a90ece12f421285eb215a0a741a784ed08021bd42ae83ff15ee2e040f391c30bda2d0c4158aa08deb12f45798b7d0abe079c8e185ed168220ac54f44ed97362e3457a8c9f0de9109631c91a90ece4b145c88ba715f21574856834f166e2e0c3a385ed10562a8a1ffc3bf092211ac41c4365805221341b28b99175e2e945db849122421c9c38587170d6a13b48be80d707460efc5a48767011e11045c5917517790d96426802906320d941ff842510922e3a40fcb292a2117762e5923909b5109618c8029109a0d941ff93170a9e124c2008b7d2a42411c5c9881f0e4d0ffe1b28b9b262e2e321b2cba717222e741ff8b830b7611ac84687910e161d2421285dd07460eac27b9151176100a618c83050c724b1414e802901b60d92587d2f919cd0d968d48bad025e42b41a791e70dba192c6368b1d03f63072014c639258a036c5878bf317ea0d94203812f00522f125d6cb1f183647bc6114ba98a9e18f43074b97892e2ca632587952049230e39386c518b9213614e8318903f1c2c3a485cb20051e065618ce7179d147e2c4851e8d0f04bc343477f9e4e364c0a38ef08e834d74449468786a200a22e7c0db17a1111e1a8844689cb0d440978c6889c7124c3bf4319863218ec96290ad2352138c2e78bad172e2bfc3b3855d077e079c2728c8d0e81173e2e78b2b03f631022e7c34f0f0207ec42644e38c7642b41a78b2123524b142e7868715ee1d9c5c785650b6e2c545508551170216dc58a8aa103ce165c805812d0f0a1e0c5d48745110e138ca288b428d0f16dc34381fb164e04bc6514687986e1a1c59445cf8c7642b41a78b210b2e46a4962881f088e1d9c2e783e309c212442ae83bf0e521c041f9481f888e2be43b38b91077e16dc58a8b3725262a8c3a384f709f247fc5d84765aa4a1d022e7caf316fa157c2f6900b153e04b43c287830aa22e4c3a28887192e44b2223c5b7088d0c6618c85cf192a31122e7cc2f0b9e2eb498b8b968b9f30bc097871d0eca30142b083e31fce173c62d47658e3a207a18cc305195a32a49508ca6806704bc461835700661d948378318995b2edc5d78c9b173132ae5de93d90ecd32a65d38b910b231274652451f8b1e164428f8488994f24945c7477f8c9e1dfa1f7c3ab07de1c342764ca5a5d24092648c2a12ac121365988c9116311e0660b884d189a2cec203812f09221e02651c2c1107932862708c9f83ce43ba223c2c1088e463264ed1ef163d326e270864b0f0e494a64ccfc71f8a112c74f4c9789ee522264acc1917863144648cc6d0e5a4364a3f4c8da13613845da4c8b8ac21b6a636c49118d9322688d8b32888f40ec8ae84470d9a0bfa643c3590bd932161ac8c818abe17b263dc39d275d31de15890e311ca4f5496e904b075931d622584491d5d31ce2e8938683930aec0e44c71825e0c6618c946e8a3b101c248851d20892cde0f3835921ae2cda637d1ad286d1476325953e887f170c2fc843f0efa) (ReplayFast.packedGroup 6 0x521c35543018e6a2b0a15fd2a1124a2c4418092511571091e0838247062a2dbc59685c302ae494c3c186c50d9e1d2415f925f06b20aec0954315862a326c5af43158a3a0c5458d43fb8f0a1abc3c04315880e2f3c8f887890c9a1df43918547284a0d6415d8884848f041c950892516ae1bd458842358f0e170c903850f0ea1041e07b8029020e0c54163823506ea500c8da813915b631445f3904f0102109211ac31518a230e438e8c51166223e43c990f7121e30345f38c5915b608dc19e8229286e15440358c4902721d640e0836f189a159c82f824704690c56628871d1872303418a837518a215845f383df06ba42343c98701011a0d347df431596e6314461c8c0d0e3a2cc45f38c51227e0fea083c0f700520c542208c3b181e0b1c5f4848504720dd4a0191b5024a04e49cb8add0102041c2478da6890b303c5f483df0a8e179c5998565090a2b74673821f0d521abc3a687850b124562242cb33181e07cc11b833d045250dc625813922561e1487b87450aa201cc0358c4f0382159c9f8824720bd110601480f7062a11041ced2530ac20e72220c2c71792402c3be8fff0c3e2c4c1ba9403236a4e5c2f6842586ba366218ac42501ee00a45ba8c0f17d211045998375090a0d3456e8ff7062912165f48aeb0397072c3c1444195d61e2432687830d8a1e1437b83df0a8e170c8ec835915ba0e2c1c682370aa20a8446583ea884b03dc014842508820dd441c444186ba46ea212c425069a2aec9288b1308630dd41ae8fc0884b2d642e185fb29fe1e0c58981cb8e921f3487840f7805203dc0e5842508623114220847595d22fc460c8c450922101c994436597e20d94823444198320f8c2488407236a0cf41149437069e0dd40c98c55024a2cfc245872d0c96193424885eb1bfa15945f8865b04d60e2a218c2c70e3a10c4220931715aa11d45959403024a11f68d1871d177511d62b083610c461e4c3578ce717c5110638e82c7180a2b04125838fa806049460284070e3a121432587951775092e203956d163235641b0821f05461e4c3c787970d5e426c326838f0906144c1258147206110c638e91b5286e0d3c1ba81252ada188c3c7909b160e55b4a1b812520623012212c1cb005203dc163808f084a07cc2f1843108820f8c64d8ad7183e152439a87850efa1e1c37b87230d1a11d45969403024a12241fe84d717ca020492481530746033429b857888eb1abc6738be488830b1c5618c070e6a101c3be87230882500c092844fa84a2f3a220cac30e6a1e143578781163510c62f191b5045250dc1a78375024a10c41f184411206240461f8b2d0b7e44ac2b287830efa174c36787490e4608ac11384890b261024205863f0e3214042f086d509fe11d2220c3170a8e15045f54431980e30542a085bf0a3d10960e5802901ee0b1c0ab892506024a8455c85490e6a1e0c3be86cf0e921c8c9288b112806049482485b705ca146430d8489001e164c205812b8bc2177c09582fe85cb2494950830105ca2ae21ced0810ef90c0649291b504520d3c1ba84e316223ed460041cb81ee00a40e58c5106020e74163940306ea2b6c38e8be7272e02041ae8d96873b2b6c3b18b30860308dc8da833d045250dc1ba8139166255b46068c39121e1c74624836f0eb231342a885670b72417c570824789ee080e2a8806b07ce4aec1ce84f2839700a407b82c70396178c1018c0f18762b7461387350f0a19cc599823906ea500c092813917d2041e39a87870d1a1e0c3a487850e8a1abc37b85b70a92023c1ef808107da054c1d180cd048e312c083854d09a642cc62742478746245c34f8c4f0bc2177c23484cb087a091c20882a125b5080e0f985f3046e46d419e8229069e303c61d8c4b22561e143c487450c9a154434f838b189e0a842b3942304c1072e0e5802901ee080c2c88561159e0b962db88a684072ffc1638abb24a21cd42db8b130f061df43c4800b0666500c36787491ffe19340928139040623341ae8ed70bc22eec15582a908de2442101cabb0e6a1e1c34687850d5e4944589856b047216dc2a488d10be6156c17285f71812153463390b9004e0e6c5e485ed25963fe40e08387048d072e07b8029236a08a41a78375039615842c890371869072e5898fb5181103de01484250bd6072c1a680f7040631145bd8c19080e0aec18485bd19b645dc270420388621c7416b834d15820d743b18b1906120dd47c640f783960d340148425040603dc54e8b5f16de152418b40f78406170c8f887830efa1b14391830109c213b456b82bb162a03dc5968c3f06ea52b48b1890b08f90c062e18ac3180e1524203843f162a0494a568b1a840724941018a9316ae1cd420384930d39080e49285c323e22c5c3c1877d0f0e1e2446488c515721b143a487230d1a19342a4835d057624e4a7d88850a32080a0e5c02903960c02218cb6d262e2d72180c4250bd60c0462293d716f63064203855105761384393843126463152180c4250e3a0c045b6844116b90c06212871d06020b5e1f182bb17761e6c3c8878f0d8a426c241858b05ae0514583444187c6101c9ff908c8603109438e85eb180a101c5dd87910f1e48241e141cb8052109422081cb16be326c5b741cb8bc609040ab85c323e21e0c3be86c50d9e1d24391844f09c20afc15d92a30dd2178416b83db16ca)) (q (ReplayFast.packedGroup 6 0xd7487587788617384c73681491a95041e0a38d8c818f130406340f181d2039c93d80f080b3041c02c86b100510a167e4844d1d45089e0a48e50820f016431c800a80cb393477381491b110166005830b00ca184c0148059207a089c18580650c2640f40148059020e153c308859f206a0a1418a8b57169e2d8418cc56124610c5698b849316962d548ba8b5a850b10fc6c9410786160194309903d005201642a786110b3e16d481a8107050a0c546c983190102125c5e343199b2602045e3881f17a10c565ee83ef06310a1614293170926101c218838e850b0c641b28561093a0a14384861c820f041c18a4485829239820d9c55f036511f615e8357219a4b0223ac00316f9113e0018ba2889307049d84441a236434c929443f96a2020454c420384062b72213d34911610cce22484511d410c066448bb680cb002c14e806485cb0c247a2406580160c2c032802900b20b9419983011092109ca788b56884f124c7fa4301820e45ec5d485b5071e125c98b8300871f17a45aa8bf317ee101c7604107820e0e3a199d17b06650fee3a4946a86670c5418c833317ba2dac1f7d03f18690ccea788b5107de2dc218ccb6318362fd4610849d204a1e44362805a862b2a6455d8ac7159e1724235849d26124092172c02900160c2c032917b00b2089e172822707f62b5c5668ab50cb212448ba4227982a2d7c5e78ac3207e2ff2032c00b00520c2c02c848d0c1a182c0458319044e019424b9317204a1e3c84d951106030b5c5b04107892e158498b831480cb0c042138065020e2f745b583330102035c0738d4680cb11ac84687930f221bdc3858749200640245a88b7107be0192213cc1b17a612740408da886032a645639469159d089e18c8301044e0fee324927717b6307c040854b252a1dea113c3e3251e2b5c5668a9d0922089a180d28f15ba2dd461d8be9184e0c0423580d7252a0f7c040854b084e1c3438886f70d920fb41e2c3a30bb90c6618c8365071e0f141fd8bc716ae020406b8d89265e351a1fdc40109260fec5a5843181ae1f1c35a43fb87c2206c39487270dee1c2c3a4806508d6400c8048b5a878b2f1404083bd861236221c7caa9156e2a4c55c83e10b7a11ac06b849312650d965ac8bf528d22ffa18cc64917f90c56556909915890c2e31e800a816b392c78c814b1b0d01661a080b50c7a369493c818700b10c0656e8b7517d20c6461342f795ba2ccc62794bb19022fa2172c649184d0afe21583252269092e2f18c26848f44fc5748c5118ae2fc459f83e1046b152c25e821f0abe2c3a115c36129a641ac87c420381022fa20e5d387167106ce0f3835905761b42083cb270ec62b3a07bc5e31649002e0148097001502de2db8b14812f0de4046c63b2159002e01480f7020e025c05b8375011a002c8da847480170dd400582390be62fc40d98ae9069a531404086748367239415890e327aa4b7463b83ad2a920bda046c029016e025c083808d058e500c09281b308fa30120d9c0b70052041c04b808d058e500c092871d080e2e1c163838e811b025c083871d005202dc1ba800b01ee17cc0d98c0507c6023456a834d1fee072c5f1408d8ac2239487882b121c64f5404681e309ee4b741d686ff05ee1d0caa48703188106ce203860706ea002c2f981b3069a2b047fb8bcd03970d74a9841b391ca43c415890e327aa2f340f184f725ba0eb482382f70e5222645fc40b7812e041c01481cb0366311460c84e118322cfc2488407016e0d9457440b78e521d1487b8b3f183207cc11b833d045250dc2a88c55027201cc62b856720be15445f89367016e080a0d9d56d0e3a06cc6028b2b06c208d456a822b0a962f8a11ac3e3286e0494243864b0f2a23e20d9d56d0e3a496cab68c6f0365072e04b81070396311460c84e10e4e12442038b7b0bd60c2467583c28397025c08381cb180a2db438e82d68457087c1f185eb077a163c185957a8397041c04b81ca844f035c3a341cbaada1c7492d8407163223e43c7909b208e2f320d9c24b1581025e08380f70052089c04b81b30396494c1ba91b50f0a1bdc56b8be5010242220e5c2c7280604941ba91b51936072c32587870601072e203844e836700a49508925058e500c0928375236a2ae439a877d0e464124172861b272e40b45e340978052089c1ba83330472041c0d98097298a0d34092813922c64c6415c81cb16de241456b80270b5e242c61f41cba2c60ae42f58407039613843258787046a08aa0e5c40716be2b0c2a4843e812f00a407b8107044e06cc04b81cb16dd025e1ba800b0be6091c1f1849109c21ca432587010f0e15ac04688e521e20ac487193d50a1a157404b92dd07ce481c5bc83ad004a1414273931a848f2d7c0e5c1cb24a508ae39a8a9c836700a4113810701ee06cc1a6843083672494014837525422d5c8f887830d9e06ca113c10701ee00a4123808f057e0c541f1822704562cb456b8565043e152439a85d30f0a30fc3578913204e310a115cc9b0629089e014831507c6055c8da833d045250dc1a78125030e0fec4818901165a30fc25d854122561e143c1877d078a1b3c391822b044e12242c984090816190c33c82ff26723c9a1fdc4911fa50c56603831515861cd458d8c07062a0fea212c3590abe47f218ad1b5067a08a4a1b8c15032216fc89587830e92) (ReplayFast.packedGroup 6 0x13f432b41cb86b216dc59e85df22d613dc0e542f7819a002c2218059011e055c92987850f061e1c3c486f70d9e1d24346864d05ee52ac785812505d2054c26d85b7081a02045f7916917d5103632c916915cd0bde17b85b70bc2177c1ed838b071a02ac102945b034e000420694850de9009e98c80268e1b13dc9c386588e13151c5ca4703948e249452046ff8012103c85390830a3615845298a570ed2176c51890b709ae03ac91f8a208deb177c3d785e089fb13f42ef46ef89361bba36ac1290daa196c8c146ef8b6e403c9f146d5981a2f3458c812907c2484c91646b588d61ad406681448da30c1451b46c98aa208cc158887904611a8e622849518a11a7e537849314ed1a7615488208ceb2794929467397fe128452945af8b5e2a12329c1290ca6196e3258795233d16be2d78a788ca7121c39f83e117c518fe0d18129170918be42b842310e118b64dc92a1135d18761ad82fe8b7f178417f831f16c9119e07c84668b5f293486f8a708b5b04a440045a98d7a2662281c5030efd168e2d189db092a278a2d1c49b0942274a2cdc9e1136e1dd44ec456393de26e44ed89e321ba41c42e185bf0c96265c4f4878723921cd44b6418186b606020f4c49b03d114c6001899c8a53119454541f39756057c0b28e6c82c705bc0f98c1102c639ba0bbc16f1822058c0b585ae828f39dc6a981471d0d05ce0b58c1082bb14a40ae817702d605fc6e3415d8a52057476781731bc114a6294853112363b1a298c15f02d23732294c15d1e55140ea1b88a888cf224c96e846689870d5c4a244c18bc62742232d2dd08ca0b7225fc5e314cd119e4038465a67603fa115c563045507560ea93848523558c20e41f382be2f020ddc4430ddd013e9be8464809b179c1484043808a236a004c04d009e166c5d480090962119a018cbd5126a2f5a004c4670c7607cc027881500620e8c65c8d1300120f5c086857f0b0a346c68e84c3273e335c38e8d0d19ca0e1c1029253008633dc329877d03761cbc7ff8cc1214e140a233cd21009f013c649804b0092011c2d185ad0982119c25284ab10ce23da027c5a90956013caad8cf2809f12ac294859b009e184425f404f895633cc25684a5095616a4261853110ca12fc9cf85a30c5a07cc10a929110ce013c184833f027e00a4647404f981621fc02789c6897f129425f45a989564fba25fcc0b091d06ee40a83a30b4616b42d484bf0b36084417081ba8c374284522461380b206ba306c01500aa0392179c54f12dd0ab609f92b320c907be95d82f303dd001600282ac8c17148444945ed811e4bb22e9c54d0761147e28f8f348823104421d44859b42121477d450f8a1e3b822d7ce811a9a051c737416d92ee16bc6ec816d1cf916be0ad81591b6d1646139884e8b1f15442b494228b13016409f457998263c4a2b8c5cd22f64612268c80509a22032287cf17028e3612013c7b30272009a271d2f70bc10a1e96e88ba80b30c2402c40f1a4f249046d28191044d01861ac8b2480b3143c2b884e301e2143c02c80610af24d149cb82868af3123435144e38a1e03c40458336859f0c941a240f18a1e3edc25680610a1e03c42ab907328ae0b3a063c053018e0f2a167c4e300a100b601680311cbd03c6287857100c2143c07883411f2d0a3695a94ea81e3143c02c92fb00c2155c2879073269a01641bf80f10b124ad414340f18e4249ec16780f108c20a4c14643379e3a3b9c0a38d8885030dd413bc23921c1018628782810e4209dc2c78183066e018403243378af20a042c7818b03061c8419b83b91861163e13b850f05021c8427145798a1e0d247cb42818502143c2b8c4ad1f6d11367e58b651d490a0602c850f04ee138c1f7844d0b42168c2ed847708c20a7c1e58281003e008c0cb819d0662050a271c589050e3eec7cb42778a1e3edc2568276877308dc8d9420d841a43c2143c62f1e3909de2b8827715de143c0284277850e01642878571034a0d241a68277282a0b3496e819b06ea15440798047094a022424783b9003a103c2bc84e2850f01642b881a506920d3413b892725ba0b3213bc72107de249c2d185db04ee4d146c8828708c2451c9ea42778e420fbc2d394030e4209dc14381968b1344ec78e45718a1e3e5a226d3450ae10d96029940f117e118422683648ae31c8481482778e420b3c93d827701e105160a28570850f11dc85b827788c2176c14340c78a9e17bc2ed8567018d09b61368f831ea609dc6f745798af207ba271c55104ae022410d801f0ae62fec1d884e28af30a9c0fb45379522079c573451f9dfa051c6d1450f8b0a143a289c54f0bde144a287c63d096e143a28cc2372a81143e28c84ab0a1e2bbc18488908a3b089c8ea4519896e0c2425585190e42505228cc3090956065c96e94268a2715d4a11450f89560c247c8450186120b32146c5a10bb6451c1e5853d003e0a3404e44ed86ba0d6463c44c5880a07dc262897c89cf3f447a48fc312e61fb2271cc0b087a16649bd448b88c2118c226c5db0795105e2f994de859f1c849a281968197105c16780ca844f165c2ce8462807f363c1138eec800300fc000402f805a00bc7134145828a34fc0a38e1e828b052c0a28d5a887f21b44128f16886307dc00e809c87df42dc07841079e42041c775438f805a00c472e4365a59e1d4c07a8142862b))) (q (q (ReplayFast.packedGroup 6 0xb1c14781bb24fa50dc0e841bb858e17cc84b93af07961184290916f03760bc21e9c4a30f650c7e04986bc857326c44f189bf129e151c2db95368527224ca04877e83770c9419581cb00a103e604980f90016278c4df88df0ac218b4862414783da19ca07cc0f91362278c46f8709129d03e62558293230203e40dd8147229a1dba0ddca6914a606ec6524293895619d45348a5303763ee20f2c09f05260c7a0a3c467116503e69ce8c3b14f203b475e90a908ca14a407c8146812712ac04981e513de270c24783e3092e158420d82b90886409479d8ff30f261e3c380909b07f20fcc39f815b01460f4c38d42b993de270c2b0859a83cb024c255848f083613bc289847f0e86125c3fc89ab03ca0ae42df4513891e26e44e285470b6e43b43c287830dee1d249d183a30bbe0c1427b89a918e649744f4828f1af2132c18488771e8913be46f870d11be276c20389b907c2158c24183a3237a1ca21dbc49b02ef125c52c409382ee024c289800b12b20d74277849707c61584abd87930f221e3c38086cf21360fcc82283b70b2624742304513812605dc255813f0a06144c281835d07023bda289cbc3150a0d549264503825204bc51e400980124b3227ec0090b1d105e004841689b7002428944d78012319a244c00912f911360048632881b002467144098012215218fc0090d810c56004954e86030024a11429f80120a7a09ac00902690bde004920e854f002485c4077801201da130c00929e9091e00493d4844b00249da42218012135a05ec0090179072e0048576818b002406241538012417a084c0090a79025600485b28127123c20d817709560424049815700b2002c04782c7051e110c04a87910f1e1d2484d8153024a500ca1b808b0c6a10cc26d4153960e2f3460b94250ab60d742c5859308160c542ef40958eb6491460b40938212123c20d81770956054c0e58a4b14b20f8424b8561204a3cec3c9878f0e02426c1fc83f3160e02541db8fb91cce11840498fd2839700242f9849b0daa15ac907849b02523c1479d8abd229a1484460415382a61c74329415394de4c5c52c4109801217cc247841b02ee072c02c800b051e30640848237286e0cf413091b48213315c02c82d117e20f8449d89370bd6091c57494ab0a96020409283eb0de61bec39194750d1e1224112822102a6054420584090c86042433741cb82ee12ac54281a31832126479d4177891e05dc02c800b011e072c1538925006616dc92994ff0f0a1bdc5be93ab21120e8c03d8081226e2a7c3648af2854f072c0bb800b00b2123c1478925054e494c3be8fff248a2f2a153c059051e023c80587850dee4eac84483a300f644dc06680e1081a08dc19e82b52a8109862a88191256a098414f84608397123c0bb800b00b2023c25581cb24a61e143be86f7206613f49d59089074601ec040913711c203848e485510d920ad402f82a70601072e0bb8059091e12ac0e594370a060746045889305c60cda0e5c0590016494c3c18749051e023c09b813903962fbc2db85df22d613dc5f5854d22a607449c841cb8836002c2218059051e0494929877d0e461e1437b808f27564224a1283a30102102c89b81cb067a055c7858fcb05920c7c7b1844d0a6e06448da417785ee05dc09f83810e9a04a424d83631de905de255813f070205dc5268a3f0a8e1a1ca3f858b0bfd05de0ae92dd0c1605da17bc2f7091e1bbc950861b0e06494c3c1877d06ba1b3c3918fff20661bfa17bc48f083612ac2d784430f8e293440b8813201616dc3c287830f121bdc3a4864d275642242f085df07ae020427b82f7140e0d648788a1a8f8f04a40d18f2706b648522d7d39d0b5e1ece0d18f3a8f5f15242a38ab48c37186c528479987464eaa3c0c49b23491dee0d1846b1d951dd6a708b9c8ed308a46104759a62600a23a9c753172e2962115c1e704551d4e532951114b11d465298c8b146d1b6e8578b91024e1b6c28d8ba08e9b24940198a308dfb1bf452f474782521e6217bc38d05ee0e2a388d04317491af633a8a788d73478c0c045a9825228b223fc5a908fe42843e8447f8d7a268215cc5b708fe0ae435c8986857316dc38882b9123d1d0e9748bba8e1b1c344d7931713551c368428bba862b138c18a84fb16c916fe22181570b7d07962db8313083607941478711136a0d749d285f7136608a4386462d8c8e402c316473f93c22c1c4e1472f8696222221ac43501fd0cbe00485f10c4e0cba18dc12f06351a8e0738023075d07a60f486a28e3f04a497a8bb48e33295c5078c8513f11c462db8157088643b43be8fff0c3e1c14a0181250b7e285c4df45bf8b6e43b43be87230f061d2436787850dee0f84244859308160d742df462d8c5a26c2386c5490a8e2572361c5e307ed195e7ff86bd173d0c063be90330f0a1d14180947f19562c0227ecbe928fe2e2a26dd1390ef21e4c26d86b715662fb42128b0a89b71e4c37b86af0e8a136c2a5808119ce524459844db95ca2a3c41893d90e1910361ae92530f0e1a343be8fff00b2429c8418561081a52ac0928abf24762f2a206d2530efa3ffc30f87850dee2a3459786c316110bde05581a70de9072e92987870d1a1e0c3a480cd0016110c02c808f05ee072ca558f0b01160494174814f02a6136c3f481a7035216dc20685e10bbe02041ed88bd17de) (ReplayFast.packedGroup 6 0x68c06b8f271c6a502478e42938c7a08b409f8ec71c320e0c073856b1ff640ba101c63d01f224b45c18aa3034602040458d6e83b72edc6138983040609040ed851684072fa456e81a3052503e631e848d01f2080c18d822d078a0df409783f30852287c461921e87e718f411694670e4e192c362879506ae3174abd8a2086fb0f142008a1d06fa1c9c222437d8b92035c38586c5106e0e8c2ee8ade863704fc1e2831b145e27dc214812f243e0d5c36f431b8c7a153c1e285ef06fa519c3258795081a04bc040831b28ca156406683f2881b10cc86d437d8c7a0f141be840d0e521116a888a30881b153c047861113ea17bc37b86af2466339c1d18adf141652cc2b582e907e7103444943c59466290c1f9812f07c23f9c243437d93ea287481f8a3906fa125c518437d8b92035c20090470e521c9c37b86c5078a48ca101ca3f0b5a299c526942906fa299c2d68a4d28521cb486c868f0e521abc51f9463140d076e15e80d703460d549a340f9827e18f4a764093801a153c31e848d0f5601ac07c80930ff2076c4a7898f12ca0d8c8cf87630f221e5c22987490c9a0a9c374838b09ee0a84ab941db83b6080c21ec8491291080e31e806b03b610042a7849b2a5225748cf87630f1e114c84d8715054d076e3d589ad1296262c1f0849b06c6467c47e93b30f2205640aac6cf247d024e00680f90406024c0aa8a470fae128c5e441558c7a01ac3d5854f091a076c51289ff207e29cc2e58155011607420edc0f90c7a01ac3d5854f087a035c3eb84a31576020481f8c090b96076a21ec7ab0fae128c5ac4093801a03e410180932a0621245204429892e2902049c0f90c7a01ac3d5848d2a0610a4040843d01ae5194092809303a110f64248a20885310044f980d70b9210cc3c687270e161b1441b84290746177432c4433892e27e21fcc7470c961e549e94203801a12341018a4317a6126c3eb4203801a12341018a5f07eb068c9d9820f89462fd2101c00d0c7a01ac3d5854f091a17bc10189fb01021d8c508856b041d0fce24b8a4e84070f8424d81290cb6121a07cc7ab091a03e41424155a12e4de4a0f40f98c7a01ac3d580f90c92299a07cc1a301f2309c5ba820301ae05541efc7bb0d1103e607c81fd16a6471c3428723292a2f3a0fec129034650a4396868f1ff207f207ccbdb01f20f4e24c8bfc877b08b44bf898e873b08b44bf8a2486fb230c1168a2c866f0af406b934685270d548d542858c922742035c34100d503fe19f92d701fd076e246809303b600849bc80e70509076e0ed941f0d46425c142cd431a6a057c699420f881a0ef2035d2d70aae08dc93c806b0c8a083c29140ffa07a03fa0fed1c7153903fe222926081f3299c31f8acc81274ad493c808a80e704a40978a32801b12ac04991a901f24b1407f93130052053c00689eb03fa2762006c073133e00344d740738b6e111c3b3899b13321d9403941fd938647bc4d3414f930225e44b892eb240625ea07fc4ab0d6103e604980f9050a07f498980ff12aa2514223894c81ff12ac856837d23524c4c1e785f10526053c8c080ff0be23fec123834b1f2d053e16e9145048e0d2c0a741fd850a03e42558093235217c418990c10c6225c4989856916420f3c17b85970b4a027c0fe8521230203fc0118ffb091e10f42e9810906463e5a0fec2dd12aa254c4a689490b6e0efc3708f31162a07f47594285850a04fa199c9c701b6267a149c9d90b62267a142c0f90956024c8d490c122c24c4c85690a9079e0c943b7814f129907461498336829f32641998284825b11ac28f40f9812617c4255812d262615a459090ad05ee165c2d2848f073a07441be814f07a603e453b43d38e3e0b748a28247069607cc77741d1a15a15a48d485f12182074404f82dd14ee28645408a59194229ba1ced0ad0ad246a42f89097027e453485493af0662430400481cb2ac21dbc5258a19150229645028565190d04b6049812d027e17c42558569215a0bdc1be88930efe0c7e1a486c90695053e09f852101fe1cbc7fd8246825b024c25590c1013e179c8d485f1091e4c4c2b48b21215a0f3c17b85970b4e16940a781d105ba04b45298a4714d229d450a83df0a8e0efc4838f311d66367c0fed3431df104b604f82dd112610cc0968337061231f417191c5067104b62c1857d2ab6134c7dc81fd092229ac536812d142507f652b8a0f025a29520e8c52101fe10f41fa80231ff60ec4191854d0211053e20d809f024a425c9bc93af2152473419881f70396210c0048109014e14fc2a685d3087a03343b784d10b6e17e43c3868d029e3d8c7ea8fcb0d563df40fe882081f3292c53784e51479024e04980f913c2074424742b9a6ba395a0e8c1d100b2002c07c809318a22f9c606856112ce0a3c62687790f261e4437b874922d63124114887315b5074607c809313c203e404984ab03a229dc1e98c0c83a303e40498c50837745843b740f9812603e44f189b1137e151c2b085b710e903e60dd80f901260744247805905720e7427842b9851e494c3be8fff142e24a20e8c0f90376024c2478059181e2fa456492530a8e0a3c3c28783189e1bdc3a4908b22d62b741148c4a8377024c15c8093063e06ec929877d1ffe40cc36d87508377024c07c831f091e12ac2db81bb061217ec78e877d03463ffc50b8a528377)) (q (ReplayFast.packedGroup 6 0x10ea0adc15b1ba2381c0af8dde82b7080c0ad81691dfd080e79b81751d9907b64c189a90b5a2eda0edc4a5001906ee0dd88b282e71704aa18aea82df0d444d4416382de05cc0b14147a73a051c9ce81ed0926126c52841d1811e4f9a091cc2318362fd464e8b9c820f15440a940f98976171c3af40f5a422490a063c247228a438a006c00d01f2031c0788639258a46a407a845313be4c4c85689d306f226fc8f789a081eb18e4083805881e3031c07c800d091a03d44f181230c7a27243d5830906ba3ec47d1846b06ea274c22980f10ec6259207ac0f9001a18f4063848d00b21eac0148059045a022c04780f515920dfc1ae82b92a01048e00189a081b7000c5ce40c781f2003424680c7024618e496291a908a64c4c85683790666074406d89bb23de27320e8c99d0ece0ffc4cd413180ea0422091c00d018e048c2468a010a6204c418c87d08263000c4cc4123801a18f400680c70262003424680f9018e1eac18481d11b4a08dc93c834103222bf495a954102460ad20e8c7ab091a0c240ed840106ba181c0e8895e83b70c244b0835d03a31d8c7cb951708a504c63d5848d0509031e07c800d00b2031c31c81078eb20cfc3b840c7820e031c006848d05d604c4424847482630c145bf412d861e1362063c0f9001a12340838029025a18f402c822d011607441f08059011e049402980c728520ebc2b9872922a21bdc09885430a961962098c3e907d60eac0408658825b03e4083802900b2023c006848d0c7a08b4045812d01eb15ac0e880c78a9e17bc18a80c701ea1182096c12d06fe1d040cc412da7f20dfc15c8364820f03e402c87ab001903f61d1923281f3003424680fd01f2041c18d89a0820f03e4049800d01fa4c4c09f848d020e2e0c5238bd317ba049c3bd410781f2003407e848d0dfa03e400680930c7203f4989813f025a041c0938355034646ac765833708d62b3c1168b6a820f003404980fd027e17bc1a380f9025a4c4c2468ba708d6041c0a294090a1d04b631c848d0ee903e607e800d091a03e411a80f9001a03f4246889b001a024c07e80f9091a04b4098820e825b03e4006809301fa4c4c246899d22b6267a07cc00d0bde024c31c80fd068e4c4c09f848d01f2076c521812d1489076e31c848d0252068c76581db20861a14a4680cd1125076e98981da81f300342f7809301fa0d1c09f836d01f2100434340f9a62618e424680f914ba09246358a110e5a4364a3c40f9a626410c342948d019a068c09780f9091a080c31c822d0a010db6989836d06fa28d435a87070e461384518437da62618e409481a3285203e4393872d0e161a3c8e386b5154208b45a1436da62612345198b9b0252068c24a8ece868f13f4045431b81b6272211ac9ad01b62662098d4d50e5a436409886e6841f26741aa81310c7219ec4e38235092a08b41074249a226139452e42038ffa1a1a0edcb7f08d62e0207ec00d012618e4246806b01fe0a4c98981db01fa114c4d889c912ca263c10f82a3103a06cc4ee88ed13bd03f603580ff01fa297c52389ff144a2854673912524bd03f6035808b01fe092407e8b5106362f7207ec06b01fe09240d180fd04062b3c18dd25f24d2490a07ec1a315322bb45b582a3010203b46a480fd1ac509265638bd316c62c7c60d8ce724861b2c35441db801a024c1498639091a01ac07f81db08a609244a58947127e250c10f82a3036620744a988ed12a10926006809303b64c4c31c848d00d603fc11a84010492261c4d785c9092a490c3af92090d990926006848d012618e403580ff2626076c1498453046a100418d8347043e0a8c40e854b0546087c0d98249208e12548d489d684931ca439386af0d9e092492181c113aa17944eb434792c6125492186d30f190c6e1f0835f0bd6256c10f82a30a961d3c2748992846b26b44c589c7080e125492186d3208d076e2f5800d012618e4035808b0526123407f831b068e10040ed8235143e28342e482bb06b250b42748a48846b10049898081046a1f0482391a9013e0c241e787191a5a0fc46c1423587c217ac5048235235228a21a3ca1113f6288c10f82a3036646a4531431ba62618e403580ff0252068c18d834701f20db41ef91c686db2d3c41a84950d710d1e09483470e5a50a441a8aac868f068c094868f0d26471c54b849503010c6e0d18129063603e45a68bd1106a1b4c921431b834604a42f58aab152a1ff4a1283090e4e32c41e142938c724302101c0d707be49d20edc4010bd601ac07f89f713e617240ed8727285204948d490c10c62280c4f8834f18c1076e3dd89f281f30f84040854b1ff24d3c3454093801a123431e809301f2076c4a789a11392278c1de89a113622594111854b06da40344df41db801a024c07c863d091a080c120822d03b6255c4a5894512fe250a0edc1db02620a4c24d8afb093604c44d683e123da453a149c9b913a251ec30b42038406255c4a58947128a1fe41a3420383b604c4101914f09360db436e8a3b041f26b44b083e123da1baa101c9b913a240144b641db935226644ce88ef093654aa07cc63d091a03e40ed8a79146e297c1ce8a3713fe0d5c523854b0446403452941db81f204fc31e848d03b6080c116831b024e0db410781a31d8e3b2c1498383084615ac8178f0f1d91083e246820f03463b3a18dcb9d168a) (ReplayFast.packedGroup 6 0x12c023800b0966118200bc13d22620064003804b002e0114023940f020a243c1ba88d5127a002c54d88630286125c49788f90eba0c64420413d80320114023837d032e204200cc00700aa00540098019008a011c09e8311035e04ec14e860d01120ebc1d687eb093e22543178144875b001c02a81af06fa200c3fd87ef025e1004a128cd50e521cb43f286af0d1e436413194630fc50df6022804705b90c460038059011e0c445d4436f808e01140cb4311808a015402b813d0fbe011c0cb80070096011c1d6413d800e04f43d58058827b0c4419f808f05e60054009813d08650c4600980892262015c02a8311002a001c07181af05990c663c886cf0f261d149ec830d124208a444042a5927a000c4514043808a011c0214289808a011c0cb82dd0fed098e11982b10ad6450a034c37700d1098640887ff088e1faa12ec1e7223907ee2a1845c8287218c0f3892e80d301a42408260809f191c2fe4043832e0b743ff400780aa0c643ec8043035e013c22980070c72238a003c3190fb20a7418c87d90f96050c8bd87cf0096004c00c8045008e1efc30683b30b8a02243da83e107564bc47f08eab1cb6366c70280071fbd050e2568042809f0c643ec863d06321f6402184ad0d8d010e0a1834f06321f642f780550096005c02b81fb0086155c12e903d246e08b432287cf0b2e1eb402782bb029e4f6c15287d284bb0c6431e87d8809f08cc12e826305120bda021c0430fc21e940fd814300aa015c471830f0ec60df43d483750f45010e0a18055008a011c02b830f06de18a43138df7009e010a1b7c05700aa0c3c7cb81fb86de114c3d888e3028615b41bd87d303f6053a229c14306321f641bc837506821f840a787630f490dbe0a180150026414402387a3008a0b720a1c45300aa0054009836f035e050c4a0445388a6120403482a688a71f2c23f87e106321f6402b814f06c218f46d287b70f4a0adc24b845288ff0c643ec863921590dbe1b7940f0f450dbe022804702ae134425184ea86331edc23f87e109a615843bc87910e920c643e1849d06dd0c6618c8469242d138623b831889a7011402387a309a244c416e44d180aa06ba1b7c47f0fc21584025804906de1f4c27985050f9e16dc2a091a086df11fc3f080550096015c1df836f0f52238c187837506ba3e62251c157226111fe02a847f035e1e8c31d8045008e1dba23fc63b258a42b40a7837908821ec21ccd2c723aa10e422f85d107310596251849918a10566a1f886b02ca056477244298582330c21491f688eb1414a274467871642ac80544658aa20ac4aba81b704b9117620083e1231511662308227081e21bc8c4445385463e020afcf1d1dce057c7dc44458b9a2ea20c0c1a3024e5334348818088773a8c0ac8f2488670cfc93f40c5818a11748f2442989ee3242211c597166910363fc937513c612644e243ff85be02521f9c059029d099608683db04c9028e051869503550f7e7c483df094a3e1a1efc3df1d26011c23484ad00190fae060818323950f7e07583df1e223e241f584a51f163e1c22583f3001a011418c87ff0052249c7be43f387be3e242528f871f16112c00683190f850fa69de83e887d70fac74981651f150fae0d083eb008e00347c443eb822a055c7c5815f20423b6a1f4c45901290f7e2568f88878b23c417943c38a9e0a9a1dec92517890eee4c18bb6875b016425784a908c200a4930800a84f3157c0f38278818b031432e439d801a12e21bec045008e15e21b5c36b07190dce1dd84fb25110db6250946b2502467a19bc63d00d50c66023913c85d702ac41042918a0a43fc98e9390846b18e496241538f164952098c235001503fe0988be30c7a04c45f182eb169e26bc07f87ab005103fe5e3813117c60a442468bd102a62f945ee95110e5a43641758b4f045a2ab44d78a4501fe408c5c0429182622f8c1758291169d0bae4d7813117c60a745e882d1178e054c5f28059148a42bc3dd87908523023c5d4415382622f8c175863902a62e040358aad05222c14376821f23522f840d99307169d0a460988be302a60a4c5c0415382622f8c14e85ce8263054c0988b81066e29142fe87830efa1e2436790330c9a1a820a9c15302620db45f285f10bea15042a48bdf155a07642b4831910660ac41a383ac82a704c45c08b4f0b860cdc52281530d322ab20a9cb4f02a60db45f2863b02622e042e185d717c207ec58290f109ee45743b686e882a70db45908be482630db45f2863b0ad216dc19b8a4502620ddc5828b15155a15440a9837d06e60b1ca1b8291073a4cc41d1d1d303750e760478b05115e0bbc95d81cf1eba1cc40f3905317c10dce1be836d17ca18ec1b9437d86da2f9431d85b702620ddc5828b15155a17c419b8a45064a0cf45a78309135e0d1c15d8065292e0334a0b413186da2f9431d8337148a0d6c2b485f102623e8c18482e305ee415c72b89ae86db26bc19b8a4506e24fb419b949714890d962e185fb06e21e0c3be87890d9e3ffc326923f233e05941c643378bea002c4d7431b830e50da18ccbe31702110458242eb812e0baa098c35b02ae26bc0d18f1f20ae3e3204cd1b702620262175c029135d053e0a7897512f1053e2218453029d0ae62768c3c856b091c1bf4249825e3c0a11ac0590fba00a2107c11702221472101c5990b56)))) (q (q (q (ReplayFast.packedGroup 6 0x36c581800303ce4c4c5e88031169a0cf48da943705920de442580c9148612540768e8c8063000c9898bd101b62c0c0088bd705762cdc5e2400380222f5c06d8b030abe2f6c1b090830f221b3c07a801101b62c0c5ed813d17b2000c5bf8361028200c455541418022036c5818bdb04562f5a018c229006104f606d8b0317b60d840088bd7214e1e44367814301eb0c345a640db81b62f4409e80c901ea2f6c24989ad00b21f5c52140f581b62f4406484070bd605045ec813d169a00445eb84bd057616f407a82351485050609e8b4d0b86036c5e8801117ae12f4064875f02a504f606d8bd1019204f40a08bdb29620ddc5ec91b5155616dc2a492ff1789050609e80db17a203243d592a117b104f65bf83050192036c5e8813d17b226b411a8a43092a060209ec0db088e2f4206dc0db16fe000c0a240db80222f5c06d931317b6156c3d58bd90ef24a042db855b06ba154ca7d916b09ee2aac8ff8bd481b705145a680db00222f5c521836306ca2f642a785bd0aa6429c27c879117aa172c4434011828207ac5ed800316fe07c45818239002204f42ed8b4d0ace0c2406d8a4306ca2f649e183c303c20ac41a090930a5a4c6c957846483c32f545a6836517b22aac0f0836883e307ac5ed8011169a187c3c887490dd213dc0a9827f178907ae989801083b714142a684750e264c74a0d401180222f4406d8a4309421f5c4d6415381b6290a0a0c14117b2050c0a0824f17b1050e5ed80030f562dfa0a0c1410286054c5ed952329722dfc2208b0282a70ef4064414382862dfc2d88a428287290c0a08143028b4c4c5ed41438bb6032411083fd0f0100460088bda82832f4406485b700222c5c5ed410d8b720d5c15e847d0d364f2420f90cd028a0434371876b038a0e2c37480ab09fe1afa06dc059135903260918c2501b6032461341239392048c0a98b6306862b1c0a0814282a702545ce82d100b2297c1aa81a3258641f20a1c0db184d048e06d8c270286048c52f414381b6309c0a08ac7012a2e740ab85b1184a18e411689c9027e0c240938edc828302545ce82c106a2442c36c86cf02464c4c17f8a5f01da306a06dc0db012b02544e440af815e471204ac141012a2c7c0a18c270c3e1e3c3238153184a49448958769158d054e0a18c27012a2c7c30f87930d5e054c5638ce717a5054e914814082870504047814305e6076a0a0c14300b2054c6138141184a18e40358bd3158e0204184808b1afd050602c8a5f0346025458f835f0bea0e3437286470281054e04a81eb163d050e04a8b1f02a6309c4e4814303d7016452f81a31549050e0a98143184d054e0a981db819230920a9c095163e0cfc1a08b63158e0a8c10f81b3049e308a064c0c92626306a04ac095184e0a4c0a9809527a2309a0a9cc250192306a04ac9c9012a297c02c8f0b02870cf419f8ac7184a16dc1c88bf4812b0fd44e440158ad64fdc163808f047217cc2a88107056208c49ef91b1002a4e0404a8851053103260648c2706ba054c52f94050f2e19340a14153888617d400589c8819315a4221812314be16dc223835b01da2e740a98b1f162a2b1c0838bd302da076c5b1808f058e50dc19e841d03d60cbc064940c83d70cf474e91270745076e9219123201505b631d91b52375054e52f80ed08860ddc31d8152824718ec96292fb215a46a41bc8122828b0af41ab9193221d050e9e289c8828330948058bd2827b159c28381eb23f104ee23b813b2626274209dc47706ba11a409d9083027a1e4c3c8878f139e1d2480d900913161eac4ce863d045a26b44b094cb289626ea09ec4770b6e04ec23484e2827715844dd412d828204f44aa813b0efa3ffc0968957204a25220a0c12d26e904f60968957027a12344a5843d129d04f60a0813d0c7a2ea48bd8597127e250c4a881c70e7213dc56c90ff20c20b920a0c1410aae04f44a1812d12ae0a7431e894b0c2a0d044bf8944828312344a58337128a04f44a1812d12fe255a09ec13d127e0d0c116814109b608c20a0c13d127e04b4a578918827b04b44ab813d0f560a744a284c31296088c954894f0802269209ec5bb053a252a09dd00b128d04b631d92fb025a46a44a6895312920f3c83c412d825a4bec4a6412d929e12444a44007800e0e72078c00701e1024e0038092820b001c0ed400d800e0032013c007004d02be00381f080d3001c208405f800e145202bc00717f5015600389308097001c1574049800e4dca023c0070281011600382168087001c20a4017800e1cda00ac0070e61004e02f8007820a004c8988013002e17d40038055008a011c02b80590016138430687df124e04b2009c045008e0dbc02a80570026005440c830f02d900561b7837d002e17d400a87e30e6a1df47ff80af0c3e1fac3f28239298a0d3c84185610fed005600b82630fca187c3c7864723e21f9ca1b8394802715b40038045008e4c4c31d90ad003204f40098069002a0c943b7804b0092202c3ff87f70fca0efc0f38f5e802b012c0248045008e0b740218289101609743f24013827a001c98980450c7642b400c80170bea0054009804702760b74130413d800e4c4c31d90ad09a200661bc8028802f041400b8019002a004c0228047027a04ec16e8810827b005c00c800700524c4c15241058032041200bc019002e04160038055035e) (ReplayFast.packedGroup 6 0x16dc096849521ba261a01ec12d2626263414e8407092a262c4c390470e4e1c5c22a40358bda016407c80c900e64db2017c5ed00b200d42ab86150c1e0d042e680e9005e00f495a9057019201cc771403d80f63ce2017c0350aae1854074825704aa4b74073807b0c1e1734120917b04ce38c46ef8f0d005e3c1c06980d7007a029410081cd076a3cba0e6c3ab074e0732133c0350aae039c30785cd0bda01648bd8c532a3903a601a85570c2a0d042f68059027e22c4073c0350aae183c2e685ed2692039a03dc0350aae183c2e685ed034201ec073d34518be039a03dc0350aae18541a085ed00b204fca874035811600d40d094eb006a068446785ed268a17349764035806a01ec79c80e90bda111421340e9806a03a42f68081053a45ec1da865922ae03e2074c5ed0b11008e2f680e301d2008c2098570849304fc124426389da3f6a130c261014a4e32130cdeb015234ba12ec25b0b22211212dc2bf2861093e05088d2817b167405e420f8b7a4a8a08fc11f041d034625280d0849b096c2734245892e0b5a11ac15704cd07ee17680e5004249cc0fd41a5848a33e446e82350349091625b8d2481434b74050423585c633a210bc71f042d08c623b8458845b046c21742238b4216ac23140a1845a12dc05082230d4a2292111c2230612509a111c223014108b605088cf03d6088c1718fb68447045c30940bd8b4a103c05e42178a0629da050c0a1085608ac10b8223031a2a9c17d9413023a1cac0a4cd77029238ea10bce1702923542050cd5d1c42033403d842b0292028410b8aa7045a39d417d94131daa0474395422d819a01ec050842b045706249b142178856063411140a1819a01ec21580a109661212050c149019a01ec215822d046208d473a82170292033403d842b045a08c411a8e75023a00fc1838ed311a6028411587550cf219c49728f00846b062c82b42178292085a118c0cd00f6234c116807b019a2a9c115803f0856052408e81af00b20b441708ed304624d5c76c4231814209cc100822f848a0012116c07b1f5d08ae0ab80cd00f6088e21590572825085e2258efe83d707ac104c1051f9d07f61d893b1075d07ee16582ee83d712b47e741c7822e004a004c0092721071633683ae8387103c1cc41519f3e05ec6f941358a4204d4231414ba79a1cd2078c0611859033e06789e881b303644ec8c8f13b6267c31d85b70882488c8ae814f12c61db473d90f081b30a741994027866a009a06ac40f08b21c841cc40d1895a03c2067c06113c502165bb917b16f501f65de917b1785018e15882332a8901863248003010a2e94031807d03f60aec0ed8c330a860f842e3888b20221e143c187890dee1b1432682d5265607041f6807b046e551415082b100c227440a58388810b01f40fd80850996033c38380d117b626e4200883681a3033c379807d010a132c26493a8810b0214067c1fb057a171c06784bb0bd6100435340cfa0661c8c4e8805906ce31c2042c1fb057a171c882406380fa07ec2e384c7097617ac06780d90802034445e88b9156a2e2c2a281c7057a088c27f808522823d84102806301aa478416c408588020212031c223038e151420086550cbe018c12680858cc61ab2031c397010a018c1f281ea81a3131c06780d903f60344145873b0a860f841d586f881a3033c0fd84c701b203444b640cf83f6171c06789d1137225b40e3873d0515033e02c81fb019e034456681db14ce020461981290346311a068c059207e07f450340cf8b8e2f6c55a8a4d01ae071c8e386890d8a0b6a03fc4950ba901f60fd85c70412000c2a1807d042e30ca03ec209000607ec0ed89d100b2299c5d2812f057a150c47388eb0b8e1c440d183550e661a149a384cd099e054406880cf07520e940e181c500fa01fa104c1fb041226e402c8a4d045e2fc431e91c70d161a1482190f717163ff40358ab4842f17e43c187490dd108260fd90170e761c3c1d58401106e0a120fdcb5316d207ec3949429132e01642d441fb96d2150c1d583e1208107c625c846903f507ae2008223057a4f2c18e41e18e0a09e44f641db8f5603e607c863d200d048e48a92b511ad03e607c81230936125c5278059137503e607c89d10246016453383d313a2016453381a303b63e4c82b8f2483b7274402c8a670252068c1a08acd170a2f6a07cc123078a18dc07c834126261ac40ed830903c204b44c589c7139a16f425e875e81f34c4c18486b101f207862f78347164242b42cb83251752060425682cc81f304b44c589cb01f2271a0d9d26109561f720c0c0db269200320a9d44307ce0e8421b4145895a04120a0c5b70281050e2488495146105064f290ec827b16dc8bc915880232be40a08b01027a2bdc0a780291416004409495088283050457a813d15ee18642f1814f0052282c09f8495177105060a7829d15fe04f4014814113ca282a0a0c5b721da2bc209ec13d26262c0209ecaf3027a2bfc57c829d10922bd209ecaf126262c0461485470b6e13b483640f5857e213c0bf891481b70a7493d40318e420fba008c2091255000e001856901b62c0c0088bd70c7600c45bf835301ea10a455540f580622dfc06d8b0300222f5c1518cc28063000c31d801117ae036c581855f03ce0d640188aab0546087c87c81b30d662d3432393070e6a2f62018c01117ae)) (q (ReplayFast.packedGroup 6 0xed401d84b300462ea49c583d9044e051c691403b90fa2ea42cf859d0b2e18f4040803b00d617bc09a808b0bda153c1a28017013e00bc07a8a46813f059c4d8406b8c7a02042f7806b013e0e04063409f827e0e0c04f815d01a600bc523403b8c7a12e443e85ed02ee0a741da8081028e55bc08d8115071e00ec0cd806b024627744c789a1021a278a0cdc1471596278c04585ed02ce000c07f81b3033653aa0d9c36d0259059e2a785ed005e3ce40968345002e382447d8167059e3f6a040c081159202043d5805913c502060bb863d01021eac02c89dd053a03244d8830907561dda0c0c63d0301020631e8081030303442f6408181020a74064897f04f102060408059134102060bb863d0bda48a424689a115462e0c04080c917620eac31e808b076a36720bbc63d01a245ea0b2d1870e8d04be0ab8146824f439c31041198932126c41541138226059460683b71831044e53b8177150903a625b83de81b70cf40f540c187d64afc00340b981021afa000c5b705820d44223918d22ba1b34372876d05fe0e341c585df015608141ed8000815f05c40ba8dc0814f0b1c615409b8a420304935825a80f33b8c3b98fb28047036c03c84b9022e008a03cc48d030101a605c806880ef023c1ff406987d24c7a02ecc7114690116093812f0df9010e021845e807300e45d8812714e500e6094812f1471009e0eb8012802b00541048039002a0b1c022809b238a01740578c2b004e0bba02ec0150411011600a82c9058e419408983388073415c9cd84d8802b00542558f90802f4514153809e802b005c00a87ab0072002c46f84ab1f9900e62bd857f0b0a005c00a82c9058e023c93e8045028e017417a84d503a220bc1da803880bb0b1c00b927d059201142bd857f0b0a17cc10881b901d2148c9db40458aea15ec2f980770956023c0a98489047a1e8403440278426071a00bc63b04120b1c3b8939b185500569898045058e005c19c85f3002a072c95a9540802b009c0228229058e005c19c906500ba0b242998079014e136417780bb03a600541c28191059a073c95d84f50a15029e998830e808b01741638027014e046402282ef03a24d5c10c9572808b009c0538119058e005c19c805d229a41941c2867d0be6011491a904b05320afc0094045a0ca0e1433e82c7011e3c3c3cf8299008a0afc9ab81cc823317cc00b81cb058e0ce4832867d070a04248a681e9040e06f40e840a7804e0b1c00b833920ca0b240894027858e005c19c9065059217cc2ba857f0912009c785819108c20b348a3828f0799009e2f980170af616142ba82c720ca01742268013040e4ff200bc01704720e1400b805d058e47d40098027055900e67c982110499009e05d803904220bc200bc2c7047208dc11f85350a5e0174164801701160344009809d057e009c10c8587096e3c8c7de83871ef1009e16382bf03f2009c8fa823d0472023c7bd844309b20bbc95b8213083611641cf818303be029c7898d7f1ee23e54015882081370b1c15f8c62802f14bc29a82c7002e0bbc2f983010592017411b82390c12026c198823d1ef608fc00688a5013a2ecc0a7409b8a6a14bc0c5846120aa4e8200bc5350a5e01749ab830f0432161c25b808f00ba14bc18782c726de0cc41a780170bb608e411b823f043a0b240d9904f001a22940a7809b24ba25b415181e08137187c3c786470136279c39a865881374a0c2dc89eb12d20e444e0405d8136017411f8239023203cc0ee83311f2e047404e819683bb03cc11c81dd09b2045ca8041dd81e60474a80411980ba08e411b809b059207741658119023a51241dc800d286209b2165c09b1f2d07768df805d858e0ce4832809b05920174089c187000d01767b682c70672026c02e82c90be615ac78581d1037a0774089810f0595044e0ee856b05e2044c165d14d05320a0e14f846083bb15acab8914d0b060a620dec2c70672419414181b72096552400a81dc81370b24163808f0be615d42c2857f0af60b2c08c811305ea06f419c848900ee0b34785809b053206dc825804324190b3695d91f9059906f6089805d046e08f411c81bd276e47e48348460859715ec2ba82c9058e023c2f984d905de043c070830105950b368a38460859715ec2bf85850aea017428c8461270a4edc3cf802523f20f2a0dcc025003a06e41f38488859312942588fce840f082c10382ee857f08543b042bb88ee225a157c2af06110a5608e830923a64d5c163938b04160a52157c08f2a3d0a9608e81a10612474c9ab82c72716082c552814f052b500c1ba92d905290a6e25b91c482df0d74184883b069e0a2c0b7823906b60cec096818505360a8413b429b86120d3c0b791b5051625b49fb81a1067e27bc2db915921560e4a149c34b03d505be1ae816e85170d640a7426da6324fdc163814f233a3dec136428980b228e4513933714c10a1629091d484ff0474309427980b200f2112c23b0812089414d426788b2051a0fdcdd102f639d20f4c52715c506c622781b0839b4e1c0fd419ba68a233a0a8c1e90d3e2a1207cc4b3087103a684b83ae81cf054474b40d782923b52069c15d033604b203dd04f007d00f601e8997130e263c4c484970ac2428484c8995053a262a01ec63b007a4c4c4c686b1258a46a44c2814f132647bc4c4403d931e4c4c4c6803d132a) (ReplayFast.packedGroup 6 0x7d436b9572830727f45698a8703ce2ae404882351eba10c46fc416d8c7602dc2ec85a7012e068c0c1816d150e27f48ca8ab883470d6c1ac8a12830700ec8b0833a816f175c2ec816101fe18ec35880b703060d6c15181a308ce07320d1cc85028205920c1c1e102e705040a740b783d202dc50941618c76430209ac0f103d504c62b585510602018a086d15905464442066c1890b6e12ac26089e3137204c4066812d0fb604344ed40cd860a26a40c485b713c626e487687830e92177c09886c50f0a1bdc26084ab019a276c46f90de819b26e40c485b70386033409a8e29007904d627b8189011e0a3c042925d2762075c02f4131831216dc4dc90ed0f061d24a43406f80de00f408dc33d002901be2a881891372151c158856b046e17cc2e185f90f061b1495181c106025512024d16b072655343b3402980522e2c5be8135124a2e0a014c63b262603fc0148a2f01da4a7424a8b8280534c4c01489988073278c0498059009200e456e9447159101260498059009201bc56e409394f203e408d8093026212e412581c30a4222ac8a688f2826329e40d180f90236024c0a38f36823712c408d411f922a05f443d411b94f2068c07c81eb00922b7408d91cd1da20eec19e9012823729e41ad8f2c81f703ec75a8c751d6d03ee07d8fef08a23fa207dcc751fd503e60b092530f12193407c8add0072432207cc16124a61e2432690c900b22b24079c31b236901be0f5833d1591012601c8a7902c215244f285fc807305844f18059001600e43c286b70f061d243be9033009203242e0824b0f121934120806b0bc247642348b33000e0a540748fb6809305848858bb7058e0a3c62784250b6e177c599916b09ee3c2ca018c4b027215ac2a68c732886105a01cc73502c100b653c84b3094a12c423b819b0b6e299c23c84690802004c52681f114fe153402b812d02e628b404788b6803714ac29c825f04110026458802d116203ec044801b003e3f3c045825710ca0f7c96e800908323c0c7048f4d014a08040798ff1007201241eb879d1fc501267328ff125ba19ac32881c52a3500e6168827f1f6d002645880fb0112007c7e7808b04b203e400483b1085a01249b78fb6801322c407d8fcf0116080c07c808900de007c128825723b60ec42ce8008805b00e40168477038500b622180390112007c7e7808b04ae21941ef92dd0cd60ebc0168fe31cca38247a680a5040203cc7f8951b07ae4af2079c4b301f500e601c88c70972046c9aa403981e604c404580890036047c234847b045a038c00991c9286e074c7a68fe31e0600e410b84cb18c9047e9cd84b881e711dc25c808b023e022400f801b01c6023c8c483b1002614248ff403b847246da01aceb9006a3f6c0c584b8806b0d3c82c80f3006a060c01d8f02836307cc21d8eee8047008c0d841138046044a0a8c02302a1085e011821684ab008c18f425380461d4a005c023001509360118ad08493008c456423f8046227a11ec02315dd089e0118328843b008ca62421980461f52109c02310b9084601188608413008c1a5420780462cc20f6c023167507a60118a6e83c3008c59541df804630120eec02314b1076e0118a1883a3008c4f041cf804625aa0e6c02313b1072e01189a6838f008c4e741bd804627aa0ddc023138506e601189b6836b008c53b41b3804629920d2c0231645066e0118a848313008c4f7418180462a020bbc0231631059e0118b3e82cb008c6204161804631420aec023145505560118a4a826b008c5c4412f80462812091c02314f9042e01189e681d3008c24740dd80460d22043c8091fb101b6011848f08ee003201dc03b1fb601b40b78fb680db021c25984b703124d2c09281ad0c2604c4168808f23aa3fc47048e65116202c4085806d038a03a4a8d80a504e603743328252810f12dc0f5406d8046021c12a806d115904560dd812c816718041fd8782813f4c4c04f813f016607b43688023124a085a059cf0509563bfa04fc0b3013e03447fa409f804612ac08a8a85013e12fc09284770462148414288d7011e047c3094115804624943a98477021b08c407ac521038502ce0598a7881e3008c1a640d38de20692067c0a10781031e1b890af0c4a1e440b081548167008c6528a76813f296c1f184870c961e1c8f88735225628b4503822914fd021623b800d0f324622040c619025d01f63098479036901ae011829280c3008c1a481ea80773edc18482e303d500d61a7889d26ae3eda011c145004609f45d4402f868a07aa011c181004605dc31e85f501a200ec2e6803503b600bc030808529e2033a017c1810076173401a802f007a008c0ed84010b6a03442f581770c7a347ca778fb7055e0a941a0930d1e9a0b4c353876b10524022017c03b0b9a00d40ed80d1030218f4a7880230076173401a81db01a218f4017818100b210041fc8a1e806b00ec0688181004618f401a80b300b200bc09f95670302016451740358c7a05dc011818101a200ec2fa85cd00fa020403580350f721ef4086803c80d718f40bb80230302034401d85f50b9a01f42da806b007a0af420083570b2902062e6809f010202cc5a387a70511027e01a89ca810302044bf8990810310040b2828880fb0184078807d010a4cdc067406b80b2092201dc0d11751008e068863d0bda05dc040829d0192))) (q (q (ReplayFast.packedGroup 6 0x53c02c80f5000605147db414786ba059c0a381df02ce053c2db85490bee4fb402c816702ae0044005841b0e6a1e0c3a485b708860a3c42d814d01b23b5c2ef85e103521a720a3c14f00b2059c0ab814701b650dc2558191001608c4008416782ce002c0a7416787e60b1ca9181670be60d74103816702d207b491a81a5109205da0b4c14f02ce05a40d381a90886084c10892450f221e3c3cb8749213619341c58177092e0f8ca8883730906162c37a41698f36125c0bb4147a36a0fca07fc4970e4903ee0c2813e81ef18ec25f40f58c7603da076c24d013d02f62d580bc81d318ec85d401d803a135a051c169014503661ae8bbe81ab03b40e640c987e2116c7d640b98cd21462021d04b036e176c1e38042816f0d743c887970d9e193417e838b03c60a8485e40b39fba382c0bc8ebc813f02540cd408582da04ba016c0851fea12e40168146810b415c7db405d810a01cc02e85fd0efa3ffc3ad8a71005a04b404f814501ea099a042c31700e50176046931303060d3c03e85b70bfa1df43919033025a4bfc02e407d80e6021420d81b500fa000451b407d948e06d403e80b3030629e2059ca690b6e5552042c0c9010a01f452381b514d218043c187490e1615342359003011e33f45124085810a01f40da8a4714d602cc5304085948e01cc0da8243019101f605b840f010a165c04780b900da01f409640b9816e11dc06a4085816e051404240b7836a4c4c0198a78812b060c039812d262607a431d81b5027e085c2488f04810b11dc8ea8521046101ce0398a4f03ba290404a8a5108e602142a68a54812b01cc0ee93130066296a042c46b03ba11cc3008a550f061d242019009011e2882039ca4100e629449898a5b03ba16dc87687890c9a1e0c3a4841b0fea1fc41ae85df0bc23b5c5df820505d501ce0ee85470b6e1fc4039863b14b617e43c1877d0f121b3c3a48fff0c9a187c2db924506ba177c2f08bbb1dae2efc1b583db040a112c05582c280e7110c0ee85b714a643740a390bf016e03fa019c12d0023004401985b70bf61e2432687830e921df47ff87850dee3fb42f085df07b60d74841836b071a0e2c2b081a9040a1fc452987f5148202e4844403386ba16dc5b393ed00b20e342f081a108d2005408d800d0066022c19286a504b500ce9f685b716ce0e341c585e103420a84234800d1122502407d40118022002c039835d0b6e17ec3c4864d0efa3ffc3c187490d9e3fb401989250886429c1b58b8d111a223c21085df0bc22efc76b82c5040a11c40d49155058501ce064922b0efa3ffc1ae90830ac213c2024c0110dde180c04a401180fe0044024922b0f121934a4b861900d600cc368406b946e24945184011802204fc03f821701d23c0a024c0c900661bbc51940118c3212ac09f807f0702144400880c900e63bca008c07f027e186425583810a220124915877d1de602847de8fff008a0824a6990e30021012610b8ef280731e0c3a4804e800716dc2fd87850dee00e42f186c30236017c4158873000500e601c85b70bf61df4819947f0f1219343c1874903d6036403585510bbe178427b8469010a001c0d0804881b307ac17094090b6e17ec3c4864d0f061d24047833d00be476406c85df0bc213dc2349391000e12b41da951b16490366045829501d253aa042c33d23fe333a02fc16d03be03640d181c50bc603342db8acd00b2002c929808f0f0a1e0c47086f70e92177c14784f715ce45ac32c93b103ae2ad402f808481b3077c06c803883bf077c929877d1ffe285c55d41df8b6e494c49287830efa1e243a48fff0c9a187c41188270bc2177c1ae8ed7071a0f6c1b582052925072e4b292a112c507160d181c50346072c2db835d11c217ec3c187490bc211a4003829501a23eda0e5c1cb038b0714027c5b70bc211a400381a1177e0e343d7804f0dc9072e1ac835d152107162db876d0ed6191c7ff85f90a1a1de43d741a382da0066046863b26261ac400c807e82db068c0b681c525c21b920e2c1c50396126c32793d28397525c4b241c5a92e25b20e1c0b7217d068e31d806b030702dc590416d93ee05b4503818313fa03642db922713f1060e0b69313140d05b64ff892513f1050602c807e81b3036404b8aa30882111ca618a8881b325944ff8141155d02be4d180af03f501fe0c181a302da06ec0e880d907c602341a781c3025a01fc39386cf058213720e1c63b011a0dec8d4814f23de06f2066c63b0199068e0c181a301b34c4c06c41a3888e05b20c1c30502d905ce80f87830d8a14920b6c16d135226640e5899b214226820b6c1cb0b6e18ec8d4876700d601844cd855d25f603641df860509ee13e4a404165811e031208ac5d1052103fe0ee8a51088e28c207dc80f272e096a05bc5f1011a18ac17b837906ee18ec05b8007094a17648f28115119e0c940f540b7811a0de42ec926f016e175c25984ad079e03ea05bc63b218217640b68379016e0784509817301fd02de2ec863b02da0de42f8862b0bae02dc1a781830aa2026408383d1034607141ee8165038507166f48f691ed60fc4528817b1eba46047474165854203fc0f3846702c9070e31d85d70bb20f7cab080ff09ee070c138826f04d2320c63f81c503ce05920e2c5470e961e1480541c399a237a47b48f6b199a09ac13a83f103be300c2a3904c8347) (ReplayFast.packedGroup 6 0xb740b28017026900be000802f0a4201140178521001a00dc25c402fa5ba00ec017800d085601fa017c031007600b40b2802f26260e0201dc145009a00ec00b8040807705148a284b900761222020c165008203c401d8338808b22cc25388aa80630114016803b006200b401d804b0002558c19081b0809749640174045808a012c25c8435006f00dc017404b808a012a026c8ab0001012e0478001018a22aa022c4ab000222cc0b2800c8083167c06240378af60792018c339005703c400bc11b002e0164015828b006200da015c02b0062438a015c05d002e025c018811b00b20c24020822b008a00ac14540458062046c01bc309006e3e8a020c01700620104a80805d002e025c018811b00b20c24015c8df008a0ac42b5802a808b001c23c804b00a1010602e8017012e046c02c8031061208dc0c2833b11be4a1c25a84a91f6d00de2558f9c802f08dc02e811b061200c400b8001006e0104022915f1be501160bf816b1bb101061f58883239500de073817f02fa36da018c11b061200c43908037000201149cd804102b1011601b8001023600c4390830900ba37dc67a81170c2600f403280cd10b100de08d80310e420c2402e831302ae01641ba8003009a01140d08187022e038c056803700b22a9406640379dce37e474e806702661a0433b84b31f62112c01b4045809a046c0188721032e249c6c88045000d01361ba811b00620c241208193031a01342ba806b020d01363908ee71d3a3c749a193811b1100c6030804d06ea00c40ca818d00e6046c184810302ae08dc2f9824126a601ac2448f1d017e3622039c11b06120212035c075013900c6026803100ba018408d8309062601ac0cb808d010a017408d830900e6001c78e80c9116a028a039c06700ba055c08d83090be60c4c12084ab0aa215d403986830cfe198434b808309620c0421f81ab1ac9023608d8309011901ae0ab818b010a01ac046cdf9095637d2042cee700fb12ac771406b896e01aa039c1330162392a035c0671c9a3a7405881330d0219dc3aa844b09663ec2026c001023600c401e805d009a0e14037806589360d940e84061823608f40f580458aea1614022403182360164000830900c212ac035815f00ca00c496e885880d7000408d830900ba01040608df902f63a72030c11b00b200041a7830900ba01846fa817b1d3200c404d941480c3046c18492dd0082504a02ec05d0956046c1848fb280bb046c803404d823617cc2b4809702c218ec0748551013200040a78309007a33c46fc8091037626f44df85b70ebd010619292dd017100ae2bf811b061212ac02c8157020e154411b85f3096212dc1809545009a4aec14581ff1b023d547b78fa11f363c5401580a900820992026cffb0aa22394112804311be3eca022c2372a8217cc2a88300802f154400b4033864a0052017c16303320002016c141027e03740f5802f028200040168721036100be016807f09562362016c06101ba531c03f8141000200bc01680318222184a017c06100fe00bc6e592dd0062045c257803e806305040d7402f80fe050400081710c26044408b8db925ba0c2a016c17502f639b2014c4772312108c21c808f00610006014802d005e0004516402d805a00060c18000805b00bc014802d012a1924533807d24a61e0c3628749041e1ba40e084f707aa29fc2a0805c805f025403e892500e500b604a80850b6e01cc1c88085005a00cc0178045012a00a439a87830d8a29c4324805b0bb6299c08a8a7e808b01cc04a87350efa3ffc3c187490a9251ac8468a6700ba01f2019c02d012a00a404285b7145a0e44510402d810a000401480950b6e00b4046834f06ee0434504402d810a00bc04680950e6a1e0c1a781c8800300040168a3f005203d2016c00100d60252014c02d028a023c0008095005228fc022803308ee04b48ea80d324a6037c0708521250e1df49c98656808b00040168a35012a000401685b7005228fc58b8a36805300a40168001012a4c4c03e8a350bfa01743be80730286539c5194029805a000404a8547005100b60c18015012a0cf4096807d010a15240a2805d012a004407b802c80030254026800106a20b0441e8313008a04b2000c09508360002026c5b7012900be04a8085203e1e0c3a48549005e01f40268a6d28d60174531404d812a4c4c02680331505013604a8085203e1e0c362804d00b629ea026c54d264500be04282d1009a00bc31d8095203e1e0c3a486e909ee4e943be8fff013e491404a8a3f01da29fa04fc09f012903b62248172809b12f404a8085203e1df47ff854900e6060c03e875b00ba0134533409f806603da04ac095013e094c0da4095813e04b404a815d036a0914039409581fa048c0768095013e0d749418181036a0a3c20381e8812b03b40aa80fd0246025404f835d250606040da8147051e0f843c7815122fd03f607e812f013e04ac3b181da825703b42a681470f1e426c3c887490d9e027c1ae82a707ba05340da84830b16164c2058407080204aa0a6c0950225051e04a809f06ba044c31040fd81da08a42aa815d025a03f4362925f264606ca07ec09f0f221de42b0807281eb18ec0304003829e059c04b8147166616dc0058059058e023c2f985fb0f0a1e0c37b87490bbe13dc08d8a91000648d459e916b16724e1c07e8b0c8007)) (q (ReplayFast.packedGroup 6 0x149cb9431047e199c9ab8037003d007600480170039007e12e8002803b00149cb80b4803703bc001400d861203c47c84009800a04fc002828d000a014c004802d011e002c8eb8157002212c42c292b5075e50c442283c9016a0e1c170913500c623a2004c00504124e5ca184005800a003400d801d286e0064255801e800b00140a28008801b0064068802b035a006c00e943700320034050802106fe345441684b70419008625b801900360074a1b80a121c6098a00fc00511b210ac00f825711ba04c200fc00509da0dfc407401b8116006c104801901e20b1c0068249003e0014015800b2806062c0658003006a034401d8005285e093c13780210b02035a010c00523a607bc0a48ee2803f0014045801e80370014444808b003a00ac0028c2b035a0034900800b0032006c01f84a9250e062c11590e110d2004a00ec0590055006e002837f0571003629d8539001a006c00e8005004a03c41048327047200d4010802b035a004c35d829a806b217c15b4025a36600140a2803e804314d429c852f000a0c0400fc1450855007600b8247003213b2006c0050032007400f802104720cb41c28059014e2364090800c8043006400e800506fe08ec0a2807a803f14ec29c801705690076191837f0466082200dc5350a7214bc002801b09560c04553401b800a051429a85390a5e0c044584005828a001400d8117003a0164005808b0026231c04481d30052007c0fe8057076100769cd801b8036000429080ce8037001402c800b011e006c003857f011615d42bd8301050e16842d5935d021e117c0ea91888037002c23b935d007100160158059011e028400288a515620b7c00d800b032e03ac03485850069006e02c8005114a0b8c16f82e915620284047800b032e03ac9ae810f00d200d491a91890afe07f4009801b0736131410d4005814201641688157022e001400e82611b1e37ec7bc8f9105ce0c3c3958f4703f22ecc117401d800a045c9ab8f90800b12cc05081170016001400d805900320b8c00e85f3017a0884010818b0646176c14140218016016416f808f033e03ac03484b7006900761bf84ed1f39006e00e8058800b016417182df05d2045c00580bd003202840478847003601dc2ed80050412500c001803d03ea07dc9c8802500420ec401480e4807b3dcc6fa826f1eb1001602c82d102ae090407986c92a8a0dfc27684051e9637fc7bf80ef014a001200dc5f3003500ee23b851c804711dc207848a80230fdc0088022807302840cb401da9560952007c00f03a206ec00c81890082000401d81cf009255ec3c986b7003a09ec0a7401d801e00640c481d103760124abd878f213600e41f180410002126c00e803d018e4eca01cc00f03a206ec1f18041000200640c4849b039a00e498a401d801e07440dd8049008a042c2b5807f0be608e402581c7003a023c2a68109003201040008189093604ec14790a32766049c0d082a100da10240a9404b801e006402080010312126c2b0804e808b00640208001001e062424d83e32af61e4c3c886c50ac217a401d81cf097615143a58045009a012c0e3804f8c8206e2026c00f0076073c02d803c80970064007807f03120a3c94181bc80930104000800f00320dc40c44045801e0734203801903120104000849b0076073c10c851b043e188c3c887970d9e1c5c32680d523d2115c237846d1dae187415482ab0b1a0c0c57084df0585010603f8041058e003c00c818903a20d74022814f0472500c1ba8125037655ec07f8593016d01160078019031200ec3b181ce808300ec078800f039e00640c483090ec60d747c68375029d00e6092802a801f0104007807f0072005c0e54041801e00e402087350efa3ffc3f98bba808300e42db8391137d003e01c8443001e01fc02081570f8a1f2400b835d12ca4fb406c8ed7009204f405582a924150106000807f0072186400b8045081a052a007c07f0082055c2218039002e077c007841b00930d742a485b70bfa03649f68783027a0e2c05587490e360f6c2ef400f80fe005c01c81df0a9201042fe877d1ffe187c3ad814f04720dd410e81251376248c007404180fe005c02280390002126c6848bba8073010403f8019019a00e40ab80db00be278c39a85b70f061df43a487230bc2177c23483db162a053ca558125137250a41f0875705f2102c027800716ca05bc1f58e9c80730064020807f007246d403783848073000400c835b008a033401c8734808301fc00b80cd026900ee00b807e806f004c159828080630004059883f1c0605ec75440198032060c017c13f005700ec018802b006200bc0008037007605c40ba81af02223712018c03b008218ec0a28030808300bc25b8049007605140204049806e00ec00085a3010204a4049403b805e4d8c01d404582da073a01dc02f20ae000403c802f20ae12bc7dc4037807600bc9c591d31dcd00c6017939b25ba010401b88b100610106017939b25ba4c4c458840c807700bc82b807c806f000405085a28057000401584ab015d00ae255802f096a1484937802b011e475401b402ba396030c31d802d005649f201bc63b0002103408c8113009203e2018c63b038601fa017c001005e17cc2f8838111e900be018802f000200340ad4031805e000401884a702b500c6000802f05ba05940168001005e) (q (ReplayFast.packedGroup 4 0x54004400b802e001a004c0050006061c0039057064a50ec09a4003800a001c001811d20ae4b640098037012e034410a820b0035000e00384b70006005c002800907d615bc018800700b206b416380550069000e25984b7001200141f58007003203442b78277002e00c402c8139026e00340058003044e010c0774009800a02ec08b80e52736002400283eb0462002a006c015000d0026003939b012e0342003c019000212cc0028001000e4f3c1f5802f0016014c0114007800a00041f5802d011e001c255802f01f6002c0ab8187035a118494391d51856004410490e309da021c990885303b214249c84007800a00041f5802d005e002c0c38185250e30ac10490e309da03447ed40018032041400280090176000400582bb000e15d42bd801d001a063c038809d1142118463d82a6803b016400281910066088c18a400d80020024002800b0576001c2bd857f0aea01640ce866726ba00a400680530736105c00a400d83fa009c1d84001800a002405d9267001214844798000801300240028017003a4e5c12d800d000245bc08f400d8012005c006801d000a4e5ca1882e1065608fc2f9800b026e04e400f818f0042512408080470ad606fc23084f5053d0086002818f001602742b582970e5611e4230800718f6122200fc00b002e) (ReplayFast.packedGroup 0 0x78001000e001400183250016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30158 : (runProg 6 (evenMask 217) (s30158,get4 s30158 0) p30158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s30158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4090 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z4915,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R Z5719 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7006 u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z248,Z4308,Z248,Z248⟩,⟨Z1158,Z5049,Z1158,Z1158⟩,⟨Z2310,(R Z6098 u64 64),Z2310,Z2310⟩,⟨Z3445,Z7193,Z3445,Z3445⟩⟩,⟨⟨Z546,Z4617,Z546,Z546⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5234,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u60 Z2681 60),Z6594,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3684,(R Z7393 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z728,(R Z4782 u78 78),Z728,Z728⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5523 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u120 Z2903 120),(R Z6830 u28 28),(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3875,(R Z7657 u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1030 53),(R Z4941 u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2145,(R Z5762 u109 109),Z2145,Z2145⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7064 u46 46),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5106,Z1182,Z1182⟩,⟨Z2420,Z6236,Z2420,Z2420⟩,⟨Z3498,(R Z7252 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z592 68),Z4688,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,Z5271,Z1474,Z1474⟩,⟨(R u53 Z2734 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3732,(R Z7448 u30 30),Z3732,Z3732⟩⟩,⟨⟨Z758,(R (R Z4818 u78 78) u109 109),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2935 121),(R Z6874 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z3974 u78 78),(R Z7703 u28 28),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4184,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z4991 u102 102) u103 103),Z1076,Z1076⟩,⟨Z2188,Z5809,Z2188,Z2188⟩,⟨Z3319,(R Z7114 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4514 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5146 u103 103),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,Z7295,Z3563,Z3563⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4734 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1535,(R Z5329 u103 103),Z1535,Z1535⟩,⟨(R u53 Z2758 53),(R Z6744 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R (R Z7512 u28 28) u30 30),Z3786,Z3786⟩⟩,⟨⟨Z864,(R (R Z4854 u78 78) u103 103),Z864,Z864⟩,⟨Z1787,Z5580,Z1787,Z1787⟩,⟨(R u57 Z2952 57),(R Z6913 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R Z4014 u78 78),(R (R Z7740 u30 30) u64 64),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨Z175,Z4247,Z175,Z175⟩,⟨Z1126,Z5015,Z1126,Z1126⟩,⟨(R Z2237 u111 111),Z5970,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,(R Z7163 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z482,Z4581,Z482,Z482⟩,⟨Z1325,Z5181,Z1325,Z1325⟩,⟨(R Z2634 u59 59),(R Z6498 u28 28),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3613,(R Z7348 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z710,(R Z4758 u78 78),Z710,Z710⟩,⟨(R u32 Z1562 32),Z5373,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2820 53),(R Z6778 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R (R Z7593 u30 30) u46 46),Z3837,Z3837⟩⟩,⟨⟨Z916,(R (R Z4881 u78 78) u109 109),Z916,Z916⟩,⟨(R u53 Z1879 53),(R Z5675 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z6943 u111 111),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨(R Z4048 u78 78),(R (R Z7812 u46 46) u111 111),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4921,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),(R (R Z5726 u103 103) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3201,(R (R Z7033 u46 46) u64 64),Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),(R Z4374 u102 102),(R (R (R Z276 u72 72) u78 78) u102 102),(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨Z1164,(R Z5065 u109 109),Z1164,Z1164⟩,⟨(R Z2320 u46 46),(R Z6125 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3454,(R Z7201 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z557 4),(R Z4641 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5253 u102 102),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u120 Z2705 120),(R Z6627 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3708,(R Z7424 u30 30),Z3708,Z3708⟩⟩,⟨⟨Z736,(R (R Z4788 u78 78) u103 103),Z736,Z736⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z5530 u102 102),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,⟨(R u57 Z2916 57),(R (R Z6838 u28 28) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3879,(R (R Z7684 u46 46) u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z35,Z4149,Z35,Z35⟩,⟨(R u53 Z1038 53),Z4947,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2161 u46 46),Z5774,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3246,Z7070,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4470 u102 102) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1193 32),(R (R Z5127 u102 102) u103 103),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u112 Z2493 112),(R Z6280 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3527,(R Z7264 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z603,Z4692,Z603,Z603⟩,⟨Z1479,Z5280,Z1479,Z1479⟩,⟨(R u117 Z2738 117),Z6716,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7457 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u32 Z772 32),(R Z4825 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1724,Z5553,Z1724,Z1724⟩,⟨(R u121 Z2939 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z3984 u78 78),(R Z7710 u28 28),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4200,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4997 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2194,(R Z5826 u109 109),Z2194,Z2194⟩,⟨Z3333,(R Z7123 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R Z4519 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5151,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2573,Z6414,Z2573,Z2573⟩,⟨Z3570,Z7299,Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R Z4740 u78 78) u103 103),Z657,Z657⟩,⟨(R (R Z1549 u78 78) u96 96),Z5339,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,(R (R Z7528 u30 30) u111 111),Z3799,Z3799⟩⟩,⟨⟨Z885,(R (R Z4860 u78 78) u109 109),Z885,Z885⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5655 u102 102) u103 103) u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2956 57),(R Z6921 u28 28),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R (R Z4019 u78 78) u109 109),(R (R Z7760 u30 30) u111 111),(R (R Z4019 u78 78) u109 109),(R (R Z4019 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4258,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R Z5021 u109 109),Z1130,Z1130⟩,⟨Z2242,(R Z5985 u28 28),Z2242,Z2242⟩,⟨Z3388,Z7173,Z3388,Z3388⟩⟩,⟨⟨(R Z492 u78 78),Z4586,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨Z2649,(R (R Z6520 u28 28) u46 46),Z2649,Z2649⟩,⟨Z3617,(R Z7353 u30 30),Z3617,Z3617⟩⟩,⟨⟨Z714,(R Z4763 u78 78),Z714,Z714⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6788,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3854,(R Z7617 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z940,(R Z4893 u78 78),Z940,Z940⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5686 u102 102) u109 109),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨Z4066,(R Z7823 u46 46),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z4927,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2117 121),(R Z5738 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3206,(R Z7042 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z301,(R Z4380 u103 103),Z301,Z301⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨Z2412,(R Z6166 u64 64),Z2412,Z2412⟩,⟨Z3462,(R Z7235 u111 111),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z577 68),(R Z4645 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5259 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u53 Z2723 53),(R Z6650 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3715,(R Z7433 u64 64),Z3715,Z3715⟩⟩,⟨⟨Z743,(R Z4793 u78 78),Z743,Z743⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5534 u103 103) u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u57 Z2927 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3883,(R (R (R Z7693 u28 28) u30 30) u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4158 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,(R Z4968 u103 103),Z1044,Z1044⟩,⟨Z2178,Z5782,Z2178,Z2178⟩,⟨(R Z3260 u111 111),(R Z7078 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4482 u102 102) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R Z5132 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6305 u28 28),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3534,(R Z7275 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z615,Z4705,Z615,Z615⟩,⟨Z1487,(R Z5290 u109 109),Z1487,Z1487⟩,⟨(R u117 Z2742 117),(R Z6727 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R Z7473 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z811,(R (R (R Z4841 u78 78) u102 102) u109 109),Z811,Z811⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5560 u109 109),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2944 121),(R Z6897 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z3996 u78 78),(R (R Z7726 u28 28) u64 64),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4218,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5003 u103 103),Z1110,Z1110⟩,⟨Z2207,(R Z5837 u109 109),Z2207,Z2207⟩,⟨Z3351,(R (R Z7133 u30 30) u46 46),Z3351,Z3351⟩⟩,⟨⟨Z452,(R (R Z4524 u103 103) u109 109),Z452,Z452⟩,⟨Z1288,Z5159,Z1288,Z1288⟩,⟨Z2585,(R Z6447 u64 64),Z2585,Z2585⟩,⟨Z3577,(R Z7306 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4745 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5355 u102 102) u109 109),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6760 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3805,(R Z7574 u46 46),Z3805,Z3805⟩⟩,⟨⟨Z899,(R Z4867 u78 78),Z899,Z899⟩,⟨(R Z1817 u103 103),(R Z5663 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2980 121),(R Z6928 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨(R Z4029 u78 78),(R (R Z7766 u30 30) u111 111),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4274,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1136,Z5028,Z1136,Z1136⟩,⟨(R u60 Z2256 60),Z6002,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3420,Z7180,Z3420,Z3420⟩⟩,⟨⟨Z523,(R Z4591 u109 109),Z523,Z523⟩,⟨Z1337,(R Z5223 u102 102),Z1337,Z1337⟩,⟨Z2661,(R (R Z6529 u28 28) u64 64),Z2661,Z2661⟩,⟨Z3651,(R (R Z7361 u30 30) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z718,(R Z4770 u78 78),Z718,Z718⟩,⟨(R u27 Z1572 27),(R Z5391 u109 109),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u117 Z2847 117),(R Z6795 u28 28),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3861,(R Z7638 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z966,Z4904,Z966,Z966⟩,⟨Z1995,(R Z5707 u102 102),Z1995,Z1995⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6982 u28 28) u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨(R Z4077 u103 103),(R (R Z7845 u46 46) u64 64),(R Z4077 u103 103),(R Z4077 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4935,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2131 u109 109),(R Z5752 u103 103),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3211,Z7053,Z3211,Z3211⟩⟩,⟨⟨(R Z328 u72 72),Z4388,(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1178,(R Z5080 u109 109),Z1178,Z1178⟩,⟨Z2416,Z6214,Z2416,Z2416⟩,⟨Z3471,(R (R Z7244 u28 28) u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z586 68),Z4673,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1470 u30 30),(R Z5266 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u53 Z2728 53),(R Z6686 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,(R (R Z7440 u28 28) u46 46),Z3725,Z3725⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4814 u78 78) u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),(R Z5541 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2931 121),(R Z6855 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3919,(R Z7698 u28 28),Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4169,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4973,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2184,(R Z5794 u109 109),Z2184,Z2184⟩,⟨(R u112 Z3293 112),(R Z7094 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4509 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5139 u103 103),Z1235,Z1235⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6334 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3545,(R (R Z7289 u46 46) u64 64),Z3545,Z3545⟩⟩,⟨⟨Z639,Z4730,Z639,Z639⟩,⟨Z1498,Z5302,Z1498,Z1498⟩,⟨(R u117 Z2750 117),(R Z6737 u28 28),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3780,(R (R Z7485 u46 46) u64 64),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4848 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6907 u30 30),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z4009 u78 78),(R (R (R Z7731 u28 28) u64 64) u111 111),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4234,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1122,(R Z5010 u103 103),Z1122,Z1122⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨Z461,Z4554,Z461,Z461⟩,⟨(R Z1313 u30 30),(R Z5166 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,⟨Z3593,(R Z7339 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z706,(R Z4751 u78 78),Z706,Z706⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z5365 u103 103) u109 109),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2806,(R Z6769 u30 30),Z2806,Z2806⟩,⟨Z3823,(R (R Z7584 u28 28) u46 46),Z3823,Z3823⟩⟩,⟨⟨Z908,(R Z4874 u78 78),Z908,Z908⟩,⟨(R u4 Z1834 4),(R Z5670 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z3037 121),(R Z6935 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨(R Z4044 u78 78),(R Z7787 u46 46),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4293,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5035 u109 109),Z1151,Z1151⟩,⟨(R u112 Z2275 112),Z6042,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3427,(R Z7187 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z541,Z4613,Z541,Z541⟩,⟨(R u27 Z1353 27),(R Z5227 u109 109),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u60 Z2668 60),(R (R Z6556 u30 30) u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3677,(R Z7382 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z722,(R Z4775 u78 78),Z722,Z722⟩,⟨Z1595,Z5411,Z1595,Z1595⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6819 u30 30),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3866,(R (R Z7648 u30 30) u46 46),Z3866,Z3866⟩⟩,⟨⟨Z970,(R Z4910 u103 103),Z970,Z970⟩,⟨(R Z2001 u40 40),(R Z5712 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6991 u28 28) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z4916,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2091 57),(R Z5720 u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3196,(R Z7008 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z249,Z4309,Z249,Z249⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨(R Z2316 u46 46),(R Z6099 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,Z7194,Z3446,Z3446⟩⟩,⟨⟨(R u4 Z548 4),Z4619,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5248 u102 102),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R Z2689 u56 56),(R Z6614 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3686,(R (R Z7394 u46 46) u64 64),Z3686,Z3686⟩⟩,⟨⟨Z732,(R Z4783 u78 78),Z732,Z732⟩,⟨(R Z1603 u96 96),(R (R Z5524 u102 102) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z6832 u28 28),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,⟨Z3876,(R Z7659 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4145 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z4942,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,(R Z5763 u109 109),Z2151,Z2151⟩,⟨(R Z3235 u64 64),(R Z7065 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4416,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z5107 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2421,(R Z6249 u28 28),Z2421,Z2421⟩,⟨Z3501,(R (R Z7254 u30 30) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z595,Z4689,Z595,Z595⟩,⟨Z1475,Z5275,Z1475,Z1475⟩,⟨(R u53 Z2735 53),(R (R Z6699 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R (R Z7449 u30 30) u46 46),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z761 32),(R Z4820 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1712,Z5549,Z1712,Z1712⟩,⟨(R u121 Z2936 121),(R Z6877 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3976 u78 78),(R (R Z7704 u28 28) u64 64),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4186,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4992 u102 102),Z1082,Z1082⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨Z3323,(R (R Z7118 u28 28) u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4515 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5147 u103 103),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6394,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7296 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4735 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1544,Z5331,Z1544,Z1544⟩,⟨(R u53 Z2759 53),(R Z6745 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R (R Z7518 u28 28) u46 46),Z3787,Z3787⟩⟩,⟨⟨Z873,(R (R Z4857 u78 78) u103 103),Z873,Z873⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨(R u57 Z2953 57),(R Z6914 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4016 u78 78),(R (R Z7745 u30 30) u111 111),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4248,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,Z5016,Z1127,Z1127⟩,⟨(R Z2238 u111 111),Z5974,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3382,(R (R Z7167 u46 46) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z487 u78 78),Z4582,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,Z5182,Z1326,Z1326⟩,⟨(R Z2635 u59 59),(R (R Z6517 u28 28) u46 46),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3614,(R (R Z7349 u28 28) u46 46),Z3614,Z3614⟩⟩,⟨⟨Z711,(R Z4759 u78 78),Z711,Z711⟩,⟨(R u32 Z1563 32),(R Z5374 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2821 53),Z6781,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3839,(R (R Z7596 u30 30) u64 64),Z3839,Z3839⟩⟩,⟨⟨Z917,(R (R Z4882 u78 78) u109 109),Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z5678 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z6945 u64 64),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨Z4052,(R (R Z7814 u46 46) u64 64),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4923,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2102 57),(R (R Z5727 u103 103) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3203,(R (R Z7035 u64 64) u111 111),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),(R Z4376 u102 102),(R (R (R Z280 u72 72) u78 78) u102 102),(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z2321,(R Z6126 u28 28),Z2321,Z2321⟩,⟨Z3455,(R Z7212 u111 111),Z3455,Z3455⟩⟩,⟨⟨(R u4 Z561 4),(R Z4642 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5256 u102 102),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6634,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3710,Z7425,Z3710,Z3710⟩⟩,⟨⟨Z737,(R Z4789 u78 78),Z737,Z737⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z5531 u102 102),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u57 Z2917 57),(R Z6839 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3880,(R (R Z7686 u64 64) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4150,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),Z4950,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2166,Z5777,Z2166,Z2166⟩,⟨Z3255,(R Z7071 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u4 Z351 4),(R Z4474 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1196 32),(R Z5128 u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6284 u111 111),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3528,(R Z7268 u46 46),Z3528,Z3528⟩⟩,⟨⟨Z605,Z4701,Z605,Z605⟩,⟨Z1481,Z5283,Z1481,Z1481⟩,⟨(R u117 Z2739 117),Z6719,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R Z7458 u111 111),Z3739,Z3739⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4838 u78 78) u102 102) u103 103),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u121 Z2940 121),Z6884,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z3986 u78 78),(R (R Z7711 u28 28) u64 64),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5000 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,(R Z5827 u109 109),Z2196,Z2196⟩,⟨Z3337,(R (R Z7124 u28 28) u46 46),Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4520 u103 103),Z436,Z436⟩,⟨(R u121 Z1271 121),Z5155,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2576,Z6442,Z2576,Z2576⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩,⟨⟨Z663,(R Z4741 u78 78),Z663,Z663⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5352 u102 102) u103 103),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2763 53),(R Z6754 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3800,(R Z7535 u46 46),Z3800,Z3800⟩⟩,⟨⟨Z887,(R Z4862 u78 78),Z887,Z887⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5658 u102 102) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2977 121),(R Z6922 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R (R Z4020 u78 78) u109 109),(R (R Z7762 u30 30) u64 64),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4266 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z5023,Z1132,Z1132⟩,⟨(R u60 Z2245 60),(R Z5986 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3413,(R Z7177 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨Z1333,Z5198,Z1333,Z1333⟩,⟨Z2658,(R (R Z6521 u28 28) u111 111),Z2658,Z2658⟩,⟨Z3619,(R Z7357 u30 30),Z3619,Z3619⟩⟩,⟨⟨Z715,(R Z4766 u78 78),Z715,Z715⟩,⟨Z1568,(R Z5382 u109 109),Z1568,Z1568⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6789 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3858,(R (R Z7631 u64 64) u111 111),Z3858,Z3858⟩⟩,⟨⟨Z950,(R Z4896 u78 78),Z950,Z950⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5697 u102 102),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6972 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,⟨Z4068,(R (R Z7827 u46 46) u111 111),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4117,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4928,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2119 121),(R Z5741 u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3207,(R Z7043 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z302,Z4382,Z302,Z302⟩,⟨Z1175,(R Z5077 u103 103),Z1175,Z1175⟩,⟨Z2413,Z6174,Z2413,Z2413⟩,⟨Z3467,(R Z7237 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z580 68),(R Z4646 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R Z5260 u103 103) u109 109),Z1447,Z1447⟩,⟨(R u53 Z2724 53),(R Z6674 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3716,(R (R Z7434 u28 28) u30 30),Z3716,Z3716⟩⟩,⟨⟨Z745,(R Z4794 u78 78),Z745,Z745⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z5536 u103 103),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u57 Z2928 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3884,(R (R (R Z7694 u28 28) u30 30) u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4165,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z4969,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2180,Z5788,Z2180,Z2180⟩,⟨(R Z3261 u111 111),(R Z7079 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4490 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),(R Z5136 u102 102),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6306 u28 28),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3538,(R Z7277 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z620,Z4706,Z620,Z620⟩,⟨Z1495,(R Z5291 u109 109),Z1495,Z1495⟩,⟨(R u117 Z2744 117),Z6732,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R Z7479 u46 46),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4843 u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z5561 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2945 121),Z6901,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4002 u78 78) u102 102),(R (R (R Z7727 u28 28) u46 46) u111 111),(R (R Z4002 u78 78) u102 102),(R (R Z4002 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4222 u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1113,(R (R Z5004 u103 103) u109 109),Z1113,Z1113⟩,⟨(R Z2210 u59 59),Z5856,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3352,(R (R Z7136 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z453,(R Z4533 u103 103),Z453,Z453⟩,⟨Z1296,Z5160,Z1296,Z1296⟩,⟨Z2607,(R Z6450 u28 28),Z2607,Z2607⟩,⟨Z3579,(R Z7316 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4746 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1555 32),(R Z5362 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2784 117),(R Z6761 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3806,(R Z7577 u64 64),Z3806,Z3806⟩⟩,⟨⟨Z901,(R (R Z4868 u78 78) u109 109),Z901,Z901⟩,⟨(R u4 Z1827 4),(R (R Z5664 u102 102) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2981 121),(R Z6929 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R Z4032 u78 78),(R (R (R Z7767 u30 30) u64 64) u111 111),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4275,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R Z5030 u109 109),Z1137,Z1137⟩,⟨(R u60 Z2258 60),(R Z6016 u46 46),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩,⟨⟨Z526,Z4598,Z526,Z526⟩,⟨Z1338,(R Z5224 u103 103),Z1338,Z1338⟩,⟨Z2662,(R (R Z6530 u28 28) u64 64),Z2662,Z2662⟩,⟨Z3671,(R Z7366 u46 46),Z3671,Z3671⟩⟩,⟨⟨Z719,(R (R Z4772 u78 78) u102 102),Z719,Z719⟩,⟨Z1573,(R Z5395 u109 109),Z1573,Z1573⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6796 u30 30),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3862,(R (R Z7639 u28 28) u46 46),Z3862,Z3862⟩⟩,⟨⟨(R Z967 u91 91),Z4905,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u40 40),(R Z5708 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6983 u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨(R Z4078 u103 103),(R (R Z7847 u64 64) u111 111),(R Z4078 u103 103),(R Z4078 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z4936,Z1018,Z1018⟩,⟨Z2136,(R Z5753 u109 109),Z2136,Z2136⟩,⟨Z3231,(R Z7057 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z329 u72 72) u103 103),(R Z4390 u109 109),(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨Z1179,Z5082,Z1179,Z1179⟩,⟨Z2417,(R Z6222 u111 111),Z2417,Z2417⟩,⟨Z3472,(R (R Z7245 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1471 u30 30),(R Z5267 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2729 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,(R (R Z7441 u28 28) u111 111),Z3727,Z3727⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4815 u78 78) u103 103),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),Z5542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2932 121),(R Z6859 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3931 u103 103),(R Z7700 u28 28),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z4170,Z88,Z88⟩,⟨(R u117 Z1065 117),Z4974,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2185,(R Z5795 u109 109),Z2185,Z2185⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7103 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4510 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5140 u103 103) u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6336 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R Z7290 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u78 78),Z4731,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1499,Z5305,Z1499,Z1499⟩,⟨(R u117 Z2751 117),(R Z6738 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3782,(R (R Z7487 u64 64) u111 111),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4849 u78 78) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5575,Z1771,Z1771⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6908,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z4010 u78 78),(R (R Z7732 u28 28) u64 64),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4235,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R Z5011 u103 103),Z1123,Z1123⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨Z3359,(R Z7148 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z462,(R Z4558 u109 109),Z462,Z462⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5170 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2611,(R (R Z6493 u28 28) u30 30),Z2611,Z2611⟩,⟨Z3594,(R Z7342 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z707,(R Z4752 u78 78),Z707,Z707⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z5367 u103 103),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R u53 Z2817 53),Z6774,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,(R Z7586 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z911,(R Z4875 u78 78),Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z5671 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z3039 121),Z6937,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R Z4045 u78 78),(R (R Z7793 u46 46) u64 64),(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨Z228,Z4294,Z228,Z228⟩,⟨Z1153,Z5042,Z1153,Z1153⟩,⟨(R u112 Z2281 112),Z6054,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3428,Z7190,Z3428,Z3428⟩⟩,⟨⟨(R Z543 u91 91),Z4614,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1358 27),Z5229,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u60 Z2674 60),(R Z6562 u30 30),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3679,(R Z7388 u46 46),Z3679,Z3679⟩⟩,⟨⟨Z723,(R (R Z4776 u78 78) u109 109),Z723,Z723⟩,⟨Z1599,Z5417,Z1599,Z1599⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6820,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,⟨Z3868,(R (R Z7649 u30 30) u111 111),Z3868,Z3868⟩⟩,⟨⟨(R u4 Z973 4),Z4911,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2003,(R Z5715 u103 103),Z2003,Z2003⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6997 u30 30) u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4097,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4919,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2093 57),(R Z5723 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3197,(R Z7012 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z250,Z4310,Z250,Z250⟩,⟨Z1161,Z5056,Z1161,Z1161⟩,⟨(R Z2318 u46 46),Z6106,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3451,(R Z7198 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z551 4),Z4620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5249 u102 102),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u120 Z2693 120),Z6622,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3697,(R (R Z7396 u64 64) u111 111),Z3697,Z3697⟩⟩,⟨⟨Z733,(R Z4785 u78 78),Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5526 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z6834 u28 28),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,⟨Z3877,(R Z7666 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4146 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1033 53),(R Z4944 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2157 u46 46),(R Z5766 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3237 u59 59),(R Z7067 u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),Z5109,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6250 u28 28),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3505,(R (R Z7256 u30 30) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨Z1476,Z5276,Z1476,Z1476⟩,⟨(R u53 Z2736 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,(R (R Z7450 u30 30) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z766 32),(R Z4821 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1718,Z5550,Z1718,Z1718⟩,⟨(R u121 Z2937 121),(R (R Z6878 u46 46) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z3980 u78 78),(R Z7707 u28 28),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4190,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z4993 u102 102),Z1088,Z1088⟩,⟨Z2190,Z5816,Z2190,Z2190⟩,⟨Z3327,(R Z7119 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z428 65),(R Z4517 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5148,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6406 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7297 u30 30),Z3566,Z3566⟩⟩,⟨⟨Z653,(R Z4737 u78 78),Z653,Z653⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5332 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2760 53),Z6746,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R (R Z7521 u28 28) u64 64),Z3789,Z3789⟩⟩,⟨⟨Z879,(R (R Z4858 u78 78) u103 103),Z879,Z879⟩,⟨Z1789,(R (R Z5653 u102 102) u103 103),Z1789,Z1789⟩,⟨(R u57 Z2954 57),(R Z6916 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R (R Z4017 u78 78) u109 109),(R Z7749 u30 30),(R (R Z4017 u78 78) u109 109),(R (R Z4017 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4250,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,Z5019,Z1128,Z1128⟩,⟨(R Z2240 u111 111),Z5978,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3385,(R (R Z7169 u46 46) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z488 u78 78),Z4583,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨(R Z2639 u59 59),(R (R Z6518 u28 28) u46 46),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3615,(R (R Z7350 u28 28) u111 111),Z3615,Z3615⟩⟩,⟨⟨Z712,(R (R Z4760 u78 78) u109 109),Z712,Z712⟩,⟨(R u27 Z1564 27),Z5376,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u53 Z2822 53),(R Z6782 u28 28),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3840,(R Z7601 u46 46),Z3840,Z3840⟩⟩,⟨⟨(R u27 Z928 27),(R Z4889 u78 78),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 Z1891 53),(R Z5679 u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z6964,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨Z4056,(R (R Z7816 u64 64) u111 111),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4925 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2105,(R (R Z5730 u103 103) u109 109),Z2105,Z2105⟩,⟨Z3204,Z7037,Z3204,Z3204⟩⟩,⟨⟨Z281,(R Z4377 u103 103),Z281,Z281⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨(R u112 Z2386 112),(R Z6156 u46 46),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R Z7224 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z564 4),(R Z4643 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5257 u102 102),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2721 53),(R Z6638 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3712,(R Z7430 u46 46),Z3712,Z3712⟩⟩,⟨⟨Z739,(R Z4790 u78 78),Z739,Z739⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z5532 u103 103),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R u57 Z2918 57),(R Z6843 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3881,(R (R Z7688 u28 28) u30 30),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4151,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4951,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2176,Z5778,Z2176,Z2176⟩,⟨(R Z3258 u111 111),(R Z7072 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z387,(R Z4478 u102 102),Z387,Z387⟩,⟨(R Z1205 u56 56),(R Z5129 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6294,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3530,(R Z7269 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z607,Z4702,Z607,Z607⟩,⟨Z1484,Z5284,Z1484,Z1484⟩,⟨(R u117 Z2740 117),(R Z6720 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R Z7460 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4839 u78 78) u102 102),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1746,Z5557,Z1746,Z1746⟩,⟨(R u121 Z2942 121),Z6885,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z3988 u78 78),(R (R Z7717 u28 28) u64 64),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4210 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1101 u30 30),(R Z5001 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z5830 u109 109),Z2198,Z2198⟩,⟨Z3339,(R (R Z7127 u28 28) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z440,(R (R Z4521 u103 103) u109 109),Z440,Z440⟩,⟨(R u121 Z1279 121),Z5156,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2581,(R Z6445 u64 64),Z2581,Z2581⟩,⟨Z3574,(R Z7303 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R Z673 u30 30),(R Z4742 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5353 u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6755,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3801,(R (R Z7563 u46 46) u64 64),Z3801,Z3801⟩⟩,⟨⟨Z890,(R Z4863 u78 78),Z890,Z890⟩,⟨(R Z1815 u100 100),(R (R Z5661 u102 102) u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2978 121),Z6923,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨(R Z4026 u78 78),(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4270 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,Z5024,Z1134,Z1134⟩,⟨(R u60 Z2250 60),(R Z5990 u30 30),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3415,(R Z7178 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u27 Z512 27),(R Z4589 u109 109),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1335,(R Z5200 u109 109),Z1335,Z1335⟩,⟨Z2659,(R (R Z6522 u28 28) u111 111),Z2659,Z2659⟩,⟨Z3620,(R (R Z7358 u30 30) u46 46),Z3620,Z3620⟩⟩,⟨⟨Z716,(R Z4767 u78 78),Z716,Z716⟩,⟨Z1569,Z5388,Z1569,Z1569⟩,⟨(R u117 Z2843 117),(R Z6790 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3859,(R (R Z7633 u28 28) u30 30),Z3859,Z3859⟩⟩,⟨⟨Z956,(R Z4897 u78 78),Z956,Z956⟩,⟨(R Z1949 u46 46),(R Z5700 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,⟨(R Z4074 u102 102),(R (R Z7831 u64 64) u111 111),(R Z4074 u102 102),(R Z4074 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4929 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R Z5742 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3208,Z7048,Z3208,Z3208⟩⟩,⟨⟨Z303,Z4384,Z303,Z303⟩,⟨Z1176,Z5078,Z1176,Z1176⟩,⟨Z2414,(R Z6190 u28 28),Z2414,Z2414⟩,⟨Z3469,(R (R Z7238 u28 28) u30 30),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z581 68),(R Z4647 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,(R Z5262 u103 103),Z1464,Z1464⟩,⟨(R u53 Z2725 53),(R Z6678 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3718,(R Z7435 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z748,(R Z4797 u78 78),Z748,Z748⟩,⟨Z1659,(R Z5537 u103 103),Z1659,Z1659⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z6852 u46 46),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨Z3885,(R (R Z7695 u28 28) u30 30),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4166,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z4970,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2181,(R Z5790 u109 109),Z2181,Z2181⟩,⟨(R Z3263 u111 111),(R Z7081 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4493 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1221 120),(R Z5137 u102 102),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u112 Z2499 112),(R Z6310 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3539,(R Z7283 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z621,Z4708,Z621,Z621⟩,⟨Z1496,Z5298,Z1496,Z1496⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R Z7482 u64 64),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4844 u78 78) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5564 u109 109),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2946,Z6902,Z2946,Z2946⟩,⟨(R (R Z4004 u78 78) u102 102),(R (R Z7728 u28 28) u46 46),(R (R Z4004 u78 78) u102 102),(R (R Z4004 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4230,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R Z5006 u103 103),Z1116,Z1116⟩,⟨(R Z2212 u59 59),Z5862,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3353,(R Z7141 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z456,(R Z4548 u103 103),Z456,Z456⟩,⟨(R (R Z1310 u28 28) u30 30),Z5163,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2608,(R Z6477 u46 46),Z2608,Z2608⟩,⟨Z3589,(R Z7328 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4749 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1556 32),(R Z5363 u103 103),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u117 Z2786 117),(R Z6763 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3808,(R Z7579 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z903,(R Z4870 u78 78),Z903,Z903⟩,⟨(R u4 Z1828 4),(R Z5666 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2982 121),(R Z6931 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨(R Z4041 u78 78),(R (R Z7768 u30 30) u64 64),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4282 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1139,(R Z5031 u109 109),Z1139,Z1139⟩,⟨(R Z2264 u48 48),(R Z6018 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3424,(R Z7184 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z532,Z4601,Z532,Z532⟩,⟨Z1339,Z5225,Z1339,Z1339⟩,⟨Z2665,(R (R Z6531 u28 28) u64 64),Z2665,Z2665⟩,⟨Z3674,(R Z7367 u111 111),Z3674,Z3674⟩⟩,⟨⟨Z720,(R (R Z4773 u78 78) u103 103),Z720,Z720⟩,⟨Z1593,(R Z5396 u109 109),Z1593,Z1593⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6798,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,⟨Z3863,(R Z7641 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z968 u91 91),Z4907,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1999 u40 40),(R (R Z5709 u103 103) u109 109),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3158,(R (R Z6988 u28 28) u46 46),Z3158,Z3158⟩,⟨(R Z4079 u103 103),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z4079 u103 103),(R Z4079 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z4938,Z1023,Z1023⟩,⟨Z2138,Z5756,Z2138,Z2138⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7058 u30 30),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z330 u72 72) u103 103),(R Z4392 u109 109),(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨Z1180,Z5087,Z1180,Z1180⟩,⟨Z2418,(R Z6224 u111 111),Z2418,Z2418⟩,⟨Z3491,(R (R Z7247 u28 28) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z589 68),Z4685,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1472 u30 30),Z5268,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2731 53),(R Z6694 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R (R Z7443 u28 28) u64 64),Z3729,Z3729⟩⟩,⟨⟨(R Z756 u111 111),(R Z4816 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),(R Z5543 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2933 121),(R Z6862 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3954,(R (R Z7701 u28 28) u46 46),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4181,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4977,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2186,Z5805,Z2186,Z2186⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7108 u30 30),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4511 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5142 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6340 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,(R (R Z7291 u64 64) u111 111),Z3548,Z3548⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4732,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1531,Z5306,Z1531,Z1531⟩,⟨(R u117 Z2752 117),Z6740,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3783,(R Z7490 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4850 u78 78) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,Z5576,Z1776,Z1776⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6909,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z4011 u78 78),(R (R Z7737 u30 30) u46 46),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4245,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,Z5012,Z1124,Z1124⟩,⟨Z2225,Z5962,Z2225,Z2225⟩,⟨Z3373,(R Z7149 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z464,Z4566,Z464,Z464⟩,⟨Z1315,(R Z5171 u109 109),Z1315,Z1315⟩,⟨Z2613,(R (R Z6494 u28 28) u30 30),Z2613,Z2613⟩,⟨Z3595,(R (R Z7343 u28 28) u30 30),Z3595,Z3595⟩⟩,⟨⟨Z708,(R (R Z4756 u78 78) u102 102),Z708,Z708⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5371 u103 103),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u53 Z2818 53),(R Z6775 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,(R (R Z7587 u28 28) u64 64),Z3833,Z3833⟩⟩,⟨⟨Z913,(R (R Z4877 u78 78) u109 109),Z913,Z913⟩,⟨Z1871,(R (R Z5672 u102 102) u109 109),Z1871,Z1871⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z6938,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨(R Z4046 u78 78),(R (R Z7795 u64 64) u111 111),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨Z237,Z4305,Z237,Z237⟩,⟨Z1154,Z5045,Z1154,Z1154⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6058 u28 28),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3430,(R Z7191 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z544 u91 91),Z4615,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5230,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u60 Z2675 60),(R Z6585 u46 46),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3680,(R Z7391 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z724,(R Z4778 u78 78),Z724,Z724⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5521 u102 102) u103 103),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z6825 u46 46),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,⟨Z3873,(R (R Z7651 u30 30) u64 64),Z3873,Z3873⟩⟩,⟨⟨(R u4 Z976 4),Z4912,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2083,(R Z5716 u103 103),Z2083,Z2083⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6998 u30 30) u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4101,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4920,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),(R Z5724 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3200,(R (R Z7031 u46 46) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z4311,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1163,Z5064,Z1163,Z1163⟩,⟨(R Z2319 u46 46),Z6110,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3452,(R Z7199 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z555 4),(R Z4629 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5250 u102 102) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u120 Z2699 120),(R Z6626 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3707,(R Z7407 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z734,(R (R Z4787 u78 78) u102 102),Z734,Z734⟩,⟨(R u32 Z1614 32),(R Z5527 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2907 120),(R (R Z6835 u28 28) u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3878,(R Z7681 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4147 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1036 53),Z4946,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2159 u46 46),(R Z5767 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3244,Z7068,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z345 4),Z4420,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),Z5114,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2492 112),Z6260,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3521,(R Z7262 u111 111),Z3521,Z3521⟩⟩,⟨⟨Z602,Z4691,Z602,Z602⟩,⟨Z1478,(R Z5277 u109 109),Z1478,Z1478⟩,⟨(R u117 Z2737 117),(R Z6710 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R (R Z7452 u30 30) u64 64),Z3737,Z3737⟩⟩,⟨⟨(R u32 Z770 32),(R Z4824 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1723,(R Z5551 u109 109),Z1723,Z1723⟩,⟨(R u121 Z2938 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3982 u78 78),(R (R Z7708 u28 28) u46 46),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1097 u30 30),(R (R Z4994 u102 102) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2193,(R Z5823 u109 109),Z2193,Z2193⟩,⟨Z3331,(R Z7120 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z430 65),(R Z4518 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5149 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2560,(R Z6410 u30 30),Z2560,Z2560⟩,⟨Z3568,Z7298,Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z4739 u78 78) u102 102),Z654,Z654⟩,⟨(R Z1548 u96 96),Z5334,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2761 53),(R Z6747 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3792,(R (R Z7527 u30 30) u46 46),Z3792,Z3792⟩⟩,⟨⟨Z882,(R Z4859 u78 78),Z882,Z882⟩,⟨Z1805,(R (R Z5654 u102 102) u103 103),Z1805,Z1805⟩,⟨(R u57 Z2955 57),Z6917,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4018 u78 78) u109 109),(R (R Z7751 u30 30) u111 111),(R (R Z4018 u78 78) u109 109),(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4252,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,Z5020,Z1129,Z1129⟩,⟨(R Z2241 u111 111),Z5982,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3386,(R (R Z7171 u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z491 u78 78),Z4585,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,Z5186,Z1328,Z1328⟩,⟨Z2648,(R (R Z6519 u28 28) u46 46),Z2648,Z2648⟩,⟨Z3616,(R (R Z7352 u28 28) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z713,(R Z4762 u78 78),Z713,Z713⟩,⟨(R u27 Z1565 27),Z5377,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6783 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3841,(R Z7604 u64 64),Z3841,Z3841⟩⟩,⟨⟨(R u27 Z935 27),(R Z4892 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5685 u102 102) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6967 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,⟨Z4060,(R Z7817 u64 64),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4926 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2112 121),(R (R Z5731 u103 103) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3205,Z7038,Z3205,Z3205⟩⟩,⟨⟨Z291,(R Z4379 u103 103),Z291,Z291⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z6162,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3458,(R Z7226 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z574 68),(R Z4644 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5258 u103 103),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2722 53),(R Z6642 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3713,(R Z7431 u111 111),Z3713,Z3713⟩⟩,⟨⟨Z742,(R (R Z4791 u78 78) u109 109),Z742,Z742⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5533 u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 Z2926 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3882,(R (R Z7689 u28 28) u30 30),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4154,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4967 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2177,Z5781,Z2177,Z2177⟩,⟨Z3259,Z7077,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,(R (R Z5130 u102 102) u109 109),Z1209,Z1209⟩,⟨(R u112 Z2496 112),Z6302,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3531,(R Z7274 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨Z1485,(R Z5287 u109 109),Z1485,Z1485⟩,⟨(R u117 Z2741 117),(R Z6721 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R Z7464 u46 46),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R (R Z4840 u78 78) u102 102),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5558,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2943 121),Z6886,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z3994 u78 78),(R (R Z7723 u28 28) u46 46),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4214,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1102 u30 30),(R Z5002 u103 103),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2202,(R Z5831 u109 109),Z2202,Z2202⟩,⟨Z3341,(R Z7128 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z446,(R (R Z4522 u103 103) u109 109),Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z5157 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2582,(R Z6446 u64 64),Z2582,Z2582⟩,⟨Z3575,(R Z7304 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4743 u78 78) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5354 u102 102),Z1553,Z1553⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6759,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3803,(R Z7567 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z895,(R Z4866 u78 78),Z895,Z895⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5662 u102 102) u103 103),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z2979 121),Z6924,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R Z4028 u78 78),(R (R (R Z7765 u30 30) u46 46) u64 64),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4273,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5027,Z1135,Z1135⟩,⟨(R u60 Z2252 60),Z5994,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩,⟨⟨Z515,(R Z4590 u109 109),Z515,Z515⟩,⟨Z1336,Z5207,Z1336,Z1336⟩,⟨Z2660,(R Z6526 u28 28),Z2660,Z2660⟩,⟨Z3647,(R (R Z7359 u30 30) u111 111),Z3647,Z3647⟩⟩,⟨⟨Z717,(R Z4768 u78 78),Z717,Z717⟩,⟨(R u27 Z1571 27),Z5389,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u117 Z2845 117),(R Z6792 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3860,(R Z7634 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z964 u91 91),(R Z4903 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5701 u102 102),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨(R Z4076 u102 102),(R (R Z7843 u46 46) u111 111),(R Z4076 u102 102),(R Z4076 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4931,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z5745 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3209,(R Z7049 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z321,Z4386,Z321,Z321⟩,⟨Z1177,Z5079,Z1177,Z1177⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨Z3470,(R Z7239 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z583 68),(R Z4648 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1469 u30 30),(R Z5263 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3719,(R Z7439 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z753 u111 111),(R Z4798 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5540 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2930 121),(R Z6853 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3886,(R (R (R Z7696 u28 28) u30 30) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4167,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4971 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2183,(R Z5791 u109 109),Z2183,Z2183⟩,⟨(R u120 Z3292 120),(R Z7091 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4506 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z5138 u103 103),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6316,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3540,(R (R Z7287 u46 46) u111 111),Z3540,Z3540⟩⟩,⟨⟨Z637,Z4729,Z637,Z637⟩,⟨Z1497,Z5301,Z1497,Z1497⟩,⟨(R u117 Z2748 117),Z6734,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,(R (R Z7483 u46 46) u111 111),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4847 u78 78) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5565 u109 109),Z1765,Z1765⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6906 u28 28),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R (R Z7729 u28 28) u46 46) u64 64),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4233,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R Z5007 u103 103),Z1119,Z1119⟩,⟨(R Z2215 u59 59),Z5868,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3355,(R Z7144 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z4550 u103 103),Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),Z5164,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2609,(R Z6478 u46 46),Z2609,Z2609⟩,⟨Z3591,Z7334,Z3591,Z3591⟩⟩,⟨⟨Z705,(R Z4750 u78 78),Z705,Z705⟩,⟨(R u32 Z1557 32),(R Z5364 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2788 117),(R Z6768 u28 28),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3809,(R Z7580 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z905,(R Z4871 u78 78),Z905,Z905⟩,⟨(R u4 Z1833 4),(R Z5667 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R Z4042 u78 78),(R Z7772 u46 46),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R Z5034 u109 109),Z1146,Z1146⟩,⟨(R u112 Z2269 112),Z6022,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3425,(R Z7185 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z540 u91 91),Z4604,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1340,Z5226,Z1340,Z1340⟩,⟨Z2666,(R (R Z6554 u30 30) u46 46),Z2666,Z2666⟩,⟨Z3675,(R Z7369 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z721,(R Z4774 u78 78),Z721,Z721⟩,⟨Z1594,Z5407,Z1594,Z1594⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z6814 u46 46),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,⟨Z3864,(R (R Z7642 u28 28) u64 64),Z3864,Z3864⟩⟩,⟨⟨(R Z969 u91 91),(R Z4909 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2000 u40 40),(R Z5711 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6989 u28 28) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,⟨(R Z4080 u103 103),(R (R Z7852 u64 64) u111 111),(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4940 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2140,Z5760,Z2140,Z2140⟩,⟨(R (R Z3233 u59 59) u64 64),Z7063,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z332 u72 72) u103 103),Z4398,(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨Z1181,(R Z5104 u103 103),Z1181,Z1181⟩,⟨Z2419,Z6234,Z2419,Z2419⟩,⟨Z3495,(R Z7250 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R Z5269 u109 109),Z1473,Z1473⟩,⟨(R u53 Z2732 53),(R (R Z6697 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3730,(R Z7444 u30 30),Z3730,Z3730⟩⟩,⟨⟨(R Z757 u111 111),(R Z4817 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),Z5545,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2934 121),(R Z6868 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3971,(R (R Z7702 u28 28) u111 111),Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4182,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4978,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2187,Z5806,Z2187,Z2187⟩,⟨Z3317,Z7109,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4513 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5143 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6358 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7293,Z3550,Z3550⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4733 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1533,Z5312,Z1533,Z1533⟩,⟨Z2753,Z6743,Z2753,Z2753⟩,⟨Z3784,(R Z7501 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z859,(R (R (R Z4851 u78 78) u103 103) u109 109),Z859,Z859⟩,⟨Z1782,Z5579,Z1782,Z1782⟩,⟨(R u57 Z2951 57),Z6910,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4012 u78 78),(R (R Z7738 u30 30) u111 111),(R Z4012 u78 78),(R Z4012 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),Z4246,(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1125,(R Z5013 u109 109),Z1125,Z1125⟩,⟨(R Z2236 u111 111),Z5966,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,(R Z7151 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z476,Z4570,Z476,Z476⟩,⟨Z1320,Z5178,Z1320,Z1320⟩,⟨Z2623,(R Z6497 u28 28),Z2623,Z2623⟩,⟨Z3596,(R Z7346 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z709,(R (R Z4757 u78 78) u103 103),Z709,Z709⟩,⟨(R u32 Z1561 32),(R Z5372 u103 103),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2819 53),(R Z6776 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,(R Z7590 u30 30),Z3835,Z3835⟩⟩,⟨⟨Z914,(R (R Z4878 u78 78) u109 109),Z914,Z914⟩,⟨(R u53 Z1874 53),(R Z5674 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z6942 u46 46),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨(R Z4047 u78 78),(R Z7799 u46 46),(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨Z243,Z4306,Z243,Z243⟩,⟨Z1155,Z5046,Z1155,Z1155⟩,⟨Z2308,(R Z6097 u64 64),Z2308,Z2308⟩,⟨Z3443,(R Z7192 u30 30),Z3443,Z3443⟩⟩,⟨⟨(R Z545 u91 91),Z4616,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5233,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u60 Z2680 60),(R Z6592 u111 111),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3683,(R (R Z7392 u46 46) u111 111),Z3683,Z3683⟩⟩,⟨⟨Z725,(R Z4779 u78 78),Z725,Z725⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5522 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6829 u28 28) u30 30),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,⟨Z3874,(R Z7656 u46 46),Z3874,Z3874⟩⟩,⟨⟨(R u4 Z980 4),(R Z4913 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),(R (R Z5717 u103 103) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7005 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30158 ok30158)
