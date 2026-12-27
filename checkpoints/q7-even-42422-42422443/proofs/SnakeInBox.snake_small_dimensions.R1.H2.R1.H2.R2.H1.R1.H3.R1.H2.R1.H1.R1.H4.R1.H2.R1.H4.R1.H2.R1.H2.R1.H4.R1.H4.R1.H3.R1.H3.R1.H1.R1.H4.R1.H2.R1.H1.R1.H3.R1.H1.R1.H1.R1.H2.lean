import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082332) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 15033172052) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1022435872735952918) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 846764700808249364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646737) (lf 1144009971790233646) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 8855419035764380090414) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178579145) (lf 124809335144496) (lf 132505178579145) (lf 132505178579145)) (node (lf 508967238281003088) (lf 1044938477710147606) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 10805715085) (lf 1080990363332509798) (lf 10805715085) (lf 10805715085)) (node (lf 522448346657734676) (lf 139646433132622) (lf 522448346657734676) (lf 522448346657734676)) (node (lf 103971162662587912732344344) (lf 6493920523659648335884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 103364830937120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458905) (lf 1080989262411497500) (lf 12416458905) (lf 12416458905)) (node (lf 174830805049402) (lf 1022395190134030348) (lf 174830805049402) (lf 174830805049402)) (node (lf 15101272273) (lf 846758103335731214) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 7674728336952530599984) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 131956025983066) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 124809469181978) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 6789194534027151147028) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 8926167118) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 8486511179185817124916) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 124807858847814) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 990882088310046746) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 14630469660) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1008923970718318676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 50033282596890) (lf 7305604284502109274124) (lf 50033282596890) (lf 50033282596890)) (node (lf 1148555360443678942) (lf 8560172043696106668064) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143888187405) (lf 98967723868206) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 138003474382860) (lf 14161584323) (lf 14161584323)) (node (lf 4280131071041755430948) (lf 8559982882616152113166) (lf 4280131071041755430948) (lf 4280131071041755430948)) (node (lf 3309887) (lf 114361826410558) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 17046683768) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1044959918857977888) (lf 121509793849485) (lf 121509793849485)) (node (lf 893029) (lf 122058408362004) (lf 893029) (lf 893029))) (node (node (lf 112711552835723) (lf 126452763508820) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695672337) (lf 8265105217603160948794) (lf 62125695672337) (lf 62125695672337)) (node (lf 531473140380483606) (lf 1022425980218163268) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 2056403) (lf 990899680496353306) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 1008905279020367900) (lf 83572884127876) (lf 83572884127876)) (node (lf 135252279607446) (lf 1144040757645852756) (lf 135252279607446) (lf 135252279607446)) (node (lf 123160135155916) (lf 747674508118507532) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244301) (lf 990888686051000356) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1022431474152505358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 4353927054535982596166) (lf 846777894545326094) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3244369) (lf 120960775290942) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335889) (lf 94566926155820) (lf 335889) (lf 335889)) (node (lf 486415151055323172) (lf 810743595673223214) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 4058644027621966921742) (lf 1022424878693253158) (lf 4058644027621966921742) (lf 4058644027621966921742)) (node (lf 7584210991) (lf 122060555845652) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667109314694) (lf 1144034160575987719) (lf 95667109314694) (lf 95667109314694)) (node (lf 16174686377) (lf 8855401037858544992332) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 124809469689944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 846768000148488224) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797335) (lf 126450682937372) (lf 2214797335) (lf 2214797335)) (node (lf 32438948806682) (lf 1035947769116541018) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510215200) (lf 1044938477039058956) (lf 6510215200) (lf 6510215200)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 119860458373196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789254) (lf 1130511268542185492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642343) (lf 846759203250028564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 122060556337232) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 8053293063) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 983124) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1022405086678351898) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 990879888884105236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 1144009971320422446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 124807187726392) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192074449) (lf 990910675344359446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 1144040758115811430) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 117655797940302) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 7231790286609372577804) (lf 123709622509721) (lf 123709622509721)) (node (lf 545000433077911608) (lf 972880884343177248) (lf 545000433077911608) (lf 545000433077911608))) (node (node (lf 50031738724379) (lf 126451891093532) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685025441) (lf 1022405085738827788) (lf 12685025441) (lf 12685025441)) (node (lf 8302034753247350751392) (lf 990873291411587086) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178801) (lf 999917876343930928) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 638981) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 131956428636256) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022413883174158368) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 7674638249566820237332) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 126452763508814) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082866342) (lf 8855464075059188760628) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 981902380672499858) (lf 124809066807384) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811091) (lf 846773497304055834) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 16107044892) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 117655797940308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 8559982881516640485388) (lf 121510733439131) (lf 121510733439131)) (node (lf 17047617760) (lf 7969930276531855818784) (lf 17047617760) (lf 17047617760))) (node (node (lf 53328528777241) (lf 117659421818926) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 7305631307199385174030) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 972885284268736580) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 94566053691436) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 103365099675684) (lf 121510062301325) (lf 121510062301325)) (node (lf 892973) (lf 120956211675156) (lf 892973) (lf 892973))) (node (node (lf 7527046280383705464964) (lf 139646903238740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 9371981919621785370682) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 124809469526084) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 990906277566218266) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 98964099989532) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 9371927891819419615318) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202833862875) (lf 7674638245168773726220) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 8560118002699601379364) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 12482887738) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 124809469083662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777095) (lf 122055320649742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 8560181070686570725444) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598057) (lf 1144008872278605868) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 9371756733043346669614) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 124809335062566) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 990876590483390486) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 1144037459580928096) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1008918474770874444) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 127558584336488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 7231916398394055458848) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 123151745450012) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486450842) (lf 8855464099248444571744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025179345) (lf 1044912086343729164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 7674674293757002055728) (lf 3178785) (lf 3178785))) (node (node (lf 8412526037914533249156) (lf 13691191372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 1022435872601735188) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 6493947549655459119124) (lf 62129454227529) (lf 62129454227529)) (lf 95666571690012)))) (node (node (node (node (lf 548875) (lf 11543814188) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 125358687682646) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 103364428587034) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 6789140490831622602772) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 963882479369502796) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 8855355988668131672116) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609772716176) (lf 1022435875017654328) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 720660606935629850) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 139646903238776) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 123153356161102) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 999880490532110348) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 936836688792502304) (lf 2056379) (lf 2056379))) (node (node (lf 119857170497674) (lf 98967589650476) (lf 119857170497674) (lf 119857170497674)) (node (lf 1515697) (lf 1022418279878557708) (lf 1515697) (lf 1515697)) (node (lf 811043) (lf 6789077437138304417806) (lf 811043) (lf 811043)) (node (lf 3178809) (lf 120958897029176) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 1089620) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 131956697071716) (lf 15637881001) (lf 15637881001)) (node (lf 486432745389113412) (lf 124807187529760) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1859755) (lf 846777894947979284) (lf 1859755) (lf 1859755))) (node (node (lf 24740957921293) (lf 131950455947342) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 1035926878395613236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 522465940991524932) (lf 14899708003) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 2056437) (lf 7969822186842263846938) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 95662746484764) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405095) (lf 1035951066443415636) (lf 16577405095) (lf 16577405095)) (node (lf 9224371956933029675210) (lf 720652910354235404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 990910676015448096) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455658008) (lf 126455514972206) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 55530505183301) (lf 1022408384407977998) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705543946405) (lf 7305649321597894688782) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162439) (lf 120960239239248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 1106040) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 9371909854331165917228) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 936838889090973732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 7674728321559367811092) (lf 16175177901) (lf 16175177901))) (node (node (lf 43433863553039) (lf 117655797940229) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 1144026463994495052) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 124809335324742) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 1044956070164627482) (lf 8121131109) (lf 8121131109))) (node (node (lf 1252047976952643590) (lf 112155823800348) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11511308765289616048152) (lf 8855464093750886432854) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1144037465621479638) (lf 846777894411108364) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326223) (lf 7674728330355460833316) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1022405086275698708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 8560181040999756775438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342681) (lf 990910678431367236) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384583) (lf 1008901980485435399) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 95665565319214) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192781) (lf 124807187660848) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 7969714098252183502870) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 1080989263820882020) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 8855473095452583051340) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 6124958620587021942796) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 999895885037305888) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 8053751836) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1080987063925211232) (lf 12685107381) (lf 12685107381)) (node (lf 123710025113761) (lf 999913475881435148) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 882808892869345328) (lf 3326241) (lf 3326241))) (node (node (lf 10846892702916925472774) (lf 14630469710) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286981) (lf 1022405086409916438) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 7231817312605183361044) (lf 66528037642313) (lf 66528037642313)) (lf 102263641554972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678048302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 139652339056726) (lf 3825606697) (lf 3825606697)) (node (lf 5302214667) (lf 1022431474957811738) (lf 5302214667) (lf 5302214667)) (node (lf 811083) (lf 990882087907393556) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 1080976069681348684) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1026919677798547508) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933443) (lf 12617277502) (lf 5704933443) (lf 5704933443)) (node (lf 132506789224625) (lf 990879889286758426) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 12482723868) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 1144040757645852750) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107578442) (lf 6493947545257412608012) (lf 6107578442) (lf 6107578442)) (node (lf 8523792446) (lf 7305793446681575456800) (lf 8523792446) (lf 8523792446))) (node (node (lf 981886983751221386) (lf 126455380754476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 6125012664882062114830) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 990910677626060856) (lf 3309881) (lf 3309881)))) (node (node (node (lf 172037) (lf 14630838362) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 15436021862) (lf 3959791659) (lf 3959791659)) (node (lf 486432745389064204) (lf 1022435873407041568) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 7584194661) (lf 103364025630740) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 123151745449989) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 1008908577555464250) (lf 62125695688749) (lf 62125695688749)) (node (lf 522465940991410196) (lf 124807723647038) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 2023651) (lf 972880883940524058) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 95665565057052) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167016493206) (lf 1080989262411497556) (lf 101167016493206) (lf 101167016493206)) (node (lf 9224371956382669815962) (lf 8560009903114404757516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 124807187382286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 999890386271125518) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 14899970236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204807) (lf 17046757502) (lf 204807) (lf 204807)) (node (lf 26941055131661) (lf 9371972904725949218860) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 124809469263908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 999913476418306068) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863934074886) (lf 1144031961552699399) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030833321) (lf 1035940071327039564) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 124809335406672) (lf 118211661586583) (lf 118211661586583)) (node (lf 958549) (lf 846766900636844064) (lf 958549) (lf 958549))) (node (node (lf 14429642899) (lf 5637783580) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 9371981935014948159574) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 936852085981970444) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 1044956070835716132) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 12483231802) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 999917874062229518) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 999917877820325958) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1384581) (lf 1080959577006932014) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 95665565368366) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 1022425978875985968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 990888685111476246) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 125352379449351) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 9372026965513663807564) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 7674485122781442850828) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 7969822190140798730272) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1026943867054456860) (lf 14563877015) (lf 14563877015)) (node (lf 103916332548268) (lf 9371981942711529554020) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890961569) (lf 5534689832924518449166) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 120958896963632) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794593103878) (lf 16107044942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047159881) (lf 103364160151574) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 990876590349172756) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 117656804573212))))) (node (node (node (node (node (lf 155653) (lf 126452897726492) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 15301640276) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 124809334931478) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 720657308400746516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1384601) (lf 98964972666932) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 981880384332185646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353741) (lf 138003474677808) (lf 132506252353741) (lf 132506252353741)) (node (lf 508967238281003056) (lf 120956345892886) (lf 508967238281003056) (lf 508967238281003056))) (node (node (lf 11879456909) (lf 1080990363466727526) (lf 11879456909) (lf 11879456909)) (node (lf 522446697188851732) (lf 1008923970718318670) (lf 522446697188851732) (lf 522446697188851732)) (node (lf 103972048106303450790821912) (lf 6789068428839538032652) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 545000433883349080) (lf 882808891795603488) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 14563942553) (lf 125352379449372) (lf 14563942553) (lf 14563942553)) (node (lf 12685090993) (lf 1022398488668962828) (lf 12685090993) (lf 12685090993)) (node (lf 123709622460577) (lf 666610814337318926) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 7969930285327948841008) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 13690830853) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 14630715482) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1044959918455324698) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 846773496901402644) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 117656804573262) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 8855446060660679245876) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 114361826566224) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 846767999745835034) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 15033171996) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1026938369496236116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350227) (lf 7674539165976971395084) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089201) (lf 7674737335355692335136) (lf 2089201) (lf 2089201))) (node (node (lf 17594132414484) (lf 102266258800686) (lf 17594132414484) (lf 17594132414484)) (node (lf 13624729795) (lf 124809469067276) (lf 13624729795) (lf 13624729795)) (node (lf 4280131069392286416932) (lf 6125039686479826386958) (lf 4280131069392286416932) (lf 4280131069392286416932)) (node (lf 3350935) (lf 118759872987198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 7527082324569524437036) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1022408385884373028) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1044938477575929876) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 131950321729620) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 8486511182484352008250) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 1022431477776384068) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 990900780007997466) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 1026919677798285340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135251876954262) (lf 131949449314388) (lf 135251876954262) (lf 135251876954262)) (node (lf 14832845004) (lf 846773496364531724) (lf 14832845004) (lf 14832845004)) (node (lf 3260685) (lf 999895885305741348) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1022435872199081998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 4353927054535982596134) (lf 7305739393590442262542) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 3260753) (lf 122060286918718) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598033) (lf 1035922481221517356) (lf 598033) (lf 598033)) (node (lf 486415151055323148) (lf 810743596075876398) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 495439944778072078) (lf 1022425978204897318) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 8523735143) (lf 1044956069761974292) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1144034161180262490) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 963882478497087564) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 1044959922616074328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 6789194540624220913696) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 131948912164892) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 9371981937213971415130) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025212121) (lf 936825693676224524) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 8560118003799113007142) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 1022425976996937748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 7969669061156398088212) (lf 66527500755017) (lf 66527500755017)) (node (lf 229383) (lf 1044956073788506192) (lf 229383) (lf 229383))))) (node (node (node (node (lf 548871) (lf 9060679708) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 17046683732) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1022407285701640218) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 999887088138846228) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 102263507845178) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 8264979113515059462196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823225868432) (lf 1022424879901212728) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194321) (lf 6493974574551758274586) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 1144040757645852679) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 1144031961552699470) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687688) (lf 7674512144379207122956) (lf 123159866687688) (lf 123159866687688)) (node (lf 544999333566283832) (lf 120958896832544) (lf 544999333566283832) (lf 544999333566283832))) (node (node (lf 120409073868947) (lf 131949449314332) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548465) (lf 1022407284762116108) (lf 1548465) (lf 1548465)) (node (lf 827491) (lf 999880490666328078) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 103366441549880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 1089614) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 15033368672) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 1130500274231050272) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958091) (lf 7969786154746709934100) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 126452897726542) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 1026919679140855860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 14765490275) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 7969786158045244817434) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 983068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 1008926169741606996) (lf 12416606375) (lf 12416606375)) (node (lf 121510733373595) (lf 6493974566855176880140) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 990906277968871456) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 119858445107246) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 7674566188674247294990) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260741) (lf 120959433932868) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1008900880974118956) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 124807187562532) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 122055723302932) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 1026938371845161046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 1144016568390189114) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653084887) (lf 1044959921273897028) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 8560226083593100328986) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1252013892092182534) (lf 1144013269854748700) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1405154423310975000) (lf 8486511197877514797142) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202833862871) (lf 7969786150348663422988) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244303) (lf 972880884611612708) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338083) (lf 12482936890) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 1044959917650018318) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7305793436785970806798) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227993) (lf 7969930296323065118788) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014184452) (lf 918829990421299246) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 837765193437495342) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 1044959919260631078) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 6789122477532624715798) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1035953267547095140) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 8486529206778466173004) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 127558584352872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7674638256163890004000) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 125351037141020) (lf 5972893717) (lf 5972893717)) (node (lf 1126003273486385306) (lf 9371972933313251541088) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101321433) (lf 990899679556829196) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 990893084902883376) (lf 3211553) (lf 3211553))) (node (node (lf 8412526040113556504708) (lf 139651667968076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 124809334915092) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 6789095454835348815892) (lf 62129454227497) (lf 62129454227497)) (lf 98964972404764)))) (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 126458199326806) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 124807187480602) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 846766899831537684) (lf 909411) (lf 909411))) (node (node (lf 5033271307) (lf 1008918475643289676) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349391) (lf 918833288083767348) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 124809335210040) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 7305631313796454940698) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 11543085084) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1035953265466703950) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 8559955859918876213260) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 120957016981536) (lf 2089087) (lf 2089087))) (node (node (lf 119859250946194) (lf 11543363628) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515681) (lf 103363489062924) (lf 1515681) (lf 1515681)) (node (lf 1876195) (lf 846759202847375374) (lf 1876195) (lf 1876195)) (node (lf 3211577) (lf 1044938479991849016) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 688135) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 15301804132) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 3984857050227617071116) (lf 1022424878290599968) (lf 3984857050227617071116) (lf 3984857050227617071116)) (node (lf 2056363) (lf 7969822183543728963604) (lf 2056363) (lf 2056363))) (node (node (lf 42333143965709) (lf 8926462030) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 9371981916323250487348) (lf 1450033) (lf 1450033)) (node (lf 396363501956268052) (lf 15235530940) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2007267) (lf 990893083426488346) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 95663149137948) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577405079) (lf 1080987063388209236) (lf 16577405079) (lf 16577405079)) (node (lf 9224371956933029675162) (lf 7674566187574735667212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 122060555943968) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455625232) (lf 131953073193006) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042054213) (lf 1022413881966198798) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 999889286759481358) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 122059750867024) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 17046683653) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 9371927868729675431980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 1022431475628900388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 990900779605344276) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 117656670634070) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 963882476215369804) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415255) (lf 124809469542470) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 6125057710773940551712) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893331) (lf 1026932871938015260) (lf 10268893331) (lf 10268893331)) (node (lf 1515701) (lf 1026938370838528086) (lf 1515701) (lf 1515701)) (node (lf 139653010940122) (lf 990893082486964236) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178773) (lf 990899681167441956) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 125356808634426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022407285298987028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 990906276760911886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 1026916381478387758) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 963865983540953134) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 138001327194160) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 990879889018322966) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 1080989262411497479) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 1035940072535146572) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 6493893502061884063756) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 8560081971703559094304) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 139646433132572) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 9372026976508780085344) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 990910674673270796) (lf 15101321377) (lf 15101321377)) (node (lf 3178789) (lf 891816092124102704) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 15033172046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1022407285433204758) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 7305604288900155785236) (lf 66528037642281) (lf 66528037642281)) (lf 112159246352412)))) (node (node (node (node (lf 1138821) (lf 12080685108) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 123159932829786) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1022435873004388378) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 6494001592850987663380) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 1080976068271767559) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 98964100251700) (lf 34637770711055) (lf 34637770711055)) (node (lf 5704933395) (lf 107764756799556) (lf 5704933395) (lf 5704933395)) (node (lf 16174948529) (lf 8560009910810986151962) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094675) (lf 639004) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 131949449314382) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107578394) (lf 6789095450437302304780) (lf 6107578394) (lf 6107578394)) (node (lf 8523726910) (lf 7674728328156437577760) (lf 8523726910) (lf 8523726910))) (node (node (lf 18143888236565) (lf 131952938975276) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1022431474018287628) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 846761401870663694) (lf 1876069) (lf 1876069)) (node (lf 3326265) (lf 999917876880801848) (lf 3326265) (lf 3326265)))) (node (node (node (lf 303109) (lf 15301910628) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 139653412798566) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301387) (lf 124809335013408) (lf 121510062301387) (lf 121510062301387)) (node (lf 925805) (lf 936852086518841364) (lf 925805) (lf 925805))) (node (node (lf 81000834017446539126980612) (lf 123154228576340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 1035930175722340410) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 114355853721662) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 120958896783386) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 1144009971319816220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135252279705766) (lf 125352379449428) (lf 135252279705766) (lf 135252279705766)) (node (lf 123709890977997) (lf 846766899294666764) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 6789194542823244169252) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 12080234548) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1022424877082640398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 846773496498749454) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 127558114312296) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204805) (lf 783720902088310828) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 9371981911925203976236) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1044959919126413348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 8560226080294565445652) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 119855693889626) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 112158239785036) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 124809469624400) (lf 135804653068487) (lf 135804653068487)) (node (lf 958517) (lf 990882088712699936) (lf 958517) (lf 958517))) (node (node (lf 963853893275631750) (lf 117653516173340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 1080981566367072342) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 972880883000999948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 6789194543922755797030) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436579) (lf 139650460008506) (lf 125906229436579) (lf 125906229436579)) (node (lf 963880284776317062) (lf 103364025933844) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243941) (lf 122060555796494) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 122060556255302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 95665565057029) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 1144009971320127534) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 936845486160740400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 990893083158052886) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 1144039658134208517) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 1144026463994839116) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 990869992742436876) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 990893083829141536) (lf 2023655) (lf 2023655))) (node (node (lf 10805780629) (lf 1035951066443415580) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 1144039658134372452) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 6051198666989325418510) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 122058408591408) (lf 3309861) (lf 3309861))) (node (node (lf 11745435815) (lf 983118) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1022424877619511318) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 8559982885914686996500) (lf 132506789404901) (lf 132506789404901)) (lf 123151744991237))))) (node (node (node (node (node (lf 90119) (lf 131948911755271) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 15435874388) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 124809469149206) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 7674566191972782178324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1646745) (lf 1035926879268028468) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 8486511175887282241582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579089) (lf 1044959919931719728) (lf 132505178579089) (lf 132505178579089)) (node (lf 508967238280806448) (lf 7305793441184017317910) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 14026940557) (lf 126452763656294) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1026938369496236110) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048137830297584074776) (lf 846758103201513484) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 545000433883349048) (lf 891816091050360864) (lf 545000433883349048) (lf 545000433883349048))) (node (node (lf 14564139161) (lf 1144039658134208540) (lf 14564139161) (lf 14564139161)) (node (lf 12685090977) (lf 1022399588180606988) (lf 12685090977) (lf 12685090977)) (node (lf 15101272225) (lf 7231790287708884205582) (lf 15101272225) (lf 15101272225)) (node (lf 3309863) (lf 990906279042613296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 13691297868) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 139652607492186) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 1022407286104293408) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 792714902438805524) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 123154228576334) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 9371954894725486215220) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 124808529936464) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 747682204699901978) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 15301640220) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1035945568885194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 7969687071156861091852) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089185) (lf 990900780410650656) (lf 2089185) (lf 2089185))) (node (node (lf 15944663597068) (lf 11677581358) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161600707) (lf 1044959917515800588) (lf 14161600707) (lf 14161600707)) (node (lf 134706081112293) (lf 6493974567954688507918) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178821) (lf 14765490238) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 16107044869) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 8264952087519248678956) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 1022413883442593828) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 882786895388983316) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 8926462036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 8855446063959214129210) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 1022435875822960708) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 8560181047596826542106) (lf 1859795) (lf 1859795))) (node (node (lf 98966046916740) (lf 1035926877187244060) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 1144046255204073556) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 792710504392294412) (lf 15034196172) (lf 15034196172)) (node (lf 3326221) (lf 8560081973902582349860) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 12080578612) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 124809334865934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 4353900032388126785574) (lf 999900281875922958) (lf 4353900032388126785574) (lf 4353900032388126785574)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335897) (lf 1080958476085460999) (lf 335897) (lf 335897)) (node (lf 486413501586505740) (lf 8043591159733843034158) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 495439944778039310) (lf 1022431475763118118) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 7449927759) (lf 1044957169273602068) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 1080987063388209159) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 9371909871923351961676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571222) (lf 15235530972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443539636) (lf 846773497706709024) (lf 16443539636) (lf 16443539636))) (node (node (lf 5972893719) (lf 8053702684) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 9372026973210245202010) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321437) (lf 120955674804236) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 122056931262502) (lf 3293463) (lf 3293463))) (node (node (lf 6641602578041397330052) (lf 126457528238156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1022431474555158548) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 990874391325884436) (lf 66527500754985) (lf 66527500754985)) (node (lf 1105948) (lf 122060556402776) (lf 1105948) (lf 1105948))))) (node (node (node (node (lf 155659) (lf 139646903238684) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 119861129461846) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1022413882771505178) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110232232) (lf 8560009907512451268628) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1006739467) (lf 1144016568860000314) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 918833285265195060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898653840) (lf 1022425979412856888) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194289) (lf 6789122479731647971354) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252850316) (lf 1144046255673950320) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 119854821228622) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 7969660049559096819724) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 122058408460320) (lf 2089211) (lf 2089211))) (node (node (lf 120409073868939) (lf 1144046255204073500) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548449) (lf 1022408384273760268) (lf 1548449) (lf 1548449)) (node (lf 843875) (lf 5903633721598635327502) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 936852088934760504) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 638983) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 139653010145376) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1022418281220735008) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 990888684977258516) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 131950321729614) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866318) (lf 9371972909123995729972) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48933972369429) (lf 15235514556) (lf 48933972369429) (lf 48933972369429)) (node (lf 531488534281470002) (lf 990888685379911706) (lf 531488534281470002) (lf 531488534281470002))) (node (node (lf 1220629) (lf 17046683676) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 119854821228628) (lf 12416606359) (lf 12416606359)) (node (lf 122610245066907) (lf 6789122472035066576908) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 999913477223612448) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 123156980039726) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042021443) (lf 1022405085873045518) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705812644005) (lf 990879888481452046) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293509) (lf 120959568150598) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 983045) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 94566053740588) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1022424878559035428) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 1044916484390240276) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891648401540) (lf 1035945571099918422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 963882476215320652) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 1022431477910601798) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 990910675612794906) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 1008908577555300380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 8855446079352376918102) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 990888684440387596) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 120958896865316) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 117660227125306) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 1022399588717477908) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 7969885230639977381902) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277145) (lf 990906280384790596) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187975) (lf 95666437734446) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1035923578652573742) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1022418282294476848) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 846764700942467094) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 8855464088253328293964) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 5460875833932270125068) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7969786161343779700768) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 126450682986524) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 8855473106447699329120) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179297) (lf 990900779068473356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 999900284157624368) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113757855876) (lf 688206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 124809469132820) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 846761402273316884) (lf 66527500738633) (lf 66527500738633)) (lf 98959536390151)))) (node (node (node (node (lf 548883) (lf 11677319173) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 131955757547606) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022424877887946778) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 738671706910261268) (lf 909387) (lf 909387))) (node (node (lf 1812062219) (lf 1026932874152804428) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 1008905279020580916) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 124809469427768) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 7674566195271317061658) (lf 16175145169) (lf 16175145169))) (node (node (lf 1812127763) (lf 11677319196) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 125352379449422) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866572952) (lf 846759202713157644) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523792494) (lf 122056528609312) (lf 8523792494) (lf 8523792494))) (node (node (lf 119859250946186) (lf 119858310889516) (lf 119859250946186) (lf 119859250946186)) (node (lf 1450145) (lf 124807187365900) (lf 1450145) (lf 1450145)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579)) (node (lf 3227961) (lf 7674728341350577111096) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 1106004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (node (lf 486432745389113356) (lf 1022425977802244128) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 1663147) (lf 990893083023835156) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 139646903238734) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365801) (lf 1080962874669400116) (lf 26941189365801) (lf 26941189365801)) (node (lf 522465940991524884) (lf 127555966140515) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 2007251) (lf 103364428283930) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 1008901980485435420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12013854871) (lf 1144037459110920276) (lf 12013854871) (lf 12013854871)) (node (lf 9224371956933029609626) (lf 7969714092754625363980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 1044956070567280672) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164750401552) (lf 11677925422) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 1022418280012775438) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 846767998940528654) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 120960776110168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 17046741118) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1022435873675477028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 117656804851798) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 1008918473160163404) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 1044959921408114758) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 6493992592248802672672) (lf 8121131061) (lf 8121131061))) (node (node (lf 118207768879251) (lf 1035940071326973980) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 8855473100950141190230) (lf 12416622745) (lf 12416622745)) (node (lf 139653010940118) (lf 999900281741705228) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195157) (lf 990906278237306916) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 126456320278586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 1022408384810631188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 999913476015652878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3228009) (lf 999913479773749318) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1187973) (lf 1035923580733145134) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 1008901980485746734) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 882802290632196144) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 846773497035620374) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 1080989263955099748) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 9371981929517390020684) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 846754804666581004) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783959) (lf 846777895753285664) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 1008923970718318620) (lf 10805780631) (lf 10805780631)) (node (lf 103916399665325) (lf 8855473108646722584676) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961617) (lf 122060555780108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 936852088397889584) (lf 3195173) (lf 3195173))) (node (node (lf 10847144904496058220550) (lf 15301640270) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 7674539170375017906196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9060335644)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 125358956118106) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 124809334964250) (lf 13758980291) (lf 13758980291)) (node (lf 495455339215929386) (lf 846767999343181844) (lf 495455339215929386) (lf 495455339215929386))) (node (node (lf 11476770955) (lf 112159112495180) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 1144013269855010868) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 124807724630084) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 6789140494130157486106) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 688156) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1144046255204073550) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107512858) (lf 846761401736445964) (lf 6107512858) (lf 6107512858)) (node (lf 17114783967) (lf 7969876233336327274528) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888236557) (lf 11543707692) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 693632412101591054) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 1044956072177893432) (lf 3162431) (lf 3162431)))) (node (node (node (lf 565253) (lf 15301927012) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 16107110512) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 138003474546720) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 972880883537870868) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098436) (lf 123151745449991) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695688721) (lf 1008908577555513402) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 16846127166) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1044938477978583066) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 98961281417244) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252279705750) (lf 1080990361923141716) (lf 135252279705750) (lf 135252279705750)) (node (lf 123160135155916) (lf 990882087370522636) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178765) (lf 846773497975144484) (lf 3178765) (lf 3178765))) (node (node (lf 3422855203) (lf 117659824472116) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115943860034904068) (lf 1022425976594284558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 120960238354494) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335877) (lf 918828890909671468) (lf 335877) (lf 335877)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 990910675210141716) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 1144034160575987717) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686381) (lf 1144026463994544204) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1044959922079203408) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 999889287967440928) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 123151745400860) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 9372026971011221946454) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510280784) (lf 120958896668684) (lf 6510280784) (lf 6510280784)) (node (lf 3162391) (lf 846773498109362214) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 13690847308) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 124807187431444) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 990910679236673616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253521) (lf 95666438078510) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 963865985822670894) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901350691461298454544) (lf 1022431476434206768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 972880883672088598) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456911) (lf 1144039658604183652) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579221) (lf 117653516222542) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 5903624713299868942348) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023639) (lf 999900283083882528) (lf 2023639) (lf 2023639))) (node (node (lf 12416393365) (lf 1080987063388209180) (lf 12416393365) (lf 12416393365)) (node (lf 174826577149998) (lf 1144040757646000230) (lf 174826577149998) (lf 174826577149998)) (node (lf 123709890896033) (lf 6124985643284297842702) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 1044938479454978096) (lf 3162407) (lf 3162407))) (node (node (lf 15503532199) (lf 17046683726) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 1022425977131155478) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 6493974571253223391252) (lf 128108608659625) (lf 128108608659625)) (lf 123154362794012))))) (node (node (node (node (node (lf 155655) (lf 131950455947292) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 16107044948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1044959918186889238) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461608) (lf 7969714097152671875092) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1646761) (lf 98964972961844) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 9371981913024715604014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080987069898653896) (lf 103366441852984) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194345) (lf 990906277297782806) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 1144040757645852677) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 1035945568885194830) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297449857048) (lf 666609714825691148) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 545000433883217976) (lf 936852087324147744) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 1269787) (lf 1080990361923141660) (lf 1269787) (lf 1269787)) (node (lf 1548473) (lf 1022401787203895308) (lf 1548473) (lf 1548473)) (node (lf 15101206689) (lf 7305577264003856629774) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 990910677089189936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 13691314252) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 126458870415456) (lf 11879653541) (lf 11879653541)) (node (lf 981896882577490058) (lf 1022408385615937568) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 7231916391796985692180) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 125353251864654) (lf 11476885643) (lf 11476885643)) (node (lf 792729753094504590) (lf 8486529193584326639668) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698569875) (lf 118759873077336) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 990883187821690906) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 15435874332) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1080981565829988436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 990876589812301836) (lf 122610379350171) (lf 122610379350171)) (node (lf 1974497) (lf 8560181050895361425440) (lf 1974497) (lf 1974497))) (node (node (lf 1318945) (lf 11677630510) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1022398488803180558) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 846764700405596174) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195205) (lf 936856487249707076) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 16107217008) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1022418281489170468) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 936830091722735636) (lf 893005) (lf 893005))) (node (node (lf 918813498284261508) (lf 8053751815) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795126800) (lf 1035930176930496570) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748119) (lf 124809335308356) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 7969930273233320935450) (lf 1859763) (lf 1859763))) (node (node (lf 98966248267908) (lf 1080962874132037660) (lf 98966248267908) (lf 98966248267908)) (node (lf 66524279119913) (lf 139646433427540) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025195735) (lf 7231916387398939181068) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 990893084097576996) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 139650057355316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 138003474399246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 4353927053985891008550) (lf 120958896685070) (lf 4353927053985891008550) (lf 4353927053985891008550)) (node (lf 3178841) (lf 7969885260326791331908) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598041) (lf 94566926450732) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 8264952088618760306734) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1022435873809694758) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 846761402407534614) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 123154228772960) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 981896877006602316) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 16846143708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 792721499508572192) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 117653516222492) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450858) (lf 8486529217773582450784) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025212065) (lf 122055186432012) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 846777896827027504) (lf 3326231) (lf 3326231))) (node (node (lf 8412490009117514285188) (lf 131955086458956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 972858890016981012) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 5903651739295679725588) (lf 66528037642341) (lf 66528037642341)) (node (lf 94566925828124) (lf 1044956074325377112) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 286731) (lf 139647037456412) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 123159664394326) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1022418280818081818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 6493992585651732906004) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812045835) (lf 112159112200268) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 1080987069898621072) (lf 1022431476971077688) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177961) (lf 846764701210902554) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 1144046255204073479) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1144034160575987790) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687640) (lf 990873291277369356) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056411) (lf 1044938478381236256) (lf 2056411) (lf 2056411))) (node (node (lf 102264984453258) (lf 139646433427484) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416589985) (lf 1022413881831981068) (lf 12416589985) (lf 12416589985)) (node (lf 811075) (lf 6051207674188580175886) (lf 811075) (lf 811075)) (node (lf 3309873) (lf 972880885953790008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 1105998) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 126459138850916) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 103364831240224) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 999895884231999508) (lf 1859787) (lf 1859787))) (node (node (lf 42333143932939) (lf 131948912164871) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071953480082833550) (lf 8855473082258443518004) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48933972254741) (lf 16846127292) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 846777895350632474) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 1080958476085461020) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416508055) (lf 1026943867054456916) (lf 12416508055) (lf 12416508055)) (node (lf 122610245001371) (lf 846764700271378444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 8560226086891635212320) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164750401552) (lf 125356003328046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 46734412161093) (lf 1022407284896333838) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 999887087736193038) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 972891881338503248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 983047) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 1144008871808499756) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 1022425978070679588) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177933) (lf 7305793440084505690132) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 1080981567373705302) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 112158239735884) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 1022435875957178438) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 122060555894810) (lf 991349) (lf 991349))) (node (node (lf 1252047977019793414) (lf 112155421147164) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1405189058262794264) (lf 8486529212276024311894) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123160269373654) (lf 999895883695128588) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293455) (lf 1044938478649671716) (lf 3293455) (lf 3293455))) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1022401787740766228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 990900779202691086) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293529) (lf 8560226106682844512324) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253511) (lf 1008901980485435397) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 1080959575597367342) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 103365904982064) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7305631311597431685142) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 1080989262411497477) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1026932873280389196) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 990888685782564896) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 131948912214044) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 9371981940512506298464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321425) (lf 990906276626694156) (lf 15101321425) (lf 15101321425)) (node (lf 3277089) (lf 8560118009296671146032) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 14362001486) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1044959918052671508) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 693635710636474388) (lf 66527500738601) (lf 66527500738601)) (lf 98965106622492)))) (node (node (node (node (lf 548899) (lf 11677319175) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 14362280022) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1022425977399590938) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 7231862348601457147924) (lf 909355) (lf 909355))) (node (node (lf 2885902347) (lf 1035940073407561804) (lf 2885902347) (lf 2885902347)) (node (lf 26941189316623) (lf 1080962874132250676) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 1044959920468590648) (lf 6107603027) (lf 6107603027)) (node (lf 16175145137) (lf 7969714100451206758426) (lf 16175145137) (lf 16175145137))) (node (node (lf 3422773267) (lf 12080021532) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 126451891093582) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 990874390789013516) (lf 1794139) (lf 1794139)) (node (lf 69826908110910) (lf 1044923081460006944) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 981886983751221386) (lf 125355869110316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103366442483872) (lf 1022424876948422668) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 990874390923231246) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 999913478834225208) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 14362402902) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 131956831289446) (lf 3154485291) (lf 3154485291)) (node (lf 486431095920295948) (lf 1022431475360464928) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 9224444023323630321834) (lf 999900282278576148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 139646433083399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 1144013269855305780) (lf 26941189365777) (lf 26941189365777)) (node (lf 522464291522641940) (lf 127558584074344) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 2007219) (lf 936852086921494554) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 1080959575597105180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577257623) (lf 1035953265466703956) (lf 16577257623) (lf 16577257623)) (node (lf 9224362949183415074970) (lf 990879888347234316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 846768000416923684) (lf 3260681) (lf 3260681))) (node (node (lf 123156108083344) (lf 139649654702126) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926090784102505085681668) (lf 103363623280654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 7674593210272011567118) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260743) (lf 122060287737944) (lf 3260743) (lf 3260743)))) (node (node (node (lf 139271) (lf 17046683655) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 9371954890327439704108) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 124809335046180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 990906277163565076) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723237347941498886) (lf 1144031962022789206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 1026932871938080844) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631447) (lf 1022435876628267088) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 6789140497428692369440) (lf 958565) (lf 958565))) (node (node (lf 14429659287) (lf 112158239719452) (lf 14429659287) (lf 14429659287)) (node (lf 1515689) (lf 1035945570093285462) (lf 1515689) (lf 1515689)) (node (lf 139652943790294) (lf 103363488759820) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277077) (lf 990910676283883556) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 131953878499386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 1022413882368851988) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 990910674807488526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 990910678565584966) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253509) (lf 1080959575597105157) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 1080959575597416494) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192721) (lf 1022424879364341808) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 7674638250666331865110) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 125353252028516) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1080976068808933452) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 639588117061419020) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 7674674284960909033504) (lf 2089207) (lf 2089207))) (node (node (lf 12416393367) (lf 117655797940252) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 1035953266674679908) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 1044956069225103372) (lf 15101305049) (lf 15101305049)) (node (lf 3227941) (lf 972880885416919088) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794660253702) (lf 15435874382) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047094345) (lf 1022413882503069718) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 7969687075554907602964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 5637373959)))) (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 126458467762266) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 138003474497562) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 747678906165018644) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 1144026464464650316) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 8265105214304626065460) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 108864268427334) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 846766900234190874) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 14362001436) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 139646433427534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 50033282596890) (lf 693631312589963276) (lf 50033282596890) (lf 50033282596890)) (node (lf 17114718431) (lf 990899680899006496) (lf 17114718431) (lf 17114718431))) (node (node (lf 15944730714125) (lf 139649520484396) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 124809334849548) (lf 13624713411) (lf 13624713411)) (node (lf 4280131071041755430980) (lf 990876589946519566) (lf 4280131071041755430980) (lf 4280131071041755430980)) (node (lf 3244351) (lf 107764756545598) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155205) (lf 15435874309) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 139654083887216) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 124809469231136) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 120958896734228) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743115) (lf 123154362794068) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672361) (lf 1144016568389894202) (lf 62125695672361) (lf 62125695672361)) (node (lf 531473140380483654) (lf 127558583386174) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 2056419) (lf 120956614328346) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 98961684070428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 126451891093588) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15034196186) (lf 999889286625263628) (lf 15034196186) (lf 15034196186)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 936826794463068174) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 999895883829346318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 122059749982270) (lf 3211601) (lf 3211601)))) (node (node (node (lf 204817) (lf 94566926106668) (lf 204817) (lf 204817)) (node (lf 59926403915789) (lf 1144008871808794668) (lf 59926403915789) (lf 59926403915789)) (node (lf 495439944778072134) (lf 103365233893414) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 7584211023) (lf 999917874464882708) (lf 7584211023) (lf 7584211023))) (node (node (lf 95667176464518) (lf 1144034161046044762) (lf 95667176464518) (lf 95667176464518)) (node (lf 132503030833297) (lf 8486466156383682871372) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 124809335472216) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 6494001599448057430048) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 125351037091868) (lf 1677910037) (lf 1677910037)) (node (lf 34088820293674) (lf 1026940569861783642) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510280736) (lf 122058408296460) (lf 6510280736) (lf 6510280736)) (node (lf 3211543) (lf 999895885439959078) (lf 3211543) (lf 3211543))) (node (node (lf 125905692598437) (lf 13690896460) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 1022424877485293588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 6789077440436839301140) (lf 57731273498665) (lf 57731273498665)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384593) (lf 95665565057031) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 9371909855430677545006) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461164236816) (lf 1022435874480783408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 120958896750614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 1144039658134208519) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 123151745450062) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 6051198665889813790732) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295513) (lf 8560118000500578123808) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563877013) (lf 1035953265466703900) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964701230) (lf 16845865059) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101304993) (lf 6493920524759159963662) (lf 15101304993) (lf 15101304993)) (node (lf 3211559) (lf 122057602351152) (lf 3211559) (lf 3211559))) (node (node (lf 11745419427) (lf 14362001492) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 1022431474689376278) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 6789122476433113088020) (lf 132506789404873) (lf 132506789404873)) (lf 125351036682247))))))
set_option maxRecDepth 524288 in
private def p30942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8602a83e08e431c343904fe98e1a3fa20f3c04303cd14d638785348a671c3c29945398e1e14e2298c70f0a6114de3878536819700fc06540c7807e031a0e3c599038d0ea62cb83a8828b01040a2414180820502070c04f01c1175e2ca85d6a033010480c415b80a2056a06fc04f01bd036e02780da81bb013c06e40c9807e0322066c03f0199050e0208142828f01040a345b58b2616d22dcc5930b7117562ca85d48ba716542e941e5808607920f6c04303d907a602181e883d7010c0f543c3808a0f0a1e0c04507810f1e02283c6878b01141e243c9808a0f221b3c71106cd0da6388836886d71c441b5436d8e220db22dbc5930b6d16ee2c985baa21b013c88650f98ca243e2859c70f21654236029908c8e571cac00c511d814a18da88dc06b026a1d5439951198a4e064a1d2c3df0b2e0e9436551178d9604ac88851158c62094412786cb222712842518034a22318c4888450782d600f428351118c5e02ac83d510f874e109c01484a8a21b03fc885c0a501b90a7614e833aa21319140e88260a20f166431881e9050d42e620990b8a20b3c7c2ce8eda9acb359472481a11e25440e1ff8405075144060cd81a11a4d3b7686f802f0242081c1a14e0b9dba382c17f8efca1ff08f485ec37b0cd642f287ec03f008a120c22d4ff7882e3fc278bc19f181139367458dfd033e34aa6b4c23d1fed34be7268d6903423c5a68ecd1d1a5e067c7474d1d8336068468e4507895e141a87dc1ef055143e601f8043059e090414350f7841631aa872d0e500d543d603590e5017943ce33785d4a1e30bc419d50ef8cc6170239ac7dd0e6a01aa3b8c7c5035e1e8c3b850cba19601aa876c6d70c82162c19281c90b4143ae0bb80888f9706cc3e58504a1d31f1c3aec7df0eb9439e0d790dba1b61d82283c507026e1f263e487558fc21d52283c3f10a0d439686c8732a1c71db40da50e18222053282cc7950f151cfe82c873ea1bf01440298342a1bb1da43a3c7df0e8d1f2e3e590db8fba1db23dfc7bf21b31f8439f50d78306041c04450d580a2014c19f50d382120222868c70f0a7d433e283873780d61cdc3e650cd80d611fc865c7350fba1f02864c2df01111dde3ee8776832b06140444193832a00a40c950c7859e431633982aca1870d0c19d812102ee056a860c10b011142fe16682aca17b1c5c353c6a706bd42ee34182b3055142e62348462a16f1bb43318714a16b03f406e50b38c5e1b1429b50b1849641e2857c3cd0b81404e32580b5202542b605a83b5086d42ae26e8342a0d70bc483550a9880e0222853c76f214b1cdc0354fef8e2218d412782511fdd1e563ee87948f331f4c3cc50a38ba2182a850c6730c6d422638886c905ee0be48448538a13f11ac342509d8e22092c1b5509b849618da84cd0850c6d41f628e851b0c2a41f2808c711031a109480890978e2209440c6836ca12b020404281b69feb1c447fa505f80d6417c1a85093824206427f9c4ef0981143e3888ff28a17142c042850e86df1c441b744e98e223fa2271c4e90d76138a848c6ed0cc61c5a2e3c58d0b8d2a6e36c8a9aa11f089410f85b4a11b16542cc8206a11702a40c59089884600d2843c2451ff54216210841d0069420e0188190a1030dcc7fd507f8bb6170a83ec6a50e2941ee2cb8599006941e638882f106dd41de3778714a0eb18fc2358413016a10d2839c6530c6d41c632e8714a0df092c156506d85721a12835c62d0c520d9a834c2dd05091846308861b0d0a0a4c2315067892a12fa832c4170a31418e24e8521882e1482830c34f00d6417e3cb87378fb61cda82ec2f50d96049419e45cb873a0f72150c0530b960a8410343298086087c0df81e8863f0c7c35b8328818b00fc13b80c4a0b71d5482cc7e10ed5415e24f8532a0ab03b40d65053823e0474365405d80c2017404780b6a0a30bb41b3504f8dfa056a826c2eb067904fe02082eb05ea04fa7f5c6fb1fd5412e35e86c909c1412626184cb0d953bce8248ee3043a3bca824c21904363bfa791c3eb07ea3c8a823c04102fa0222822c1bf03ce07943718322a08706fc0f34f2786460c7c371822b0c153c8602a90428487014c1208243040d3c6678c8f2707ce3c8278cc3ed07e63c62821c3a307b541060e28252a07f0fec1fe84509da708341098ed2a07b014c1118088a077046c09f503984320d2a81bc70f203e031c81ac2410cae40ce20f8636a063136c26a86caa05f0ff4247502d8d2a1242815c05508020222814c5950e1a1bcc365502784f6407a812c11b062204fa811d01f018e195c142502188161a54306501f807e03123bac7e10ee940760088005000201ac1e787310f631f7c3d8501783a2405a80dc40b0111406608c8144a02f0ed436e85a38b16168a80ac07d0a19123624f870f0a72108c1ee4487890e0204246501388d2104c21a50118d9214e27f6cfed0a71403e388824506e60daa7fcc64b1ff140361768326a01713bc2ae45b38b2616ca804c7610fba1d2a803c6fd0d954016387841f0a6d400e33484170e2a1a9428c50018dde3ffe33487149ffb0bc43654ffb8e220bc41b34ff9816a09927fbc2e906bd3fd6178824b06cd1ef63a387df0f793fce17883689fe3125c28c4fef8a6e3fb625284a700693fae2ca8677040a175a7f4c6f70e41181e20983cd08bd181630280870c0d) (ReplayFast.packedGroup 6 0x133c1ef526981da00dc02481110e621d5493152678c4a18d422b5265830203ec8545263834204da930c113033604da92fc3110285073e0e783baa4bb1b8c2dd525b80d2019422e83cf029e49663d38766a4af12bc1cc83b6a4ab19d439042c58e661e3c1624745876e1e8c3a252538106144a928c10b0921493e0a5801303e1469e32b91a6a49b1e8c3ad524b8306144a924c08700fe123a923c63b0d0549161f68734a4871bec33b82050ba9490621e844b0c6d0d0610a803b0092058c852433986821af419c523f82d6044491ec4bd029948ee1a685dd03ad48e609386caa46f044409b523585d61b2a919c1c303d10c76115802f20a60c74918c5ad03d148be2678510a45b16bc307522b826a003405b52298b021452913c4bb0a19489608d8140a4470ccc19686caa4430cd4365521f8b5e0f1290ec4430781486e089819f026d486604d80c6a42f029c0c8521583ae484e0fa87390ee548463bd8758a41f1d740a6520d8b021222905c2f50069482634a848ea40f023406b51eda3da1d2a902c5ab0789480e04c80f901b90cfe36386b9067d480604e91ff820a031a8fec22703d147ee11481e6a3f305848f881150e961d840a650a9808a42a25f0c039007a2f828fbc5af079147d608a814aa3e703a40738eeaa3e3025406a51ef81ea03ac6d251ed8ec2052a8f5c039007a00ec70b4d85807200f46c251e98df6175a8f3c3f519b947960dc81f4a3c71ccc7c3c7a10bf13e167778f870ab63e128f0d11309c9456e36d915aa3bf0f1422a51dd8372074a8edc27303cd476638882f1200d475e0bf8146a3ab02040db51d389de04cc8e8c4950969473e08080cca39b03ec06f51cb814206428e4c66b0e2d471e0998300a38b0bc419e51c389ee157a8e0c643152d46fe125836ea37b105421b51bba14a1f342814b5ba3762c9c27b8b5aa37713cc2778b428f7f1efc05d51b98242056a8dbcedd040e00ac0c851b5816a06928d9c13303491b7e0e886df0b4145de1b99176a3630bcc10351af8aca14fa8d6c241051146ae12082aca3531b8c36551a7848218da8d2c3930679468e24b851a952f0ed42d14a91952211a454b51a186c61b2a8cfc6f90d95467637185b2a337026401a519989e213028cbc4f1096146560f185b4a15f19b4857519384964592853d0a70359464639a874aa31f021c04185149fe712547f9518d8c6a0a228c5c10108a9462603f8083036d461e04083c2a30b0bb4191518384fa18da8c0c7550e6145fe32a85baa2fb08e48bdc2e906c145e624a84b0a2ef09141b3517585da1b2a17ec6ad096a0bf4383517387ee08748b8d0cb08f545be05180e0a2db09148b2516b813a407a8b4c49722c1449e20f9126a2cf13bc2af516586e241428b1c3a10781458628c86150e29457e2ec83cb0ba545760e181e4a2b704cc25b515981fe0ab28abc39d07b54556234855ca2a719d437985d70ba6089430751518242413a8a7c3b70f4601aa8a6c0a101b544962099124a29708c430451498da217743825147846218328a2c78f0e65450e0be8142a2830284070513fa0a6050a89ec7330f1e0b2289dc5dd21eb190c87a51398e5a1d2289bc14d226b1d74397513381420372169c2d305a20222303c4690c0d44c607f80dea25f13dc2ae512d821206da895c4c90a25127624e9129882a1462893c53b0a61449611e861ca0c308648305123845e182216bc2db05ae0222890c6d309ee1c0a88fc7330f1e0b2a883c547093e14c287ac3b50b3d43be2798702a1c308bc30650c381fa037a857c2370c394116395872ea06f13c43814ff1882a3fc2812c03721e918463368610a047164c8834edd85ea3b727f6d0df21851f863878fec8fbf010c82247dd807e40da3edc03f20451f6637890ae891b015424646078cca181a3ebc04921c11f562c690ee8fa705f481245c58b1a17122cfc58b0b3d04d601c81348b8316342e041d5807607520ebc03b03ad074e01d81d2877300f41dc43b7807a0eda1ddc03d077502ee01b80ba816f00dc05b40b9806e02e205ec03701790536024814c82a301240a8414f8092053a0a5c049029504e601c813881a7011c06940d7808e035a06ac04701a9036602380d883e7012c0f941f5809607d20f8c04b03e107e602581f8827700e409d43bd807a0ef20ecc03b03b107de02581f6826f00e409b43d1809a0f421e9c04d07a50f3e02683ce87ab01341ea45c38b1a170a3d5c7db0f551e0e3ed87828ef31f6c3bc47438fb61d0a3c6c7db0f191d363ed874c8f871f6c3e147b78fb61eda3dac7dd0fa91ea63ee87a88f031f743c047618fba1d823d7c7dd0f691e8e3d187ae8fa31e8c3ec47c58f461f423ddc7a30f891e9e3d187ba8f431f4c3eb479d8fa61e823c7c7d30f1d1e163e987848ef71f4c3bd472d8fc21cb23bec7e10f4d1cae3ef872a8e771f7c3ce47398fbe1df2035c73b00d51cce39c806a8e631ccc035472f8e6201aa00cc72f00311cb63968018a0ff196c2c6907e8b43162c2d050178c96405a885c04f2215440e2cb9102a16b013c85a50f38b2a43ca87ec64f21f9431e12090c6a09f014482742a184420a82062c1030189423e2c9908e8b9701542e550578e1e415a828c71120a1410e10f9042a077010481d502184624082103c053040d0f7e02a83de87c701541f143dd80aa0f721edc05507b5)) (q (ReplayFast.packedGroup 6 0x4ea60bc84cd0a19487e203921ea583087c96053a788ba03529d2c07f010e032401683c0a6b300e49ac53a3807205ac1fa9358a7430e642df83d0a73f023421780baa73b05e48dc539b81f2407a9ccc03f020202223dfc3ef01d610bc04687bf08f54e5e1f280810f4a495c21480c6a72b041421e809f01914e4e08982ff02694e4612e80baa71f020c04285d10c1948b6203922ca71b16b4194538b82f213340ad538980964e1e39993858f320d2a9c1c78503e94e06040807f078a00cc0f4537f82c20454873814aa6fb135c092815aa6f708541a5537982fe050280ac08120294dde10581b903ad4b9e07992e6a6eb193c22c515787f6455a80dc10b20354dce01e83f121494dc6201921ca6df0254069536d862a4bba48ac92d12320dec48a536b897a301a9b4c0a120f547e607391f8a6cf306c2ad8c18a6cb156c6485341a68232229b1c0e717814d8633f8c3692df12bc4b7535f97a205ac61c4b378bc22cda99ac15f262704440a54aa98b2a2aa498983b515ee2aae2ed8af29553179c2ee8af1076a2cf2553c5930b2a2a9c55585e1155143de99a8ccb07de3372621cc4321ee316a9aec01303a51a5e34b8604a6b705bc0b38be8a6b342943ab8136a6af03e4635530fa61e06b29aacc13033a2e529a9c043007e0a2a9a8c02902814cfe8528701267d4d3e076934d811e02da8fec5930b3247f29a5c17f0a294d260a08322a68f4d0c19153458d721b1c9a1c33d156b05cc08c814095632ad4558534197ba0bfc625533f8f2e0d3299ed11f009a30d299dc08303ba051a99ccca50ab632a299bc449018d310e10b821118854cd61fb83f319854cce5ee819b182548ae0b590e4827704ec3984b5581da03d45cd49558eaa48aa09dc7550275254e4aa85dd12a52d4622683c696532d545a985e116a12c8e5918b28a66300e401e8bdea65f2e540d08bdca65b008c03680c6a6570c445b6532999ba156c671532786a62db2635c09901b50b1633f82c498bb3174642820d18d5317610d821118b91fbe1ff87eea64b30fc991ccdb0ab63382990cbe90ab62f9298fc18507fe145298ec19b18414c6e619819b18294c6634c914aa62f33645abc67f19012d562c98595169e2d5c2f38b5492ff164c2ca897ea62b05ec0a353138b2616545a18ad99676176c59f4ad795b62b642ee8ad69317053487485009303046c0a2497f931626042f085e712fd2ad62ed8ab4a6231d1c069530f8ed24b863ae814a96db164c2cc92e096d3324c3808cde96cf2da45b385e716d92da62ee85e116d14c3601480c6a617303c60582ff179d4c262ce8c32a60f05840a64bfd8f561d8a592c04d00922ff24b6c029028525ae4b685dd12d52c8e2c98595164a177459149878d721b142ca859707ba139a4c0c5930b2a261c2ee8980a60b30ec981ccd90ab6337a980c5930b3208ac0f452ff84560a1a97ecc33095e30e297dc5930b2e0f123f7c5950b2e13241ef42c5852e0b123f5c7eb0fde022297cc44308060f0a97bc22506754bd60ba833ca1ab1ae436390d4a5bb010496e52f38d721b1c19e52f198b62fbc17f8c969317164c2ca89831316176c4c452ef82fa051a4b7c5930b2a25bc4b685db12d54bb62c98595128e25142ed8942a5d74b7c49f52e9973e06845f552e78e6a4b0a8a2d14505854b9619482a8a5c7041424452e1845207a296fcc2d184a0bfc5e84c0599a6338425e8c04a5bb046c04d907aa5b7105c28e52d988161a64085848ea5af19743738716a32b1b8c8ca50a38802428a39bc7370a014b56399879920714b4e30f862505594b461f58399095e0f4c28187b70f991e6e2fb87d10f360d3a967c32925824b3632a85b2a5970dc428752c982f213441ff8510a147089485148f98e02167447c52c7873a0f12962c76b0eaa04d2961c76d036548868279220a58306fc0f252bf8206407a95ec29b1eb94aee17892b98df60cf295bc2f7049e0d9a95ac5bb045616ca74fce9f1a76067c70952b38cae0a2a946c6d12519462e081810b08a94226084918a92771b2484449398c6a093c12887e0926708a40f64931926624ec49c86e71ffe24c2499c9330e4624da958c17502b53fbe36485230a5a3fbc1b750ef8dd643ba957c54d0e414ab683d8ffca54f1bcc92a47d98cbe16342f087d892674a9c49d8725126a24cc2378930926724d4499855d09ee24e2844c539084a4222955c49f09c1438e39a90e2a553179c38152a7a0e21b9c49c436b81360daa952c20300693ff63888ffca103091484041e38dc6078c951c37706414a862a39056a53f081c19d529d8a8e449a94dc2ef20a60c9a1afc7170c2e0d7a94cc22b03d94a5e38686f724694a562ec82b30d054a4e37d86ca85b70a1414582db018d4a462a384e0a51f0bb4806832102fa0502946c5e70b3d4a2e0a4904ca32b19548ca51e1805e00a40aa91e0a5130a6c0f8528785fe074a942c12502461b2a941c015001a117406a83cf25031e9c3a847af81d602e43a087af08ba0f3a93fc677055149f6937872ea4f705e4268815aa4f312bc22dc1110271114e30f862b08a9113e22d862308a5110622784410c6d1dc607a877108f149de09a834b0f321d62926c3e7073204dc92683b6a4eb05ec0a052738b7e07ca938c5bf03e949be39c81f124db0a3c06d45a7806e03c439744458b4e11141e1526b8b9a) (ReplayFast.packedGroup 6 0xbd481892d10d961bf49f552d180ba31c463986bb20b940c602e8f67005e0bd410e8f7d0f7e39d40348029004a00740188c7118e63ddc5fe8f7306aa444c37e903109c92ff62578399247e2ff41dd529b806201747b382151e7a08747be921f1ee2388c1078f5d0f7e39d403285bd0ba23dcc9bf8f77253612f41a392d0a6ff00c402e8f67042a3cf410e8f7d243e3dc41078f5d0ba23dcc1cc802f04120bbc2e785bd2462388c3df8e7500c231c463994210a22142c0c185591dca508c365812926fd508e3df8e7500c2049c9bfcea903364dfaa10c7bf1cea01a4032810f0976507e1e987a70ece0532793c18327310bbe018805d1ece085479e821d1efa487c7b88e23041e3d743df8e7505f60bbc1918f270d5e1ad42e8812b1ee64a6c7bb93eb09d63de42bb90daa52700bc10382f525254a6e1cc806900ca4a6c93c84af0b361d5c3d583baa53712f4034806524f212bc3a987570eb61ec43d587c525361402962d2c50369504e014901ea823156c7ba931f87fa0f6a86dc5270a7d073e86d81b280bb017479e820b042e3d747be81cf0ba210048a394110e4e4c7aa08cc7318e2017479e820b1eba0cc417a8029005e00740128031042e3df40e785d106aa444c36590a30b563dc42cd810f0f7e39d403284bb282205320e7c05d1e7a082c7ae8331042e3df43df8029004a007401781cf030a1034a00911309d615ac28a41cf9ee6073c7bb529b80d208241cc83cf07a60edc2de84690c16102c7ba41cf821e1efc73a8065097a05343af877d0eaa436402e8f3d04163d7419882171efa0bd494d941f1ee20e64a09806900ca49e425781cea83f01840188c7118e6101c1e283c10b5610a482986cb1c4604a47548f79089a350ca0ec19f27b94a6e02e8f3d04163d7419882171efa1efc73a8065006231c463982fb25361b8c18a8e2324f23dc4a0cc407078901763df8e7500ca043c018805d0df60cc437e8f5d04223df4a008f7706aa3dcc25e814d0ebe1d543be941905f60c4471192792837487c7b8541980d2082401781e90b3616bc7b88399077612bca09d2ef1c450d5620083de80bb0bd43df8e7500ca0824087802f18e231cc1aa805d060a1b2c0f4859b0b623dc4a0984bb029a1d7c3be94191ef601a42648f7307320ee4214856b0a8a3de2a0ccc7318e21b2ca08d4111eed505e1c98ee4a82731cc63882f506aa017436583050f7e39d4032810f27d63ddca09814aa82b03ec06e5413805e08240f485b11ee2166ca08cf790ebe1df43df806926da388c09584af077a10a42a185271ef54fae28585771ef101763df8e7500ca0824087802f0d6a047c25181291c463aa40a5875f0eaa01747bb93eb28160bec09a850b03363b94a07c5791ef1502e0f292cd03d14fae0c284050a21017603287bf1cea043c0a5875f0eaa00a402e82fb24f204d47b8819b1dca50347bc405d80ca1efc73a810f02961d743b4875f21b201841048029005e07940f482550caa16cc7bc805d1dca066c0d7934f0ab6350c7ba844908064faa02ed40d00ba502aa06c19f2817501c6a154099a863de4a03c101280b1134063435585ea1efc73a806900ca08240878029005e31c4639831d1c460d540f4859b0b5a16bc3658f71094604a4754814b0ebe1d543be94011eee12bc930921b077a3b949fdd3fb1a8550060c2940286ab31c4639831d1c4600c417d830506aa128c90f8f7128023ddca01c40d0a2150063df8e7500ca00c493c87530eba48fc7b993f388020f6a3dfc20918e231cc3df8f67065e0ccc7ae821104163df49f68f3c8f7f1efc6388c73041e085410e8f5d1e7a3df419b93f2a7ff009400e840321a54fee21493f58202031a9f9d38d25091efe104811927e60c7c017812306461b8c0f3825500624fec7be921f1ee23d9c17d8e2302423aa40328061021e054c3df8ee50336416e09a905b03591efe1078f5d21463dcc10493f5004a0074044860f273203ec084867b1a8636ec7ba845d0f7d4fce9fd8f7d27e608246388c73065e1bec7ae93ed04163cf29fec101203d4fce9f98f7d27f7084410e93f79eba0cbc7b353f385f60464711806900ca0824087802918e231cc9fb92850dc64fcc30553f981ba36ea9fbc11902461abc1998322a7eb01a4032810f00524fce0408401081610342038f731eea3ddc7b884af02721d5c3d5925727e310a421793ef818e350a9f6c125005e4a141829230a7d705ac01893e9021e04dc3aa876b0eae1d0c3a98061036a1d1c0308c6f0ab2156c7ba848925c603fc6a18dbb011a02dc05c80d501a6192c20990aea7d312bc9f3c3c11ee146a617591a8a7cb0e741fd83c0a7c7111c24453e181e210bc05c53df8e024f6a9eec08f01714f6e1c98f66a7b30fa41e750e782c2439c0a653d7846202229eac7990ec94f4e3b581b4a7a3480c6dd53139dca06cc3b4875d26254f3e04c80f9018d4f36115902aa797216442a8088a793026c3ed53c782364de2922c04d24894f1600e802501114f0e00d802301110c4e8298140860b0c4c18286ca92ab43644aa53c180fa020428a53bf8092429a913c04902be1cbc3ae922702994ef62b892e2a7770e7c1e153b988124ede26483daa76b11341e0514f809a0e648a7502d881615ec81653b3860a07a29d8c2310c1549860b39260a75f027404f8636a75b13349ce53ab8812))) (q (q (ReplayFast.packedGroup 6 0x97c0ec810f1c46173c0a98f3d00ba00c49ac83e505de10a493283f127cd499671181531e7a07646a1825f05de10a42e7810f00ba4d641f280311eee4f9c1f394231ee50ec621483e50b360ec41e18f7085df173c087805d26b20f9409b87590f321d5c3a18025003a00c46388c730172023c0468ea91b76048409481271cea1b2c1778f7724d63dcc1f48f7501fe02240c28f67243b0bfc9bd42ef821e01749ac83e5026e00c49cb8f730b9a0f7212fc5cf03b2054c79e8e23007201740878025006231bc1778f7702d612bc7b88f79080e0f0421484431eea03c41fa90a50e621cd4812875721b21f0412f825b026a02e417f808d01263d9c6dd92651dca156c30e847f0cbe11e22e7c049283639d2177c1d902a63cf471182ef1ef1134e94284d30a210bbe20682ef1cea05e49dc42ef82be103401c810f286a3b9407685cf026a0bfc7b3818505dd173e024840d00ba00c43ab90a528463dcc1f383e91ee248747ba42ef8a2a158c7bd41d982a63cf471181d9025e04cc94d94311a86067c7548f79024204a40938e7505de173c7bb94358af2060c28a45cf85de012401c805d006231c463984af27d23dc422183c51eea166c2d580f107ea1b2c85287310ec61dd49bb8f5d0b9e1bf491f83551ee550c601480250202031c7938f77095e3dc49f6c44d1ef13c9e2068f26a53704bc01c805d021e00a40188ee5033606847548d431ef204845498e7500920bbc1468f77276a3dc48ff8f7507de42943b78763260e12ec28592018ab206ca8ffc105089248043ed428d895e4fa42268f7083b3388c014929b27b239d40ec8ee5033606847548d431ef20a347bb8a9327da0fd41f88f751ee2110c8ff53ed82be01249edc03926270174926c10f25c12a4e07180f5243211247ba428d9dca057c01c805d005200c49da8f7128463dcc54980c700fa0a32549c3e7085211248a780f51ee90a360af93c50a2a038c2ac931283b3388c94d93d91cea054c79e8f7903b24f14146924d1eed0a360848f7501c6057c024803900ba043c1fa90a50eae04e417f93da83b3388c0a9929b27b239d49f68d431ef2057c0248f3d00720174087818303023ddc7b3831f05fe04e43ab8779051a07648ee859b1eba4e5c8518f72851b017405880b5214a4dcc1fa8f711eea110c2be8a8f09fe2a4a141c2830c4a0a329f6c15f1e7a01740878029004a4e64080901f030606043ed82551eee3d9c17f81390ea61d5c3ae877923ba3d7412185d1247e3dca9ecc02502423aa40cd819f1dca350c0ba9398a53702041f28401081610342038f731eea3ddc7b8816b05de1efc73a42ef881a3ddc2038f7108023dcc1cc840b1eea0f940408029097a0bbc3d893d9206311749fc47bf8072017401481211d52067c6a19203018e36ec214943482a7388c01c805d005200943df8e7502423aa494d81531dca05d49f694312062067c6a18f792732040490180c7089250342008dbb08523dd47b88f73286b03ac8a7543182ea00c490f8f71095e3ddc7bc840d249b15e428a50319c461efc73a93ed2836054c7728175253601740878029004a007481893591ee2038c044902b08163dcc7ba924d01e210a49f753ed98e231cc0b581691eee3d9c9f6942d89a65002a0dc031009a012c7b98f5d02b210042e883de82a700c4a0d87bf1cea009400e9431285a3dd4205815301114f469e88d42a85b50c494d87bf1cea04847548e23286a3ddc0bc840d285950d607a819b02ce01740878029286712bc9ac804727f150c671187bf1cea0484754819b02ce4a6c02e810f0062020403e80e3285a3ddc2579359009a50be7b98f7b09ba0f6aa16c7bf1cea4ee628884cd1ef54a6e3df8e7500620f9494d8f7320623dc41f8902d9eee13441ed47bf80621efc7b990311ee240b41f883ef1eee3dd4931d3b91ef50ebe04681a100c643643aa80b9075e498aa13c18302124f12816c7bf1ee640b4a11c401276f00c49db8f7aa05b1efc7b990311ee2388c7bb9423284e166c257840102be043c018902d077a1e94a15c75d28530f6c25d814ca05b00a421480c71a8610bc7bc902d1ee9509e0af80490072017408780e325c34b84397542580fa4e640848d43085e3dd2a11d0311ee2388c0af810f005e07a417d927928434b843a953eb81e23dd29bfc15f021e00bc1cc84af272e49e417d81e90b360eec9bf87a4a72f043c3a9937f8eba48f23dfc7bf25370f9c8188f708f7f388c0af80390f7e3ddc8188f7125364faa968c4491ef14a6e1cc840d009201740878025003a12ec0a6941f0ebe1d8c2de877d214a038c04481830a123b9430580ed01ea166c6a18f75077210a4971525ba4b20f4a818c031243d1efe0178031283648fc3af875502be2ff493c859b05f607a2177c15f00920174014840b080e3dd47b885a7272e350a02ec7bf1cea01747b3821d1efa0bbc2008f73081a3ddc25e84071ee20e642058f75010200a492d93f885df01747b3821d1efa085479e820f1eba1efc73a806900ca0184104810f005e00c46388c7305de046c08f831d1d521abc2e79293051e1bf430583df0b3616a42d78f731ee20e640a5875f0ec61df43a683b926de10a46dd82a3279e350c144842f03ca3dd409e80ff27890bbe02e8f67043a3df410a8f3d041200bc0188c7118e6388c90f8f7105de07a4918859b2536) (ReplayFast.packedGroup 6 0x39c07693d08a071f2404280290a06350c0718f7b240636ec0738ee50ae206da281c0e301ca4fe2248c1531efa0a947bb83f904be388c02e810f006239d402484910a063dc42579359152612ec25e8f730f9f0f6c1fe87c98f8a3dd2281c4911cea054c7be82a51eee097c711810f0f92140c77287cf152704dc3a9875d0fad1f3e1fc8c6b0f92012454987ce98d71f24024803900ba043c2018f7501ea44da549cf7907f200e402e803127d20a3421484431a863dd4076855b0b4e491485287b10e821f043e680b908fe141400885e107a51f3e7bc83f90f92012402e810f00623dcc1fd93e5051a110c6a18c6b1ee91f2601884bb097a3dcc1fd83da8a0700a4a048a931ee60fec2488e750092054c7be82a51eee0fe412f8e230072017408780310a063d9c0c093c501c603ec39893591b7643643e745039ee60fec1fc805d021e00c4380850327d21f247ba923f88863de23e4c04918d5140e09b87c90a052a4e2488e750092054c7be82a51eee0fe412f8e2300ba043c0148031152648fc3af875d0eaa04dc7bc94051a86169c7ba840308864fa2900c7a700d53e1e014925697fb149c29e4a9387f200e402e810f00620204071810101f649149ac8d431b761d043e7d3e9011a1ebe21480b8892339d402481531efa0a947bb83f904be388c01c805d021e1ebc7b984bd15263b943e78f710922038c89b47cf854a3ddc0a98f7d07f2388c9bf8f3d0b3a2ff2248c1531efa0a947bb83f904be388c02e803124023dd49ff840303023d9c3808f790afa110c9f484910786140c33d859b1f0e1f3a92bc447018d48060149201249b350c906d4051ef148060a98f7d054a3ddc02483f904be01740878c6ba41e169a549cf7d1eee0fe401481a1266e2a4c6a18f79081e0204a0247af9cea00a43d7808107fa0fec7ba8f7127e21f141528f771c4612bc02481531efa0fe412f803900ba00bc85287310eae1df493c83bd877a0bec2cd859d03d23cf23e2c0f101d64f423d7ce750092054c7be82a51eee0fe412f8e230f5e12ec54987c51dc92a4e01c805d005200c40cd81a1266e3aa46a18f791eea2a4c146855b0e6d1f163d784bb1cea01240a98f7d054a3ddc1fc825f1c4600e402e810f004a00740a687650ec61d9c3cc90a50f8a038c04481811ece1c04281813306a11ebe01883da854b0a947b983ff276d0a9612f81531efa388c01c805d24023dd420482a51cea05e49e280e3248a1db492b93ab1ef50a960148e230f5e3b949008f75266e102412f81531efa01740878025003a00bc6388c73272e038c07680e70112350c0a58dbb030a1d943af8f670f0a1d5409a82fb05fe3cf40f2826d18d60a3c90682a524994836204924124194e5e71181531efa0fb4026825f27b54cde0d08d431ef24a6e0829336a49b3d74913c5bf03ed48063d78ee5240205e49138e74a403388c01c804d02a63df41f6805d04be1ebc77280f50e621df48528757021e00a40179201278a10147b8839927e20ee42cd859d244e3cf473a81e902420bec754819b0269489e026805d02a63df41f6825f1c4600e407a924ca40301740a98f7d04be388c01c87af1dca03d4922876d010248049135269833606ba92bc5590f5e3b9412f8e2327b206d2913d2271cea0564286522782a63df41f68e230f5e3b9407a803900ba043c91347af84be054c7be805d004a00740c182ef1eea0fdc3d78e75009243947b98f7b0ada495c9cc80891a86038c07d85a71b761d1c22e808d01a9495e0c191d4a1cb3dec793c3ff030613242b6850c8f5f060c3d78f7307fe1344a07850c8f5f048475481531efa0bbc7ba818304be388c01c805d004a007401885cf1ee210149ec93990112350c071808f248a1d0405c84290781173e02681211d520fdc01c805d0b9e350c0cf808f01e243949f045cf830604047bc8579036d0bbe204942684bf388c0b48f6702ce505a0ecc32f1eb9054e711802504be054c0b3816b1dca3c9c7bb415384be173c0ec81531e7a388c01c805d004a00741778f77081a3c9c77287af0112144407180f9020a12ec6dd8f7524ae1f5c73a812109a23aa47b9809507d246449d352578eba1da40d785590a291ebe0bc81851cea3d9c17f810f284204d2177c25f03b2388c02e810f00620bbc09b87530eae1ce43d587af08524fb47b883f124ae0ef41db8f730b36005c20090a30c163d742de81f48f5f388c0ec85cf04be00c4177930d00ba043c071810527463dd2177c4af1ee23de420393b484bf388c0ec85cf1a86097c17787af1eee05ac9f3810f00ba00c4934939725364d641f593eb87b63dca9f3c05d021e0f9420593eb26b14e5e25d8d4304be07640878e2305de1ebc7bb816b026e1d4c3ae9269278a05540a68e74a4d3043c0b581370eae173c02e803101c64e8c9b98f751ee216ac307848507851ebe2e7805d021e009400e8031081a48147b887af1cea057c93480890a22038c9ac83e71ee613247bd526982be01740c194231dca3dcc1f392688f5f10342e7805d021e009400e81790112038c3d7935907ce4b247b947af82423aa4047801d081a00940bc808900ce059c0b48ee51ece509ca1280fb28023dd46dd84bb09a23dcc1cc87ae85df388c6388c7305de057c0b581691cea3ddc7b3942d25090bbe6a182ef01c64a6e0728dbb24cb00a406e42ef9a86)) (q (ReplayFast.packedGroup 6 0x3cf21dec26d0c6d06c63e2804903621d8c01c805d06a242947b88005010e00c41fb83e91efa3dcc1ee85fd2831076617f91dd04aa407a0d8c10f0299054e024805d021e00c40b081531d5204a4093811b1c4600e40d88f7501ea055489b41b182a63aa408d8e2302c2043c0149337260e1d7c3aa8137077a00140418087095e3ddc7bc85750a29054e0b08049021e4c1c3b1875d0ed2054c0ec8f75036212421dec3bd1ee106c60768d4302c2140c0d84601837207c2281c559000a01fc04392d1091112460ec8f750092058408793070ec6054c002808700ba00c48738559077a3dc401e90a507ce0fcc7b98f7d07ba180492441d98092058408793070ec6054c3af90d9000a021c02e803101ea3de41a88f71276a350c0ec83c086a300f41f790a482a7001403f805d005200c40cd819d1c46350c7bc811d023e48340638f71089200f47ba80f502aa429207cc559012a01fc04382a51eea122421480b925a2350a002c05d021e00c400281191cea01240a98ee502c203e47ba85031b76039c2488f770f5e04146a180370f9e3dcc54993070ec642941f383511ee12a4e25d8f7b0ad240523e7c0f91eea12447bb803124c512463e781531dca140c6dd80e701f23dd400281191cea0584024805d021e00c42488f731ef24dc47b893730ec650a2248c1531dca140c6dd80e7000a046473a816100920174087923d0ec64dcc2488f708f9f054c77285031b76039c07c8f75000a046473a81610092017408783fd0812100c7b98f771ee248f49b987628a0703e47ba80ff0a06350c96893ce8a07001407c8f750f5e3ddc2488f71023239d40a98ee502c2046c754804900ba043c01880ed033a140c0d793730ec6053491e84bb28223dca3d7c025003a05fc20480888a0712447b8803d000a046473a81531dca0584024805d0eda1dbc39a937307ca3ddc0bf93c4892303e47ba83bd80620d469b88f7881f3054c7728005023239d408f811d00ba043c014803102aa097c6a18351007a3dc41de80f924190ef600281531dca03d408c8e7502c2046c754810f1b760ef47b991ed05490ef61a8803d1ee200c41fd83c106a200f47b8810f00ba001408c8e7502a63b94018811d023e055412f93ed1a850d460188005023a047c0aa81531dca03d408c8e7502c2012498942ef87fe0222152c095274d05561f283f707d23df40aa8f7284bf00dc07a816100924b820aacc7118e60fbc1fa8f71054a3dda0a9c005023e0474012803118e231cc0bd81551eea054c9e293991a86097c1fb83ef07ea0fa47be8f711eee3dcc152d20524d61b2a12fc11b1d52046473a80fb1b76023c01b80e30092017412f8f73274e1d2c7bc873502ca3ddc2bc934a84bf046473a803700920174087803121ca3ddc0b2942b0e5d072e25d83da82a7054c7bb8081000a05ec2c281b682a70f940aa8f75000a046473a804900ba043c018816502a63dcc1fd8f71007a072c25d87cf25c1072e01e81191cea0594024805d021e05343b187c52149054e00281551eea072c7b881191cea12f40b283e50102012402e802902a6169c92641cb823239d425e83e5010200a41cc81cb0f6240c41e741cb807a046473a8165009201743e2872e82ab00140bd81191cea0174012801d05de04247bb808902ca102c1fe8f7d1ee612f40a98791262a0bec9ef835106a63d9a0a9c005023239d4087920e800b01740878029004a0074711803902a63df412f82a51eee0fe424881211d52140c0aa8175000a3dd408493ff01123dc41fe84af1ee601348a793590852067c9f74005892205540ba82a51eee388c00284af1ee2072c02680471ee636ec1fd80fb2789072e0148e23092204847548155054a3ddc00284af1ee23de4a06850302a63df41fc825f00720174018873121b2072c040810127d2350c0ecc42927b9072e711810f005212440908ea902aa0a947bb8005095e3dc47bc940d04be054c7be83f900ba140c01c90a50eae04d417d873121b21cbc39c874702ea009400e802f011250141fd8d431ee6023c05b825503ca3cf417f81cb1ece4e9c6dd80db051e49cc0ec400582aa140c24881211d52054c7be82a51eee0fe412f8e23007201740878029005e00149ec819f0102350c7bc93f5240650142148dbb1ee2011c85287310eae1df41de8138800b12440aa81750a06054c7be82a51eee0fe412f8e2300ba043c0148025003a4d6409b804d008e001400587571ee636ec3a187ab01f602241fd8f7127c24fec1db41558a0612440908ea902a63df41528f7707f2097c711805d021e3b940cd81551eea156c3d78f71095e141c9ac870100964fda3d7c1211d52066c1fc805d021e1ebc9ac804d1ee63dec26e91568f5f156c0908ea903360fe401c805d0f5e0fec7b987f7809a438a3d7cf7902423aa40cd803900ba00c49f4828d0852350c04780b90e824914a1741559c4612440908ea91dca066c28181531efa0a947bb83f904be00e402e810f00622a4c6a1808f0fee100c0aa873126b243643d793e882ab009400e8031009a011c7b98dbb01fe0f6c0aa80888fef140c0a98f7d054a3ddc1fc825f1c4601740878f71095e1fdc9ac4a939c4612440908ea91dca066c28181531efa0a947bb83f904be01740878029020a2a4ca198f70952704147c3450381c61244012801d0a0602240ba8ee50f93) (ReplayFast.packedGroup 6 0x4dfe7f593f324854a7624f929c86d7032c04e836aa21308dc15c9108966f179c59b537b82c24efa1d7c167075d453e1f3914ea4ef05a493b51158e2244521d2c0550749483e0b8920ea2f31b648bc50e7822a439a9bbc16126f5054e1088152a5274234949425f822a097a934c16124d14a0e0759282a3c301dc8f050238c42408a3efc21f0fbd48de0b292368f9301443e447af86a61eba9b6c1692725112e224844a854b03ac152534f81de4e4299dc0eb274d4cde1f993a0a353164c8d4523d82ca48f2989c0eb273d12462118490887b10f49de5287842a4a1a917c40d245d45263749148a3ef10048fb50e584564392222c40b088948c61159230836310840d8531184524eca970c569275548b6115922ca3bb082c8ee528d8c724a32968c19d269d497e0be925ea40f039490351db844e476a8f9c0eb23e547be07b91ee8faf057c3eb47d58dda1f523e9c0410fa54b1e07482c926221e22952c09927354a8e0bd9224a4f30fec9635273880a4bea2e5c3fb0b95410e0219042a4e30684718526b83de0cea8d6c2cf2359498e373871483c70bac1a981e2a4af103428a524d9fd608148554195845a065291cc17d247148fe1fa80f70e5d48ee08280cca4734db41895237897a489e08a814ca41f1c041a7520d8092059439a519d83ca46740f352058372075206bc01101ad47fe02992a4a3ef17441ee51ed81fe44ca8bac40723ed43962d781e8a1a705c439a50318ca21a72816c10303b1406e07e914c8f7b1ef423c4f87820a112490c4f7ba2a618123c6c61f0c5a0a123b7c78d0edd3dd622393e49ee703fc06d40c9820a03227b8c22f203502a605480a70c6d3d76082925698e70e749b84c6b81fe1222549c64f0c6d29b63f0818b00691f3e323841508611f260ba90d28f8b1c448ba47bf882610c23d9c4f70e0e1a9425847af85d64a8a157c3fd07b90a9e157862d054d1d4e33c867514d914d629a8537093e15523a1c67904960e54156444b8e1e112c04d90b3275d05560aa84508bfb0e341b345cf8b2e164c04283c48ae303ec8994503893e153429844d386a64132248c02d006212940c7853687ab19ec39443b18d6e0cf218ac3950d390a3608081d98136407a0e5c7130e5106c606080ab848e02aa0aac657203e113a0a8c66f0ba50476337869c81f3057c91b405d89ba056a00bd0a50f9a1412002c005010e020c00b84bb062a005c25d8151023a39d408c8e23007204847548005010e017401880f902aa06c49f48f7508523de41468d4301e250743a08735009a4faa07cc3eb01f23dca0aac151023a39d408c8e23000a017408781551ee601347bd81cb026e4d643ac87c90f323b941ab8f67069e49dc9ef82ff1efa08ac79e41cb823a39d408c8e2302423aa4002819b1dca3de42b3918882ab001404380310396005e08e8e7502b200c40028087002e4faa07cc11d1cea0014043803101f23df41fc902c81f300c408e8e75024a048c0aa8f7500c6054408c8e2302423aa4002807f00ba043c0148225045608c47ae8f3d1ece0bfca118f77036204e43ab87430ef247749bb8255076250741f88d431ee2032622380c8802f047473a80050106021c0188c7118e6005c1f583e707da3ddc7b88f7d240a134a00bc151023a39d408c8e2302423aa4002807f005203e47ae821f044a3df400b819b033e3b947bc8d43281a47fc7b88f750f7e12bc2e78f76802f3dec08e8e750232388c01c805d009a054400280f91eba087c79e82231ece048475493930eae429403f80290f923b9400b90310a063dd200bc11d1cea0464711805d02a21d5c3ac87990ef21d4c3d8800501f23d741118f67043e3cf417f82251efa0f541e78017247503e607c8dbb0052001403f80dc81f3047473a81191c460484754800500fe00a40ec90311eea3dec07c819b09223b9207cc11d1cea0484754804d02a204647118039000a01742818ee501ce429439a876f0e821d2c07c81ae8a0700142b8918883b3047473a804d02a20464711803900ba076400b83cf0f621cbc07380eb1dca3dd4248c005010601fc0db857d1ef107660268151023a39d408c8e2300720484754800500fe0174014850307aa0f3c2df83991efa3dc411582311e7a3d9c24890a50e661d5c3bd939303b2067c6a14491800a01fc01480eb01ca1242281c11d1cea04847548095009a054408c8e230072001403f805d021e00a43d987b10e5a1cbc1cc80eb01ca3dc4248cf7524ae350a0a8c11d1cea046471180050106021c0b593b91eed047608e84bb000a021c0418151062b3ddc7bd856b0a1904a6094923882a3047425d8005010e00c425e93ea823f02340a8411d823a047c7b3411d823a3ddc0b2810f029a1d943cc811d1eee0594002808300ba0d2c1a782fb0e023df41158f3d05fe051c71141b1800a021c01884af27d248fc7b841538536489a08ec1531dca04742c1918f0009054607280b8823f00141118f5d04523cf40dc82311efa021c02e803102a21d943c281f524e216f41ee8f72823b3dd408e815f1c46058c7b381531dca047c0a8c10f02a1047e00282311efa08a479e82231eba021c01887650ef6047c7b8859d26ee0bec98a411fa62a0f041e283150ca616d208ec049000a01fc02e810f005200c40d88e23023a047c0aa87c5029a1d8c3ae90a50b4e00ec6a1901f2676)))) (q (q (q (ReplayFast.packedGroup 6 0x19441434ab983fe0cea550c6c92416108c29c4a9fa2da0bc44be837106a6464c8b286af0df64adc1b4928f0c4a0c8c8478ab506712a5e3358714952b4f7c545c3bf07512a1636984fd06921c1a11fc23f0dce1c5433489f294cf0b341434a55a7364e7c29849758c9225d2516c1ff2771289e1b8897d0d5e461211fc23f1459283e328828892f70b7432890c704822a5a4bac5dd0dbd253633185c6926b08e485e435f85d20d7a437c37b239108fe11f82f10dee2a54840872312f625f4437925d27f24ed49538fed13020e2c4a6486f8dee08fc54a897b12ea1bdc391897b12fa21bc28582f1141e149c7f6898103de24d454f93b302664f445a64a0f8dee1c8c4bd897d10de0bc42878387067607bc49a93b3145125f684082f106e20d4c269833b156a50ea4bdc6f70e464204178854d291e4fe49da92a703160dc41c3838b028a0cec4a6c1ef14524ecc550897b150a295409982b91c5d21c6041835728d508fe54a86d322be08fc545894d02661c8c562887128222b02438c6f71572197c2a692a715861ba49d985e1288e07bc2e08703068a0cec1e584ed209508fe37b823f10e225d633a84bf141d21c637b915f047e1c8c438886e926b1b4c5508b4b02665042438c6d3153e04cca088a0e90df25f44ae89750fb225ec33a84be847f457c54a86d30a9a523c95792a70e4618ac32c92ad047e0d145149447144d08fe0c386d3126a4a9c37b92d506760b9c51483610c7608fc11e8a6710de21c454281330dd24ecc2f094470606082c0f892470e061a041a48739247d4b5695381ef14524ecc5134935928224d4945c2e923bf08f41b0515f952a457c94541e18dc6078419251a984324b528afc2eb0dee1c3424f854d291e4abc8d492a70e460d4c269861f0c560cec0ac8503255a1514a07818f0056026c10380872492477a25fc6eb09e2125425f915f206d525e17486aca76f0904166927e952b2a5450d52b583ca4ad49db4a959fee27ca547ca95151d482e179920a952f480c14446438c862a5a551c635084610949a98034952b2a8c2358a948b6b4fac2da52ad893e153429c509785e2425c28786f7255a4ed2a4ac19b1c79524e55a84e6a923010c0208326a91f19e4957c6f5255d2a5e1a283b50da62a5c87a81c90e020c7c09684b8a74305cc9d0548d84a241e20f0c1e103b6081aa45c3b52841522637d90f2a90f087c10350358e1e19cc81a509b8ce6426a9c8c673272152162028514a5171bdc50784950dd64a2aa3dc3650c6d4fa62fd869c953f2a7c54a8aa1092a13c4375947aa51713c49f4834525161302a41c149068a4132a40c46f0cbe1a12a17d257081a50baa3fc6750ba54fae02280430b7516d69f585b4a8fb07241815411892a5042a3dc3cd097d466624a9198a35709048d593b9240651ea845d3b903fe422aa3dc1bf050d51e620f84569d57066c75544a382b2128c09554778bf6490aa30d461096151d636c858b21ea0ed435686ff0961445637e9114a8e74ebc0655421a7e6125ca1091bca8e318bc365546f87f2005aa0dc65308ad4a5624a941a8403080494a546da0860c92a35c15b067951a61fb8734a8cf067c69b52ad831614b49565465876a1efaa31c133111151862ec83ab0b65517e0b484b4a8bb104c30e51258c8e19b4892545b8cda1872a2cc70309564a32a2bc19b0969515602980550bad514e31a828690e75134439478383e21e0c3b1493b8cb624eaa28c1bf040d513e37a92aaa89b19542db544ba1ba06baa24c7c10f520ee2a23c5e10dd21c12a22c6530b6d4fe617893f8a8371634a0d5053a0a60512a21c46b0f7d5106094818e8cfb0ed436e858b082a18f430e90f50cfa10c2a1fc4af1e6150f6322859e8f1b1e3434e54378b1a50daa1dc7df063d50e624f86caa86f199430e50378da640da9f4c6d327d1465e24a9196a853197ca145433840a0cea81bc6eb206d50c607a90e6a85f020c307542d8c72179c340542b8f3a1d92a14c46b0d01509e1da928ca84b066c759542383122892a10c19f096d506e37886aca82f07bc1a2833aa82313c425a5409808600fc141525d8cf23fa22dad25d281216d2a07c02d0062063aa06c3a1281146663759198a813101c1e050338c9e40ca325c0b50c96098a9ffce3f1aba0684785439f873e109a9fdc17d24490dd612282ed06ea0db2290c4970a41427e32f909e927717843414939927224ec1b653f986de18b427453f3892e4fca9fbceb31df606746a953f3882a147a9f8d3af018d4fbe08180cca7db0e7c1e353eb83b600d2841c02d21054fa637584f10e0d4f9e7778e2d03363ab29efc05507b200d29edc223040d4f6608281d8a4ff081493f53d189e239729dec08107b912a62f08b78874f0e9c25453b9855242d415853b78c1a16d295ad2b5010e101c9db508fa11e081a9dbc1e50b694ed67fd862d1fd14ece374865b0bc2170a9d5c93912760dba95ac5bb256a07929a4c09b01954a3e176928f023640348fd8322a51f0bb494781e7010608a49a453a782ee056a9d1c2050df6490c19d85d9068a1c1294ac67705524a542ea53a18232056a526c97115b602d452645a18c821b5c2d0539f884a00d20e3c203038d4e6e25284230a614e6620a851ca72f08c430750bb8cee490c10285d921754e4e3398241059e1944154832905094e4612086510c6d) (ReplayFast.packedGroup 6 0x10e437186b524f24fb41e383c922061abc38d8b5d02a22d62566cff716912aee393898c93c32ad426949df887227ac4ef89e11fee27724f0c6af012e1c9411f871909a64a9c0a491990aba2aec4f04a3189ee28c432091210b3e168438586a50766085425a88fb000e49da55dc54d159a11bc3918ae094d7179c524c6610572491a4bec4f1076a45e240bc8150695099613280ef04c120562f782150b411de69c287648e3313dc11f45e39392464c4d24439812e1c6421c85e3047e1abc3bc90b712fa2aea3bcc6af167225f404b87190dce1c54334866b14d51c6e35a86af25211c6638c80970872178c11f92630cc6197433489a516721c9c51b4719930a025a2f1c0970dce1c5433580970dce1abc38a866322da269c1028a048873025c37387150cd60bec36685e3167220544d388170871178e85b86e7140a20fc420843989ee44842f18706812f025c21c87188cfb062483e4439a16e10e433e4719953e2762353c4ef23a1025e04b8a408cfb1c6c38c86170d4d10c620886230c820ed436f84310bb2529a04bc723012d18e624a8638896f125c1da84b68c7313bc25846158ef21e5a04bc097141111ce2ac87288397176c51c4097812e072a21cc37b14722ce44da4097812e11cc5114097812e28f420d89fb0bd610e450b929d13d110e631c84388bd740044fd41cb8396025a2f4c6ef22d111ce04b825ba00627ea04bc9fb012e290451e825b14461ad48938a2b0836190450494ad0bb628e433a92af1406285a12dcff71411025e5048a410836096c04b86410e4a2ba45888439876a510a04bc25b012e106c3208a4108e610e43208acf08de52b480585db15c6513c579443988360ed423886dd296e10e421881c9015a185434282b304ba29241bb828288e7190457394b71619096e20d864114821c945b88af7083652dc58d4097812e3fc457b4097892e106c32086cd109e21344f483b527e6508433e86dd0dbe1f3c8de8097096e12c42f585e908e6096c91580b6a0b7059c82d441b8dc6106c5194a0388de402a20dc41b0dc6280a93ec6e90d9a1adc35785c3282e1c125bac6732065178e10e84f70aba0fdc47d441b8836178c37189ae88372b1420d45e38bc62ce61a98b3c8837106c11f87251671106e5ba841b0bc62ce43718a1d0cea1abc2a684bf142149ae20f853896eb2ce495385e2968711542a2441b892e13dc17d86cd238612d420d819b2345106e24b91a31fe2146420d855d096212d41f7811302ce52ac1dc4b3d8d6e1abca194b398dc628d2260c6eb09e212542604b13809a012c4a64a31807200f425c49858dce21ba47fc725047d23ee2af855d02da03d49c348efa2ca18b439045e5a4fa14e22f1cb130bc608fc37186af22da07bc9d987271461178e47784f70dc60bec3668b130dd242dc47f88fb22421c1c2f185e50abe05b41a58797130a06ac8524b378ce60b5434e4b138dc628ba477c4f70dc623bc3918b750aba11bc58948f38dd2178438148ef8dc61c8c36686b70d5e0d4c19d81ef276623bc47986e909ee0bec2af855d22421c1c0b680f50bc617949c344c18d9a1abc26094830e0d2b6659c8b430bba2cf2564cb3715b12b1e93593b295772aec3928ac91ffe1b9c5634a0f85ba283a894c6a522514f5e20593d683c3078419d547d8bb21912927c13328f91e063b08781249d532e04680d2a99309dc81654c784e24b02a62c405008a013c07e8194a4d3039c93490dd26dd4fa60bd903a827305ac089813894a7294494e8a52a62300a403e8142a5071a349d7527d813e032a84dc711213540ce3879032a41f087490751e187d24a0a8e0c06f23c1467e32693e8a1eb1c3c8cf46dd8dba47024a6c6ed12991b7e36e90f4838f0bcc0e346458c8a1b7a0e1c1c326211b56025927c85fb1b5417e538980764e22a61c07f0c1d53063159106a97f1024244547f8de651faa5ed2c10b6d449e2a49126a9771654337869d275e0b7495f54b98bce52b2a5bc3b50f7d52d62fd85b6a9670b7434e92e3051152c603e8488a86b4254a1a54af8bba44823dfc4690f7d52b632f846f0d0152ae3d1875b02695186a309120a13f18f484f542d8cbe11bca1654a9859e40c21cec39d0785529e233869ca0db11bc83654a58cba1a029f4c66f27d1528e233855c931705944c552a98da24aa2546c471151946061208673059e0aa209cd18102711f769d787dca94311bc2ae42758df219dc2ea426784ce09d431b549f8d061a0491f8702a93b197433489f8952b444c8428a9500690efe3299085077e00d23eac5e10fa90efe1df84508c9708dc15c864a8b6b1b8c2da549b825a0c7a8cfc595233d286e0c48a1aa93319bc37c85fb0ba551ae012946aa7eb1b4c9fa945aa8231b4ca0850bf8cf242faa35c06f028508b61169046a8bb01f4172545b8b161ab2a2cc181036d467e24f919ea0af00bc0c74249893e14e4a2c9056840309241005459883e1512a27c54d254d50ee2a6944ea7eb1b4c2f39458a2771b4c89d53d18cba41da9cfc09b27e94e6e32e9262a51f1bac94751d9893e476296ac0a9031d4a3e36991c9892a1ab28c2d043067145b617583530675140e957862b0a05457ea0b9446a17b1da40d9504b8cda51727f6c41728b52d3624b82e90312147c30d8360969718b41444ac58cd6498a561c133096916ce32685b29583)) (q (ReplayFast.packedGroup 6 0xbec36684f7092e12c41d984b51fe2470c0b3912f234603d4a2b8113026a1d5c3e1847b0bce28c21a8c1170e46281c04b83510836179c32094ad13d90d4612b8a00861f1aac28d42578e4a045e08b8439141506f620083dc837719448d641178836190418781170872025c17d86cd0b42167c81b803b076610540dd890f086e2dcc38c870b102a23ea0ddc483012e045c20d864106a252b411f86830d0203dc2d08213037a1a9421884150d9a167c1d983ab007640dc21c858b05f610641d687330ef606ec30e841704ae10e451242578836190408b868108ce10e494e837516b2095c32b8a5284af10e404b841b14d612da0ddc21304ae06ec0e943ad91b24a742e04351812e06f4352811708360bec3668419075a1904341868101ee1684109859f076600ec36f87350f8211e427b83510e15106627e945f0e150eb621c88b686a31904341868101ee168410983510b3d06f620a841b0c82045c366859f075a0ecc2d0803b012e1b7c21c858b05f61c0c382912109fa12ac40a945b037a147c28c92470d0203dc2f785310e0613f438c90370bda106494e88d88bdf19043408815000e0d461a88797102d17b638184fd083217067fb88e088331a0407b803b293e1ccc395877b0832074c12b861c8a6311e445b90ca8a3f025c36681170e061c6420a9037061e10da28cc30f022e1b3404b87030e32105481b8483086d12de59c8a7e8907197c21c89fc886f10e45ae929d14b910c618784390862196c51f4431812e045c93e44158836190408b86cd0b3e0ecc2d086df061e10e404b82fb15f2277c57a86e90cb641fc8a487030d061a0410584fd01ee4e22187c11708361b7c20d830f0872025c4ef8af50842105411f44218dd252ba20ac09708720c3c4ef8af50dd2105408b86cd206e2b9438184ed0e360f2c2e0866515a10c7e03f80da86330704129430f812e105421083ab06321c6411f841b076600f418786350c9e045c21c82fb0d9a0c7c890870b0d4a205425a81692946115404e826f203e038c40b879710ae4292210c11708361b3418d4415822e106c36686410b3e10e420a8117012e106c36683b305f61c9c11f87190e16205447088dd11f5105621c8aba861f1b3420d8097022e0c3c393831f8e3208fc2d091210e1607243528345293612d218dc6410b3d0c66327848306e90c3e35986b10c9e045c21c809708361b3435a86af0c82167c81b83ab063e120c1ba843706320c3c31b86590cde105437485c10e060f2c2768abb16921594270431991be3fdc45a430f863e1b3420d80970872045c32786410b3e0eac2418375206e0c6c18c830f0d6e10c458788e3169210845b1866524f910c6366841b012e045c32786410b3e0eac18f848306ea10c438184ab0822146221bc6cd0836045c32786410b3e0eac18f848306ea156433d90fd08a2106c32081170d9a167c1d5844f24060c6c2148097086219042cf83b30b4200ec381870509fa12bc40a8e571b12011c07590cc886318ac04b8117206e0c6c18c830f08721adc35786a50dd21054a2a843108222c2c58781c70a3e42140c384a288631abc31594550d6e2b34210c1c7210a128c09092bb0325105658c8ff716c50dd620f853b08a10c7e20d8641022e1b342cf83b30b4200ec3598439012e0bec11f871922421c2c3748815063e40cc337890b11f50c7e08b80970d9a106c38c870b047e448435284b502d21ba4320859f076610e418f86b10c9e1acc33786370842106c04b81170d9a1c2c40a86410b3e0eac2d0803b05f614fc1ba8695089e480c1bb834b203e1e6407193c10e66011c6eb43758cde0c3c08b86b70d5e174c7f392c906790c7e58c906516c5045e04b841b0bce10e408b843715f22d147f88b650c822c74a5b831f047d045e21c86cd0836025c2188437022e277c9cc86cd0836025c21c8431086e045c4ef8ff10b16190420a84b70d6e061c1ba8abf031225ca25bc41b086e1b3404b84390862045c4ef8ff11601045e2f785dd0bda0bec57a890b120e2d041da84970c824fcca4594750f9e46f425b84b1022e03c40b5911a886310dc20d8641012e177421c843115ea2d043938b6f296e2c62218c7270d5e176421b89df21e6106c32084390dc610c459a8b0108d21efc2ce85310ca21a4482185451ea914c621b89df08721b8c357866f0bb2174c93c90f3083619042c5854512e614c45279043016a190c6b5859d1a79190e35986b128e514c6337837705ba40c41fe8b01296608d4120904b14f510c621b89df012e106c320823f0d9a0ed43d98643296e1c6437186af0cde17642e9927908721ad41c584310a8a3f4428584c90a622c3a573c63508a1297652e8b64886f10dc21c8a2508722b865058abb9fee27f252ecff716390dd61ba91bf149e42bc53d44378836025c2ee8439147610e404b841b0bce1abc2ec84370ba619bc51f497d8e32157a21bc437012e10e420d85e7147d10de3719279083e1764358864f086e10e423384831416025c11f87190ab910dea5d8454863f1564209841b076a10a4320809705f61b34a13897d0dbe1b7489d843728ca17640e480f115c20c7c27685770b0a12c425c9105093606840b392c4863f104c21c8a5d0a8e106c1da8437015a2aec856831e94bb1c9c5ae431f88721ad4357872716ba2974272837705062ad41c8831e95c3) (ReplayFast.packedGroup 6 0x4ec466550078d721b1c1a14fed865e4cd45fd4fdb809608443984fd180960124630832f17f53d562ee8cca961f0f9458783ed07bf0f7c6604f178d8e1acc138832323f9379e3c8834a9bb7164c2ca86969ad702640624cbf81ce03cc5d94b7d8bba176c51e4b7b8336429a5bcc5930b2a1c9c3024b738c5e18848c58455278603125b8c25711112dbe02085990b2e028408d803496d7508c496430183360c025b2c1a117152c7658e8c3496c72d8c1fc83f719ad2d8e8f38ce296b3164c2cb92f8963b309c2df8c40963319042d1c6d70b452c3e1f983f919890b7e2ca859707b90776310863126a6189c04482df206207741424b0da5fa2f4257cc30d25dd2ba65878c40956f2ba463f4aa58b261654205931894af103416747af8f5e12a60d0819d179d0b3e117848283a30b3c55b82310952164c2ca83530c1623642068b6d070e312c54e85930e4e0e4c618933916d62a940e88a56956f0b3c58c8af8955b2db41424a9d8c6218848344a69972a32742178ca494b32e24614825d1849205e0f3830b05111f7611282068f5f3c5c5e84665881a120a2e2c22121190b86040807f09050b3e1678b1909521ae436385930b2a0cf419d81750e4e0e3465b822523aa182a167cb0d163212a435c86310d8e16542cc8b1d059e095459a82e105f60de483c833d067640649788695044a2d64103808122661f72170cb0d0d8e1acc17093450649170e6408c5704ba2e7a2cfc21504323112170c2cf04aa2c7486a8b1909521ae431386310d8e22241bc9079067a0cec090907b01420b841568a69211a089447d42e18b2a166417042cf961a2c6416787af0b2a296c2c98a5909521ae4363833b03de1b5c320872714be295c37487030e0a167c2e285c321de13fc0b88817073219943c887b1079d1ebe25485930b2a1acc3d78aad15661c9c55b8aa508422a72167cb0d16320b3c17d90d509521ae431886c70b2a166483c9081067a0cec0908869203241ec97880a1044a081c5aec2d50fb90b8617082d5040d0b3e36386b906760cf417d8b1d161a435458c84a90c4e18c42ca85990b2e0de480c82dd059e4bc496f803f044a1c9c34a820709060ab42068099006a1f3c090932126ce066c4964b598d72189c36386210d3a4bdc2414b1d8d8e1ae42548b1d072d2c3635c86c70b262c345ac86c70d664d141914b598d721b1c2c9837720860cea5abd08d067d077602186310c420a240ee810501112d2622383c2968b164c2cc8043044e43240f343df8b2a165c26883de9673149c2a94b199632164c51a4b358d721b1c58ec2e105aa2c6e846833a96332c642ee8a409633165451d4b0fa612309216cd33918610b3e3188621050e0b3c16c908c9617020c0a34af7896e150a563c2ff18a912a65638a3f0b26165430284a90e52338c254857719d12b1e2c9859516162c3c58c8af7161628fc2c985950b32165ca0c92fb010a021c0a381e925e22acc5638ab696332bdc36385930b321acc58c8ab525f60c94191808716230ddc0f34af796161b1c3598af706a62c448768ab516330d4c9794b1195ee0d4c51f85930b2a2de45bd8ac78d721b1c5634b0f8c0a2be257bcb0b15ee1ae4363859316da2c36194833a961712a451f4af78b2616543028af715f30e1c65b4af799962bdc35c86c7153a4bc480c833c95ef1ae436384af17de4064977833c95e73334660842f17312ba65eb84af18ed2b965ab8ce895a3089484641bd8b2a165c0de4acd8cb6491a254c5950952179c2ed8b7c8953164c2ca84a916f52afe35c86c7053e0cea138c5930b3209c411381e695774c5c6744a6b98824d846144a5da0860cfa529cc570b3a331a518c62f0b2618842cb840313bf115c1e3498f8bba32da4b9cc4f19aa1674660490f82424da2483c0fb055923ee5e58cbf05323212471c2ff1e9923869e08409091d1f3e3e78a2a91bb518c40648d98816120a45bc98f156e04cc5a348b18bc228ea40ac0ed02ce06840d647dd8ce641ba3e7c23f16691f0676d8eef04ba34da3dfc23f14551ece019820307b91c6e11f88ba8de71c6438346e3a416401a36ecfe11bb611747ed46cd8d9e23ca358c6f5093e17b2286c07300de1432354c66924c5190e33a86f328a917be02193cc8bdb014402a84ea839b22c44568034816744e406a40af8266069405780b303461b641da86df0dba456c25c821707f2073424c849b02de41122e0d081269116d60af81611bcd0bbe02a82ee8a6752340654531a55a18ac957451fa0ca14663548fec81af01ac39a87a70e96035c1e844fd9c723c040d08d5689830ff41ef44b78e1e51c429c4415a1661c3c2998537084610942aa920b0829129610191e883c31294253862303c112c60c4917a890716542c9860a88f71c3c3ee44398dc2493a21bc18723bd10c611581e6849f0bdc127836e88374ebc062441983ce0c8220ac6f70d950ece370813306050eb604d803486eb1c3ca1c435185520b4c0ab83590671095e04b804300820c920f0c425083e16d208bc2eb012e0d4c269916d268e2ad41bb81e128d9025e04b811709820d4208bc09706a2045c12b823e822f106c04b811706a20dd41d6864108420ecc39194b9142a513c51b43b38836025c1a8811706ea0eb427b855d08de1c8c51043ad93e20eb4a2789ee875b10844fb437586a23fdc1a880970836))) (q (q (ReplayFast.packedGroup 6 0x2c3c6458609198e149c60a8729033a19ec34d8b9718ee112494d93cf1972022c5dd890785324b1a3fdc595216e262216fc4490a8908b616f8cc1000e2f7c5fd822d26964de40409264845b0b7c0038bdf1eaa332435c86c5198a08b42aa84e7120e4062116ccc505be33045fd804f000e2f7c31386211fa21fec665840f0d3a1c0407e822d19151fee5528c331986156c07a82df19820fac0b78bfb009a164c2ca869718ee2dbc4bc87fb21c6084c58c4b6f809e001c5ef8b6f182a06749018b9685bf2a946198cc90c4e188416f87ef08020ff46628ccb1986156c5b387010d3a0e446454bfb97760f2c7aa8cc9000e2f7c2aa8fdb1986402c5fd9019099a3314483c90706a6322a805c00717be1ae4362814909ce3fb6204934a9fb73d54664855509762a94619893708ba001c5ef8cc7156a149c5fd91f918293f463948f55999224dc2a685950b2e0f8c66085931fa23d54517928d0e4628da7aac595199224dc2a6859707c633047e885931fb628442ee8f5519953f6e2ca859707c633047e8800717be4e845fd8593097a0f3466289f502fe144c2ee840d19953f4651c8a17079a27ea7aac7230c092d9e2c9859516cd318608c907a92a7164c2ca8952989b4d4480f4b0f870e327255fc2fb203124de29f8cc6920f164c2ca87011996236634a86048eb31ae436391a48983112491d43df805249d2163c0832449074e0278b6e81b316542cb84c0800f332416381d3000e036498d90db198d0b1e66381bd8aca332206cc0d90afe331a06cc1bd01b21ae43639189058b0cec3138631211a241c35c86c725ea06da0dec1d3000e06f45cb81a1161d06f61ca81d3000e06f498d41d381b2322c0968219042a31dc78b8c4c800f03649798759198603646458169025a00e436385950d6601441ef88d90f2e1d5c16380071776011c3988775058a313419282ff26da04d460a810f0026074c0eb83ad172e097463b8945069a376c7aa43ad8b32165c01f83ac858b1d6466182c700720f7c06c8c8b02d2001c5dd80470e62436446c875700a204b431386310b2618842cc859700863c5c63b82c505f604d4087800d022600d460a809b172e02dc12a84312086332c34e8c61055619fc14b8936858b03640968f1718ee011c64581690072164c2cc8329260207ac6308ccb04aa0b12003c75919860b1c46c875707be014406c8c8b02d200e42c98599157e31dc0038c4d0086243c60a8113026a0bec194930103d632746308ccb04aa09ec7ed8b9721b23c9a003c8d90eae2afc63b875919860b1c1ef805101b2322c0b4803905fe4db409a8c15000e004c4878731007e1dd45cb825d03a52afe06c8c8b025a3c5c626936d182a2afc80d4b0f872a30ca46cc759161e23625a2c221053e423246cc0390eb2330c1ef80d9191605a4852804b18c2001c06c8c8b0b2623641948c4d05fe1fb21efc3e507ea0fa41ef8cc491b30bec93b475991b2305408980d919161d6417d860924ed1d6646c8c15022603646458169168a04d43ac87990c120d2a793c08f01de02da5a2c8d9182a0364645860902d204b401c85930b2a16642cb82ff189a327478b81e9260207ac13d8c77010e332c12a8b9701de4d345a2874091b323646198aa5871a327246ccaa501ce2362304c5930b2a082410e8219199631dc34c840b0c112a9606c8c8b02d206b406c8c8b0eda2a946268fd105f63c9a7e8c0d9191604b478b8c77043205a401c85930b2a16642cb930103d2332c0438b45a48a2d12793c0d9191604b45528c4d1e2e31dc10c876d0f2a05a41a54aa58eda1e540fbc1692439054e2c9859908620ddc98040d98b2a03647938c77072630cc0b38153154a1db40fb902119952a9607981ac91b347b45dd41f79e4e31dc10d8393186603cc0b38fd10072236439a415382a603640d08b971f0e331a0ded4c91939054e0fb8c3302a6436460a81bd172e067c552838f18ed2a960778fed269907de60a81bd172e054c86c92d11fda07dc64e41bd982a044c7e880d902a61d548058c332636059c09a82fb16da313446c81bd0426085c63b8aa5199506f664e81bd03ef0e0c63b41bd9866059c60a803901e61cd43a5920317764dbc14c8cb881b300e466181bd01b231845878f2718ee0e4c619816719720834025829503ee44f2805c38519393fb62c9859904aa09748fd8c4c835f035423481ae9e4f0e0c64e4b0f99860b1e07b80eb01e231dc5dd8b971ad6327206cc1bd1986088c84680d901ee03ac63b829f177506f61f28b0e81b303641978bfb02be3f4401c90a50ec64cd206cc223211a0a3c2c985991fda1d943b1878f0e9a0b1c63b829f1776532c06c8b9708ba476c6608c4d037a085c66542c78446423414785930b2a1664109821b189a332c0f3860504aa19ec16341538ebe3fb40a948d98b2a165c1f28b0f11b2332c1f68b4587ba330246cc23111b12c3e2c98595276243da0fbc5930b2a19ec33f86051995054e6309007199232e43bf85930b2a2c3c032816702d630cc6628f27271633040148153199610349d8415382a616fc5dd81f701f649b2587ccb90efe00e45878b45201606e46268b6d06163272805d28903e22eec14780de968b08341088c771bb6332a587c17700a2164c2ca8081161e082c1068211189a31dc6658b4522952c3e07180810096164c2ca8731161e) (ReplayFast.packedGroup 6 0x323c10e8b4916ce3334922874112ba4bec5e08073121e4bca5b3cbfb000d2d2616281a1000e03145ac80ed26ce2d245fd8ccc9693023c01b85930b2e49143a08af901711cfe16280ed006e2abc00380c516b2164c2cb92fb078e49e40428429244a4d9c047819d01721d0439f9245199e156c666473f8ee208749b240c5800e2eec06240bd8e7e02f2597c21b0426086462d932b192d2c2611890a8960f02e408f808f1786074c60d42238c4e18c42ca85990446081c81e810b22b1277e9958c43189e12f41978bf290cb2e2c9958b90818b001c2c985970c42031431789de8ee3087410b8c8f2656314a18ac2dd0d3903162c98007018a49e46688b0719b20c545848429058a4d6c4328b6326061dc458ad20317890c5600380c510ca2c1c1628ce9062a2c3e60e819b17d50c5666c86270c4232b4a64869d070e0c52062cb0f028e03141868cac837b014463040c5962a21940038b070c4e1b1c2c986210b321acc0de869d23b6031419041bd800e2c1c4328cd919d232b41c58314818b031401481bc962b051c587c5cf000d1dbe3b782c2960b03cc0768b8e95cb12f439b4ad1809a012c631431b86363342557c16f154f05b46484a6b84124234621498b81ea4d8a3b8c45d0ee1256659885dd165d1b566118cdd180e50c420ccce326d6335218acb6915ca28f2162c0070daa0b1418a85cf01f606dc2c3862f0c42480c4ac43158daa21940038315071a106218acb59062910662bf8393072a1acc31886c70b2618842cc859713162d4497d93150512021c20c498b8d8e1acc191898b14634d042fe8cb69317164c2cc918903d117f62ca8aa70bfa2df42f38aae858b1b54162838d1771262608a898a92cb1ae431386310d8e0ab4568833a90cb2c5400346d5858a001c2c98597175a50645dd8c4112ca309410b803b009e011461b83f70daa49cc61c88651852262407b8a310eee48345f8811920f6026452c832f184e2afc8ee4a3183a630243a08c3b0b26165c5a883c7171210a4047934e90cb1b5461b804f008a16642cb886501e22e2404c8035023224be1c892f290cb25945a286d5184e012c6208c3707ee309410b803b10ca1ccc3c28c271882085c2c99279163a4792432d2731872059455a8bf08dab310461b83f717a228c45c480f110ca1b540b4816b185a531461c46d592ca30945a28c270372012c62082170076164c2cb873121b21b546048af928391b565a28c2701fa028436a4865986e28c45c480f117a231041fb8965184a085c01d804f008a189c3188621185229ac34e8a59050e2194497890f17e2057c88f4af988520f1a497cb890f5e24ba558cb45200d28c69e7844d187526266168c410e0226224b2cc4112ca30b45dd927318721c044c4827118612626313862114d61a7451e496596da0c2c61849618462411a2fec59515622a9a1c2cb6714550b1600382c5070a17f400392fb080616542e585970b2650644a7831512fd253e66e845d19a917f62ca85cb186a11744a74385858a0e1400385930b2e50645fd8cd50b2616544b085fd12bd0e1616280070b2616541c2894f162a2eec66e896112be176c18a896292bb164c2cb83c719b210a4226811f17351d3e3c2874e8d33164c2ca869892b70fac869494f977630da34cc69922450e161628385000e164c2cb94190b2a25842c9895f188217f62ee8964870b0b1400383850bfa33942e781010ae606da2fec44d162a253c2bf846712ba0c542388962870b001c16283cb08ce0e144c4927312b617f488c495b8d721b142708c15180a256a4c4c62f0c42256622b8b08870b001c1e580cf0fea011488883850d72033c36286b30fea1b1c02286bf222e05d497d927312b202045188b1909c2256c67084ef0afe25721c2c3cb0d721b14939811909ce256c6028b6f0637337c25e8c02858b001c18d82c5070a30ec1c4c5930b2e2d421c2c0470b26165c5c480370f5e03949398c3b186230e45ac8bfb15f23c8c61b8c35078e5064616845d085231040b8870113110b1618d8007161e2c149398b5917f6322c16292fb156a42542ac8567180a1b4461942c5800e2c145a483850ace0b121c2cbed033e2e8a162cc7707121ae43639189070a0b12645cbfb24e61ae436284e116df159c5b74c7797ba067c5ca4bfb8b2649e25a4c007160a4bec040808518422c662b381b6862b189c3108314961f2c3c58c8006961f001c2c9859716a23392584c5930b2e0f1a583c5930b2e100c5a4431b961e2fec18d800717be339218dc00706362c1651892fa8637001c2ca8b590b960c6c368ccdb08ba334a18dc00724e616542e586c50d72138460a8c050b2a2c1c2c98b0516121b442ee831a986715fc5814c1582ea46e25fdcb0f187d2f7e2c98597013611348c39404875b014409083ac9777100c97d45698ad204245cbc183036d2c3e0038b19161d17f631886c70bf92dbe84a92fa96334bec2b99094962f04040db4b158b26165ca0c4b0f98762a9629391ae9313164c2ca8b17162a176c2ef9170926f046c0ded2fb010a0502003ccc7037a001a3fdc6b90d8a014402a84e68c13013c8cd422d8d3649420e8c62f0c422d0a003c00717be189c31786211eaa2a94619822d14560744661855b198a331c9a59379081a1514014872908aa1a740628c9c83a308b45528c33199224dc7aa81d10ff6)) (q (ReplayFast.packedGroup 6 0x15f466f4809800e0eac31786210af611622c3c55901de0394062805f00c6001c2c985950b0e2eb46148c3503762d141cc84bd163a0f4c56f8b4f0f620ed43e385008f071b5407880c5186e33642b38cda8ee316542cb83e28eab0ff44c3473f82f606da36ac0c517122e8c39f86d50ace2e7a39fc18125e51b560628b8901c606da1e3c38f25e50e2692d87d6818b03b41c480c5172a09c41c480ed018a039c5c08b45171a2e2c0038b5503762e942ce82c5173216fc2c98595145d0e2606280f50712262c6b58ca487131664062859323b6039c00381bb07122f2c5d7859d058a0f1c5e186d50e7e0cbc5da870114651cfe5e18bbd0d721b142c98ba909ce12f450846d581ce0e241e382c5177a001c06281bb179616642c991db175e16745d885bf07222f0c5e585930b2a2ed43808b76878f039c1c482c5177a001c06281bb179616642c991db175e167401f80e30b2a102436a83c7176216fc47681948dab039c1c492e117911a660dc806127050f1e0298195832a4bca1c4c099216a0312162c5950b2e0aba0ddc40b0d3104d61cc83ce823f1e0c0a540c581e603d465f8b0518fa026494d8c808173082410d821d042e1b5463640178b26165446c4007800e49cc00385930b2e506416285930b2a166405c8209026a005c671811f0436085c1088c7f18ce476c39f81bb040d005e00380c50b26165c5a8801684bf164c2cc8c5d23b6310a00bc0b904be084409a8017000e03145ac82c5078e31942ad8388878f0b1409a80b904be085c00b820904361b5439f8061065e0f1a39fd32f04e22d945e946d58c62164c3108599188a205c5b643c78b2a1664103828f168a06ec5e98b8b17e62ebca659009266906ee2c9859903ce09c40dd897e8713019403082090b2616645ea8b8d18862db40f382fb04aa06841c4425f826a02e400b8007018a2d64162932917de097c5b6830b196d0e264aa93d284bf01841628007188629ac62d828f04260cbc6428c07168a4cd45e5876324d21d3461194cb17be2e9209ac0b9002e001c0628b59058a164c2cb8b51265605f493c8c43244a0cbc08f813526522e943aa86d4826b4cac621832f00c2085c3b88b8b13be2fcc605855b033a439a08fcce3042e315205cc017000e03145ac8b63058a164c2cb80b919ae047c5a8817d173a489460d825f156a300208fc0b916ce333c08f82c5000e03145ac8cd701ea338c2c9859726b62fa401c92450eda0f1c2268aaf1739047e00380c516b2005c1628387267102e600380c516b20b1439f82c50172005c00380c516b22d8c5b38937026a05bc2c98597071200e439890d9078e001c0628b5916ce0b142ad93230ab205bc02286b90d8a10a42268b9b03422d2408f85271782013c48784e70a9d0e2616280b90ab6005c00380c516b22d8c5b3893702de0d142c9859726422d440be83c7101221945cd84290e6243644ae40b9800e164c2cb8af9000e03145ac82c50e7e03140038b5916c6005c09a8b67017224dc162816f068a2b441c48865158e1cc403590d90f7625745838be327f6305a583cb59160e05f4404922508fe19fc1c88c0c960f2f945e7847f08ba19fc5d38bd701fa44ca563c937058a05bc1a2886500d61eec56343898712001a568c0c5000e2d645b18017026a2d9c49b82c502de164c2cb803900d61cd43dd876d155e2d44563c00716b22e6c23f867f07222e3a557c2c5034206d205cc937058a05bc1a2800716b201142c9859725f60f1c0398085089a2d54432873100d643643dd8479199a2e6c4ae88091832068405c811f203a2f0425e890f17fd25760ce93dc90cb00e401d803710ca2e0a49bcad1065e2c923fbc19b0fed1cfe071898b16aa0264a024135800e164c93c82c5000e03145ac8cdd01ea05bc5b185930b2e33540268135174a00dc3aa873121b24bec1e38081085202e408f808b01ba2f2a09ac0070712031200bc007018a164c2cb873f026a005c5a88ba48fef044c9ac4017800e031439f8135058a2abc5ac8b630b26165c1e39279085211345cc8b9d17362e4402687010ab603d4515853b002e2ad45c1803912b9005e5cc804d173a1ae436284e7170a12f446880168e7f1ae4363873f0436087410b8c6d188e4d0c78b473f992e086410a8c8518b64d1478b41358e7e0b145578007018a2d645b181350eaa0b140768037000e164c93c87f719a91d561628007034206745f78937184504d61628007026a1d540d0819d17b224dc6074755800e03145ac81350e7e0b140768037155e2d8c5fd87f7191904d639f82c501da00dc5578007018a2d645b185930b2e04d43aa8be925f60f1c93c80850852333c912924518361d040ce8b068eab0b140768037000e164c3808755033a49e45158b590b26165c97d83c7010a10a429d880912ba01345928ab517c525762c9859500d6433c3dd847f08f225747fb8b6092bb176c7fb8b5e90132f949128c188eab1c043aa82c4826b1cfc16280ed006e2abc00380c516b22d8c0d08bfb026a1c043aac80921c504d609a8cce8e7f0b145578007018a2d645b1859326521cfc990895d192204d493c8cce826b087416281a101da00dc003804d248a1d0401b87310eaa164c2cc859725f60f1c0438429017240940068255026a079c563495d858a001c0628b5926521cfc99081a101da00dc55780450ab6) (q (ReplayFast.packedGroup 6 0x1c8c12b807700ea01e403d93ca8e371c6c47348258342066c68c481f85e20d0a40bc13309ee397202fc05f1f251e0e04b9296895738946a281a11dcd10ae17f8d5084c7025c8064257803a095c32e88170f0612ac13182570cba10ac15c92470bb2206c884881190761f9e0218045288910ae131878308562042356d45308a910ae01f8043048a0dcc9594263904a095c3c186ad0c76197433d801d00ea011403c881f21020b943f3823705721a14131842b085e31d430e481f84ae1e0c356864b210220423c1c2570cba00743c18817a4c621f23c1d0ff103d1a8e09994108d070dcc141425790621a0c404801d0f061b9c37786ed10fa221c46989050d4622742ed888b2102219c80b88f70c9a095a351c595003a21f4327825711661b947fb88db23b21a8a3c1ca970d5b007443e86a910d91a8e87f888a8d07007443c866b24c628f22edc37b1ad112ae0208043012e0dc4806425780860114a5a42358cba1a0a00ec2350d46007485b8861118108d600e8235216e1aa412b85d9248622a212bc01d046a1b9c35186cf216e162c2ed8255287a1c14381834509561ab417393a304ae205a351c01d216e08d400e939b0d9e1b9c3c186a30bb21c0c431947711821c9c38c4863846a007435488a68f07007411a939b0d5222b2351c043008a490c48088eb0c9a16da2edc01d046a498c32e86690f0508d601f8043118a08d4433824121f20b3451e82870cae195444e88f70dbe176c9db8904846b192400e803f008a42dc4829243040a1bec2ec916d110e191447b9477147a197483890bb0d021a8c11a86250c6a119c30e84551166104c44e4861a486081437d93b70bb245b44308645110521560249136902f218c32288848f0722b487c885e839b381c69a819f1d2d066670494671d31008678f943f1c1100760e688c91222010400e80210f06205c0cc88dd1c7d205e020803f101a23743b9cd051c0206746f64199834e15fc4be88e8804321540e688c9070e008417d819921f20de230bc16d1c650666488838700420bec4468617071624341bc803f008609049db82871212195437493f511f9008644482eb16e100760e6891110aa22340c3801d0e4e243431d8021070e0e2c0cc83610c2f0b9c3b94199807e010c11a8617047242ec4348909050e4ecc30f90fa80431e0c40b888922fa21a200ec1cd1222232438c807700f6145442a802111220e1c00e819911da237200ec01d0036149c0cb4891808200fc02187831e96356c71e8817111221a417f825d1f1e0e447bb419980823972010c1cd1222232438c807700f6145442a80210082397c10286fb22da2372010c8b500f6007400d802112120f747ec83cd11ae1bf49558198839b22840e68723147a1c9447388b314063fdc469948f11b51bc637884ef079a419a0e6c723114201d401f804500f201ec448925d0dee1c9438d8719112e073444c88d90ca63fac9f5902f0d6e11549268f20839b007400d801f004245540e6489780f201ec30788f1248610844804891914223fc45088910dd21784890489180f201ec92e84f70da652842ae8471112e43bc38583451152490c7f58205167a183c19c93eb09ba194c448489780f201ec2ec85e7248623ac46c88969143231439287231176230c31d88a10bb2178492188c0914352b445048ed85d6095a42ac85521623fd417886f7070e0cf403b801d003646e4a47819091b3010c02286530c1a16da432c71911e50dd637e809705d60dd240bc2cd28112026175835304ad1e0e04b82eb29211dce1748b708ee3014c02786350c560ac236ac0ff0da91dbe3b781b2873b0fec1ce4759814618da36ac3fd09151826943921126d9171633f83f72279161e03f808312da407a225d1d7012e0c4a1c7c161261d06563df896881a309a48b5405f85fe390a02bc54524d614fa009c0c500261d645f84013a5e60e4c0094019990203a45e240138026031436286c70b261664304838f018a182460481150026161c0628c09002600fc07185930b32017c5d680e9012a30a48ed81bb184a015c00c805501b20ff40ca875480af16642c991db000e0eac0dd8ae9181200fc313859700a6171401a90b113a624940c48c31143a09dc225923a8033001c0628c350732310402b8061007a309c58e81b900321cb43d3877f266e03440f94609818a004c36a8609186d1b5606280eb01ee2eb45588c288c133e1c61d458780524a6c61d438f986e03ac07b8bad1852026402f92a523b604ac12a838f018a30945a28c270372018407182fb23ba49bc3b9438fa5de4bca02fc03f0b32165c30440138daa03bc2c387710f061d5406c801318f22fdc0778c7f097a031461480e30e7e03bc0728bb301c6001c1d58bd7156e259c0cf91331819004e97986d501ca03140098b45071e2eb2009d2f30f0606ec3b8875501b2031402f806300c2001c404838f1872309c58e8c35073212f41e9941f0f72004c9c14809a5e603141c78bf08eab1ae4362875509cd1e0e36a80ef01e2031461b83c718f91dc636a877101e2031461b80ef072a31f23b8c58701c62e5c20485870daa03bc06280e318521a6c24745878daa03142c387710b0615d461d477181e203142c28c368b0f1b5407880c50d721b142c384e709ca0b142b98c368b0f1b5406287710f06202440b858717e215f460148179872) (ReplayFast.packedGroup 6 0x16be0df82a100a6101c2d7904304ce22049dd493982424e9a488d285256122ce36988b2921f020ca2e490d805e00a412949099bde3a440d08d1e920b3c4c724819b1d7d24060b4816d1bb923fe5b589da91fb067c0ce8e0291ef03f404448f39246286c4e848f191e2342c07a8cfc91e303c40768e0491db34446aa82ff1a7d23ae0288053067123a602982250111239e6af8e4103423c3246fc59d132d2376109911e91b74f0c9e2819691b316741f991e291af410c19248d38756001a464c1e706411bce36986f2856319dc125820521624ee405082b08b6717ec2d948c5888e0f02461c049246e0fac89a450582ca141487480408d5b03d438387030d5a45ca3a2d3e1085e1d121e1c24b21621dc41e148c18dce1bb451c47818d4a146a3a5c2eb0641171601c816701e61cba08fc21b0b89003e10687810e96034c006800f023d22fe072944b094522ee1fe8c6a916b05c49c348b389ee51820edc1db211d22b620e83a8915300dc01d803d0072386467f844d1c2d0c0e36d83028c83026c0c7448b8806122a219c037007a104c31e846b0865168e32085a2914f0d4c1cb45a3807600f42d1485982c621a49ea903884470a6442c401b8036088a0dec01b0379229600d890e85df006c17746e380361b8a450c01b2755105600d841486a3006c1a8489f80362a521dfc01b077d227600d89389133006c90548978036295244ac01b1541224e00d91149123006c84b488f80364f7a3e4c01b0f91223600d91fe9117006c536488980363dc2443c01b1fdd221600d911285a7006c16948838036408a16bc01b05ad220600d908490fb006c83d47e180361f8243cc01b205500d600d80348113006c04448758e221c3c0c9487382ca2b92123c289048e09140c7486d8cf219d4103486b80361024860486982c6052a1e4c087088e4e940ef83c8871f04541c74867809a256a431c96f000d1b06360807880ef11ac03b438387062cd242fc175036d21760ba8b1890b71b4c8cb481d8dc2207209ac3e702691806105860090b3039c9b748478dee134a251c0e529950bd617a84a28f8b025c3e24321812e0c82193c097064d0c8e04b83228dcb025c37246b18a9a1ac2168c097246107ee16881fb054d20f601591aa9063084c9c4482b812e43b240ec2e9238d206e3118aa2902300f48a7480d9552001a404c241217d1f9e00d840d045e435a3dfc317298d1c6e35083a58ba20e92350c09727191a0e139902c846f10bc11b44b99ffa51021e2c6e123a50f0e00d818d0c56422a013c85909721a840138073105e20f41e28827078611a441a83b51f990f16341841f097201b4011802700e60f140aa44b9905e1a8438d806f00aa00940a18835097215543df846f109652643f2d0b710851efe40e8e5702661f923dbc6a910a11c6e41786830e36164c1ba471b8aaa12e2356c16f02da1c1a350c7bf117d1a0e2a984b9105d19b6029804f00a20ce41c882a68973015402786dc864b025c19244b3807203cc5bd44a5894a1c6451584ef142d129650089ff09e62822230c17726fa488a227c01b20ba42621e7d10d01be03742478489014619cc54940d580364f5a008c74d0f6e035400883ce889716742578a98860b08a43658305246216b430793b10cde1292216c03701e21cca149c03701ca1cba148c14b28560df2130c08100fe183212cc33923620cf212bc6cf0db62a6a116c409045908de076895c81b70fbc1fb8fc880f700e401b8cfc80f305fc22540778826197c22f4075a7aa053a022c63f046e0ae4130404382ca058c7cc404182ca053201fc4b90d4212ca00fc01b00a243aa00dc809003500766bf8e1b0536389200dc831108e20ac03a807b1062095c392848f0036206c00e803f0086011432f804110fa28ac44e863b08de007c2ec87e711ee1a1488482b30d5a219a020c82b00ea01ec41882570e4a123c00d801d00ee010c02280790c7601042ec85e701b621ac449889508de16dc28a888f0caa1c64172885d05723e0a06dc63b0082179c2ec8810808320ac12b8725003f52b438d401b84ae20c400e8043008a006c43688ad0c8e198439288a5116611c400f885f0d0217642f3944d114d007e00e801b10da20c445686610c8e01d403d8429091600fc022807904aa08dc15c82e51a923e0463d842d0c39006e00d801d106221e432f846b003e216c323841300ea01ec214848b008610d4342825904ba314430e401f803a20c400d887908d6197c323841300ea01ec214848b04ae007c02180790082117c34083cb0bb2036ca3f820710ea16fc79c4041808a206c0218f510082394417f8f95070e3e9a06dc01d008601142ec859d10e5006e00d8831108d006e235863d0cda104c03a807b106210a424582570036007406d801f00f21a1434085d9052611845df83cb209651fc14882071b6d0a4e235863d05320a4c65d904a84af20c412b890d116a18ec22788e90d0652b2356c6570d59113e12b8831121a22d440d844f0d072034488444f84ae18ec00e88810cc200fc02286810d06119c235844f113d203612b801d1102010c02285d90bce23f43f385b7113e195484f82b910d11a0e12b863b003a220433092470d021a0c235888d113e0ba411e83610a7620340c488de8d07095c00e888105660ae4434803f00861a0a430c2ff1da920ee37b90f09063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be2d180ae86031b6c18048658482299a09cc03902711b4e3698864823f03dc08f4c8b98f6064a5dfd3af177d31fe02680471b9d31f636c84b496ab04242474b4f969e2d5263dc7112341000e001930698f30a5c6a04bbf958e407a361c6c30d8e01e25afcb5f1daa08547714aeb854641024e9cbbf1ca526be51a89d321fe26ba555caeb155504de0b38136967b2cf477b4c65821a319263bce3f1e16066c75d4c759c5e399433f8e5898cf05b40b08e7a9817039c0768cf485af23ac16b4bf1a05a4ffa5b1c1671c6926864d08f2a93732fec550867f16c6268672b81a11add26465f88c24926b271c4c889b9126a268209fc13f06792bbe01581c50fb52aae5558aee980f4c3493a4aa198163cd2072caa101c92e1e5c3819d0336340a385c70b1bea301c74a470b8e16301c0ce8d0a8e171c2c7024c65a5fe0222631c9670c6d318604d8363031d306e60d8f1098a33b2c6d0845d1d89313e490891d1fee246a095c0c102562b1a622c41f0a9d2b1e32b826f0c6d20964128e4c954303cc5504aaf958e2aba5bdce2916f61de47b44c4385fe1de260cc0e9183130d699682d727dd303e6078f0a9867066c7214c27833a35ba5e5c219214d09de13b93ee83332f2c0cc4c259d92395c0cd8f2a9837358c0d08e46982f3b9460b8e229833058c0074c178342350a607cd5d033a3aea605ce63034235da5fdcbfb1ddd2f4e46b916c97072e0c78747af8f5e302c6fd482597a620940ce8d00981706846944c099d7a390c0cf8d60980f066c0d08d2297232e446c44bfb9a9a068471644518c4218bc2284bf38c4218bc22c4bf1a7ce19fc5724be98f563de25f1c2eb064527ce960915d067504ae36386c50255278e392850a88e311c44f1846b13e523ce4798eba954701245514bdf809a01247374bd5810201f42884b59837e21b25aacb5516b23cec10b8f6e96c72d8c7954bcba20237e40ce8d0e929f253c5e54bd3904a37a25c3cd1b034237aa5c1cd610342390a47bc08724a51ebe0cd819d1a2512a63d78b8909522e0c0cd8b86845f08bc47b4bcf9a2e06846f240bd817a41525e0c7350f160b0c14a82991b452efe0d08d6c977705b482f428b8c4218c41454bb99dba19025d9c26904f218da5d8c6210c620a225d4c9270bc224aa0aac155018d2e9671d819b1d6d2d2e311918c8c3f187c5a54aeb8bce17845754ae59e6a3b440cd8e62959f2b3c5724b9d8e1a04a496a4b9b9c1a34e40cf8e9a87c30ffc1f04b9984d6460a385c19f1a651c26120916e88af195c22b469f8e121a7c3854b91834233ea5c7c2eb06490ef61de947e971b3cf47b382ff1c450ef626492a684ff09fc1de4b8b8ee628aa5c2d2a70c192e061f983ed1f8921866fe88611dc52dee7148f6905fe3cfa5b7c63b0d012d4601c803d006e342258cd40b24662d42195c32b0d9618c458c4ab7956e2dba551c04d15452dde1f483ef1d092dc610c82131c212b965728ddd02c637fa4f1c47113c52a3633d8a8f08de2a325aacb5916a92ade0798ab696df2adc07b80ef1a65296601c803b006e33fa517cae914b2265a0e5c1cb146617845174b6787fe44aa58cc2ad2119036e1f480da95cf2c6410a821d1eb1072e2f381ca90fb189457348238dee0962219c823086620a2095c12b10f92d961ed947e96c73bbc33f8f34958f03cc5634b45968a3812557caaf158d2d8637a92a716c12b3e0b38ace96c3172c2754b5f8426086476b4aaf81ee2aba5acc21b042608645a78f4896ab2d3c5a44b518b321b2a5a7c209259e28425a4c215043a3d125a2cdfd0cfe383259ecee30cfe3bfa149c2930e8e481a58ccf47042e3e72583c77503ad2be60248af8960b014c110808895f3011c6c6413b807204ea42cc21d10b1185e4ae861695cb05a40b3815f1cd523de02788f6956f2adc07680f51a912ade69580f11dd5039655b8da501ca34aa56fcadf15f22b92238c47108de277257cc0f101d633ba572cd3301ca36aa56fc0ed01ea039c67c4ad1a6fa1e0a567c16d02c2377a563d1f323de36f2064c40301912ade07680e719e5032608280c89203058c4804ab1956200d254dc16715352ac6126911d05552abe0748daa95531834321808887f701541fd8088835b059c0d64aa3808e365246fc25d11bd2a8607480ef19dd21ce0248872953705ac0af8e70953305840b78de281934f0c064485987f24cfa3fbc295053235f23d5c11510b11d5e37b82eb06750ede1c3833c8017059c93087f70eae002c3d583b68a2705e42894a978ab21c3c29f8ce6952b1d7499a4a938e1a1c3c2a84a6d897604d2535c6210c5e115209ac45d054a4a0409a4309812e0c243654a558096011c6d14a1b94363dac1098f469437085410c8f409423284450d821b041a3d8a50dca111eb608447b74a11841e087410c8f6093bf06b486e80d281af011c22e83e901ad274610e94688f2708549bb87910f261d743ba935d02951de60af87792669224e1788892931724ac05a899c8ee728f4238846f159d1d1637c84e68a0f34743b9400f852e003a00ac507095e003400a8744930f13cca50445f88de197c20b845e92fb025c2ca86fb246903560c0810901a925be120896d8b26195431b4969a76e26d24b3c1c103c925760b5816f02e237fa4adc0a1014e0ab24aac10508064f8a440c40b241111e61f7944908f1) (ReplayFast.packedGroup 6 0x38f25d2cba51e0d36f6a4a8eb89a2b3784733819f1a29360e9aa8c309adf06746ad4aef9cce366c60c8ea295073a3c2ad8eb8950345146858a77853236d2538ceb71c76067c6ac442b8856097474f41359d1e369c78181351e0929be0df8aee91c738f40d08d5a801f369c7368ee1001e3b9243fcf9111c638fa43dc87b10fd29969ff8d6517220e2c6b74a6394ee2a047fb8a6e90ff29c443f8d83150529865328a611fee298a6aacefd034235526ddc04d008e370a6dbc3f50e6d36ae7578e3103363bd26d4cd810336366a547c147028a475c8e0444188822a3a699ce3d05fe3d2a548ceaf1f1634cc7c94a8da57a36ea220c559151a2a42068c10301a211026d2c19f1c7d36860bd913e9a87388c6a1819f1d51318e94c822b0ca6318a6cec239286d366672e8f31034235ca6cac5e1193936367d9855b1e19360e32f846f29423fdc5c28b6f0ac20fe410d81ab035246ea180d061060135fe15c8b849afb197c836443785d210da6bbc4f30d9935c67b68f4305fe38ba6b7c29917f535367778ead033a35326a9cefb284a38d26a8ce351df606846a947bb9aa249c477a447d93024ffa21cc7bb08f90b9e35b82e7087245fa6b6c2e9251d09960e482649ad741d452f4a7584723fe230dca2b047e29d228dc1890a3a146c30d86ab06c11ef607587bd23e1358e9ed83428ee310942118771006935860c490629abf1bec102916c8bff19bc37d85ff20620ff40a84d4f8bc2491a6a4c6db292d351e36c91c89a5b2ad41924b87970e34b24e9c9d31e4934c6367870298673af46198f0e984f3cac6138ec8961f2c3c61d4909a66630c247ec90911fa34c40cd8d069a5b37fc696819f1d1935166648ef09a8335c472c81a11e5934fe20f937498f31fdc0d08c789a770a6414d8f5e9a733ad471c819f1aad017e02f8ebc9a6b348c29b4d339b823d9c7c6867f1a31017e7c98f7d1d023d3c02f87aa9a573544718819f1d5d2d2610e877895c72d245718f4904263dba694c36f06f1348e38786230c56107c9f84d058e4633c25d4c8eb12452c9e5458a9b1c0d07060e082d095fb10049c788e895c7086c5d44a6b800e0eac5354adb9df6382417f8eda95a700e401b8d0489ef2b6c27b442b9a0a10ac69d44f795a613dc57147738ee613dc2798b2708de2bf2469c657234e234c22a4d1f800e0eac5f94d1d92de09049724d1b8806458a68cc095120d344e04c935703fe00d2049d2c10125343e1fc83f51fc5342e14a820d2289342654b84409a07187c8184cff8c4a18b434e4adb89e613bc56d4cfd809a011c6d44cfb86a646143a5490f921e0e5a67cc10519f248ea67bccf71bad33e68b59240890b12146694cf79ba6156c6d64cf382de058474440bd81da02f2678c08500fa123a677c41f090d339e082921899170204a614a7d840a0ce2155cc8b147d024e4b382aa8123024c048861c94f3025c91a485982e22162539ca7309ee13bc53e4a7394f213cc5394cdda5064afa54aca950ed1336e015919c99ab15547dc43198c6e4ebc18c4cd386b20d5c0444c679f823ef42ad8f128087319c0218e72999b3ed4785855b1f6133166628f3299971214240808891b30214a584217842e2362662cfe10ab63f9255eca2b047e1f3c6628abc998703fca5f4c3d8d16330a5d0cc3d033a2e82664ce2f0342353a5e7cbcf1ce52e465c88dac98f331e414a829919e131e663c8cf6998f331c14a82991b31331e6ce82971d491fde3fb8e1f052e360a521c2ff04ba290a22cc64f0c6a094443e8459090a407a662d0ff14e90f3e07f83ce99871a4431b4cc1881a102434e4cbf84720d82573cae71dde03bc69b4ae781e603b46a64a1195ce4b045084cbb800e0fcc1f38cd484e3189c2c986210b3209c4218869c994b0eb419e4c8b93ae0dec4d94c4f8056415a5c2c63b0d090ec61c583b0877b4024251438987d20e221d8c3bd076219ec6278729081a495c86d80831709313e33d83b10e5214c429f4b61945608fc56a48958342351a275c39907ce0f4a262c539084a2252229c7b107a50926124853e877b32941de854507610ef61d8867b0e521bd41de84cd02f21c84a428453099a131c9e080570242076404d8373031d0ef633d8729077a153429f83b0877b19ec1d88729077a1bd45b084eb07fe131464583dc89d7313c2754cb99e5e066c7654c8b805a4f0402b901f06e6503a5b0c67b07621ca437a872108a62d84627c49f0a7d2ea610b821d14220ca479d4b138ed62052575c115260d210642b8b1310812aee14383788a07127c80243b18762165433d85930c0a238455d43b1876219ec28187289247226419e44c395d60ce21d8c3d50dea1c34491840d071a329433d9257278250bc03c8083030a05e43068675254e130c62783b117512806515823f14012ea66458199184a2ea4329847097534ebc9f88bbf204e10fc2dd49b982422d62491cca507aa1c3437a807927820e341de8923137226440c9837303b1248e491891b175211bc7f14ca58cf6238230bc1670c2d327631d94ac991b082c8f24aeb81462baa22dc15f08b5301e0808c0698c3049c6304b8187ee2e025acc6f723892d2610c8b48953305ec58b4a8b82ce2a62462c4031189299e1059204883b1074545422d8b0208b2360c6bb0d81229610f8b588b47013c452444f91d6113a0d7c0e7035d)) (q (ReplayFast.packedGroup 6 0x185c33d870f083e140c22680c323d62b1c3bbc2cb223e1e2c3bb88ac958f25740d886871bca335c5df48ad809a011c0048dbb1bc6361a0d8cc8f18f104e61bc827b218e2af426e80510ca2127c3878f850a9e14942a28ac7089a06c445686870b6e1b94371411d86f2194412a86170cf61c3c09c92030e12066425481cd104a2e1c55b870b050e14942a2903507ea08645cc8455157a0b2c343855b0f16047403d8bdf0e6904e612a86170cf62abc5008139039a20945c3870b07ea156c10c807b188504e6500827b0272354c9f38c2504322b6a09cc27b155e194412a86170e1e14942a2844d018622a409c8b7716bf2d7c10c8b710426066c74e4b778cf60b2c3c5877716ee447c4ae868717ca2efa5bbc049008e00246bc8d8f250e364257ccaa316ed04e6557854f177e1a1c4ae85b715c62dec5c68dfd15f23bb477484af027130367728e2303363aa25c6c55b18192bbe03d8cfd223d24d665c8e5a801f36ac567800f126a37845778b8c98872be488f4c0d9d5638aa5ebc6e521e92ece0a28029006251ac80c8a93924615524f1c11b0c810ec61d889e28e7f041c39f498b931627a2486c90d028929f603e814694cb40fc1ee4a1b820251624b3c029028907b64b3907303d928460bd88f3a03204fa37ad2f304f309e40818a9327e231145d9454f97ae30a40cd8c0c84df09bc41140c18182153a2e5c53f161d048e0ad802f02464a7a1d1c6c7076d0a061408a93178231149f8426f810604fa060c26f018207fe9e08b96818309bc1c98395071a154c391871f018207fc80c8193074507fe84a86f503fe4734a0a8a7d0b9521de68e92c08b9700b41ee85ca83ff030437a870d032607fc19e86b71a1a0e8a0ffd0950dea1c348c4860d067a208c19c81ff0d6e20249698093256a1b1c6d08ae310ed030684a870d23122a6408092030182473c063802d013e02744b683c10dca183c5a788768183480c470810110be2a6437a819311e60cf417a833904061b243a2853f1b8e223c43b80c1142123ce90188e12312208a470c809055a09349fe4877832614fc6db45cb8b960cf2213c87722790e8e29f8da4873f28fc4d9886f13ad09be0c9853f04de303c0cc83871c1d09be29f84bb032623cc1c3838b06f209bc12a827b0502286c70687290e1a1c7c9018e0f27ce299458793af17820e7c70183a3099213341d888e118fe30945578b7687470e7c701819314ca4f9c9018a1b1886121c2138c25155e0e8c63f8dd11ae711c488f4c43961e29949f38a1b085249046128adb09ba35cc6ef8a0095b72b6c6218e118ab62802707d019028a51ac0188029124523ce29f819318ee051c8eb8e0d19e223ca706c7230aa52a3680c83b691e7064c66688f294ef29dc54648959c4e22547744d4b9a963bb26f9ce4b03423c526acd0191302475c0a380850919248e37e8922848b09148b54d219c7635640d08f069a1b165437c8da0973734846f981a11d25073668681cc8f5f1ebc5cd4e07915a06c45d44e058d5e2ea2701c03d00763d4a6e3c5d10fb9035e6f68fa51b8e3c2c73f8fb11e9a3eb414c81610426035a21fc147028a01f4a09439f887e0e7a5b1c38707264ffa532ca6502da2d8a532cefb02d23822148c21906b629945e78b91258e00341484e01a18e45ac862478d8ca21e326ffce731a2e0674734448d893e138c27286f9091937ee77c8eb1033638ca577c19b15dd37866f08e1d1b0230647114d559aaa38da2e5c6c909cd04763278443023a172a53bc29514ed1d6621d87591ee537de1539181254937d637e82589be305c40b48e3c9bd700e401e8d851c8a34646f84d8d82d237aa6bdcd8d1f6d2f86980827e90c34cc44548be104fd04e674588611dda04e46fe4907807200ec0008e0f1c2a241c6bd4def808e3402647c55b07de0fa47e34c2b8e2251ea5bbc2cb223e1e2c1f483ef16ee1d843eb8e4e97cb004c00382cb223e1e2c1f7879517ca323c0fb8c52953719ec78c911f185630a461e4a8b95162a6a683ced31dbe082c76a4d01853244f2676c039006e00046838ced120e34026f5c1631bc11de673a8b8d1c461de47b34de991c61c043dd4d4b9c5606846a54dcba676393a3e5c21d0e02372c3e580471b4d2f0613782810c6d295652a8bc09b6f38fc7bc8fa51b8e3ed47dd8ebb007205ac02380e905324dbc1fc91909b4b35746d28eba9a1f343c1fb8fe69ae736b47928f1f004203a44084b339ae6067479848bd847e2cca45cca2b047e22e445e8db69bbf156c6eece5d03363b32621ce5d1f323d5c6218e889ba30fd41f48fd6800701243b4876d0eba000c39a4dcd9ca6066c7614adb9ce62b6c77d87791c112c9e07f902e95372a6c59381651bb9372e380946e92bb25746ef8fdf07e63f2a6d8c04d008e36ec6e68db11b9623e46e84d258b621b9257ecafd0ba20982686cd251a1a06746fb4d258342066c6924c7998f23ca41f88f1a98f30fd41f78f1c92bb0fd46f4476f98f21dba30bc61712ba37aa5bdcb7b1ced36f66de8f089bdb00e401d8e129adf3c246b78eb89bd73be40b4816d1c0d37a61f783f71fa537961f583f11f89378e9438db09bbf0fc41fc8fce91c7238c7844d938092011c6c94dcf9e023ad40cd8e389ab73ae46ad819f1c7937066e08e0102d63c226e1c3f507de3ea26dac04b008e36d26e0c16f02ce) (ReplayFast.packedGroup 6 0x11c14c91a908564512055c2831a3a0a0c84a8b552312037c09192b1015600c45b2412390460ce419e820328fe1adc8ab940a81bf0a0c30785a9245a2d0a055c175024500be000802700560e3438e8a111b49009e01580c100021534387844b005e1494055920301be0e5c38e871f06f209545e0827b1012165c2ca83e3004e406413740278b2616543028cbb000e0eac3598b4f007a2abc2a781470c2e36c48a280270bfa23ea0a3c6c711ee2c6a06fc449090d02ae060802f0a4a112c01580010a9a1c3c38e871f072e0de40a383c10156234c2a240aba0320de406f80ab028a00c45d443c181820004015854d03d20a062a6850a828f33c4285814703d312940e641b1947a2d6c45e40df81c24c4406f402f889600ac06080010a9a1c3c24890b30e3a1c7c1cb837904aa00bc90181e917820a0413d8c45010201f480a83db11e62abc9f38c2507822d7c5c5847123d6185c0d888bc805f066480c802f084a2ea20f4c70f19de2f0467c402fa1661c3c29b86b520a500ae06080010a9a1c3ca07852f0a4e00ac84a8c1507b61104225871d0e3e00bc04d8ba8805f42545aa857127d24624627940f005e51fc22a81e51f2207a493382ad104511568c48809104500be9f490952312313ca07860d0c1e190c2eb802f03ca3e44a0d81e8805f2024017896d014e2262220c38d00570e5c000802b0c823184090871d076d00ae22a844b0182149c29780010a9a1c3c1bc871f1302115c12a8ab717f635444d08219171611041a4802b154219fc165878b108a274447288af08d2226a015cd51043209540158081010a0f942008407226646e45a88aa31ae500ae6a88219281e0f6c4e98f7b07d2164c4b686550e1211c4015445588960304293940f000215343878cf1090e46e41bc8d1f0cae1c7438f80a91751112e3918000887b0f9c1f88cce86f7350c33f8c0884b34a4c9104247947a356c3808c08823b1d142aa400180021ca2017d2b9040d0006000918901821c3c017811d0202217c5cb9203048e0e3412c8523087a473c327837a887b1944060802f023a000408082590a460e34123870f10be480c5cb918906f71554700833904db29bc10394bb0ba21d1212cd0b31a4614d2123d095087a14d4095c44925c50476017867b00022ecc08e8d2b1a862b4c10c812b14e203dc12380fb10be2e5c6c68d5b07ea037c147913d00923452123cd4314e203dc695821915a619ec0e08247008e37c46ad83f51a0234e2123d4351b4907066c08cf5033e366a095c11d005e00045d9912d0306356c6958467034e1a5460487010ac228aa017c001281e00bc04d810110be19040128a92805f313c0608527281e000484a9189176600bc08e8f9103ca04ac0e081e987823d3471f8f791aba3eac7d8842f14850706327947882570004896806f023a42548c487c90182149c5d98f910ad2503c38786910d2a1a2c09585cf01522a4a095c5b71e9a38fc7d58fb51f760bfc225402f818214b4297800123121c3c3288883272200bc1c68d03048e0a0c50781c102424a4c19c402f800203043879189110619442968527281e44b4037811d048e0a0c017802903d21a540958d3f0b621b8c2aa412b800242548c487c9281e0f0470292cc823b0e34000402b84aa4b545cc812114b22b3c3bb4027a6164b7c0cd93211401000639480c10002149c297855517661c3c33d802b17f64ffc6a883790432095408e9141004e039434a868b05962a843c58795241e3664266918f099613242e98df4804f4ffc1bc811d157a450412a8bfb1aa2086433d8555156e268401393ad09ba185c6cc83f50ab631fc03d911e823b1944339918110ee2192013d3ff06f2009c328940f023a0a1c0538922823b0de408e903126022e6208ec66f0dfa0ce410f825880570004015855481b709b44b683288057190409080250136503c491400fa33e2f5a000c7290182155424f8bb30e1e19ec00086910d2a1a2c007837904aa00ac0cc84a9104a2e1c3d78545206a08643ac80e505961e2c3ca920f039a13348c784cb099205446fa402b820a0b7c06d400f8a0e0b7c63b400197660304387811d278200041bc8651001e480c38480df221612a4850400f86f209542aa84cd159e132433d8aaf1546431c500800f104a2e1c38588fd043233b488f846d13fa27241bd89a4801f0de42aa84cd155e095456784c909964f0433d849f097609ec0078b5f120e1ddc1f2851500de00ac06dd0b31a6900ae12a867b0e1e14942a2844d02562be45c086871269003e9f38545089a381a000c555023a13248c793c1099a12ec5d980c10e1e141c63b8ba5240614942a291ef0c9e000480f916b121200ac9d78b7503ca19bc103800e800336ac606821918ee141c2268aa323de2b3c33d825500021a1c4308af88003036c00041398d0e2f82000d1ef181a0b2c3c48747223e00e401e80011b96361208ec67b0aaa2ecc060870f072e0de412a8651023a04e49018709033212a40e68825170e2adc38582870a4a151481a83f504322e6422a80df05961a1c9c0878b0f5e166c3da87010bf104e626e837904aa185c33d8aaf218e2af409c81cd104a2e1c38583f50ab60864577413986f2431c55e8aaf09ba095430b867b093e09ec09c8b5f115a151424890b30a6e30946918081078247ac0d8c1b10eed22b613d865104aa))) (q (q (ReplayFast.packedGroup 6 0xe1c83c82f111d6476417a86fd04a20edc01a84dd0dca10742a240ab9982144a049d32f1861017e6b1833c801f000400786c70c620d9c86d838d1302009e9748c3a801f436c013805f001e15c48c48001256e1ca41c9874301263fec41d8b590156029c6e38c15024250ec0c840ab90762d641038c1509ba51fa049c0010e521d0c1c992b70155003e02f839500be009c00080931fea00041c99189256e3fec178807b014e33fc60a812109be064419d800f0fb902ae8c493ad00f5024e000802700be0e4c95b9189212a1f248f68b5d00f70ce495d820680bf009c23e402fa0322d62013c38d1302436c013402b895619fc69740278056009c000872907160e1c38f805f005e26e48e5402f956e26845fd8d51043200046b2872906ca2e441568047053200bc30b861b1b3201ec1fa846f084d01ee0238d9907ea0a4c69b855b1359017e5fd80011aca1ca41b291ed17220ab414c802f0c36366453984bb14c2298c43d8817134d00be1d889b28057009c00085270a5a14bc1c583870e521c742a6871f18f630ac4c08001005644cc03e91b916b100ae01589a117f635945c892d30532142c372861b0ca61dcc6cc402b890e194c37240279c1a260400090db06ca1c44297818b07160e1c61e802b17f62adc4d08aa107ee00bc6a882191aca19ec0008b5d1722009c02382992716186c30b8d991a02156c03d402f8a4e2fec6a88219156e00046b2818d0cf60d6c070828f05921e2439d837c80571a1c3478c2a804f35946a88acf052100161fe812a800303040008027000a00ac017873f087e303c292805f23ae35bc394854d0949017e39f843f0e1e0b5434686931b06243431b402f80020e44013901901820b7401787290a9a1c7c37a402f8002009c002873f0056475c1c890191ade0514a3580310052248c252402b9302009e000839501821c3c0008005005600bc0138c770a9a1c7c484827901a24fba017c0c100020014013802b0e521c3c16e93ef0c9e242466e402b8002030400280270e1e14bc293902d04e609a416e83910056153438f827912da16549a086970bfa3eea015c2dd0e51009e283852727fd00161c580018002009c50d92ef000a009c00080c106ae00ac2a687232406017c1c3871f18ee30342608dcf12122e9406180470532142c6e0802f01264b4c153847b1bda0814130811f1865017e01380c10056480c2a68005000220241c38c0d050200be6e780c31b7a0a64539861a80571ca4013802b254a00041ac8357000a0304387867b070e31dc60685250a4613046e78ba5155e017c619821b07ee02ac6e0802f0c9a24cc6f68def018736a46d3402fa54a31dc2608cff218a373c60694bb0d3a19642aa80c3005e0272061c6fd06ae0cbc136820709ce02043d940ab974a373c33d948516ce37ac2aa84bb099a364c09a8da91a3234042da8e66813b26dc93189b480bf4a9463b84c1155e2e944848dcf181a19ec38786870d1e51cc31b93af089a07b492b8dc323d637046de805f051e37dc1978d93140244f42ad82131db1017e1298abd038a2a0c2ad8d071a32369a02ec4c1272a14d2015c729000a0004060870f005614941c3805d0ce625bc9c9405d80020e1c060870f004e0014015852500be148c32883570156030c3c694bb16da155417a9451013a1bf41ac835700ba0fec692846109cd01761ac80d721be0d0c669805d081d030e0608001004e0014015870f0a4a017c0558387181a194412a83570d0e04e454e8285275e030c121809d26ae2e94a0280de81870304387802700020014015852502721a1c02f80ab26ae0e1c5d28c0d0a4609548cf85ff0df6515466980c301b647a41ce80dfa3d603dc6e78dc11b8636d45408d0b04263cda06dc32f0ba20472055c38706b20d5ca428b670aaa1bf426680ab0f1a054406b94510685035e35b92cd038502ae1ac9256813b030c2a2405f8ca24a6c04e8387155a30f2017ccc70fee0a5414c819b1b4500ae1c38c76800b009c06080050a9a00041c38527005607649ec805e805700041ab802701820014901871f0e3a1c8c2a683870c820094293852f10122ee4015802f00bf40546668a00805f026c90c8cd302aa195c203903f28fd00ae082902f1102174a002c72900020d641ab8387004e19040908127004a030429685270a5e503c387802b000a07649a4864f2782335437e834309ce00bc5324005804e1904012800106b20d5c01583870242049c060852d0a4e1c3c328800519aa1bf44bd834309ce3b74017c5d1297500160138641004a00041ac835700560e1c09081270182149c297870f16ce1554901897b0dfa2abc5dc83430b7a19bc06d80d7000900ae6658ce6804f0004977838707262d8c88c85068003030438780010a9a00ac0139189212a112c01781012406217c1c6871d0e3e238402f93fd239e00b41ed8b5710464ebc329915280bf040442f854d020206dc0379203153242545aa924b23121c3c5ab833d1a4609fc35b86c9082a02ac3078ae301be017c091867f0ef1048e2528fae81bf06c45488f771d7239f469987aa815725b48bf809d280d00be0608001004e112c015854d0e1e00bc292838d0e3a1c7c0558a11212a2d5492591891a56356c6a18a711be20fd407b81230c1a350c69c89f301be0704a0a91cd049a49fa091c37b048d037e695821915a6) (ReplayFast.packedGroup 6 0x4c94602920302922c0a0d8cbab175a066c5d3419182e205bc6164175987e30840ce8ba282a3167c636414b8c5e16642cb818d111505263688bc8828f012c0248bf4824f220c1bc40c3801e049c00780c30002025c55a846117c504e60908640826b28ac11f8958824f1c3c29f8cae824741343a583390df6521a08ec193242e4142072c5bf1199030e007800101860b7416a80db99f60d4c326809719f61d2c26983390df6076a061c00f114e0002007c38d001d017602e83ad156a2c3a054c6270c4202a202ecab5004d010e03980710905003e000805d0e520e1c021800f06e203042a68193018501d635c83a280bb003c1c3800106ee1b1c021838300ba09c4696405d81b6010c266800f0e46154c1c3800106e20ddc17d807500ba2ad42544075875a44642d180e5156a185c03a8d5081b71c8c2aa40c3956a172a060d3a106ee1ae4363859317a5010e00786b90085027e175904d01b60ce203dc6fd14f2135c826400f871a003a02fc7630081010e2698000801f000400780df00be154a007c09f0002003c423878302ae4df2007c00f00f6027c000870d00861c7c1c38c450c6e194c17588d70ead010e04f807b00860004066807d15a2211a04fc00106a6027c29f805f80be000204fc09f0186000402183710c820484060409f80f6010c9a480cd0196027c2a9807d000214dc35d937d09a5036e37d94510649010e0008043023a036c394411d8086434439185530002010c291811d14f2137c2aa411d80020e1c060c0c12099010e007800106e206640c9852d070e0e2c02187830e51010e0cc8d510086064c29788750002025c17d8723187a2adc03a80a1031e030409440758cf62fec6b28b91053202aa021c901275a185a007c62d0c661894000837100f6025c021841b19f245aca39808100fa01d41838317156a278c091800f089a4d2c36585bb0e3a01fc040872919fe182c2e6811c824718cc061871d062501d603d804322d601f4000807515a20004423807580ea01ec021916b00fa18b43198625254a106c0008371012e4f04091846126fa18d431686330c4a0bac53c8337064a0a9c18c41238c5a18cc312841b06e20e1c394867b254a2a2c316863319f22abc312863505f60bac26986fd064a0c641478a01094a37ec09c80ab171a3bb203ac0430c5a18cc31293af00020dc404b818f02521c7406040438002010c03a80df956a211a03ac00106e2010c03a800101b7003c3c140758c5a1894000809703321c745ce40438002025c319804300ea0c1c00786cb01831bf42aa40ab84320b2482c834a815313340554075808614fc021800106e244641ba850b03d1010e3198001012e0bec0548199061a0c1c55a93f70182154425d90491bfe010c1c58d4d00ea40e2060c199156a18d429b86bb076d02a631686330c4a00041b8807b0152313c0c78253021e048408d828f0e5219ec16a83871aa2130c5fd821901ca0b243c5876110d22f3a03dc3770001017e1ba8554801f148c29f4001800201ec363863106ce01ec060800f0c621b1c000836f254a1ae431386c70b2a16641d694c920de017a060c373000101ee06f800f00020dcc21f838b0002003c388920301821c7c8378723070e01ec12780db06e6130483c82f116b220ec312824502924b04a39807f00fa1134103937d2052048c03e838d0a7e495c06b8a010a9a04d409c846f13f627b409389ee82733ca4763819b1ca904d651e8a07142a049e3758ff2824716dc37240c1801e00041b9843f0002036c03d80c0823f0214041860c81b7036c06fc07b0a1e000206dc07b001e0004388920306e6036c127838d0e460e1c38f871d071633e406f8b592032047c03f807d03ca4df403f80811aa641e47fe887d2782185c09185ab0c1d048e9f38219184a2abc48288a91322343c5728def147a1c046eb411f8002003c03d837322d641e206fc001001e0dcc03d853281b700041b9807b001e030c29940d18d7a1b0a061c5530a06155203dc001001e01ec840828c80f7003c04d800121020bc40ec807d00f61ca438e80c3076e3fec86d8001256e003c04d81d900fa030c389903b00da4f649a4835b27822a2c0689217021e3e941c0879f0ec2052c73f40d1831622441df86e4818704848dc809d8a9a064203dc00f000242049ec81d9205a4d2404d92030e462d7406883650aaa154c061852720664eb432c809d00f6319c7c2829919ed0346327908120d63fec1cb869d16724adc036807f01020bc422c93c119aa224c37e88850b56182c06d90ab23d101ee51592630f9d00be39d90bc801f00bc363800f000218c41b7402f801e0004287838d001e0004807807b0e2200bc84e850706d21adc35e82f9227e450c487402f800201ec3948387005e034206bc4a50a9a14fa068c387001e2e1c1c58825043223f403d80010e521c4c807871106b642c45ac883b07024b043cf879d14b21e5406f83b1039a185c907834f0f5e2bf4112811f26fa096406b80d101ca13fc43387331736011c67e819b1b0d047e0ab84a481bf086403d800f147a2124514899b138626cc15b83490e6a0f9427f93a90399035e35b916f06dd0346515823f0c360ae4525407b8e460004007807b0a1d030e17886fd076d01ee0619019001e0004127838721622c2c03d40c3801e00041c681990183154c2aa8523049e)) (q (ReplayFast.packedGroup 6 0x189c310869d028d030600492dd0181051e65b9339070902fe00d800b00121b1c2c98599002e076c12181470322054405f8431038502fe0c882430b2a164c30285d900122ec454e92dd039208ac13481e90b261654305840104aa090c0ed86050cf6001c01e80bf267a30a20a8c5950b26181433d8007007a1b1c2cc8001064210c411582550c1610046388ca1009a447c10c8c88828f005c00481c10b2616549d8801b0c620204310800b26560a140be8c4c818329ac5fe401b80160024313862100360304660934a81830024005801b001e189c31080c10d3a0b1410383870322035c26090db048e06441038007007a0eac31886c70b2634a418b827f02a2429c51740d7870e1884313869d0cf6001c01e83ab0c5e18c4359825506ee40645a78013164a2a6c88f93bf17ed0306004800b002e0e1c0608965254a0702060c6b90d8e0ddc546401b801e001c1d585930b2a18144bf8c8518822cbc1c38c9702da006c87b82c51975006e0628007007a1f8c853400b8016006c0c180090c4e18840608cc101ae44b434e40d7a312120a060c0c10016006c00485930b2a18140a980a9176204045cb40c1871a006a054c6c70b26166406081ea8037051c1cb80090016051c06b87ef1976189c3108185126e0714660869d0152006c62e81cd048a2db411481dc839b004c003803d0d8e0c9c0008c310502429a0e2d32702a71b1c1938001029725fc65b414780161ae43638387028e4eb419e41478012002c06b83870fde32ec0078147029602a4979414b8e5225fc13783b117de32146208c971846082440281690965051e004800f0016189c31886c70c420c946948287028e0b7c34e41478d8e0c94394897f07624bc44a340d7801610342418225001216542c9860501524ec419f400b81ae051c0058009000e0eac313862f0d8e18842a2908907262174191800103da1a7439187550aa9035e00583970012002c0a390db12121514313862101ae1a74240848481af1ca44bf80d719c5051e005800902961b1c2c9859507260c8c0009301032a4d0449f8949028e250a0a5c0170016002486d890905b206520a3c4211289002e005800921b6051c16f86b90c621b1c1c3836f0362052631886c70c4209e20a3c00f032a189c310869d12fe0e349948c408017002429f85270a8a0e34214800f032a005c0ed80070486051c1c3815302a207349b3826104a6002c17f84af1921051e9908bd0801315ec2bb8008824f164c2ca8ac9024d03061228322801315fc0a38ab50aca0304004809316f233ac393897e828f052c00480c1029207145bc892f0c4e164c310869d27f629740a341c58aca29ac0e2414982920a2a0a5c565018200245bc892f0126189c310869d12fe33aa0a3ca6b000e0eac2c9859514d20b2465b8aab15d903060608ab50012030496e8565028d052699592f2828f1b1435c84e50d8e1acc25b863106da16542cb83e3180a247c50689cd0312304a060c0090d721b1436385930b321acc06083ad1212159425b85430852051c15991db064e0e449a08727056d051e1d6890903b6001c1d586270d8e18843598243028e0c8c5bc869d169e05220a3c243075a076c00386270c420cbc0a3869d04be05264bf8ce318822fbc12c8c22828f0cbc31386310b2616549d8840105524d5c0a440c18d721b1c0608391067903060048565002607440ed8559000e00f41d586c70b261acc5bc80c106462d3c0a58329028e1cd49618c3e82971b1c19186210c4e1a7451840c18012030404d83530d72189c36286310d8e1afc31086b316da0a143ed92a500fe0cac1a141278b26165456c40c180121ae436285950b2e24242b284e507c6081203ac0070b26011c5e18bb511f22eba004c00914d6159435c86270c5e1b1431886c70b2a16642cb85430a72052c03a85a3070e0e2c15680c125560f74043929e8183048435c86c7018221c4093400980122ad403a41c58d8a1ae436386b315ed00261c585650ab20e1c03a8b7924060eb435c86c7001206c6137821f0675002612186310d8e0c940a88d2904aa0714023800903622ed45d38baf0c122eaa0e2c1d103b6001c01e87350eda07140da81cc849b093463842f98c62164c31082870b86265a164c0071896167465b42b78b2a25149768acd128d0a4e2b58ce48277085409d4291800e00f461d8bbb19250a060b38161179909fe00383ab0b2601344b987fe84f30c9455d4271829614fa136c16704d909be00383ab0d721b1435f85930b321acc5888b1884db05b45ec41498292246a0e1c321038509a62d0897883d307a46168219185107a69b38ab5071e09a20dec20f041a31b205fc1db000e00f49bd8269037a05cc04c80bf10f207a4853426997fe156c6004261818a4c849b3811320b50966257800a839b1b1c19281cd25d5094e62a855b18a5093e00383ab0d721b1435f85930d6608a41858b18849b001c2c98b951896237c65b4247818a30a40778b88848b001c1d586210b3208a48ce4243818a30dc07b8c28840f10f40034205980a247a0f6cca9196e218c5ee415182a2167c1098c4682ab001c1d5862f26a205520c8c191154e30e20f4c04d008e2ef20edc00707de0fc466b41d1a6b64d7a00ac3ef0029073600383ab1619071661f931d17d9070e80c92f28383001c1d581d0836f1b1435c83ad09ca) (ReplayFast.packedGroup 6 0x1b1435f86b3167e2cec52985df16320bec4638009187603144b88093004d020e2c9859512d50176003800900ba10a400585950b26020c09a93051876337c062816f19ca0b14668807509de12bc38c8beb017e2ad43aa8976817f00240078cac80eb0024003812710221a6c10d8c8080bb020c02e807481530ed44c1405d8012002c2ca8593010604d49828cdf058a001c35c86c500ba13bc2578719076a2faca498b5280bb001c004800b0b2a164c0418135260a30ec66f82c519a20e64026816f018a0fcc01e81270d36320410d806b0f4e1e8c1dd805d097646ec2ee83d280bb020c004800b0b2a164c09a930519be0b14591831b09e601744b840758012002c2ca8593026a4c1461d8cdf058a3344026816f018a001c1f9803d0d721b1403a8057155613dc34d84af0e32139c6408beb042e086c80c8c5705f6024e99582908107020c0048ce88107002400383ab0106021e00b84508107005c0058009260a2d840ed85950b26165c61d8cdf19b203140b7808306aa100485184bb059e4ec463481bd1171020e0048007001628ac11f8c3b19be05bc668842f173e1ae436280831642140427387c7075a1d1c60e82a51629020e0058a2b047e0024003842f173e0c6c1d690b3093a2caa021c7fb008601540298051001216546748c6919a20c6c07240758b2a164c5558aed16fa2bc2005c0090526002a02bc5930b2a2b5a005c7270015009e0048b0f2432009a005c00b0ade0024672400b803600242ca85930c0a33a400383ab08a2203455a80570b2e0f740058081010a021c1c5815504de0be202bc0090b2a164c3028ce90d721b14273831b1651006e2ca85930c0a00240038cdf19d22fac2578126801732b4004c00b00120e4c86a400b8012015c005804300aa014435c86c50b2616542f6850d180a235446588cd0bba33aa005c01b0012008c005929b00e9006e00485930b2a202c400880300361b3c37485dd09da1c0a03ac057001201bc036807100e618c4363800f1b060d9c041401b8ff6010c02a80510b2616543fc880b1002200c2ee84188017015c004804300e6189c363862100164d2c00d8001001e0c8c060869d0389006e02780550086164c2ca880b1002200c00d87f48017015c004804300de009403886270c421fec005869d00ea024c0a186c70b26166416e83911191024e00480570ff61884313804300161a7403a85930b32073409d407580de01c40398007075616540078b730ff2200c3fe87f50c0e1fca005c0090ff6015c021805500a616540058075001e051c58e88428107149c46d4075801216543fc880b100635dc3fe40578af6002402780550aca1b1435c85ed008601442c985950aee301446a88cb119a228c00dc5dd129d002e3fd804300aa01442c98595119e23d44818b7d0831002600d800b0012052c1c88b348037006c004807502f644b402b80be80eb01d40058cb280eb024c02b801b0016002435c86270b2618842cc814b0d3a3fb41c3819100ea0c5c1378a8f03d6020c06c903b197605d406b40758036002431086270126002c0a5869d1fda0e1c0c88057048e14fc33d862f0d8a14e40e98007007a33ac62c8c9519c201d438082168127052402bc00900361b1400592dd00ad006e00d8395012618c4310813f051202a409f8149802e02fa09fc00b00121ae4313862102a204fc00d81010126002c00486c50c621b1c1c9832326024f2402b4093871a006e0a9814901260024005801b03621b1c2c981b71e2e0c8c9a082c9128506de1c8801a8363001c1d586b90d8a165452b81bb059e4c945358401145608fc5988b6109c22bcc59083cd15fd054e00d85930b32476c0a48ddb0d8e0c9c2ca8153205a24241c89341128625144c7894882a70024005801b05ba052a0a4c38b003718c4310801b0292054c14480a9815209320a9c01b0016002435c86270c42054409fc69d027d052600d86b90d8e052412781b082931884313801b0012002c0a5869d02a218c43638287070e0c940a482711a51052e35c8627027f1c84394401b802e006c05fca6b0012151200dc0170016002436285930b2a006c115860b081a10040db80568037006c170800b00121ae436286310d8e1acc9e484b70a7d006e00b800903820e1c00580090d721b143638ca500ad002e005801b020e21741e3401b82a6002c09f80bf00361a6c0a541538016002405f86310d8e164c2cc800102a60c848ed8d8306ce446209fc13f017e002c00485930b32054c0e181cda3b607020e1c6c70385054e1c8800a827f04fc004800b017e030415986c70d360e441918f1726820ada0a8c00905bd04fe004800b017e006c09d83911e2d04ee00383ab21ee030436385930b2a0c9c1c893410fda25044a48943128a2ba42ee8421018a09b45f78c5b0276325a060c6c70b261664000809323b60c9a05fc38b0015006e6ed800b80161ae400d817b017e042442e8393027d02fe05f800b00360024313862101821a74394839302a205ec35c862f14d6150495693a1027d054600d83930202217497940bf817e002c00d8593072618c4363817b0d7218842cc8151051210c419088f282a30e4c0bd86b90202217409f40bf871a006e00580090c4e188400d850b269614fc2a68cc10e51006e00d8397017e006c00586310c424cac1428c3102a2130412641518012)))) (q (q (q (ReplayFast.packedGroup 6 0x2a04cd081070e0d5c7fd92b703ca18942db400b800e04d42a1849f0dfa13940ac92ab07960dd425d800b248602e404c80b792ba0de46e080b72692063c5a88b8311c63484050867f15be305c3e583910f7502de2f2808681331c4c420863b04820b3404c8139031e028496982a7050e07bc0e480b7129a275450282e90765026604393cf013102e6147895d06b6024c7fa8b5100560e1c1c5837d0c2e2adc3cf873b0f2a1da40d98ef3168a2cf439a834b026620ca005c007093e1bf4272815702b24aac1e583750e2602e406087d501960f5c1ec80cd0a7204e40c7914100160de45c18d211bd219fc1c88c168017002c08693c319a607f411981df039226bc2f385a0819b18ac212888d0ba9032e4ea90ff136102e61e588a121020634062813d0faa02e2062c2f102b21bf41ec888d111e0cec1c392b6817326644f2864b1361027e9e780cb03f64b4c66d407f81960334014807f00fa027a05bc9c52766270204cc28f12ba095412082cd055a2abc153862b065e10cc29c86170d6a4b345a781cb228a08d2043c5070e161ebc1c5808681271704450402b89fa306c1c5802a810f19fc41240158a8600542b28127156a127c27284e30df2100430682c70919005639280870a86049c2a38559016e150c24f80b90132100457e86fd09ca04840a98139031e029c0a485c906a224b404989150e2e1b9c00a40b9800e127c29c8425084618d438786fd05ea131437192ab006a03142d68401038e0f7205bc543024e151c0438559070e0e2c0ba80b9000e127c04c840115fa503c30b837502960ce41bc8c611132055c12a8ab70116029c0508c6504fa245c70581b50ed6436405b88ec8173127c262814a8133138427186f9023e4542043c725000e150c09383750a86049c2a380870132054c24f86fd25561394200815902ae02e41cb8c3505a60aac27e40998a860e1c1c58151000e127c38786fd0296139435b8335098a318425c80a1054e0262043c543024e151c0438153093e1bf495584e502b202e40a58155098902e600384010e1e451c91193970b92169496a80b8818b1b9487a8604810f03142a181270a8e0e1c04341758a86151c0a840d795f635ac58f40878bb2271c505808702960bc41738378818b150c0938547018a035a0aac6fd09ca04e447340b98a0e02e4a3940d78a86055424f870f0dfa4aac272800702b2100457e86fd0cba176431d924705660e5c9119147272e035c2d283d90cee080455841558a86054e24f889d2022062c29592b7006a0ea4200888f0293451c8708396818b150c09381530a8e0e1c2ac837904aa001c30b865d093e176438782570c76491c21994a501ee052437e814b0dce1c0c38292d709ca1adc19a83f50432131463084b9014203120a9c547070e0546450836302971bf419d8afd255505264f4846b13f5049e3928126828f35548d48d44813f056c04f413f95ba2c0483a8a4e81330aac04c413b8276292452f8a4f206e294205ac0b51a2104f64f489b50c96267209dca7b151240dc53f41278bb2049c5208a19206e282a093c5d9024e04d632e80e50e29049e51e8a15206e281a072c6e70dde285a06cc9eb08d627f206bd39b018103163b78a548183276487f89b4817f0d4c5f140b9800e1c3c29c86230c6a108c2128d2305b6226464585ad0d9500566ab8e391f3e3e8c00a8fa08153001c8ec40999be6359a049c65d0cd2258a043c9eb14161b7c51a408382c206ca03ac7251a0901760278d1280af05843c94027a25241c200dc0e713bd00660b288c2802f100438d401387d621ca005c39105ad00265f88c76800f001c00581ff004d001e0048027000e0eac317862100262fcc8448017003249d498a813d189a0ddc6564019801233a400383ab17e611442148cdf004e18bc31085950b2e2fac00d84af02d62994668869b00ea006404c9414802f001c1d58009010d004e0048cdf0016009c003803d002e33a402b9315156a0bec0098c03009221640414057801233a40038cdf07e2009c01e8beb003612bc0b5805700ba2e7c2178cd902121a6c1c98c8101722da407788c712e229348dd8bb10976003c06c885f180901760048ce919be001c5f584af00ae05ac00d83f1004e00f49cf93cf21662f14023805d0d360e4c640801916d2086c596849d2375017601391cf0c4e188418a40178012002c01386b9002e2fac4f09314802f002402e8b9f000e024c217801719b1024e0048cdf000e12bc17080270d721b1456a895109ee32b4007885f09c901762ca859300ba1812041c3931925017600493cf178a011c66f8027180e2fac0b58007239e09541f8867b007a32b413b827b1902006446e8c568087114c3974027804e01bc039800b0a2a010a013c0091876031402e800b000e0eac28593c1231e12ec01380a901121024228800b0b2a164c004918f0cca33a409a8ce519b2001c049808312a60ed4234895e8153001c004866519d20fcc01e815d02fe06140bc8beb1926300c088821d10a9024e004809301063392049c0070b2602a44ab4083801602fa013c00900ba002c8c7866519d230ec0628007075616542cb8127004e10a42288ccb090205740c283dd1926334410e8810804f0174013800b0012463c3328ce9010602fc672402780120174005918f0cca33a42ca8593000e0fcc9e083ab0d72) (ReplayFast.packedGroup 6 0x76c3928a0083b7246c5018ff7123e2484a4781470a6224c421b89168047008c0ed41c58046071203dc02300f5002e011800a81ab008c06a425380462c22127c02310d5093601187e6848f008c4b041e180460782122c023114107be011889e83d7008c44c41978046206a08fc023112d0226011889280e7008c44440718046221a037c023215101b60119046806b008c01a405580460222029c11f023901460f78f96809f3f0c2ad8fbe804b4a9c4fb89fb0e4a1b4c4f64023804601bc036807100e6009441b882f20024f2a012c023105e20dc12f864300a22804012805300aa013c42183cd0dba3f5423588270a7607aa028c02300a209342394025804a008c41b824d109601bc036807100e64f449e54025804600945008051849a212c321824710a10096011805100de01b4038807304ae20dc9e585490489008e029824d00a201bc0368055004a008c027807100e6094c32186b11552093c0cb884b10a2210c41c88210bc20624628882e84a701bc036807100e621449e58253049e2082129c6e70cda21bc40c4245905e20e46b082451041014e12980531031094e12f825908ce02bc409806f00e201b403993cb21fe4204410405380de01c4036807304b24f2c12f863b08ce014c02782a70566094a12cc72504b1097e126884a84b309340368073091d074e0c481d2849f1bf412742578f6e20ba126c24d0e4601bc036807100e61f949e542538cba1a12127c2f121bd091e12388cd1b2a228a123c4f3130e1b34455405180a2203c12388070cba498c405424780aa014c12782471005093e02890b7101d093602a8053048f19bc8f4405180a21c8c40340519016190c401865b00a6013c02887e9054e0acc6a7405180e201cc12287f100de01b4029804f00a2211c47587eb07220e1c53b8d68848b0bc437b90de84871b8494a423f8d42033211ac23d0a3d08ce2268c0684570fd42d3421786224b020d6ca950359081e0b091f4840b0a0c30f8b4b1a390806199807883ff102c47441fd87be50520fdd21f006643920f7c55b1f3507b6767856f1d9107ae41a8ff7107107a62049228838b159c0e241df8c7a50a20eec0e701ea118a0edc00b0b11074e11c830f06c107461bb80df81be02fa0e6c5e116dd048e3a581bf0245072e3a784a2838f197c30e401181d6117400841c58ac6002a0e1c6d91585070609a910d218d02be3308d7e801715ec005407ba81e02ba003c00700f5030e00380c2837b001c63141bb800e34220dbc007061106d60038b748363001c66e41a5800e30f20c8c00714f1063e003891082eb001c2d74155800e113a0a9c00704cd054600383ce8297001c1824149800e1b020a3c00706e901e60038078827f001c84d413d800e40d209dc007206504d600393908253001c91c4127800e1f1208fc00702510436003831c81af001c31b40cd800e1b2a005c7250015031636780c4810f18ec36c865b12764ecc36694470bc2083402584fb021a1a02005c00b0a76033439380871441033639380d70199043607b88b481af035c9cd825a81af28f435489f8819b002c29d80cb95c22892062d15f276502b636786d9168d002e392800b27ca150c2b280ad00160eac065807f0d520312065ca411416216c50c40c593da216c4f740b985d64e8a05bc673295102d606c8a3e815f00b401984230fc102b637e92aa813f18540fb400b8e4e002a04cca41141613c450c409393da27d44c990171375021e511939b1449002e00580930a8615940038a3d025a281ca0880871429024e003800b0aca150c0438093001604b43928a41143250445054093800e002c2b28543026a021e1ba8d5880ff17ac50b400b80161c9403f8a3d131a1b9c7ff896280ff002c392892d001600569cd892a80170054005807f017202fc175835306ee0c940e489e713ae29d44cd407f8e4a002c00a8565147a25742a18845147e212450389e713861b9c323813328222a1450a849f0dfa139495583cb00fe23c404389d7073e43fc174881d24860c0c1a38a370e5e198c2e387390c01021e84080b5133501fe24f8a3f138602b40498139034a275c1cf853906be490c4fc841106ba50dc51b400b800e002c2a180150aca1564392807f0976127c37e837509ca4aac0ac8099010e061c2a189c71416215c4ed89eb016e02bc09982e9146a0c0c0e4944c810f001c24f80870a72108c69180cd2779026600383750dfa228417891d92102063437280c501320cec0f792c10b6e18947fd838b18ea22dc9d98ab302662d0203fc95d0a861c3c065810d01ae0bec05f82eb06a60e2c30b8325039201fc5a880870a5225f404f8127156e051a04fcafb159629d452f407f85d60d4c192809f00fd043606b8377017d035e52089c71432282c4ed813309e22f9c6b640cb92ba150c387835b153e22848408093030e14a45a8802b023e032c14792431fea0dfc1c3838b0f3e185c55b810c8197001c84082f10276032c37d86cb0dca026406b838b1bd1043608f810d024e1cd477982bf1991049e02593b3121504360868a4e823f22dc57d91b514bd035e09d80d7027e047c33f8d40823f22546a584af0e023882086ca510d46291a065c13b0196178457a8a5b0c962a1a065ca8915f6192c52f40c19162290205cc37105da098c191822922ee459495b86252339002e00a85650ab2)) (q (ReplayFast.packedGroup 6 0x19c0bb8035194e162c6248a6704aa03c41fa83f9194632d4039823118de032412e8b9281e316442c6801718be07d43bf87750b1631245338067013e1e1c3e8878517b600e40268c9b02ee012c02c873301c6094c65a85f5058205a204fc067002e317c2c8858d0b16046480c925f05f631241059214809b013455a8bda809b00d465383f11932005c62f80590b221634257804d0f5a1e8c3c2875b03ea07e4106828f053631bc5db80fd229a304490d93571725019e00b8c5f006a329c2c8858d190e083c0fa877f0efa2ad45ed80671936026e1f8804c80cf321c00b8c5f041e16442c681f50efe00d465387870fa2016c65a8ab517b62f8c3ba805d03f6312202ec5910b160bfc0eb405b8b1a162c380821d07f217da00bc32f190e00d465380590b1a162c00b8cb50e0208741fc879a809b163c2c584af0775005e1978c87066e0cd45bf85910b16005c0898337066a2dfc35a8067013601746378017044a0cbc6438035194e016402683eb013e328c07b805b19360e8490f874b1892406401d8bdb05fe46a204fc40b0f9230bc079805b19365034040c4431955019e02e8c6f002e08941978c87006a329c02c858f0b1a12ec26c8c9f009a0fac1e987b90f621e6481c82fb20322f6c01c85c5247e30bc651840b0f910176040815902ae01cc651809f09b2128464f806701d603c45db805d1725027e0408017065e321c19b833516fe16442c58259013e0332040c017065e321c19b833516fe16442c58081022703340c8809f8d4240646248bdb05fe027c0eb4081866e0cd45bf86b5024a0204033809b993e10041d24081866e2dfc0408ca301ea063c6174081844a102c3e48c2f01da039c5c98bb7053e4d5a033c035194e0fac0268017065e321c02c8b7f0b22162c02d8c9b02ea1d2c624901900762f6c39882ff160d016e01a8ca707d6013402c858f0b1a162c01e937300d61e5c3d387a307a60eec27884af069a2afc5ed4017844a0cbc6438337066a00d46538b7f00c205ac10a82190d6a04946248c6f037e05d41508c9b0136005c0338c9f0fbe27cc0f381730b52016c040860305ca0a740aa80d703c2443a04dc4d71961019e0a98197074d016e2c7858b00e608bc02a8ca3176e041c081845d185e2e4c2ad842f08f100d60bc803500b6317c1978c8702d6087426394031969016e01a8b7f041e082c108805b190e312465a86fd098e1344196840d0295016e1078211190e500465a403580b62f6c01c817900b216442c6803518be012c0fa873900ce30bc04d8113176e039c39783e50a21044e04d85910b1a00d462f81f50efe012c02d8bdb0072163c9ce8c1102261cb409cc08f04ed019e04d85910b1a00d462f81f50efe012c02d8bdb0072163c60a8c11022609f201ac035185e019c0af850a80cf00d4617832f190e016c5ed803900b2163c2c684bb09a2327c026806719360f9c1e987b10e5e038c0b3406782f210140338cb50b0a495a033c03902f2019c09c87b901c61e6402a81f7043e312209cc4d1193e013402c806707da480201ac0351936101404d81790a2100d60bc803500b62f6c01c809b027201349648c9e827304e402c9403214e0fcc65a413981ea03cc6518c6f0442093a04dc4cd196100d602d833517b6066c0d08c1119562e4c090939d0272026c93d84c706ce4adc843836b006a18d422683a882d72dfc107821d042a317c65a8c49066a0cdc11f4169872231ba0b3cb9702bf15e465540678b1e163425d84d1193e0fb41e94065841a0844637824d1969016e032805b190e2dfc107806680cb40645bf85910b1a019439c81f500cf317c19b807880cb016c17d8c8700b2379a02dcb7f040101662c8858d00ca0164617816702da05845ed8c8717f20cbc80c8c5f242616442c5805a80b301942c8858d0b160164653816b02ca05c45ed8bf9190e0cbc62f81f50efe1dd480c805b85f60c440b4405980b6016403285910b1e16340338bf902be058c5ed8c8704de317c0fa877f0eea09b4608811504fb1cb413dc095011e09e65db8277a4062e4a136c5910b164fa43e9826c84df019c5fc8163190e057c5ed8b7f04dd09c662f826f866201e2136c2fb02d3075c624406780b6016403285910b1e16341368bb700ce043c090811918222f6c04a81690e5a321c3bf832f02bb07d462f406780ce01940ae8b7f0b22163c2c692b124f6413c25d84c7193e06441e987b90f0a07d4137426d80ce01940ae8b7f0b1e163407d9265256249ec82784bb098e327c0c883d30f721e14136826f98be0cbc643901902d22f6a136c5910b1a07d2134cab500f21392133c00f01be0002131c57d0015098609884f90969097e12b8e3e838f105c0e341f183e21e14216404f809e3c52028c0511df9096637e819083b70d4c8b683390dfa4e8205cc6f722d9024e04989dc807f04cc01f401583b624b405c8015125102e60ed892d017224c43359263125502e612f89272486097c49382591226076c49685d90bf624ac49286cf0dce191405c891684bf076c85b892c84b3076c49690b7124e420448c90ff276e24c212bc5650af615fc2bb802283b71bdc48e8257124e246c3928a0103b6244c3248ff71242096439086710cf224a46be893084b31534378891e84af246c33a92a7123a3fdc490854d123e12fc49541dba10224643918929123a) (ReplayFast.packedGroup 6 0x5c5fc804900b216442c7872d00b61d7c22e814d193e12ec8ab403d800a326c00b8bf9007a013202dc5910b1e02ca026c01717f2044401c8005193601242c8858f0fae1d7c396808b1956501c5c9808d011e2edc2b88c108097001464d801717f200f625d84bd22ae327a006cca31c2213b4006401f8b1e163425e83d2801b069c0058caa800b163c2c5800d003e329c1f8809b07722f6c2148cab000a328c2178b93180e012c6174035801614f42938cb0800b003400f8ca7000a163c2c583f1077210a446c857b1955001600f8ca70b16163c00683f119560ee4214809b17b6005c5fc858d244a304408a8035007a327c0058004807b48f492c8066800b003400f8ca701362f6c2c7858b07e20ee42148cab006a30bc00b8bf9244a304408a803d009201642c888bb07fa00145db84891726302c04a810b033a1cb43958c6f0e921cc439e8f27056a128a01ac57d0a89007e006858f0b16016c651801f185e160c01a83b908521514655403580b6328c204801f185e060c0848055041200d45ed83f307ce013465a8c9f0efe03542f78775190e0174624401f80b6328c00f80618aea32aa00fc05b1946102400f8c87030a145200fccab0b1e162c00680631726018421483b907ce327c1f98cb500b6328c21d80ed006a2f6c00f801717f2044402c8b7f102a416c05e876b05f60bfc12a83af189206f45db8689164d0186076805b1946005c5fc803517b6044401e806107ce327c45d8bb7075e2c4a031c05b194610240954061803e005c5fc804900b22f2c1168c6e80b7163c2c5800d07de0ee4655842900b630bc2bc854480b7163c2c5800d07de0ee42178b93006a2f6c655803d0852005c5fc8111009201642c8858f279e2edc02d80c72432022c608872d03361dac3a481ae80b715dc9e04035801a2dfc2c7858b02fe00d465a83f3077210a40f48ca3085e2e4c0a080790052031c37e8bd4806b05fc01a81e9194500d602d8c9f0b16163c0068035077210a40bf842f1726489460893cf176e29b4a01405b82fe2dfc9178078806b10340bf85910b1601a403183ef07ce328c64f807318de00d4617804d02121dfc02a85ef0eea31240eb81d505f6095412e8587172500d62068059006a2edc07f805b0e721da40d98559110100d60bf807318de103400b8bf9006a091c4748c871832317a01ac5910b1a04145c9803518be0a5c0e581f2806b04145c9801717f201642e891f707c200cc25d8dc7051e0ef40a7400d8f5a1e943c28747001a0f9403483f107de0fcc1f38ca7194632d464f803518de01945ed805b01fe04145db8b9309460a3c14b8c5f23ee00cc6e3405b8b2216340bf88e902b900d600683f3196a0fbc65183f1194e32ac2ba92d8801b00d461787a50eba1eb43bd801717f20034071806100dd003604f8bdb007a1e8c0068ca7002e2fe4024805916fe01ac02d8c6f043208341388c8680b7005c5fc804900b21e8c01e806b04120034653809f17b605fc01a8c2f0f4a1d741278ca300b62edc07e913300df081c608405b801a329c04f8bdb02fe00d461787a90e821e943d8803d00b6327c0378103172608dc9e38c1080b7163c2c6805a813f1e94032c75d002e4cd45fc405b88ba0f42006c035185e1e8c3ad801717f213b40068bdb022212bc09b801f194632ac025c55b00162802006c58d002e2fe43d287b100ce327c01e87a3006a30bc0258c110eba1d1c3d687a10ef6012402c806500fa05f4643805b196a01840358215041e08646248c5f18de06fc6e3828f053e2edc434800d01a5019e25e84ea80c316442c5806101e603b46378b9303b21a0c12a81d5189101963d2804b244a3042025c75d002e2fe402c91f4806b1eb43c2803d009a012c0328ca7095e2f6c0bd9225006a3042032c7ad0f0a01343d487410f461e9401e801717f2012402c85910b1e019c651809f01c6041c07d810100d631bc5db8b9300ca08641099313011a317c6438c4904aa1cac10b811117b5027e0338ca303061eb43c2804d0f4a1ec401e858d00de327c2758cb1097615b4285406f8f461eb400b8bf9009201642c683ff05de082403580f718de2c141138c5f0d323122033c1830812160c28a404d8b1a0fc41f783f307ce329c6518cb5193e060c08481ff0bde317c6468c4880971e8c3ad87a5007a005c5fc80490b22163c0258bdb022203e4395804d1822019c5c9808d0ae22eda033c04b0f461d6c00b8bf917b603e42c7803d0f4a01242c881110e56116c0268c1100b2480c1468bb700ce060464382ff189209cc637821901d201aa033cb171962159c655404d97b6067c04a827880971e9401e801717f201242c8858f24ea043c08d872b04f6304201ac7a5002e2fe402485910b1e045413d872a803f06840cd8b9318223e1c655401780b200d4653801718be019c0bb8c99009a326c04f8bdb003e0824108820d196a31bc0378073020e03f40818ca3185e2edc5c9855b03420a6c45f401f813e2f6c01c804d1936019c00b8c5f009600d465380590b2216340fa87390f0a032411480f118de007c65183f50b4e1ccc5c980eb24062eda00fc4030216007a078c067019208a42c8858d002e317c0fa87390ed2027c5ed8039009a326c0258035194e016491f8ca308061f2400f8c2f020a20545c940c98b22163400b8c5f03ea1dfc3ba804d1936))) (q (q (ReplayFast.packedGroup 6 0x1564036800309ba2ad40348dcd1ba2377400c8d9f1bf2117425689f113fa1e048b040198336362422e89f11fe21ef2001c4bb038a15ac2b9856f00da03d42ac8cf30032000c0358ecc8033004c7348d971cfe06cc1c587691cf23a0c3a3822280070fd467980f5002615640378d9f1d7600641c583870006007c756406f81ea1564035406d802615640f68fdd1ba630940b780e7156a3a1c035c1cf244d01a600984bb09ba2ad46e68c2507d201ac0cd8e5d00d23622035c3e91d9a367c034c16f0a0200443e6401790ea005a013c0eb08ba0a943de89fd0ea2009c21c40678a9641f496d89fc80cb18ec23790650c22146202cc00127f1015631a862b084a108c51681eb0ee2129c066404d809a005402a800100b2003c06f405580aa016602683d480ab01345158055133a497402c4055809a28ac00a884d109e3fa4012925d2102074432c846f136a27644e2855d0ac20ba411e8b8516de0fe40d581a9060245ea026c7251482013402a837106e6271412d8a2300ce019403f4055809a1c9412b8a411ff6096c31a8a23220e4f4450b404d8e4a095c52089d921fe26d403589c504b60ba4511804d000a01b402a818725420394034406d800a096c511870f138a0ba41668241276e081451c92030dda0ab4a608068809b0de49db804c80d71c944ec8a4121fe26d46af804c80d3285c6a38a0880cf151c03f4065802a1c94520825b14464a74122898b1412061c8d9406383be27f2030cdd50ab6376202ac9c522fa267201bc055006d017633c906e80b74e8405f40598c7e26d46be89fa80af015c14c8d7080af37146c582ff1b65015669d8db9052a36fa026d0b71471012e00080148093003c00a402d85e62ae2005c4e910da20ea004c72714020e5439380c305ba002c1c580090d362a5c662802d278e303a005c04d00160e54024804a809b0b8c16e916b27de0e5402487270d1a06ec500400b80aa0e548eb800b009a280202ac05527420b5416e838b01b501561ca804900aa095c1244055872a4f1c0058a01072a4f1c026c04907161a6c6bd404b8716239a024c1c5018501060388126803702540b7801a807b0aec15e90a4807724f401d894b0cd2498c4e2403b927a1c943918195128e271449f8719294100de7b28f7f052e372201ac6e104c100b634981b08033039c041400382c2000a00bc013183e32bc5e3870f0c6618a4388838b197a0ab46418299134606244d54013a406005c0fe8019002e2ad47348d271d32303c01a82fb062e0c347508eb3002600dc0168d4c806f0a7c861402d84ba015a009c019002e303c01a830d1d660c5c75082fb1a4e307c55a8ea700263b3403c81b91cd2085474c80ed02c201240168ec900760fa41f78ec31d82133c8ab402d983e10242c08150802739a475382151a4e3a640768161009200dc01e8ec901fe44c414786010e721e44397834d07ca13ec06e9131005a02940518012807b06e410a83f5007707c4418828f21863ab201ac01712ce00d2009c049183e05442ac80131d864c7c1ee84bb04ea172439b80d707e211147604035802e29f406e401f84323aca00cc017156a00f41c6801f022a00d45998165070e4fdc00c88691a6e1d743b4803b03660e2c573403b8ab2003c6ba4035807600f41c68017070e4fdc020803b007a0e3400b8ba1003e0e2c5738d4d01a201e4357814902fe04549fb88690f561d9417d878f028600d414782a305860954694403580520c7c9494019807a0e2c01d803d071a005c5d0801f00924fdc0b1811510d21d8c3af90d90082023c0ce875d0456309c0258035006e1d943c78d4d15ce1f049a78019059610a4792867b0da9012e07f83170f7e4b04573825504d644349b980bb034a3c7c214848a8083085410c80350f7e353201ec017181e2ad498a82fb008200ec01e829f024501061c98c0e8077005c0ed803a807b3e445f48e7e8077005c01d8c0f20320e1c19c403ba62a005a01acedb033a34f200fcd17033a39ca00bcda5071a0662008c3e9002100364dd813313d900160028035001a098c6554005802e2fe400f8bdb022200d4653804b00821d7c2c78591002e2fe400f8bdb022200ec024872d000a326c006840312aa2e4c0468cab176e110c6354035806a01840064035801a00d45db80051936020466140358b1e164400b8bf9003e2f6c088803b009200d45c9808d0e5a1d7c99a4035800a326c00688c5005a00340028f5d1935007e00f817f03d2003200fc00d000a326c00b8bf9194e012c655844318e64dc464f803107d6007c93a87a7185e1d9c5758035182100ee0028c9b001a00e45ed803b189200dc5c9803d194e0414223858d107e100c00b8bf91eea0f2468d9175193e01b43a28cb5097a321c38088d0807b0414201817f07920152006c00519362dfc2c6800d194e101401e8039107e2f6c0bf80790df2144201eccb1001a329c01e8563195500f601e800d194e4f1c5ed850b001a329c651801717f212ec2648059193d00f6651801717f2304408a803d176e0254026403d982204e401e8c2f002e2fe408a80490b22163c396875f040d01662c7858d071100f60028c9b001a329c0c18405196215b428a400d801a30bc0028c9b002e2fe402480590b22163c01e8bdb19564a8c119927518222e4c0878037011e1cb43af804b0299013607580051936) (ReplayFast.packedGroup 6 0xd450f40138026015401780530bb6013c4da402f805e015c00f80030d5200e44ce803d1465015e02a80570bb600bc00186a912d1015e009805380061aa44ec402fa16e00bc3738a38806f400c00140358cfa0052009c0130006400c33492631445004e8408012805f3ffc00140139402004c125802f00ae014c06780030cd21aa485c89e8805f092c31d865d20e242ec46040138026007e9cd804c8027280400a90b70012000c354800100fe28e44ce82f1048a00bc8098013031627a401a801f040600dc4da4055938a013e3548002806728ec50c8243141500c60e98014805b280436986e9084228d401588b2802f00ac2db400b84821c3c0198031009e00b402e800b240620f402a82d100bd0036006801680bf2b0400b40098012005a02ec1c1002d0166061801680af2d7400b4053836a005a027d0c5002d011e2d980168083522400b403b827a005a01cd477002d00d609d8016806704d400b40318ce6005a017c66f002d00b632880168057193400b40118e46005a007c727002d002e34e8016800f1c8c0058725000e24c400792cb00b1003e00580071262005c39286f7001e00ac1b18a01009a4a9c3908011018a1d4a015c6f70e4a002c0038931001e4ed2008cd951361003e388800f0002025c020805280173fd437b867907160e1c02e90b112b6002c841805f1751002e37b948f0316037403e815b2389001e003838b276a001c1c587250722012c37b8039259601040084007800e42041c687252312002c287838d256e0e4c39292a3144e00040f2803b154a21fa005c007071a4ed2003c017005a0ae4392828f0dee001c0178721254e18b401c908105e20d9c1b7801307620e1c090901910764b0400591b910e2021403e80750c1a07640188195148a015c015400b90764a9c37b8725051e28040189249001646dc01982af255500c6027829900c236ba017c0070e4a01240174007800e4adc17b86f7076d001e37b881f051e001c95393db16b1001e38f8725000e0052017c3971ff6143c49c80a702420272016c0170e4a280431d9481000500763fb801c80431c9c0104017940e00b42398016805b005c2ac802d13860d4c05c8847156a2e3c00a88a5000d00b600b802d142a28f400186eb09de125436c916705fa1a8c25a8ff30c32184c0ee81ac805b00b4510948f0a6215340a389b32282270c00a8d59026639047258d8b07160a64717402d9fee000a00bc015140200bc4eb8a3d0e4a28fc4c289b3002e270c0318d5f142a28dc3319076802f275c51e8725147e26144d98b4d0d4620745108a15068a127c2a386fd002e00b412b811e805f28043928a3f06b61b6451e86e7153e270c0998a8505e242044cd8031051e4e8c8588a37030e42448d981a306fa02c40174031958a26ca004c009002900964ed8cbf133d008e4db93d1135100361e1813e800f099c7f44003800600341ea8003001a001c54f801500020092006c9ed13f627e4006872313f900360018719140227e4006800706b620b441486e7238644bc23390b70e2a448435689f70cd6176421489a50bc602dc16a919f0125003636c89ec800f000c4f6800700461c8c92e89f913f61b4c00689f70dd6357c4f789bb0002523c018402393fa27ec0018a010dce00344fc802313ee10844fa864d006a176459b8467225d00d637380030e3234c2011cd5f276e490ca3b89bb1326176432289f4801b000c38c86d3004634c2003c9c9134a001c87f89fc800f001c00a89ed0006280439189f90db227bc353812d001a02fc0078024800f27244d2823d000e26ec94581870a6227c425880148063000c500872313f227c424b8035105a20a44fd8031225e470c23a8477214e0d1c2f9869e800f1bdc3868353000e011a011c5d9248627da001c9ed002a000c0118067028e356400682571cc1019e00180230e4a27f44f78067139201ec87f89a526fe42dc4fb4067802a2a7c4fd86a31375008e39389f90a92151c4fe93d113dd000e00a89f10046000c39285568047008c4f785e90e4a27f2011c4970e4e27e400a86d90dfa1c944fe949d00c60034547825f096a13b41c6838704ae008c4fd8e3508ce1c045b7406380c61974931802080c700843738147144245a4503405f8142424a023d2a7022d00f66af924328fa271201cc6f711dd00c638c89fb1fee288a014c51b0029009e013851b143e36544f8402793aa36544e44021809a28f200fc251011207bc3724013802645041b740198aee142400c8a25028e4a8481d8a0b253a27ac4e389fd0b02290442988570ab216143938a3f016a018c84f8e571e5617cc2f8813125cd00662bb801513fa02b450584970a2e13b42c284b50a42061c0968c77026623fc1b889c6802f00c401481591751004e125916e8023064c08e811b144d000e2a3854b0022004c001818700cd004e51186a9144900462a38003030e019c4f84003800615bc2b9856b0a9607142a38559002636b47958f311d320fd40088e7309ba3c9422e802713e100460018573038a15bc795856b1e620fd40098dad01d6011c74c8017097615640b28011022a489c4c48f250a0a1d8c26d84d50f861d349b7801918ee3824010803927ca10a423f838b007a3bba00cc1291df61c041a08f351db604340db8144802300448f0805e80070714009856f0ae615ac2a585470976)) (q (ReplayFast.packedGroup 5 0xddc0c98b6b1d5a0ae44cf4005953e276c17d8853010e28ec6af89b7047a18ec0018005038d000600380131416001c0098001153e276c0058013000e00040048a3b012e051c50c8495005a2902004c0070026000454f89db0012002e0148a248013004c0038009146a1b5c0008d5f136e0d4c1758a01028e286450586a7025a2f8c5c7882b06ee072482185d9133e01140204009800e004c0008d5f136e1bec1a982eb012e28040f1899f001228943878147019a2864505849309de1b6463e812d0c722e3c1d581c9008a011a004c001153e001c00981e3133e00c44ed4001800e004c4e38a0b00020054009800714821c6436d8133007e12d41d586a50d5634c418185d90b3a072400b8a348003004c0038a0b000228ec00480030976271c4298857140218ec237865f193a52042ec821b248626dc15c82bd133e42044ed8d6905325284232846309ea13e41cd80428013001c0098a19002a004c0038a41138e1a8c5054001800e004c4e385bd001a276c1748033002a008c24f8011000600dc00486fd000e004c4e3800d13b61634000801b13d6449400589b68037001c009841f007614e421b89b68023000c0038013138e00344ed82e90046267c01286491b3a061c208804b0a7100360038013148228040038013138e005400680111431003600380130046006c840899f138e25d451a802b001a26dc3338015000209140c680090e1e02a437e849f04d249f450580e10bb21c64099803f003a0eaca5e40238b1a001c0098a2514821ba450580070026271c38c849705f900461e28a0a800f004401b8006803728046ca8002800f008c37b80070036009c423814700b6284c0249254804f2704a2789bc8037000c008804d130e2802003c003002201340038023140218ec237865f285a520464e85d9005e00d420b845f08c61474a5085610796006ca3f8026806b26fc50f8d5f135500be15c8065137e26548ca8a1c804700440268a010c76001c0018023005e00d464e85e113aa287c11a89b0806b00bc01180110006197c500846f009a001c01a803913aa4a2c0c385311426280c5024039802200de0018a011b2a013201ac1cd136100be17d804b24b9008e17d804b254d004e01b803927a200d401780130e26051c87f80231abe284c3698a16807300bc0098147006e4f444ff4037940200d487f8013005e051c17d850b094a0d4c004855d0abe119c07a81a7002a06a402c805101563e2201ac02f00260bec50080351396051c36c89cd0dde13bc24a84b513b23fcc3798b49224100d654f8012805f004c54f802f006e273a017c02f002a19f44d58985144500be85b80131abe) (q (ReplayFast.packedGroup 3 0x144e380070012197c42988570c76002c24a849b0932286494e89eb01b2077c20985d90be617c430e9243086a427c54289b701de024411d904480170004010801f141600144e38007001235244ed90810562267c4db80af05fa036494e80988013000435286eb14324a744f581df0dfe070c00a4007803e032a002c0010042013c0008021141600140a3800f0132286454f849513b6001c05f812d18f9001e37584950c76214c42b809705f61b3c1bb8015133e08e469884b510b61c1c95485d90be617c409783ab270e28d413285b8800b282c42982fb00020084512800f04ae021c51d8a9f1abe276c4db80050716) (ReplayFast.packedGroup 2 0x187250001000e000800f003e000400380090b1a28ec37d8003000a151c00c929d255627ac1e58076800b007c00289c7141600040108a190d460052004c003000e007c0008021001228ec06087d903be286494e89ea80130004010801f1416)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30942 : (runProg 6 (evenMask 217) (s30942,get4 s30942 0) p30942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h30 h46 h47 h62 h64 h78 h79 h91 h95 h96 h103 h106 h124 h128 h190
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R (R Z5014 u15 15) u79 79) u106 106),Z956,Z956⟩,⟨(R u68 Z1854 68),Z6214,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,(R Z7072 u30 30),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z170 68),Z4250,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,Z5288,Z1122,Z1122⟩,⟨Z2068,(R Z6478 u46 46),Z2068,Z2068⟩,⟨(R (R Z2880 u64 64) u184 184),(R Z7255 u30 30),(R (R Z2880 u64 64) u184 184),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z371 68),Z4694,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1311 u30 30) u154 154),(R (R Z5716 u103 103) u106 106),(R (R Z1311 u30 30) u154 154),(R (R Z1311 u30 30) u154 154)⟩,⟨Z2264,Z6736,Z2264,Z2264⟩,⟨Z3072,(R (R Z7444 u30 30) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z589 68),(R Z4890 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5954,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u128 Z2497 128),(R Z6891 u30 30),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3501,Z7661,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4068 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),(R Z6282 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z7107,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4514 u103 103) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,Z5398,Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R Z6542 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7316 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5754 u106 106),Z1336,Z1336⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),Z6772,(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,⟨(R Z3263 u95 95),Z7466,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z663,(R (R Z4921 u15 15) u79 79),Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z6016 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u178 178),Z6930,(R Z2582 u178 178),(R Z2582 u178 178)⟩,⟨Z3611,(R (R Z7735 u30 30) u95 95),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4103 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6342,Z1959,Z1959⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7134 u30 30) u47 47),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z264,(R Z4570 u106 106),Z264,Z264⟩,⟨Z1198,Z5552,Z1198,Z1198⟩,⟨(R (R Z2212 u47 47) u171 171),Z6602,(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨(R u121 Z2940 121),(R Z7373 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4792 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5782 u106 106),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6809 u95 95),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3375,(R Z7508 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4947 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z6078,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2634 u179 179),(R Z6982 u30 30),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3691,(R (R Z7787 u46 46) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4150 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1098 u30 30) u150 150),(R Z5197 u103 103),(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨(R Z2000 u167 167),Z6418,(R Z2000 u167 167),(R Z2000 u167 167)⟩,⟨(R u53 Z2810 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4647,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),Z5676,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,(R Z6678 u47 47),Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R Z7413 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4854 u78 78) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5829 u124 124),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z6846 u30 30),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3425,Z7576,Z3425,Z3425⟩⟩,⟨⟨Z905,(R (R Z4994 u15 15) u79 79),Z905,Z905⟩,⟨(R Z1816 u103 103),Z6140,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2671,(R Z7043 u30 30),Z2671,Z2671⟩,⟨Z3868,(R (R Z7837 u46 46) u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4039 u78 78) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z970,Z970⟩,⟨(R u68 Z1862 68),Z6234,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,(R Z7078 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R Z5311 u124 124),Z1126,Z1126⟩,⟨(R Z2078 u103 103),(R Z6494 u30 30),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2891,(R Z7283 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4706,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R (R Z5722 u103 103) u124 124),Z1322,Z1322⟩,⟨Z2275,Z6740,Z2275,Z2275⟩,⟨(R (R Z3077 u64 64) u188 188),(R Z7448 u30 30),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨Z609,(R (R Z4895 u78 78) u124 124),Z609,Z609⟩,⟨(R u96 Z1646 96),Z5970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2502,(R Z6897 u46 46),Z2502,Z2502⟩,⟨Z3545,(R Z7679 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4077 u15 15) u79 79) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5038 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6302,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z7112,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4534 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1177 u95 95),Z5404,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2131 u106 106),(R Z6550 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2926 57),(R Z7333 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R (R Z5758 u106 106) u124 124),Z1340,Z1340⟩,⟨Z2328,Z6777,Z2328,Z2328⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),Z7474,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨Z771,(R (R Z4928 u15 15) u79 79),Z771,Z771⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨Z2599,Z6939,Z2599,Z2599⟩,⟨Z3635,(R Z7743 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4107 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5145 u103 103) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R Z6361 u30 30),Z1965,Z1965⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7141 u46 46) u95 95),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z277,(R Z4586 u106 106),Z277,Z277⟩,⟨(R Z1207 u32 32),Z5580,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,(R Z6618 u47 47),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z7384 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R (R Z4796 u78 78) u124 124),Z493,Z493⟩,⟨Z1410,Z5795,Z1410,Z1410⟩,⟨Z2430,Z6823,Z2430,Z2430⟩,⟨Z3384,Z7520,Z3384,Z3384⟩⟩,⟨⟨Z864,(R (R (R Z4968 u15 15) u79 79) u103 103),Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z6090 u47 47),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2645,(R (R Z7006 u47 47) u95 95),Z2645,Z2645⟩,⟨Z3726,Z7801,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4186,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨Z2032,(R Z6434 u46 46),Z2032,Z2032⟩,⟨(R u53 Z2820 53),(R Z7184 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4670,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5690 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,(R Z6694 u46 46),Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z7426,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4861 u78 78) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u95 95),Z5839,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2485,(R Z6854 u95 95),Z2485,Z2485⟩,⟨Z3469,Z7637,Z3469,Z3469⟩⟩,⟨⟨Z914,(R (R (R Z4999 u15 15) u79 79) u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),Z6150,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z7056,Z2678,Z2678⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4050 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z5023 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z6253 u30 30),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7084,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4478,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1130,Z5359,Z1130,Z1130⟩,⟨Z2082,Z6514,Z2082,Z2082⟩,⟨(R u128 Z2899 128),(R Z7298 u95 95),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4726 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5735 u103 103) u124 124),Z1328,Z1328⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6745 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7455 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4905 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5986,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6906,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3581,(R (R Z7693 u30 30) u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R Z5043 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1945 u46 46) u166 166),(R Z6310 u30 30),(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨(R u117 Z2748 117),(R Z7118 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z242,(R Z4540 u103 103),Z242,Z242⟩,⟨(R Z1181 u95 95),(R Z5409 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2157 u46 46) u170 170),(R (R Z6557 u30 30) u47 47),(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R u121 Z2931 121),Z7348,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z456,(R (R Z4773 u78 78) u103 103),Z456,Z456⟩,⟨(R u91 Z1376 91),(R Z5769 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2342,(R Z6784 u95 95),Z2342,Z2342⟩,⟨Z3351,(R Z7479 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4932 u15 15) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1724,Z6050,Z1724,Z1724⟩,⟨Z2606,Z6952,Z2606,Z2606⟩,⟨Z3642,(R (R Z7755 u30 30) u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z5164,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6377,Z1971,Z1971⟩,⟨(R u117 Z2783 117),Z7146,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z291,(R Z4609 u124 124),Z291,Z291⟩,⟨(R u96 Z1213 96),(R Z5662 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,(R Z6638 u46 46),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7393 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4839 u78 78) u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1420 u32 32),Z5803,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2450 u79 79),(R Z6829 u30 30),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3390,Z7540,Z3390,Z3390⟩⟩,⟨⟨Z882,(R (R Z4972 u15 15) u79 79),Z882,Z882⟩,⟨Z1788,Z6110,Z1788,Z1788⟩,⟨Z2649,Z7020,Z2649,Z2649⟩,⟨Z3732,(R Z7808 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4227,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R (R Z5265 u103 103) u124 124),Z1113,Z1113⟩,⟨Z2044,(R Z6454 u30 30),Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z7197,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4678,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5698,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2245,Z6718,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z7431 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z5847 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2489,(R Z6871 u47 47),Z2489,Z2489⟩,⟨Z3475,(R Z7644 u30 30),Z3475,Z3475⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5004 u15 15) u79 79) u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1833 4),Z6174,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z7060,Z2683,Z2683⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4056 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R Z5028 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1887 53),Z6270,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2731 53),(R Z7091 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4498,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5376 u106 106),Z1137,Z1137⟩,⟨(R u57 Z2091 57),(R (R Z6533 u30 30) u95 95),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2904,(R Z7303 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1332,(R Z5746 u103 103),Z1332,Z1332⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z6767,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z7461,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4916 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6919,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R Z7723 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4092 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1950 u46 46) u166 166),Z6330,(R (R Z1950 u46 46) u166 166),(R (R Z1950 u46 46) u166 166)⟩,⟨(R u53 Z2754 53),(R (R Z7128 u30 30) u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,(R Z4561 u106 106),Z250,Z250⟩,⟨Z1186,(R Z5535 u103 103),Z1186,Z1186⟩,⟨(R (R Z2162 u46 46) u170 170),(R Z6570 u95 95),(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u121 Z2936 121),(R Z7357 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z464,(R (R Z4781 u78 78) u124 124),Z464,Z464⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5775 u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2347,Z6791,Z2347,Z2347⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4938 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z6062 u30 30),Z1735,Z1735⟩,⟨Z2610,(R Z6968 u47 47),Z2610,Z2610⟩,⟨Z3649,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4120 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1079,Z5182,Z1079,Z1079⟩,⟨Z1975,(R Z6390 u47 47),Z1975,Z1975⟩,⟨Z2806,(R Z7160 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R Z306 u15 15),Z4619,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1221,(R Z5667 u106 106),Z1221,Z1221⟩,⟨Z2230,(R Z6658 u46 46),Z2230,Z2230⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7401 u30 30),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5810,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2454,(R Z6842 u30 30),Z2454,Z2454⟩,⟨Z3418,(R Z7562 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z890,(R (R (R Z4976 u15 15) u79 79) u124 124),Z890,Z890⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨Z2666,(R Z7028 u47 47),Z2666,Z2666⟩,⟨Z3800,(R Z7824 u47 47),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4238,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5274 u106 106) u124 124),Z1118,Z1118⟩,⟨Z2052,Z6466,Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R Z7234 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4683 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5704,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6725,Z2255,Z2255⟩,⟨(R u121 Z3039 121),Z7439,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4883 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5856,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,⟨Z3493,(R (R Z7648 u30 30) u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5008 u15 15) u79 79) u103 103),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1838 4),(R Z6193 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,(R Z7064 u46 46),Z2692,Z2692⟩,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4032 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),(R Z6218 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,(R Z7073 u95 95),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z171 68),(R Z4274 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z5289 u124 124),Z1123,Z1123⟩,⟨Z2070,(R Z6480 u46 46),Z2070,Z2070⟩,⟨(R (R Z2881 u64 64) u184 184),(R (R Z7261 u46 46) u95 95),(R (R Z2881 u64 64) u184 184),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z372 68),Z4696,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1313 u30 30) u154 154),(R Z5718 u103 103),(R (R Z1313 u30 30) u154 154),(R (R Z1313 u30 30) u154 154)⟩,⟨Z2266,Z6737,Z2266,Z2266⟩,⟨(R (R Z3073 u64 64) u188 188),(R Z7445 u30 30),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4891 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2498,(R Z6892 u95 95),Z2498,Z2498⟩,⟨Z3503,Z7673,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4073 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6286,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z7108 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4520 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨(R u121 Z2125 121),(R Z6545 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z7322 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R Z5755 u106 106),Z1337,Z1337⟩,⟨Z2322,Z6773,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7468,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4923 u15 15) u79 79),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z6018 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u178 178),Z6933,(R Z2585 u178 178),(R Z2585 u178 178)⟩,⟨Z3613,(R (R Z7736 u30 30) u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4104 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5076,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z7135 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,(R Z4574 u106 106),Z270,Z270⟩,⟨(R Z1203 u32 32),Z5567,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z6606,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z7379 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4793 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5783 u106 106) u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6819 u30 30),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3376,(R Z7509 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4948 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z6082,Z1761,Z1761⟩,⟨(R Z2635 u179 179),Z6985,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z3692,(R (R Z7788 u47 47) u95 95),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4170,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1100 u30 30) u150 150),(R Z5198 u106 106),(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨(R (R Z2001 u47 47) u167 167),Z6422,(R (R Z2001 u47 47) u167 167),(R (R Z2001 u47 47) u167 167)⟩,⟨(R u53 Z2817 53),(R Z7168 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u96 Z1228 96),(R Z5677 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,⟨(R u121 Z2981 121),Z7423,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4855 u78 78) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,Z5831,Z1479,Z1479⟩,⟨Z2481,(R Z6850 u95 95),Z2481,Z2481⟩,⟨Z3427,Z7586,Z3427,Z3427⟩⟩,⟨⟨Z908,(R (R Z4995 u15 15) u79 79),Z908,Z908⟩,⟨(R Z1817 u103 103),Z6142,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2674,Z7048,Z2674,Z2674⟩,⟨(R (R (R Z3975 u15 15) u78 78) u79 79),(R Z7838 u46 46),(R (R (R Z3975 u15 15) u78 78) u79 79),(R (R (R Z3975 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4040 u78 78) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6238,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),(R Z7079 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z175,(R Z4410 u124 124),Z175,Z175⟩,⟨Z1127,Z5333,Z1127,Z1127⟩,⟨(R Z2079 u103 103),Z6502,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2893 128),Z7295,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4707,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R Z5724 u103 103),Z1325,Z1325⟩,⟨(R (R Z2289 u106 106) u124 124),Z6742,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3078 u64 64) u188 188),(R (R Z7449 u30 30) u46 46),(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨Z644,(R (R Z4898 u78 78) u124 124),Z644,Z644⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5974,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6898 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R (R Z7688 u30 30) u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z6304,Z1928,Z1928⟩,⟨(R u117 Z2744 117),Z7113,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R Z4536 u103 103),Z225,Z225⟩,⟨Z1178,(R Z5405 u124 124),Z1178,Z1178⟩,⟨Z2138,(R (R Z6553 u30 30) u46 46),Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z7338,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),Z436,Z436⟩,⟨(R u91 Z1369 91),(R Z5761 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2330,Z6781,Z2330,Z2330⟩,⟨Z3317,(R Z7475 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z773,(R (R Z4929 u15 15) u79 79),Z773,Z773⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2600,Z6940,Z2600,Z2600⟩,⟨Z3637,(R (R Z7744 u30 30) u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4108 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5150 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6362 u30 30),Z1966,Z1966⟩,⟨(R u53 Z2763 53),(R (R Z7142 u47 47) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4600,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5585 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2221,Z6622,Z2221,Z2221⟩,⟨(R u121 Z2945 121),Z7386,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4798 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5797,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2433,Z6824,Z2433,Z2433⟩,⟨Z3385,(R Z7526 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z869,(R (R (R Z4969 u15 15) u79 79) u106 106),Z869,Z869⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨Z2646,Z7009,Z2646,Z2646⟩,⟨Z3727,Z7803,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4206,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1107,(R Z5224 u103 103),Z1107,Z1107⟩,⟨Z2033,Z6442,Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z7191,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4674,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5693,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2241,(R Z6702 u47 47),Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z7428,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4862 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u95 95),Z5842,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u128 Z2486 128),(R Z6859 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,(R Z7639 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z915,(R (R Z5001 u15 15) u79 79),Z915,Z915⟩,⟨(R u4 Z1827 4),(R Z6154 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z7057,Z2679,Z2679⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4052 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5024 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z6254 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R Z7085 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4486,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1132,(R Z5360 u124 124),Z1132,Z1132⟩,⟨Z2083,(R Z6518 u46 46),Z2083,Z2083⟩,⟨(R u128 Z2900 128),Z7300,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5738 u103 103),Z1329,Z1329⟩,⟨(R Z2293 u124 124),Z6746,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3211,(R (R Z7457 u46 46) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4910 u15 15) u79 79) u103 103),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5989 u30 30),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6907 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3582,(R Z7695 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1018,Z1018⟩,⟨(R Z1947 u166 166),Z6318,(R Z1947 u166 166),(R Z1947 u166 166)⟩,⟨(R u117 Z2750 117),Z7123,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z243,(R (R Z4542 u103 103) u124 124),Z243,Z243⟩,⟨Z1182,Z5411,Z1182,Z1182⟩,⟨(R (R Z2158 u46 46) u170 170),(R (R Z6558 u30 30) u47 47),(R (R Z2158 u46 46) u170 170),(R (R Z2158 u46 46) u170 170)⟩,⟨(R u121 Z2932 121),(R Z7349 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,(R (R Z4774 u78 78) u106 106),Z459,Z459⟩,⟨(R u91 Z1377 91),(R Z5770 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2344,Z6787,Z2344,Z2344⟩,⟨Z3352,(R (R Z7483 u46 46) u47 47),Z3352,Z3352⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4933 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨Z2607,(R Z6956 u47 47),Z2607,Z2607⟩,⟨Z3644,(R (R Z7756 u30 30) u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4117 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z5171,Z1070,Z1070⟩,⟨Z1972,Z6378,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z7154 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4610 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R Z5663 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2225,(R Z6642 u47 47),Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z7398,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4843 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5804 u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6835 u46 46),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3412,(R Z7542 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z885,(R (R Z4973 u15 15) u79 79),Z885,Z885⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨Z2660,(R Z7023 u46 46),Z2660,Z2660⟩,⟨Z3756,Z7810,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4230,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R Z5268 u106 106),Z1114,Z1114⟩,⟨Z2046,(R Z6456 u30 30),Z2046,Z2046⟩,⟨(R u117 Z2836 117),(R Z7198 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4679,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5699 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨(R u121 Z3036 121),Z7432,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4867 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1528 96),Z5849,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2490 128),(R Z6874 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3488,(R Z7645 u30 30),Z3488,Z3488⟩⟩,⟨⟨Z940,(R (R (R Z5005 u15 15) u79 79) u103 103),Z940,Z940⟩,⟨(R u4 Z1834 4),Z6178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z7061,Z2684,Z2684⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4058 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5029 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6274,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),Z7095,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4499,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R (R Z5379 u106 106) u124 124),Z1146,Z1146⟩,⟨(R u57 Z2093 57),(R Z6537 u30 30),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2905 128),Z7305,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1333,(R (R Z5747 u103 103) u124 124),Z1333,Z1333⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z6768,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),Z7462,(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z653,(R (R Z4917 u15 15) u79 79),Z653,Z653⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z6922 u30 30),Z2560,Z2560⟩,⟨Z3587,(R Z7724 u47 47),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4098 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1952,(R Z6334 u46 46),Z1952,Z1952⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7131 u30 30),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z251,(R Z4562 u106 106),Z251,Z251⟩,⟨Z1189,(R Z5537 u103 103),Z1189,Z1189⟩,⟨Z2189,(R Z6577 u95 95),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z7358 u30 30) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z466,(R Z4783 u78 78),Z466,Z466⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5776 u106 106) u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2376,(R Z6796 u30 30),Z2376,Z2376⟩,⟨Z3359,Z7501,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4941 u15 15) u79 79) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z6070,Z1736,Z1736⟩,⟨Z2611,(R Z6972 u30 30),Z2611,Z2611⟩,⟨Z3651,(R (R Z7764 u30 30) u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4122,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨Z1976,Z6394,Z1976,Z1976⟩,⟨(R u53 Z2807 53),Z7161,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4638 u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),(R (R Z5669 u106 106) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2232,(R Z6662 u47 47),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7407 u46 46),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4850 u78 78) u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R Z5811 u124 124),Z1447,Z1447⟩,⟨Z2472,(R Z6843 u30 30),Z2472,Z2472⟩,⟨Z3420,Z7567,Z3420,Z3420⟩⟩,⟨⟨Z899,(R (R Z4978 u15 15) u79 79),Z899,Z899⟩,⟨(R Z1813 u103 103),(R Z6129 u30 30),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,(R (R Z7031 u46 46) u47 47),Z2667,Z2667⟩,⟨Z3823,(R (R Z7827 u46 46) u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4241 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R Z5276 u106 106),Z1119,Z1119⟩,⟨Z2053,Z6469,Z2053,Z2053⟩,⟨Z2859,(R Z7244 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),Z4689,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5706 u124 124),Z1288,Z1288⟩,⟨Z2256,(R Z6727 u46 46),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7440 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4884 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R Z5861 u124 124),Z1568,Z1568⟩,⟨(R u128 Z2494 128),Z6887,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3495,(R (R Z7649 u30 30) u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R (R Z5009 u15 15) u79 79) u103 103) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1848 68),Z6202,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z7066,Z2693,Z2693⟩,(R Z4021 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4035 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),(R Z6222 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2713 u124 124),Z7076,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z4294,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,Z5293,Z1124,Z1124⟩,⟨Z2072,Z6486,Z2072,Z2072⟩,⟨(R (R Z2883 u64 64) u184 184),Z7265,(R (R Z2883 u64 64) u184 184),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4698 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5719 u103 103),Z1316,Z1316⟩,⟨Z2267,(R Z6738 u30 30),Z2267,Z2267⟩,⟨(R (R Z3074 u64 64) u188 188),(R Z7446 u30 30),(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4893 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1644 96),Z5962,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2499 128),Z6893,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3505,(R Z7674 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4074 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6294,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z7109 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4526 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,Z5402,Z1174,Z1174⟩,⟨(R u121 Z2126 121),(R Z6546 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),(R Z7323 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4745 u15 15) u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5756 u106 106),Z1338,Z1338⟩,⟨Z2323,Z6774,Z2323,Z2323⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7470 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z4926 u15 15) u79 79) u103 103),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2597,Z6934,Z2597,Z2597⟩,⟨Z3632,(R (R (R Z7737 u30 30) u46 46) u95 95),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4105 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5081,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z6354,Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R Z7137 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4578 u106 106) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1205,Z5568,Z1205,Z1205⟩,⟨Z2217,Z6610,Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z7381,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4794 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1394,(R Z5785 u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6820 u95 95),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3380,Z7510,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z6086 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2637 u179 179),(R Z6989 u47 47),(R Z2637 u179 179),(R Z2637 u179 179)⟩,⟨Z3696,Z7797,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4175,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1101 u30 30) u150 150),Z5200,(R (R Z1101 u30 30) u150 150),(R (R Z1101 u30 30) u150 150)⟩,⟨(R (R Z2002 u47 47) u167 167),Z6426,(R (R Z2002 u47 47) u167 167),(R (R Z2002 u47 47) u167 167)⟩,⟨(R u53 Z2818 53),(R Z7170 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4659,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,Z5679,Z1231,Z1231⟩,⟨Z2238,(R (R Z6690 u46 46) u47 47),Z2238,Z2238⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7424 u30 30),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,Z5834,Z1481,Z1481⟩,⟨(R u128 Z2483 128),(R (R Z6852 u46 46) u95 95),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3428,(R (R Z7602 u47 47) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z911,(R (R Z4997 u15 15) u79 79),Z911,Z911⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨Z2675,(R Z7049 u46 46),Z2675,Z2675⟩,⟨(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R Z7843 u46 46) u47 47),(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5021 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z6246,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2717 u124 124),Z7080,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z4418,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R Z5352 u103 103),Z1128,Z1128⟩,⟨(R Z2080 u103 103),Z6506,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z2894 128),Z7296,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z384,Z4718,Z384,Z384⟩,⟨Z1326,(R (R Z5729 u103 103) u124 124),Z1326,Z1326⟩,⟨(R Z2290 u106 106),Z6743,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7450 u30 30) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z645,(R Z4900 u78 78),Z645,Z645⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5978,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6902,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,(R Z7691 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5041 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R Z7114 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4538 u103 103),Z228,Z228⟩,⟨(R Z1179 u95 95),Z5407,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2140,(R (R Z6554 u30 30) u46 46),Z2140,Z2140⟩,⟨(R (R (R u57 Z2929 57) u61 61) u185 185),(R Z7339 u46 46),(R (R (R u57 Z2929 57) u61 61) u185 185),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩,⟨⟨Z440,(R (R (R Z4750 u15 15) u78 78) u79 79),Z440,Z440⟩,⟨(R u91 Z1370 91),(R (R Z5765 u106 106) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨Z3319,(R Z7476 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4930 u15 15) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1720,Z6042,Z1720,Z1720⟩,⟨Z2601,(R Z6942 u46 46),Z2601,Z2601⟩,⟨Z3639,(R (R Z7750 u30 30) u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,Z6370,Z1968,Z1968⟩,⟨(R u117 Z2780 117),(R Z7143 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4604,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R Z5654 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,Z6630,Z2222,Z2222⟩,⟨Z2946,(R Z7388 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),(R Z4819 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1418 u27 27),Z5798,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2439,(R Z6825 u46 46),Z2439,Z2439⟩,⟨Z3386,(R (R Z7527 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨Z873,(R (R Z4970 u15 15) u79 79),Z873,Z873⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨Z2647,Z7017,Z2647,Z2647⟩,⟨Z3729,(R Z7804 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4210 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R Z5263 u103 103),Z1108,Z1108⟩,⟨Z2035,Z6450,Z2035,Z2035⟩,⟨(R u53 Z2822 53),(R Z7192 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4676,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7429,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4863 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z5843,Z1498,Z1498⟩,⟨Z2487,(R Z6865 u46 46),Z2487,Z2487⟩,⟨Z3471,(R Z7640 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z916,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),Z916,Z916⟩,⟨(R u4 Z1828 4),(R Z6158 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R Z7058 u30 30),Z2680,Z2680⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4053 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R Z5025 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6262,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R Z7086 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4490,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z5366 u103 103),Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R Z6522 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2902 128),Z7301,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R (R Z5740 u103 103) u124 124),Z1330,Z1330⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6754 u30 30),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R Z7458 u47 47) u95 95),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4913 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5990 u30 30),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3583,Z7706,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5046 u15 15) u79 79),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u166 166),Z6322,(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨(R u117 Z2751 117),(R Z7124 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,(R Z4550 u103 103),Z248,Z248⟩,⟨Z1183,(R Z5412 u124 124),Z1183,Z1183⟩,⟨(R (R Z2159 u46 46) u170 170),(R Z6561 u30 30),(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨(R u121 Z2933 121),(R (R Z7353 u30 30) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z461,(R Z4777 u78 78),Z461,Z461⟩,⟨(R u91 Z1381 91),(R Z5773 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z6788,Z2345,Z2345⟩,⟨Z3353,(R Z7484 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4934 u15 15) u79 79) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨Z2608,(R Z6961 u30 30),Z2608,Z2608⟩,⟨Z3645,(R (R Z7759 u30 30) u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4118 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z5173,Z1076,Z1076⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z7158,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4612 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R Z5665 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2226,Z6646,Z2226,Z2226⟩,⟨(R u57 Z2950 57),Z7399,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z523,(R Z4844 u78 78),Z523,Z523⟩,⟨(R u91 Z1423 91),Z5807,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6836 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3413,(R Z7553 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z887,(R (R Z4974 u15 15) u79 79),Z887,Z887⟩,⟨Z1790,Z6118,Z1790,Z1790⟩,⟨Z2661,(R Z7024 u47 47),Z2661,Z2661⟩,⟨Z3795,(R Z7820 u47 47),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4234,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R Z5270 u106 106),Z1115,Z1115⟩,⟨Z2047,Z6461,Z2047,Z2047⟩,⟨(R u117 Z2843 117),(R Z7228 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4680,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5701,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2253,(R Z6721 u30 30),Z2253,Z2253⟩,⟨(R u121 Z3037 121),(R Z7434 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4869 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1531,Z5853,Z1531,Z1531⟩,⟨Z2491,(R (R Z6878 u46 46) u47 47),Z2491,Z2491⟩,⟨Z3489,(R Z7646 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5006 u15 15) u79 79) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z7062,Z2689,Z2689⟩,(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4060 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5030 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),(R Z6278 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u53 Z2736 53) u61 61) u181 181),(R Z7097 u30 30),(R (R (R u53 Z2736 53) u61 61) u181 181),(R (R (R u53 Z2736 53) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4502 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R Z5381 u106 106),Z1156,Z1156⟩,⟨(R u57 Z2095 57),(R Z6538 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z7309,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R Z5749 u103 103),Z1334,Z1334⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6769 u30 30),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u128 Z3243 128),Z7463,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z654,(R (R (R Z4918 u15 15) u79 79) u124 124),Z654,Z654⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6923 u95 95),Z2576,Z2576⟩,⟨Z3606,(R Z7728 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4100 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R Z6336 u46 46),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z7132 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z254,(R Z4563 u106 106),Z254,Z254⟩,⟨Z1192,(R Z5544 u106 106),Z1192,Z1192⟩,⟨Z2198,(R (R Z6588 u46 46) u95 95),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z7360 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z469,(R (R Z4788 u78 78) u103 103),Z469,Z469⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5779 u106 106),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6802 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3372,(R Z7502 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4943 u15 15) u79 79),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1738,Z6074,Z1738,Z1738⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,⟨Z3689,(R (R Z7783 u46 46) u95 95),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4142,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z7163 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4645,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z5671 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2233,Z6666,Z2233,Z2233⟩,⟨(R u57 Z2954 57),(R Z7408 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,(R (R Z4852 u78 78) u103 103),Z546,Z546⟩,⟨Z1461,Z5813,Z1461,Z1461⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R Z6844 u30 30) u46 46),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3422,(R Z7568 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z901,(R (R (R Z4991 u15 15) u79 79) u103 103),Z901,Z901⟩,⟨(R Z1814 u103 103),(R Z6130 u30 30),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,Z7038,Z2668,Z2668⟩,⟨Z3854,(R Z7833 u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4242 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R Z5282 u124 124),Z1120,Z1120⟩,⟨Z2055,Z6470,Z2055,Z2055⟩,⟨Z2865,(R Z7252 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z366 68),Z4690,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1291,(R (R Z5708 u103 103) u106 106),Z1291,Z1291⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7441 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4885 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5867 u124 124),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2495,Z6888,Z2495,Z2495⟩,⟨Z3498,(R Z7650 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),Z6206,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,Z7070,Z2696,Z2696⟩,(R Z4024 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4036 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R (R (R Z5017 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨(R u68 Z1860 68),Z6226,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2714 u124 124),Z7077,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4302 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,Z5306,Z1125,Z1125⟩,⟨(R Z2077 u103 103),(R Z6493 u30 30),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2890 128),(R Z7279 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4705,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,(R Z5720 u103 103),Z1320,Z1320⟩,⟨Z2268,(R Z6739 u95 95),Z2268,Z2268⟩,⟨(R (R Z3075 u64 64) u188 188),(R Z7447 u30 30),(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨Z599,(R Z4894 u78 78),Z599,Z599⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5966,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2500 128),Z6894,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3506,(R Z7678 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4076 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z5037 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u103 103),Z6298,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),Z7110,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4530 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1176 u95 95),Z5403,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2128 121),(R Z6549 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z7328 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5757 u106 106),Z1339,Z1339⟩,⟨Z2325,(R Z6775 u46 46),Z2325,Z2325⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7472,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z758,(R (R (R Z4927 u15 15) u79 79) u106 106),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R Z6936 u30 30),Z2598,Z2598⟩,⟨Z3633,(R Z7742 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4106 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z5087,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6358,Z1963,Z1963⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7139 u95 95),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4579 u106 106) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1206 u32 32),(R Z5578 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2219,(R Z6614 u46 46),Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z7383,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4795 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1409,(R (R Z5787 u106 106) u124 124),Z1409,Z1409⟩,⟨Z2428,Z6821,Z2428,Z2428⟩,⟨Z3382,(R Z7518 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z859,(R (R Z4951 u15 15) u79 79),Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z6088 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2639 u179 179),(R (R Z6997 u30 30) u46 46),(R Z2639 u179 179),(R Z2639 u179 179)⟩,⟨Z3725,Z7798,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4178 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5201,Z1103,Z1103⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z7178 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4662 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5684 u124 124),Z1235,Z1235⟩,⟨Z2239,(R (R Z6692 u46 46) u47 47),Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z7425 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4859 u78 78) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),Z5838,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2484,(R (R Z6853 u47 47) u95 95),Z2484,Z2484⟩,⟨Z3430,(R Z7633 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z913,(R (R Z4998 u15 15) u79 79),Z913,Z913⟩,⟨(R u4 Z1822 4),Z6149,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z7053,Z2677,Z2677⟩,⟨(R Z3978 u78 78),(R Z7844 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4048 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5022 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,Z6250,Z1865,Z1865⟩,⟨(R Z2718 u124 124),Z7083,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4474 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,Z5356,Z1129,Z1129⟩,⟨(R Z2081 u103 103),Z6510,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2896 128),(R Z7297 u30 30),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z387,Z4719,Z387,Z387⟩,⟨Z1327,(R Z5731 u103 103),Z1327,Z1327⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6744 u46 46),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7451 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4902 u78 78) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z5982,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6903,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3550,(R Z7692 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z5042 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z6309 u30 30),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z7115 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z237,(R Z4539 u103 103),Z237,Z237⟩,⟨(R Z1180 u95 95),Z5408,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2151,(R (R Z6556 u30 30) u46 46),Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z7343 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,(R Z4764 u78 78),Z453,Z453⟩,⟨(R u91 Z1375 91),(R Z5768 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2336,(R Z6783 u30 30),Z2336,Z2336⟩,⟨Z3327,Z7477,Z3327,Z3327⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4931 u15 15) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨Z2602,(R Z6943 u47 47),Z2602,Z2602⟩,⟨Z3641,(R Z7754 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5156 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z6374,Z1970,Z1970⟩,⟨(R u117 Z2782 117),Z7145,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z281,Z4608,Z281,Z281⟩,⟨Z1212,(R (R Z5660 u103 103) u124 124),Z1212,Z1212⟩,⟨Z2223,Z6634,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7392 u46 46) u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4838 u78 78) u103 103),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5802,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6826 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3388,(R Z7529 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z879,(R (R Z4971 u15 15) u79 79),Z879,Z879⟩,⟨Z1787,Z6106,Z1787,Z1787⟩,⟨Z2648,(R Z7018 u46 46),Z2648,Z2648⟩,⟨Z3730,Z7806,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4225,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R Z5264 u103 103),Z1110,Z1110⟩,⟨Z2038,(R Z6453 u30 30),Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z7195,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4677,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5695 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R Z7430 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4864 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1499 u95 95),Z5846,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u128 Z2488 128),(R Z6870 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3472,Z7641,Z3472,Z3472⟩⟩,⟨⟨Z917,(R (R (R Z5003 u15 15) u79 79) u103 103),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6162,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R Z7059 u95 95),Z2681,Z2681⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4055 u15 15) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z7087,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4494,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1135,(R Z5369 u103 103),Z1135,Z1135⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2903 128),Z7302,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1331,(R (R Z5744 u103 103) u124 124),Z1331,Z1331⟩,⟨Z2295,(R Z6760 u46 46),Z2295,Z2295⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7459 u95 95),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4915 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5998,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R Z7720 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4088 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5047 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1949 u46 46) u166 166),Z6326,(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨(R u117 Z2752 117),(R Z7125 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,(R Z4551 u103 103),Z249,Z249⟩,⟨Z1185,(R Z5416 u124 124),Z1185,Z1185⟩,⟨(R (R Z2161 u46 46) u170 170),(R Z6562 u30 30),(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨(R u121 Z2934 121),(R Z7356 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z462,(R Z4780 u78 78),Z462,Z462⟩,⟨(R u91 Z1387 91),(R Z5774 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2346,(R Z6789 u46 46),Z2346,Z2346⟩,⟨Z3355,(R Z7491 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4936 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1734,(R Z6061 u30 30),Z1734,Z1734⟩,⟨Z2609,Z6965,Z2609,Z2609⟩,⟨Z3647,(R (R Z7760 u30 30) u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4119 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1077,Z5177,Z1077,Z1077⟩,⟨Z1974,(R Z6386 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2789 117),(R Z7159 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z304,Z4618,Z304,Z304⟩,⟨(R u96 Z1219 96),(R Z5666 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2228,Z6654,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7400,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4846 u78 78) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5808 u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6839 u30 30) u95 95),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3417,(R Z7557 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z888,(R (R Z4975 u15 15) u79 79),Z888,Z888⟩,⟨Z1799,Z6122,Z1799,Z1799⟩,⟨Z2665,(R Z7027 u46 46),Z2665,Z2665⟩,⟨Z3799,(R Z7823 u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4237,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R Z5273 u106 106),Z1116,Z1116⟩,⟨Z2050,Z6462,Z2050,Z2050⟩,⟨(R u117 Z2845 117),Z7232,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4682 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5702 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6722 u95 95),Z2254,Z2254⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7438,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4873 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1537 96),(R Z5854 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2492 128),(R Z6879 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3491,(R Z7647 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5007 u15 15) u79 79) u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1837 4),Z6186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z7063,Z2690,Z2690⟩,(R (R Z4011 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4066 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z5031 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z6280 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z7098 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4510,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,Z5383,Z1161,Z1161⟩,⟨(R u121 Z2121 121),(R Z6541 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z7310 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R (R Z5751 u103 103) u124 124),Z1335,Z1335⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6770 u95 95),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u128 Z3245 128),(R Z7464 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z657,(R (R Z4920 u15 15) u79 79),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z6014 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u178 178),(R Z6928 u46 46),(R Z2581 u178 178),(R Z2581 u178 178)⟩,⟨Z3609,(R (R Z7733 u30 30) u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4101 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5053 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R Z6338 u47 47),Z1957,Z1957⟩,⟨(R u53 Z2757 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z257,(R Z4564 u106 106),Z257,Z257⟩,⟨Z1195,(R Z5550 u106 106),Z1195,Z1195⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z6594 u95 95),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨(R u121 Z2939 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4789 u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),(R (R Z5780 u106 106) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6803 u47 47),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4944 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z6077,Z1744,Z1744⟩,⟨Z2623,(R Z6979 u47 47),Z2623,Z2623⟩,⟨Z3690,(R (R Z7784 u47 47) u95 95),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4146 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1095,(R Z5191 u124 124),Z1095,Z1095⟩,⟨(R (R Z1998 u47 47) u167 167),(R Z6409 u30 30),(R (R Z1998 u47 47) u167 167),(R (R Z1998 u47 47) u167 167)⟩,⟨(R u53 Z2809 53),(R Z7164 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4646,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1224,Z5675,Z1224,Z1224⟩,⟨Z2234,(R Z6674 u46 46),Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7411,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4853 u78 78) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5825 u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R Z6845 u30 30) u47 47),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3424,(R Z7575 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z903,(R (R (R Z4992 u15 15) u79 79) u106 106),Z903,Z903⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨Z2670,Z7042,Z2670,Z2670⟩,⟨Z3866,Z7835,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4243 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,Z5284,Z1121,Z1121⟩,⟨Z2056,Z6474,Z2056,Z2056⟩,⟨Z2878,(R (R Z7253 u30 30) u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4691,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5710 u103 103) u106 106),Z1302,Z1302⟩,⟨Z2259,Z6734,Z2259,Z2259⟩,⟨Z3060,Z7442,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z587 68),(R Z4889 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5914 u30 30),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u128 Z2496 128),Z6889,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3500,(R (R Z7657 u47 47) u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),Z6210,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z7071,Z2698,Z2698⟩,(R Z4027 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30942 ok30942)
