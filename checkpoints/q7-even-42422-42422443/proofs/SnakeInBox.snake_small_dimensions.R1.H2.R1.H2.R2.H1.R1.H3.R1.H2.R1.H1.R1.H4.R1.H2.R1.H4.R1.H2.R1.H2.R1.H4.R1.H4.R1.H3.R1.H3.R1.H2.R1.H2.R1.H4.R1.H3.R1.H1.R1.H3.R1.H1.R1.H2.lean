import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 7674539171474529533974) (lf 90117)) (node (lf 122608365592731) (lf 1080981567373705302) (lf 122059078991942) (lf 122608365592731)) (node (lf 97322144410151951708749891) (lf 9371927886321861476428) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9150634525732254580904) (lf 140752723509296) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1384601) (lf 3318163) (lf 6493974574551758274586) (lf 1384601)) (node (lf 3825606697) (lf 8855247890182446678046) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 16845881443) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488242360368) (lf 17181925464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456909) (lf 136348502523909) (lf 1153035864554209312) (lf 11879456909)) (node (lf 105015240155279) (lf 8855274920576303972398) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106587207) (lf 103364025933844) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 140752387670028) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1080962874132037637) (lf 103366441795640) (lf 12416393365)) (node (lf 16577454265) (lf 8486484157588052852788) (lf 16577454265) (lf 16577454265)) (node (lf 1859779) (lf 828750299010629664) (lf 1859779) (lf 1859779)) (node (lf 3162371) (lf 999907978457432078) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3350935) (lf 846767999477399574) (lf 1204359)) (node (lf 10805829777) (lf 1144034160575987717) (lf 17180622936) (lf 10805829777)) (node (lf 13758963909) (lf 1080983764853276750) (lf 13758963909) (lf 13758963909)) (node (lf 2056429) (lf 140752723574840) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3342697) (lf 936853186433122330) (lf 11476885643)) (node (lf 3154468875) (lf 8486421095098641645598) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 1022413881831981068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419117745) (lf 6051198665889813790732) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 981871586225405957) (lf 104464611246116) (lf 14161191059)) (node (lf 3288719377) (lf 8043744282121173909550) (lf 3288719377) (lf 3288719377)) (node (lf 9076798001593970114710) (lf 738672808904917014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8559964868217642598414) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 12752224344) (lf 14698111123)) (node (lf 3825639465) (lf 8043699252721969889338) (lf 3825639465) (lf 3825639465)) (node (lf 57731273252903) (lf 1044959918857977888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293449) (lf 855766402504769556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3440973) (lf 8560117995003019984918) (lf 1351813)) (node (lf 10773348921001831055364) (lf 1117019160485757030) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 9371972927815693402198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 127558584074344) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789811215) (lf 3252619) (lf 999890387479085088) (lf 43432789811215)) (node (lf 12685025445) (lf 9371909846634584522782) (lf 12685025445) (lf 12685025445)) (node (lf 12396716465226405969936) (lf 140754333827084) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 1153003977374351372) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 918829990421299246) (lf 122058542727206) (lf 12147957909)) (node (lf 3959840803) (lf 9150666020136072118318) (lf 3959840803) (lf 3959840803)) (node (lf 1126021967331868874) (lf 138003608682518) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2089211) (lf 1153009475066789902) (lf 2089211) (lf 2089211))) (node (node (lf 12684894357) (lf 963882479503720524) (lf 17181409372) (lf 12684894357)) (node (lf 172627285393434) (lf 9371909862027747311674) (lf 172627285393434) (lf 172627285393434)) (node (lf 66527500755045) (lf 90166597976100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 792714904452071444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335877) (lf 3211609) (lf 999907978994302998) (lf 335877)) (node (lf 11745435815) (lf 7527055295275178770462) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 9150666049822886068324) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 124807858028614) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3383707) (lf 936853186835775520) (lf 1187857)) (node (lf 26941189349415) (lf 6862999539014284247086) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794259) (lf 882783598934523918) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 103363488972812) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 837768495797583924) (lf 1044938479454978096) (lf 7895918115861830975622)) (node (lf 11363716796102272647188) (lf 8486421107193269551156) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17248805073) (lf 891797395259047962) (lf 17248805073) (lf 17248805073)) (node (lf 141304358953151) (lf 104466222268430) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1288047087694561294) (lf 117656804573262) (lf 14899724380) (lf 1288047087694561294)) (node (lf 17114325179) (lf 981896874993238092) (lf 17114325179) (lf 17114325179)) (node (lf 136904835916005) (lf 1044959919260631078) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244321) (lf 1153030366190682132) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 1153006177068728342) (lf 90119)) (node (lf 122608365592719) (lf 1144031962022789206) (lf 1153049061244076102) (lf 122608365592719)) (node (lf 14161600707) (lf 9371972922318135263308) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 882806688678707256) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3424613) (lf 7674566195271317061658) (lf 1138699)) (node (lf 11879653543) (lf 837756397344473118) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 1022395190134030348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192074417) (lf 17181925468) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 783713205641134110) (lf 122056528855072) (lf 14027202705)) (node (lf 105015105904783) (lf 8043699246124900122670) (lf 105015105904783) (lf 105015105904783)) (node (lf 47834326425623) (lf 891794096724164628) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 855765302590472206) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673615379) (lf 1116991671687872519) (lf 140750240546872) (lf 32437673615379)) (node (lf 12013854871) (lf 8486529193584326639668) (lf 12013854871) (lf 12013854871)) (node (lf 107598678076773038304280644) (lf 124807321747488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 8560226076996030562318) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1153012774138593302) (lf 1335435)) (node (lf 1319057) (lf 1035953265466703877) (lf 140753058463836) (lf 1319057)) (node (lf 1630279) (lf 1144039658134208590) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 108864268427334) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 140750240301082) (lf 1206973497100812292)) (node (lf 1400995) (lf 963857187447881758) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 104463000690700) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107209818288) (lf 7305577262904345001996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 1026907583170199559) (lf 936838888352776228) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 9371909855430677545006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 828744801452490774) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466033208) (lf 855768601125404686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776339) (lf 1080966172666970117) (lf 140750643232836) (lf 102815008776339)) (node (lf 8120639529) (lf 9150503897146556252218) (lf 8120639529) (lf 8120639529)) (node (lf 135805726957799) (lf 1022408385884373028) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244301) (lf 8559964871516177481748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3457359) (lf 103364160094230) (lf 188423)) (node (lf 15369281699) (lf 1117024657909678192) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 9372026971011221946454) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 108864402645062) (lf 16175177933) (lf 16175177933))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 1153018272367902752) (lf 81604190059559036492267526)) (node (lf 15906349233) (lf 9150566932148176764958) (lf 15906349233) (lf 15906349233)) (node (lf 14027432081) (lf 693632414584619022) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 720652912367501324) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 963865986829303854) (lf 1153030367398641702) (lf 1237015)) (node (lf 12148170915) (lf 837768491972378676) (lf 12148170915) (lf 12148170915)) (node (lf 6241869901) (lf 140754333909014) (lf 6241869901) (lf 6241869901)) (node (lf 208914994790492) (lf 1153012773601722382) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 87971266199692) (lf 1026932871938015239) (lf 108864402587718) (lf 87971266199692)) (node (lf 105016045559963) (lf 9371927876426256826426) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454243913) (lf 140752723410980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162391) (lf 103364025843732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3342681) (lf 999913476552523798) (lf 598033)) (node (lf 127005338427555) (lf 8412499010814847860766) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 9372026979807314968678) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 140752723689542) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 3506559) (lf 1044939577892864032) (lf 5435957263)) (node (lf 11142049619144025096206) (lf 8043591159733843034158) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14430134467) (lf 124804099932174) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 140750240186380) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 98961281417221) (lf 140750240481328) (lf 3825410071)) (node (lf 103916265447573) (lf 981883680853704756) (lf 103916265447573) (lf 103916265447573)) (node (lf 17181688016) (lf 124804905238554) (lf 17181688016) (lf 17181688016)) (node (lf 140204310257855) (lf 140750105985038) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014166282395) (lf 126452897726542) (lf 17181687998) (lf 105014166282395)) (node (lf 17114325167) (lf 1117004865827618892) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 103365904982064) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 1153035863748902932) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 855771900197208086) (lf 286731)) (node (lf 8191210140627843104910) (lf 1026940570868416602) (lf 122059750080592) (lf 8191210140627843104910)) (node (lf 11953832472922519257092) (lf 9150666036628746534988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 101161714253880) (lf 909387) (lf 909387))) (node (node (lf 5033385995) (lf 3424615) (lf 8560027925209495666714) (lf 5033385995)) (node (lf 12416524453) (lf 8486340030305348829214) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1022401787203895308) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 140753059471464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 837756401169678366) (lf 140752387833888) (lf 1812111379)) (node (lf 7010555477762724118670) (lf 9150503890549486485550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631447) (lf 122055723606036) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 6493929531958414721038) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 1144013269854748679) (lf 1153030368606601272) (lf 50031738707987)) (node (lf 16577257623) (lf 8855473082258443518004) (lf 16577257623) (lf 16577257623)) (node (lf 134705812644005) (lf 1022431475360464928) (lf 134705812644005) (lf 134705812644005)) (node (lf 3482023) (lf 122055320895502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3195205) (lf 999895884366217238) (lf 1597603)) (node (lf 11476967587) (lf 1117018059967332357) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 1144046255204073550) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859755) (lf 12617277528) (lf 1859755) (lf 1859755))) (node (node (lf 9731940491) (lf 3457393) (lf 1153035864151556122) (lf 9731940491)) (node (lf 12550791339) (lf 1080950779504345118) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 76972458442764) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 8559955859918876213260) (lf 958563) (lf 958563))) (node (node (lf 1243006692703223812) (lf 1116979577059786757) (lf 999895885439959078) (lf 1243006692703223812)) (node (lf 132503030849705) (lf 9371927869829187059758) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133398212635) (lf 882787996981035030) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905641238713) (lf 1153006176531857422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618172539877081226) (lf 1116994971229945914) (lf 140750777450566) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 1035930175722340410) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 1022418281489170468) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 8560009907512451268628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3211601) (lf 104463671689238) (lf 1237127)) (node (lf 8412526037914533249156) (lf 1144046255204073479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 1941709) (lf 17181728958) (lf 1941709) (lf 1941709))) (node (node (lf 96216999387275) (lf 3375485) (lf 828750298272432160) (lf 96216999387275)) (node (lf 15906349197) (lf 9150611968144450551838) (lf 15906349197) (lf 15906349197)) (node (lf 1080978823225868432) (lf 738668410858405902) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1035923580867362862) (lf 122056931475494) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 8486340042399976734772) (lf 1466515) (lf 1466515)) (node (lf 14967070879) (lf 1022407285701640218) (lf 14967070879) (lf 14967070879)) (node (lf 208914994790492) (lf 792711605917188110) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 103364831641740) (lf 1080976068271767557) (lf 114361960693840) (lf 103364831641740)) (node (lf 9224218816401005428890) (lf 9371972912422530613306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642341) (lf 1022418281623388198) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162395) (lf 140750106034196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 1044917583902081046) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 9371729702649489375262) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 137998239555598) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 1044959922079203408) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 102263641554949) (lf 7674737335355692335136) (lf 3288604689)) (node (lf 11142328842871013425166) (lf 9150395804158429397038) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14161584277) (lf 140754333843470) (lf 14161584277) (lf 14161584277)) (node (lf 7852564533) (lf 999907978323214348) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 981883680853491717) (lf 1153030368069730352) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 1116991671688085556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17181573280) (lf 1044959918455324698) (lf 17181573280) (lf 17181573280)) (node (lf 9445881521099733975230) (lf 104463134818318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326807) (lf 136347495546885) (lf 140750642413636) (lf 122606352326807)) (node (lf 3825606689) (lf 8486466156383682871372) (lf 3825606689) (lf 3825606689)) (node (lf 132506789388457) (lf 1022425978875985968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211559) (lf 140747421220884) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 720658409925640214) (lf 77978150488493595035746308)) (node (lf 2214846489) (lf 1080983764853276679) (lf 140752388227152) (lf 2214846489)) (node (lf 13490495683) (lf 1080981565829988430) (lf 13490495683) (lf 13490495683)) (node (lf 614443) (lf 122058139525176) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3211625) (lf 1153018271965249562) (lf 13624254603)) (node (lf 15637881001) (lf 918821190637289502) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570256915) (lf 86870478929950) (lf 1153018272636338212) (lf 5570256915)) (node (lf 8781505959783715618958) (lf 1035923578652573742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999917328870719638) (lf 140752723279892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089207) (lf 7305586271203111387150) (lf 2089207) (lf 2089207))) (node (node (lf 10671579275) (lf 918836587625283642) (lf 140749837140024) (lf 10671579275)) (node (lf 1107986675349635222) (lf 9372026952319524274228) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9003074085041039229092) (lf 124805307924512) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 1153049057485979662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3162439) (lf 7674674279463350894614) (lf 303109)) (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 9150566962934502342742) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023323630321834) (lf 16845865052) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187981) (lf 3391859) (lf 1044957169676255258) (lf 1187981)) (node (lf 11879669925) (lf 8412679154799943008286) (lf 11879669925) (lf 11879669925)) (node (lf 62127843418129) (lf 124809469067276) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 1144001175226662919) (lf 103365233836070) (lf 10268876947)) (node (lf 1080961229026295952) (lf 9371972905825460846638) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12765561280206010400794) (lf 82470016581654) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315284664) (lf 7305631307199385174030) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094669) (lf 112155421147141) (lf 12617220184) (lf 10403094669)) (node (lf 1116994424494424216) (lf 8043744288718243676218) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076843046387410583718) (lf 882795693562429476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293455) (lf 8560036929110215540756) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3424599) (lf 140750240268310) (lf 204807)) (node (lf 10847144904496058220550) (lf 1144050653250650119) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 9150666044325327929434) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 1044942872669610052) (lf 7584211023) (lf 7584211023))) (node (node (lf 711647915559436422) (lf 3473789) (lf 104466222415904) (lf 711647915559436422)) (node (lf 1062952877965000844) (lf 9371981904228622581790) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5839151123) (lf 828740403405979662) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 1153018271025725452) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 1116988374160179246) (lf 140752387883046) (lf 14429659287)) (node (lf 31339638579237) (lf 918833285265195060) (lf 31339638579237) (lf 31339638579237)) (node (lf 140202699612375) (lf 1022418280818081818) (lf 140202699612375) (lf 140202699612375)) (node (lf 25636626550) (lf 7305739393590442262542) (lf 25636626550) (lf 25636626550))) (node (node (lf 18144022421519) (lf 1117004866834595916) (lf 12751437912) (lf 18144022421519)) (node (lf 1548475) (lf 9150666026733141884986) (lf 1548475) (lf 1548475)) (node (lf 66528037642313) (lf 1022425978204897318) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 7674737328758622568468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3195229) (lf 140747555438614) (lf 1646727)) (node (lf 7046766631) (lf 7896017198347805163550) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 137999850168358) (lf 14698504331) (lf 14698504331)) (node (lf 62129454063665) (lf 16845078616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 119855827861509) (lf 936836689329520672) (lf 10805715087)) (node (lf 97318524510351) (lf 7896044228741662457902) (lf 97318524510351) (lf 97318524510351)) (node (lf 16376283284) (lf 738671709393289236) (lf 16376283284) (lf 16376283284)) (node (lf 2007269) (lf 1153035863212032012) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 1026919677798285319) (lf 140749300236336) (lf 10268893333)) (node (lf 12416606375) (lf 8855401024664405458996) (lf 12416606375) (lf 12416606375)) (node (lf 811075) (lf 1022408385615937568) (lf 811075) (lf 811075)) (node (lf 17249067257) (lf 140750240202766) (lf 17249067257) (lf 17249067257))) (node (node (lf 105014032031895) (lf 981902372551442437) (lf 1153035867104346182) (lf 105014032031895)) (node (lf 21475229728) (lf 8412697194487219961932) (lf 21475229728) (lf 21475229728)) (node (lf 136905372803241) (lf 124806381666352) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 6493947550754970746902) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 693636812161368086) (lf 155653)) (node (lf 105014031999119) (lf 1117010363385823237) (lf 140750776664134) (lf 105014031999119)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579047833768) (lf 140754334122032) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1646745) (lf 3514795) (lf 6789122479731647971354) (lf 1646745)) (node (lf 7046832169) (lf 9150395795362336374814) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 138002668740688) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312604388730732592) (lf 127558583386204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 139647037456389) (lf 122056528822304) (lf 14026940557)) (node (lf 131404458762415) (lf 9150422825756193669166) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106587159) (lf 124807187431444) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 1153049057351761932) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 1080962875676033076) (lf 140750106329144) (lf 12416458905)) (node (lf 12416508055) (lf 8855419039062914973748) (lf 12416508055) (lf 12416508055)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 3195139) (lf 8560181040999756775438) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3375425) (lf 7305658333195195957270) (lf 1335431)) (node (lf 1319071) (lf 1144034161046044762) (lf 17181687896) (lf 1319071)) (node (lf 15369576645) (lf 1117012562409111630) (lf 15369576645) (lf 15369576645)) (node (lf 1941707) (lf 12752224355) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3359083) (lf 104463940124698) (lf 13624369291)) (node (lf 3959775267) (lf 8855355976573503766558) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027648652) (lf 828739303894351884) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107210014928) (lf 6124985642184786214924) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 981871586225405959) (lf 1044939578161299492) (lf 10403111059)) (node (lf 7583703087) (lf 8486466139891008454702) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882073) (lf 747680008159674390) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 1153003977508569102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 1026922978682372154) (lf 12752224348) (lf 12550627467)) (node (lf 3825639449) (lf 8412634134196832010298) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798918) (lf 1130531060557086752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326217) (lf 7674521155976508391444) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3457357) (lf 1153022669743390742) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 1144040758115811430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 9150621006130030886998) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893029) (lf 17181728956) (lf 893029) (lf 893029))) (node (node (lf 43433863553039) (lf 3375481) (lf 8560036935707285307424) (lf 43433863553039)) (node (lf 11879620749) (lf 8412697169198452523038) (lf 11879620749) (lf 11879620749)) (node (lf 14027432137) (lf 666610816820346894) (lf 14027432137) (lf 14027432137)) (node (lf 13651122103079349665842) (lf 855771899526119436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1253525) (lf 918829986595848199) (lf 1044939578295517222) (lf 1253525)) (node (lf 3959840787) (lf 9372026949020989390894) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868826) (lf 1044917583902171158) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056411) (lf 1153011674090078222) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 981896874993221637) (lf 17181687996) (lf 12684894349)) (node (lf 172627285327898) (lf 8486484160886587736122) (lf 172627285327898) (lf 172627285327898)) (node (lf 57731273498697) (lf 124805576327204) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277077) (lf 999895884231999508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598021) (lf 3227993) (lf 8560181045397803286550) (lf 598021)) (node (lf 127005338443943) (lf 783713201815928862) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 9372026978707803340900) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1044943972181237830) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 3408255) (lf 104464342777888) (lf 1140973581)) (node (lf 26941189349391) (lf 7527082325669036064814) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1022425976594284558) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 140750105968652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 918833285130780677) (lf 140750106263600) (lf 1253401)) (node (lf 11363716797751741415444) (lf 8855355988668131672116) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14966988961) (lf 1022425977399590938) (lf 14966988961) (lf 14966988961)) (node (lf 141304358887647) (lf 936852086116188174) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1288046537603203086) (lf 119855827861582) (lf 127556100358236) (lf 1288046537603203086)) (node (lf 140200551866543) (lf 1026932871938031692) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803303) (lf 140752723427366) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277089) (lf 936830092259754004) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 6493974572352735019030) (lf 155655)) (node (lf 7010483411371519295630) (lf 1144031962157006934) (lf 122059750047824) (lf 7010483411371519295630)) (node (lf 8338874188302428700867) (lf 8855473095452583051340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 891813887933464632) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3457381) (lf 720660608948895770) (lf 1006739467)) (node (lf 12416524455) (lf 7896044219945569435678) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 675616916563476492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363537) (lf 127558247841891) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7674638256168252850316) (lf 810734797835190277) (lf 1044923081460252704) (lf 7674638256168252850316)) (node (lf 105015105872015) (lf 8412634127599762243630) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788998) (lf 1022425976996937748) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 7674512145478718750734) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673615371) (lf 1116991672695062580) (lf 7674728341350577111096) (lf 32437673615371)) (node (lf 12819161239) (lf 8855464075059188760628) (lf 12819161239) (lf 12819161239)) (node (lf 107598678076773038304280612) (lf 882793494539173920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 1153035863346249742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3547567) (lf 846773497035620374) (lf 1597579)) (node (lf 1335331) (lf 1035953267681312868) (lf 140753059430504) (lf 1335331)) (node (lf 47834058006599) (lf 1080990361923141710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958091) (lf 124807858847814) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 999907979262738458) (lf 9887797105876965343236)) (node (lf 1532075) (lf 981871586225799198) (lf 1532075) (lf 1532075)) (node (lf 12322920481182758551622) (lf 882782499422896140) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445818464106941382832) (lf 7674512144379207122956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 1026907585519583262) (lf 8560226089090658467876) (lf 14161240211)) (node (lf 11879702697) (lf 8486484154289517969454) (lf 11879702697) (lf 11879702697)) (node (lf 1549304248486395928) (lf 1022418280549646358) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956299961) (lf 7305604285601620901902) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 102815008776331) (lf 1080966172666970119) (lf 936857586761334854) (lf 102815008776331)) (node (lf 8120639513) (lf 9371864826031473524794) (lf 8120639513) (lf 8120639513)) (node (lf 131407277777095) (lf 792723701014855716) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260685) (lf 7674539170375017906196) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3490127) (lf 122058408378390) (lf 319495)) (node (lf 12148088997) (lf 1117024658043895920) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (node (lf 1974509) (lf 138002669486160) (lf 1974509) (lf 1974509))) (node (node (lf 81605370651179753903570950) (lf 3539321) (lf 846777895753285664) (lf 81605370651179753903570950)) (node (lf 15906250893) (lf 9371927861033094037534) (lf 15906250893) (lf 15906250893)) (node (lf 132505178579089) (lf 1022401787338113038) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 846766899294666764) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 981880385338818606) (lf 999913477626265638) (lf 47830836387863)) (node (lf 12148170899) (lf 7896044232040197341236) (lf 12148170899) (lf 12148170899)) (node (lf 191321265094732) (lf 720660609418657818) (lf 191321265094732) (lf 191321265094732)) (node (lf 25502318700) (lf 846773496498749454) (lf 25502318700) (lf 25502318700))) (node (node (lf 103364831690900) (lf 1026932874287022156) (lf 122059079794758) (lf 103364831690900)) (node (lf 9224227824150620029098) (lf 8486529196882861523002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454243881) (lf 792724800526483494) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211543) (lf 103364025876500) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3359067) (lf 8560226081394077073430) (lf 335897)) (node (lf 15503515811) (lf 8486285987109820284958) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 9372063008604333998182) (lf 6107537483) (lf 6107537483)) (node (lf 17114734831) (lf 140754334302278) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 3539327) (lf 140750240350240) (lf 2214731789)) (node (lf 11142328842871013457958) (lf 8412526041208705155118) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14430134419) (lf 137998239498254) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1153029266142167052) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 98965106835508) (lf 7674728336952530599984) (lf 5972893719)) (node (lf 101716973625493) (lf 1026919677798498356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14899871904) (lf 137999044804634) (lf 14899871904) (lf 14899871904)) (node (lf 140203773386943) (lf 882809990099271694) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326811) (lf 131950321729614) (lf 140753059168360) (lf 122606352326811)) (node (lf 17114325151) (lf 1144026463994495052) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 124807187660848) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260709) (lf 122055723515924) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 7305631311597431685142) (lf 548875)) (node (lf 8191210140627843072142) (lf 1035947767908483077) (lf 1044949469739319376) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 9372026965513663807564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 124806918504504) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 3457383) (lf 999890387076431898) (lf 9597722763)) (node (lf 15637749925) (lf 8855274911780210950174) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 720652912837263372) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 5460875833932270125068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 918821190502694917) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 9371864819434403758126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 1044959918052671508) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 6789077437138304417806) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707979) (lf 1144013270459334708) (lf 936849883737489464) (lf 50031738707979)) (node (lf 855785096216887446) (lf 9150620987438333214772) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 128108474179749) (lf 1130517866417356832) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 140747018567694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1153018271696814102) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1144050653250650190) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 15235252312) (lf 2056395) (lf 2056395))) (node (node (lf 1155211) (lf 3482023) (lf 1044919782925336602) (lf 1155211)) (node (lf 11745452171) (lf 1116979577060179998) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 124803965714444) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 6493929530858903093260) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 1116979578067157022) (lf 1153018272770555942) (lf 10182836929063844724740)) (node (lf 132503030849681) (lf 8486529190285791756334) (lf 132503030849681) (lf 132503030849681)) (node (lf 1558296054712647754) (lf 891795196235792406) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 141303956185273) (lf 6493974567954688507918) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805797013) (lf 1144016568389681157) (lf 114361826476112) (lf 10805797013)) (node (lf 16711622825) (lf 1080966172667134010) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266394310) (lf 103365099675684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3244369) (lf 104463671722006) (lf 1368199)) (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 8855473103149164445786) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 891820485003231300) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 3391869) (lf 828750298540867616) (lf 96217938927759)) (node (lf 846773498378748044) (lf 9371972897029367824414) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728595) (lf 1022407284896333838) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 792710506137124876) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 1080959575597105157) (lf 1044926379995103270) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 8855274923874838855732) (lf 12550824099) (lf 12550824099)) (node (lf 17114587351) (lf 747682207182929946) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 999895883829346318) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1080976068271767559) (lf 114361960726608) (lf 1302559)) (node (lf 9224227823600260169882) (lf 8855473085556978401338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454227529) (lf 103365233893414) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195163) (lf 104463537504276) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1187975) (lf 3490139) (lf 140747555405846) (lf 1187975)) (node (lf 2751782949) (lf 6862999530218191224862) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 137998642208788) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 1130531063778312272) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 112159246352389) (lf 999907979665391648) (lf 5436088337)) (node (lf 11142328842320922066958) (lf 9371756733043346669614) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443285653) (lf 1022399588717477908) (lf 16443285653) (lf 16443285653)) (node (lf 16712114405) (lf 1153030365653811212) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 981883680853491719) (lf 936845485690978352) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 1144013269854961716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1859683) (lf 738678306463055904) (lf 1859683) (lf 1859683)) (node (lf 9445881521099197104318) (lf 104463134851086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122606352326799) (lf 136348502523982) (lf 936857580050448454) (lf 122606352326799)) (node (lf 175925618933792) (lf 8855401037858544992332) (lf 175925618933792) (lf 175925618933792)) (node (lf 136904835899593) (lf 1022431476434206768) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 1044957169273602068) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 999887088273063958) (lf 1138821)) (node (lf 2214846481) (lf 1080983766396960858) (lf 1153049061915164752) (lf 2214846481)) (node (lf 13758931139) (lf 1117010363385823310) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164704931299370) (lf 1044936275599843384) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403045515) (lf 3228009) (lf 1153022670011826202) (lf 10403045515)) (node (lf 1400875) (lf 7896125284738862252062) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 747674510601535500) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419314385) (lf 639588118806249484) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 963857187447488517) (lf 103365099618340) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1080959575597367342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 693636812631130134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 7674521152677973508110) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550660251) (lf 102263641718842) (lf 140752388030520) (lf 12550660251)) (node (lf 1107989974287171734) (lf 9372062981116543303732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9003056068993060733092) (lf 137999447457824) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260743) (lf 828744800714293270) (lf 565253)) (node (lf 1351717) (lf 1080990361923141637) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 9371927891819419615318) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 14899708003) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 3424627) (lf 140752387784730) (lf 13758505101)) (node (lf 12685025451) (lf 8486466131094915432478) (lf 12685025451) (lf 12685025451)) (node (lf 12396576851988690042896) (lf 1044912086344032268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 675616915825278988) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 1144001175831429150) (lf 122058408509478) (lf 12147925139)) (node (lf 1466419) (lf 8855473078959908634670) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 124804636803094) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933496) (lf 7674566188674247294990) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684845205) (lf 112159246368844) (lf 14899707992) (lf 12684845205)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 891802892817186852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326223) (lf 7305703368091958116372) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335879) (lf 3473751) (lf 999906879482658838) (lf 335879)) (node (lf 10847144907794593103878) (lf 1144050653854679160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 9372026973210245202010) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 140750642503748) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 3506557) (lf 103364831182880) (lf 783705509597364358)) (node (lf 1062952877562298508) (lf 9150666011339979096094) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107586627) (lf 1022418280012775438) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 7231952416195958210572) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 1144009971319816197) (lf 1153022671488221232) (lf 10671546515)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245099679) (lf 103364428587034) (lf 122610245099679) (lf 122610245099679)) (node (lf 25636626542) (lf 828740402936217614) (lf 25636626542) (lf 25636626542))) (node (node (lf 17044242358287) (lf 1144026463994478597) (lf 14899724376) (lf 17044242358287)) (node (lf 1548469) (lf 9372026955618059157562) (lf 1548469) (lf 1548469)) (node (lf 66528037642281) (lf 1022431475763118118) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 891794095985967124) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253521) (lf 3244381) (lf 1044957169407819798) (lf 1253521)) (node (lf 3288670245) (lf 8043591150937750011934) (lf 3288670245) (lf 3288670245)) (node (lf 981896882577490058) (lf 138000521257008) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510992464) (lf 14898978904) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 125353386082309) (lf 936836689597956128) (lf 11879456911)) (node (lf 105015240155303) (lf 8043618181331607306286) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154513055892) (lf 1022408384810631188) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443547829) (lf 1044912086343942156) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 1026919680147488820) (lf 140749300269104) (lf 10805780631)) (node (lf 12416606359) (lf 9150548929844295155764) (lf 12416606359) (lf 12416606359)) (node (lf 811043) (lf 792721501991600160) (lf 811043) (lf 811043)) (node (lf 17249067249) (lf 1153029266276384782) (lf 17249067249) (lf 17249067249))) (node (node (lf 122606218076311) (lf 981902375571374166) (lf 122059078959174) (lf 122606218076311)) (node (lf 175925618933792) (lf 8486484170782192386124) (lf 175925618933792) (lf 175925618933792)) (node (lf 9150666052579048063176) (lf 122057602654256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359023) (lf 6789095455934860443670) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 999883789738131478) (lf 286725)) (node (lf 122606218043535) (lf 1117010364392734806) (lf 1044957172629045318) (lf 122606218043535)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052578913616040) (lf 103366441852984) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646761) (lf 3375461) (lf 855771900465643546) (lf 1646761)) (node (lf 7046897705) (lf 9371756724247253647390) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 16845135960) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363561) (lf 138004279394396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879587985) (lf 783713199668314117) (lf 1044923081460219936) (lf 11879587985)) (node (lf 131403519221903) (lf 9371783754641110941742) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254343) (lf 124807321649172) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 6493920524759159963662) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 1116991671687872517) (lf 104465953423416) (lf 828750302635278484)) (node (lf 16577405079) (lf 9150566944242804670516) (lf 16577405079) (lf 16577405079)) (node (lf 1876069) (lf 103364831240224) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1153030365788028942) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3408193) (lf 747680007421476886) (lf 1597575)) (node (lf 10805829785) (lf 1144034160575987719) (lf 140753058463832) (lf 10805829785)) (node (lf 15369609413) (lf 1144034160575987790) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 15235268796) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 104463940157466) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 9150503881753393463326) (lf 3959775243) (lf 3959775243)) (node (lf 44535523139599) (lf 1022418279878557708) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107210014896) (lf 6493920523659648335884) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 981871589245796382) (lf 999907979933827108) (lf 12013723795)) (node (lf 7583703081) (lf 8855401021365870575662) (lf 7583703081) (lf 7583703081)) (node (lf 1549287205854838808) (lf 1022408384944848918) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13872496543863466164312) (lf 6493947546356924235790) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 1035930177802911802) (lf 14899724476) (lf 14698111115)) (node (lf 8120639541) (lf 8486421110491804434490) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798886) (lf 140752723378208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178765) (lf 675621313871790100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3408207) (lf 104466222333974) (lf 1105927)) (node (lf 11342749859) (lf 1144040758250029158) (lf 11342749859) (lf 11342749859)) (node (lf 1035945575395639430) (lf 9371981935014948159574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893005) (lf 17181925564) (lf 893005) (lf 893005))) (node (node (lf 43432789794827) (lf 3408249) (lf 1153012774809681952) (lf 43432789794827)) (node (lf 15906250917) (lf 8486484145493424947230) (lf 15906250917) (lf 15906250917)) (node (lf 132505178579145) (lf 675618016075104270) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023669) (lf 7231844329804901122060) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 918829990555516974) (lf 140750240399398) (lf 12147957909)) (node (lf 1482931) (lf 9372062977818008420398) (lf 1482931) (lf 1482931)) (node (lf 1126021967331803290) (lf 1044959918186889238) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056379) (lf 846767998940528654) (lf 2056379) (lf 2056379))) (node (node (lf 12684796045) (lf 981896878013235276) (lf 140753059151976) (lf 12684796045)) (node (lf 1414162721943142426) (lf 8855419042361449857082) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273498665) (lf 1044925280483565604) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293461) (lf 1153018271562596372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3277145) (lf 1153030366324899862) (lf 204817)) (node (lf 15503532199) (lf 7895990176750040891422) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 9372063007504822370404) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 1044959921408114758) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 3441023) (lf 104464342810656) (lf 2214731791)) (node (lf 26941189316623) (lf 810743595673223214) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1022431474152505358) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 104463000600588) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 918833285130780679) (lf 104465416552496) (lf 1677910037)) (node (lf 101716973740197) (lf 9150503893848021368884) (lf 101716973740197) (lf 101716973740197)) (node (lf 17248805025) (lf 1022431474957811738) (lf 17248805025) (lf 17248805025)) (node (lf 141304358887615) (lf 103363623223310) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615255) (lf 125353386082382) (lf 17181425756) (lf 88521357615255)) (node (lf 140200551866527) (lf 1035940071326990412) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404873) (lf 828759095103651888) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 999913476418306068) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 6789122477532624715798) (lf 548871)) (node (lf 8191075032088930599054) (lf 1026940568519524357) (lf 1044949469739286608) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 3359079) (lf 999887088541499418) (lf 1812045835)) (node (lf 15637749927) (lf 8043618172535514284062) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 1022399588180606988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363505) (lf 17181728990) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 810734797835190279) (lf 140748226527264) (lf 1204243)) (node (lf 131403384938639) (lf 8486421103894734667822) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788950) (lf 81370504953876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114800375) (lf 999880490666328078) (lf 17114800375) (lf 17114800375))) (node (node (lf 50029859659787) (lf 1144013269854748677) (lf 882806688208945208) (lf 50029859659787)) (node (lf 16577454247) (lf 9150611980239078457396) (lf 16577454247) (lf 16577454247)) (node (lf 107598678076771388835266596) (lf 891800693793931296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3416479) (lf 122055320862734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3424579) (lf 792716003695263766) (lf 1335443)) (node (lf 2617548835) (lf 1080989262411497477) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1144040757645852750) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958059) (lf 114361826566224) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482449645572) (lf 3408241) (lf 1153030366593335322) (lf 1207006482449645572)) (node (lf 1400971) (lf 1026907583170592798) (lf 1400971) (lf 1400971)) (node (lf 12322920481182758551566) (lf 891789698677653516) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445818463007429755056) (lf 666609716570521612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 1035914784774340638) (lf 1153035864822644772) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 8855419035764380090414) (lf 11879702673) (lf 11879702673)) (node (lf 1794139) (lf 103364160151574) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 693632414114856974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073901723) (lf 1080966174210916410) (lf 122059079778374) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 963872580610670650) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777063) (lf 1022413883442593828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293453) (lf 7674566191972782178324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3539279) (lf 140750106050582) (lf 581639)) (node (lf 15369314469) (lf 1144046255204073477) (lf 15369314469) (lf 15369314469)) (node (lf 5973286983) (lf 8486529214475047567450) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 12751495256) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 7305739403486046912544) (lf 81605370723237347941498886)) (node (lf 12684927117) (lf 8486529181489698734110) (lf 12684927117) (lf 12684927117)) (node (lf 16174948553) (lf 720654012348891150) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 8560027917512914272268) (lf 2007219) (lf 2007219))) (node (node (lf 47830836371475) (lf 1026916381612605486) (lf 8560226090190170095654) (lf 47830836371475)) (node (lf 1532083) (lf 8043618184630142189620) (lf 1532083) (lf 1532083)) (node (lf 14967070935) (lf 1022405086678351898) (lf 14967070935) (lf 14967070935)) (node (lf 25502318684) (lf 855780695753490446) (lf 25502318684) (lf 25502318684))) (node (node (lf 103364831690892) (lf 1035940071326973957) (lf 1044943977952641094) (lf 103364831690892)) (node (lf 9224227824150620029082) (lf 8855464078357723643962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500755017) (lf 1022413883576811558) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227927) (lf 122058408362004) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3391835) (lf 1153035863883120662) (lf 598041)) (node (lf 15503581351) (lf 8855220868584682405918) (lf 15503581351) (lf 15503581351)) (node (lf 5302214723) (lf 9372063014101892137072) (lf 5302214723) (lf 5302214723)) (node (lf 16175194287) (lf 124808529117264) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 86870478536709) (lf 7674728328156437577760) (lf 3288473613)) (node (lf 91277957880799342247591950) (lf 8486313017503677579310) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7674737324360576057356) (lf 958565) (lf 958565))) (node (node (lf 2214797333) (lf 963869282075574277) (lf 882802290162434096) (lf 2214797333)) (node (lf 103915996881045) (lf 1035926877187457076) (lf 103915996881045) (lf 103915996881045)) (node (lf 17181687968) (lf 122056126259226) (lf 17181687968) (lf 17181687968)) (node (lf 9445881521099734106334) (lf 891817189354029070) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357582479) (lf 131948912164871) (lf 1153030369411907652) (lf 88521357582479)) (node (lf 140200551768223) (lf 8043744298613848326220) (lf 140200551768223) (lf 140200551768223)) (node (lf 136905372803301) (lf 882802290632196144) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 1044916484390453268) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7674566193072293806102) (lf 286739)) (node (lf 8191210140077751713934) (lf 1035947770123173978) (lf 140751447752784) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 9372062994310682837068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811083) (lf 124806918537272) (lf 811083) (lf 811083))) (node (node (lf 10403029131) (lf 3506535) (lf 846773497304055834) (lf 10403029131)) (node (lf 12416589993) (lf 9150422816960100646942) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347153) (lf 5903597691702104670220) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5570207763) (lf 918821194462494750) (lf 1153012775078117412) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 963865983540903982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 1130531059751780372) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 846759202847375374) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224882845061103626) (lf 918836583665713157) (lf 1153035866164822072) (lf 10404224882845061103626)) (node (lf 1107989974287270054) (lf 9371981916323250487348) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 130307497435301) (lf 87967574720544) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 1044957168870948878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3260741) (lf 846777895082197014) (lf 106501)) (node (lf 11476983971) (lf 1144039658134208517) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8486484176279750525014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 12617277532) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 3506545) (lf 122056126201882) (lf 13758472331)) (node (lf 12550758563) (lf 1144001175227056158) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434513) (lf 124803965747212) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 846759202713157644) (lf 958515) (lf 958515))) (node (node (lf 1243022085866012676) (lf 1144001175226662917) (lf 999900283486535718) (lf 1243022085866012676)) (node (lf 16174686377) (lf 8855464071760653877294) (lf 16174686377) (lf 16174686377)) (node (lf 1558296054712647706) (lf 1022425977131155478) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1153058410315284712) (lf 6789122473134578204686) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805797005) (lf 1144016568860000314) (lf 1044949475376562256) (lf 10805797005)) (node (lf 16711622809) (lf 1116994970222968890) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394278) (lf 124807187562532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3260753) (lf 122058542596118) (lf 1630343)) (node (lf 10846892702916925472774) (lf 1144050653250650117) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 9150621008329054142554) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 107758784020548) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 3416479) (lf 999900283083882528) (lf 96217938911371)) (node (lf 1062952877965000868) (lf 8855473070163815612446) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107619411) (lf 747675610113163278) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 792710506405560332) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044749778950) (lf 1080959575597105159) (lf 140748629147686) (lf 10256777031044749778950)) (node (lf 12550824083) (lf 9150422829054728552500) (lf 12550824083) (lf 12550824083)) (node (lf 14967038111) (lf 792718203456716826) (lf 14967038111) (lf 14967038111)) (node (lf 210015244697710) (lf 1153018271159943182) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 18144022454295) (lf 1080976069815566412) (lf 122059750883408) (lf 18144022454295)) (node (lf 12685107381) (lf 9150620990736868098106) (lf 12685107381) (lf 12685107381)) (node (lf 62129454227497) (lf 104464745521190) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359007) (lf 140750240251924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253511) (lf 3539291) (lf 122055857766422) (lf 1253511)) (node (lf 3288670247) (lf 7527082316872943042590) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 137999447515168) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341934) (lf 140754334384208) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5436219409) (lf 9060335621) (lf 8560181050895361425440) (lf 5436219409)) (node (lf 97318524510375) (lf 7527109347266800336942) (lf 97318524510375) (lf 97318524510375)) (node (lf 16376283332) (lf 720657310883774484) (lf 16376283332) (lf 16376283332)) (node (lf 2040053) (lf 936825694213242892) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 981883683873701940) (lf 1153035865627951152) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827491) (lf 1022407286104293408) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 122058542530574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365609119) (lf 139646433083397) (lf 999913479773749318) (lf 122608365609119)) (node (lf 21475295280) (lf 9150548943038434689100) (lf 21475295280) (lf 21475295280)) (node (lf 136904835899561) (lf 96763667742768) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260711) (lf 140752387735572) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560009908611962896406) (lf 1204357)) (node (lf 1297054836638023696) (lf 1117012562409111557) (lf 14898921560) (lf 1297054836638023696)) (node (lf 125907840311491) (lf 1144031961552699470) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3260777) (lf 104466222366746) (lf 11476787339)) (node (lf 3154468899) (lf 8043699237328807100446) (lf 3154468899) (lf 3154468899)) (node (lf 936861435992506508) (lf 1022408384273760268) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419314353) (lf 1152999579327774732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403094675) (lf 963857187447488519) (lf 140750106165284) (lf 10403094675)) (node (lf 1450033) (lf 1116988373153202222) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 720658410395402262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 675618015605342222) (lf 2023655) (lf 2023655))) (node (node (lf 14698143899) (lf 963872580610506757) (lf 108864403374150) (lf 14698143899)) (node (lf 1107989973884518550) (lf 918836583800078394) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9003074083391570215076) (lf 122056528912416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 6493929535256949604372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3342663) (lf 828744800982728726) (lf 1155205)) (node (lf 55528894308389) (lf 1080990361923141639) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 8855464093750886432854) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194661) (lf 15235530940) (lf 7584194661) (lf 7584194661))) (node (node (lf 1679501) (lf 3473779) (lf 1153049058291286042) (lf 1679501)) (node (lf 11879669901) (lf 8855401012569777553438) (lf 11879669901) (lf 11879669901)) (node (lf 101553901283135817486237712) (lf 1044959917515800588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 999881590043754508) (lf 811091) (lf 811091))) (node (node (lf 1220755) (lf 810743599498428462) (lf 140750106181670) (lf 1220755)) (node (lf 3959857203) (lf 9150620984139798331438) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 122055857823766) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315186360) (lf 720654011879129102) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684845197) (lf 963882476215304197) (lf 17181409368) (lf 12684845197)) (node (lf 32439015923739) (lf 8855401027962940342330) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 1022425978070679588) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 7674638249566820237332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598023) (lf 3490135) (lf 7674737329858134196246) (lf 598023)) (node (lf 96218610196643) (lf 6641611579735509680158) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399367) (lf 9372063002007264231514) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 1022431477910601798) (lf 8523735143) (lf 8523735143))) (node (node (lf 783713206245908614) (lf 3539325) (lf 122058408460320) (lf 783713206245908614)) (node (lf 1062952877964951692) (lf 9372026940224896368670) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107586579) (lf 103363623280654) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7674674273965792755724) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 1144009971790233646) (lf 891816092124102704) (lf 14429642899)) (node (lf 11363716797751741530148) (lf 8043699249423435006004) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202699579551) (lf 104463940214810) (lf 140202699579551) (lf 140202699579551)) (node (lf 210015244697710) (lf 999900281875922958) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1288047087694594070) (lf 1144026463994478599) (lf 127556100358232) (lf 1288047087694594070)) (node (lf 12819325103) (lf 9372062984415078187066) (lf 12819325103) (lf 12819325103)) (node (lf 108807751456828358694338600) (lf 124805710544934) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178785) (lf 999907978860085268) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3277149) (lf 140752387751958) (lf 1384593)) (node (lf 3825541157) (lf 8412526032412612132894) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 138001058127928) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 127550328954968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 126452897726469) (lf 999913477223612448) (lf 14026940559)) (node (lf 97318524477583) (lf 8412553062806469427246) (lf 97318524477583) (lf 97318524477583)) (node (lf 16376168596) (lf 792714904921833492) (lf 16376168596) (lf 16376168596)) (node (lf 2007221) (lf 140746884317196) (lf 2007221) (lf 2007221))) (node (node (lf 12416393367) (lf 1035926877187244037) (lf 140752387964976) (lf 12416393367)) (node (lf 12819308711) (lf 9371909858729212428340) (lf 12819308711) (lf 12819308711)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195)) (node (lf 17249018097) (lf 7674737325460087685134) (lf 17249018097) (lf 17249018097))) (node (node (lf 105014032031887) (lf 1026938371845161046) (lf 1044943972181147718) (lf 105014032031887)) (node (lf 1597507) (lf 8855419052257054507084) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 1044931877553332272) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 855768601662275606) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 8559982887014198624278) (lf 548869)) (node (lf 122608365592727) (lf 1144031961552699397) (lf 140752388145222) (lf 122608365592727)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 124807187726392) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7305631313796454940698) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 639588119544446988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074449) (lf 17180680284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 783713199668314119) (lf 140748226494496) (lf 14027071633)) (node (lf 96218744414351) (lf 7896125293534955274286) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 882786897469407252) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 846758103335731214) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 122058542874680) (lf 1269787)) (node (lf 12819259543) (lf 9371927873127721943092) (lf 12819259543) (lf 12819259543)) (node (lf 57731139018789) (lf 124807187529760) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 936826793724870670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3473729) (lf 999890386807996438) (lf 1204363)) (node (lf 1319065) (lf 1144034161180262490) (lf 17181687900) (lf 1319065)) (node (lf 8412634141899923931268) (lf 1080989262411497550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 107764756799556) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3457387) (lf 122058542628890) (lf 1155085)) (node (lf 1433771) (lf 9371864810638310735902) (lf 1433771) (lf 1433771)) (node (lf 44535523106831) (lf 103363489062924) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 846758103201513484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 1026907583170199557) (lf 1153030367264423972) (lf 14161207443)) (node (lf 7583703057) (lf 9150548926545760272430) (lf 7583703057) (lf 7583703057)) (node (lf 12691900403601495359512) (lf 792716004433461270) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164280) (lf 6789095451536813932558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 1035930177937129530) (lf 17181425852) (lf 14698373275)) (node (lf 66524279119913) (lf 8855355991966666555450) (lf 66524279119913) (lf 66524279119913)) (node (lf 108203214782563297027211302) (lf 140754333990944) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195149) (lf 999881590580625428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3440975) (lf 936852086653059094) (lf 122887)) (node (lf 12148056227) (lf 1117024657037197317) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 107764891017284) (lf 16175177957) (lf 16175177957))) (node (node (lf 43433863667727) (lf 3424633) (lf 792721501521838112) (lf 43433863667727)) (node (lf 12685025421) (lf 8855419026968287068190) (lf 12685025421) (lf 12685025421)) (node (lf 16174948557) (lf 1022399588314824718) (lf 16174948557) (lf 16174948557)) (node (lf 2056437) (lf 7674566187574735667212) (lf 2056437) (lf 2056437))) (node (node (lf 1482901) (lf 95666571952174) (lf 999907980068044838) (lf 1482901)) (node (lf 12550840499) (lf 7527109350565335220276) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 140747555495958) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7852630109) (lf 999890386271125518) (lf 7852630109) (lf 7852630109))) (node (node (lf 846764701211852940) (lf 1026932871938015237) (lf 122058945577028) (lf 846764701211852940)) (node (lf 1414162721943142426) (lf 9150566947541339553850) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66528037642343) (lf 1044959919126413348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 936852086518841364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3293529) (lf 936831191771381782) (lf 335889)) (node (lf 11745419427) (lf 8043564129339985739806) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 9150666050922397696102) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 140750776721478) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 3473791) (lf 122058542678048) (lf 3288473615)) (node (lf 25841409253391) (lf 7896017207143898185774) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 78071970070542) (lf 14698602707) (lf 14698602707)) (node (lf 991349) (lf 104463000633356) (lf 991349) (lf 991349))) (node (node (lf 2214797335) (lf 918833289090400308) (lf 122058542809136) (lf 2214797335)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 17248690337) (lf 84669039837210) (lf 17248690337) (lf 17248690337)) (node (lf 141304358756543) (lf 122058408312846) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357615247) (lf 126450682937349) (lf 127558248546408) (lf 88521357615247)) (node (lf 12819226783) (lf 1080976068271784012) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 1022418282294476848) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 846764700942467094) (lf 155659)) (node (lf 8191210140627843104918) (lf 1026940570734198874) (lf 140751447720016) (lf 8191210140627843104918)) (node (lf 55530505150531) (lf 9371981929517390020684) (lf 55530505150531) (lf 55530505150531)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 3408231) (lf 1153009475872096282) (lf 1812062219)) (node (lf 11879653541) (lf 8412553054010376405022) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 693631315072991244) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 17181925598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 810734803405406238) (lf 1044957170078908448) (lf 1543675923)) (node (lf 131404458745999) (lf 8855355985369596788782) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 124804502618132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 1153002877996924942) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 1144013270325116980) (lf 999907981276004408) (lf 50031738740763)) (node (lf 16577454231) (lf 9371972909123995729972) (lf 16577454231) (lf 16577454231)) (node (lf 130307766132933) (lf 1022425977802244128) (lf 130307766132933) (lf 130307766132933)) (node (lf 3449251) (lf 140747018534926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3178821) (lf 792716003963699222) (lf 1597587)) (node (lf 11208532131) (lf 1080989263955099748) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 1117024657037197390) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859787) (lf 124808529936464) (lf 1859787) (lf 1859787))) (node (node (lf 1207006482650996740) (lf 3441009) (lf 8560226083593100328986) (lf 1207006482650996740)) (node (lf 11745452195) (lf 1035914782559551518) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1022425976460066828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 999880490532110348) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 1080950781048127518) (lf 1153049058962374692) (lf 1220629)) (node (lf 16174686383) (lf 9150566940944269787182) (lf 16174686383) (lf 16174686383)) (node (lf 51133398278171) (lf 124807187447830) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283577) (lf 999883789201260558) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 120409073868947) (lf 1116994970222804997) (lf 1044943977818423366) (lf 120409073868947)) (node (lf 12416622745) (lf 981886979388588090) (lf 12416622745) (lf 12416622745)) (node (lf 128108608413863) (lf 828752498033885220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326221) (lf 720657310145576980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171591) (lf 3178833) (lf 936853186164686870) (lf 1171591)) (node (lf 15369412773) (lf 1144046255673950320) (lf 15369412773) (lf 15369412773)) (node (lf 7047028807) (lf 8855464095949909688410) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 16846143678) (lf 1941733) (lf 1941733))) (node (node (lf 87420906365067) (lf 3219847) (lf 7674674284960909033504) (lf 87420906365067)) (node (lf 15906152589) (lf 8855464062964560855070) (lf 15906152589) (lf 15906152589)) (node (lf 16174948497) (lf 1022405085873045518) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 7231916387398939181068) (lf 2056439) (lf 2056439))) (node (node (lf 10256524826167014998022) (lf 1035923578652311557) (lf 1153035864956862502) (lf 10256524826167014998022)) (node (lf 1466531) (lf 8412553066105004310580) (lf 1466531) (lf 1466531)) (node (lf 17114587355) (lf 738675007928172570) (lf 17114587355) (lf 17114587355)) (node (lf 25502253148) (lf 7674638246268285353998) (lf 25502253148) (lf 25502253148))) (node (node (lf 103364428988556) (lf 1035940073541779532) (lf 140750777466950) (lf 103364428988556)) (node (lf 9224227824150619963546) (lf 9150611983537613340730) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500754985) (lf 828753597545512998) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277079) (lf 1044938477575929876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3440987) (lf 122055857733654) (lf 598057)) (node (lf 8486285992611741450374) (lf 9150368773764572102686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 137998105337868) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 138002668650576) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 98965106622469) (lf 882793494069411872) (lf 5435957261)) (node (lf 11142328842871013457934) (lf 8855247898978539700270) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569875) (lf 140752723230734) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 891789697939456012) (lf 958517) (lf 958517))) (node (node (lf 3825410069) (lf 963869285364187188) (lf 1153029268558086192) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1080962874132250676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752388227232) (lf 1044919782925426714) (lf 140752388227232) (lf 140752388227232)) (node (lf 9445881521099734106302) (lf 936853185627815950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282391) (lf 131950455947342) (lf 8560226106682844512324) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 8412679180088710447180) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789388489) (lf 891809489886953520) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162407) (lf 1044916484390486036) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 720658409657204758) (lf 548883)) (node (lf 1318945) (lf 1080983764853276677) (lf 1044957173300133968) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1035945568885194830) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811051) (lf 138001058070584) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 3178857) (lf 792718202986954778) (lf 11476770955)) (node (lf 15637815465) (lf 9371783745845017919518) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 738667311346778124) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347121) (lf 6493893502061884063756) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 86866653331461) (lf 846773497975144484) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 981880382318821422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108007568553951430) (lf 140747421278228) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 855766402102116366) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671579283) (lf 918836583665713159) (lf 122058139435064) (lf 10671579283)) (node (lf 1107989974287270038) (lf 9150666023434607001652) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003074085041039229124) (lf 124805307891744) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 140752387686414) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3342661) (lf 7305739397988488773654) (lf 172037)) (node (lf 12013854883) (lf 1144039658604183652) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 8855419057754612645974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 15235252316) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 3359091) (lf 140747823874074) (lf 13758472331)) (node (lf 12550758539) (lf 8043744273325080887326) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418185) (lf 137998105280524) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 855766401967898636) (lf 974947) (lf 974947))) (node (node (lf 1243022086067363844) (lf 1144001175697211422) (lf 1153022670817132582) (lf 1243022086067363844)) (node (lf 16174686353) (lf 9150611976940543574062) (lf 16174686353) (lf 16174686353)) (node (lf 1558296054712582170) (lf 1022431474689376278) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 9445854497302812360888) (lf 855771899660337166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684894363) (lf 1144016568994218042) (lf 140751448539216) (lf 12684894363)) (node (lf 136901614280857) (lf 1144016568389845050) (lf 136901614280857) (lf 136901614280857)) (node (lf 8781695141208057757862) (lf 104464611303460) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260687) (lf 999890386673778708) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3342673) (lf 1044939577221775382) (lf 139271)) (node (lf 88859811084653856798556166) (lf 1144050653720461432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 9371981937213971415130) (lf 7047094345) (lf 7047094345)) (node (lf 8523751535) (lf 122058944831556) (lf 8523751535) (lf 8523751535))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 1153022670414479392) (lf 6420178585566483398790)) (node (lf 1062946280492531852) (lf 9150620975343705309214) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5839151171) (lf 792711606386950158) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 8560081960708442816524) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 1080959577141149742) (lf 1044926379995136038) (lf 10671562903)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 17114587295) (lf 828747000475746330) (lf 17114587295) (lf 17114587295)) (node (lf 210015244697710) (lf 846777894545326094) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 18144022454287) (lf 1117004865827602437) (lf 140751448555600) (lf 18144022454287)) (node (lf 12685107381) (lf 9371981919621785370682) (lf 12685107381) (lf 12685107381)) (node (lf 66527500738601) (lf 882796793074057254) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408159) (lf 1153029266679037972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3178845) (lf 1044917583902113814) (lf 1384583)) (node (lf 3825541159) (lf 810734799580200990) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 137999715950628) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 15234465880) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 117656804573189) (lf 1153030366995988512) (lf 9731956877)) (node (lf 105015240155307) (lf 837765193437495342) (lf 105015240155307) (lf 105015240155307)) (node (lf 14094467220) (lf 1022405086275698708) (lf 14094467220) (lf 14094467220)) (node (lf 16712114357) (lf 8560226075896518934540) (lf 16712114357) (lf 16712114357))) (node (node (lf 5973155865) (lf 1026919677798285317) (lf 122057602564144) (lf 5973155865)) (node (lf 12819308723) (lf 8412679166894570913844) (lf 12819308723) (lf 12819308723)) (node (lf 843875) (lf 747685505717813280) (lf 843875) (lf 843875)) (node (lf 141304358969585) (lf 1044939576684904462) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 87421577519247) (lf 139647037456462) (lf 8560226107782356140102) (lf 87421577519247)) (node (lf 21475295264) (lf 9371909871923351961676) (lf 21475295264) (lf 21475295264)) (node (lf 136905372803273) (lf 124806381633584) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 1153049057888632852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1153009475603660822) (lf 1138823)) (node (lf 10805829785) (lf 1117012563415990362) (lf 127550328897624) (lf 10805829785)) (node (lf 15369543875) (lf 1035947767908483150) (lf 15369543875) (lf 15369543875)) (node (lf 1941731) (lf 140749837197368) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3309929) (lf 140750106083354) (lf 13624270987)) (node (lf 3959808043) (lf 8412634118803669221406) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 792710506875322380) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789224625) (lf 5534689831825006821388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 963857190736281630) (lf 936853187104210980) (lf 12013707411)) (node (lf 3288719401) (lf 1144009971320078382) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553853078) (lf 1022405086409916438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 999881590177972238) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 114361961513040) (lf 12550627475)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 1044923081460310048) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 846759203250028564) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3375437) (lf 999900282412793878) (lf 1220741)) (node (lf 10773132748219717271556) (lf 1080990363466727526) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035937878814244998) (lf 9150611998930776129622) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 925805) (lf 127555966140515) (lf 925805) (lf 925805))) (node (node (lf 1171471) (lf 3539315) (lf 7305658338692754096160) (lf 1171471)) (node (lf 12684976269) (lf 9150548917749667250206) (lf 12684976269) (lf 12684976269)) (node (lf 12396716465226540187664) (lf 140752723214348) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 8559964867118130970636) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 837765197262700590) (lf 104464745463846) (lf 12147925139)) (node (lf 3557187603) (lf 9371981913024715604014) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 124809469149206) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410180968632) (lf 999887087736193038) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805747853) (lf 963882476215304199) (lf 14899707996) (lf 10805747853)) (node (lf 172627285393450) (lf 9150548933142830039098) (lf 172627285393450) (lf 172627285393450)) (node (lf 62129454243941) (lf 1022431475628900388) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195157) (lf 792714904183635988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139269) (lf 3178841) (lf 891795195497594902) (lf 139269)) (node (lf 11342766243) (lf 6862972508620426952734) (lf 11342766243) (lf 11342766243)) (node (lf 15638012103) (lf 9371981942711529554020) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 108858295648326) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206178758790) (lf 3359103) (lf 140750106132512) (lf 783713206178758790)) (node (lf 1433647) (lf 9372062969021915398174) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 124807187382286) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 828739303424589836) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1144009971924451374) (lf 103365904891952) (lf 14429708439)) (node (lf 11363716797751741530132) (lf 8412634130898297126964) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1144036915530088606) (lf 882790196004290586) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358953183) (lf 1153022669206519822) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1288047087694594062) (lf 1144026464598868044) (lf 17181425752) (lf 1288047087694594062)) (node (lf 12819325087) (lf 963882476215320652) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404901) (lf 1044926379995193382) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211553) (lf 8560181044298291658772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3342685) (lf 1153049058022850582) (lf 1646737)) (node (lf 7046766629) (lf 8486313008707584557086) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 16845865059) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510795824) (lf 127558583386200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 131950455947269) (lf 8560226086891635212320) (lf 10805715085)) (node (lf 131403519221927) (lf 8486340039101441851438) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 140746884349964) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1035926879402246196) (lf 1153049059767681072) (lf 10805780629)) (node (lf 12819308695) (lf 8412697181293080428596) (lf 12819308695) (lf 12819308695)) (node (lf 1892579) (lf 1130500274231050272) (lf 1892579) (lf 1892579)) (node (lf 141304291852528) (lf 891790797719519246) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 122606218076303) (lf 1035945571099918422) (lf 140750776631366) (lf 122606218076303)) (node (lf 4765294659) (lf 9150566957436944203852) (lf 4765294659) (lf 4765294659)) (node (lf 8855486620552901755048) (lf 1044959919931719728) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457327) (lf 7305604289999667413014) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c1768653114b1d5c46f88178f2e1d76468874a8ceb1b9437685991719156e0d6828904a619ac5cb863f0ce62bc432983230ab62d541f091690ec6459a2adc29f05d61fec3fe87970f1a234440b874b0d6a0efa176c70704ca2e4a134c8c9112108de14f82ea835b094c0d6822f046e2bc4134866d0ce60bb45cd4521a59e1692176cb9717261c1c2bb86530eaa23943c788910b4a16fc5c686f90ab508de2908b85035a08dc329862d0c52094c33a8b9b0cd619bc5b88b97172611bc3ae876b06462294176829f16aa0f641e542ed8aee0bb4921d2430c352296335863f172d0bb62bb87fd111e0bb40638a830aba2dec38587ff8866169a3aec1ad005208dc2908b8505be19d45cd898b0cde2e4c5b8865304a61d7454180df018e3dd43b28f968ebb1c642bb8b7113160fac3ae814902be2dec385843309aa169c28788931166216a3aec397077201ec0c180db042519d65b881ad25c21d4c16f8521170a08bc329862d0c3a094c23792e7114a4bdc5c986750aee0b5418e868f0eba4b4c47288e7018e1e3c3c88a8311221ffc2d382eb094e0a7c8ea83df16a94bde13581aca5eb0b6c979c10106714b8638392e0914b06b411786530c5a187412983d916aa0a7c3ae88e311ce1e343c88817114a1ffc1df82eb0d7e0c7430d92ef85ae02f43228b64a5cf14845c281ad046e08bc12992ef25ce2e5a978c61b10e222cc45352e78cd22e4c38386530c5a18a430e92e705aa0c743ae92d311ce031c3c88a830ffe0bac14f8b5507be0f2a973c7070aee0f645aa875d24b623943c788910b4e10cc9738b7aa5df1d4c16f81ad0cee09ac33a52ed817a0b6a290c1ad0a424b861358b928a4318ac31485210e0e1c2c5cd8b7b09ce15642a0455b8c4e187497045218b3e06b411786270c3a14849768b8d0ab6180c23186f90b394bb62908b970aee194c12985bf0dda1694975c88d0f2e2344974c63f0e95156e0d6822f0c4e187437c85988a4315dc0d682370ca618a431382530cda19ac5788b9b16e21d7446f88e511ce1e5c3c7879111a222443ff85a7085210cc5bd871f09ce14843718a830dca031c92a82f28a43139c38f855b02be1482970c59924a616720d6d2e116f61c7c9748389035a19c45c9867317361c1c2bb866d172e194c314862704a6137c371875511ca1e3c44885a50b7e1be45c652e1835a19c45c9867317361c1c2bb8b710ca6094c21992e0a5d306b43398b9b0ce22e4c12984df0e0e15dc329875511ca1e3c44885a708521472973c3d916aa063c2aa8a82a5cb071427c52e18b4e4b3e448878f11ca1d520d6c98b04de19bc5cd8b710cd22e5c2d88af10ca6094c0d692e125ca2a0c06392cf0ca60c8c17852e596f6194c191875b11be239c3cb879111561ffc17882eb0c1a19fc253855523954b86329825325ca2a0c96792e0a5cb194c0638323259e0bc20d6c66f17362dc43348b970ca6094c38481ad0eba239c3c887ff25ce4b861ef92e4835b19bc5cd87090cd22e5c3298253035a0d345aa829f0eba239c3c887ff25c106b63378b9b0e122dc43348b970ca606b4973ca83018e0c8c96941ad8cde2e6c3848669172e194c3ae88e311ce1e343c8886d0ffe06b4972cb5525c70a7c970c32305d506b65b8862d0c520f4c0d68187170a4b7e26a846f0a754b760cd83d2a5b714d43a792d990d64b5e47088d0a5a71d7496982f0a5ab22cc3ff52d38ffe22cc47352d181be0374013807b02c14b3e3ff92cd8f22239c3ad52cb91521e7a964c3510dc6049c1cb52c7880610fa2d6c0530b5a0bfc13752c580820a1c1178250a5871efc960c8cf0fbd04862738542823f048408f86e2a57f0d1c1e552bd8e3e0582917c71d245d4aee22e84d0a57315942b186a8a56f4adc882845721f14ade22c845521fd4ad601f8181010d4ace2bf85b10c714ac637e8370a55b015495652af85120a1c16a52ad880e10f2955d22d0886116c22e849aa5531d141558638a18709d414190c2a54f014c1458086a54b14fc31c52a3854e1944950c4730c714a7e02a845f010d4a7621d8baca5371194399869b0c051f9e46787e69073233441c52998ada15a41138229252f130c04352958446155c2b65293902a20743cb879311a221cc948c5350a6e1acc3058750a51f031c0ef528d8d8214e2945c465010d4a269428751250f23443cb8815116e0efc30b86c2a50b182430686c3077e22ec4648818a507238440a52818f1a238a10ac15f042949fe0af851aa4fb15f42cb527b8e3e1b8a93cc4e10a8549de3a184730a8d49d60a381caa4e7198c23787550d7214ca938c8eb10530fe43cac79510510f1e0c783c6a4df1d3c936c60d077d49ae12792698afa10942ce52678e8a0aac1e852658e8a0d341e5525ba4b61e5c4689257102e1e34931c8e324c31d643ad86af0c0e1d2a92bc3c10d6a495a92fc8e324bb235440b525b902a237c1e086bb0eb1496619e83bea4af0f0c92ac60d0e95494e2318602a4a321ac43687970f1a23444718749249f181c3aa524d85560f3a925c745030e4926155924787b249161a683d0a487235445252418dce19143a5523f8dd60e94394523d831e0f0a91dc8232473238446f5237828e0dc291ac5470dc20f42919c4e10a8d48c62a384ed09de00ca917c57f0ce209b42dd522d880e11122fec7190ee917ee2fd80850bf9) (ReplayFast.packedGroup 6 0x2d9423484b3095a12ac063842908662bc49178b92835b06b45c2854f035a2e143118621269948ce31186210a8148c694188d08fff19f418e83128f2f1b4c3ba47498c4218743a441ad835a2d54310861d0f2e0bb446888e1102a21ac33a8a830aae1d261f585fc8ceb063c91e83c10c324a32176c63b0e921bb43278b8c835f063c29b41ad835e2e143cb8623035e2e140d6863b0c3a2dc4237855316f6135417692d90a6506be1e78b9b0a9e06ba28fc5770ffd0f3e5b88663079e19d443643cfa66a48c45b2851f079e188c3a292f724662e1228fc187246a147a922c26d062948d697392318ca20f3a4c3c0fb01b114d631786dd0a8d14c621985a2879f0f641e7451f8a3e4cbc29a43cf879e061c2988af10562069c5c2932d0a6e14ec2a486b30d722d9499e88a50c7e2e5c1979290879f14c457882b10e8a0f741e74811852a0ee2298c3d91022147c2988811030e1994997875a8a6314c43cbc5490f1b19445b245318a622a0c408854916ca48c44c381870cca1d6c46f88e30f2e1e34442886d017a15245b2849f0946119c20684250a762e3435986bd25da190c11d858ca463199491892cd1091261e408898b130e189431b82b5056e15245b29327033e00cc20d84a1037213da918c4b116e211bc06384ac9d1b118c04348118e8a4912407c47324651e463a2879107a248d41a9835526191f4646687d08f274b2c03847918e8a18dc15a82b7246114c63c288e30f1a21b41ef834d035e1d142a8855516e22e145bd846f09aa14ec0c385308f1f230440847858cca1d6a298c2ab07a506be29881af0c5a1d149234531835a14c41e491e88a6306b48e141af835e0f7429841af835e14c60d691e8835f0f7c9ab8b9b15e2199493c8b85035a2a0c3c2875b11ca239c474878f0f221e4c42c88490fb214c40a4932b26ae2e6c3329279170a1d6c0d692f716ca0d344079159035e2dc2407cb7b02923a344c5898704a60e6440792070ad24a6426182990b6a110a407c507244514c6913907d06fe0e2c8cd915904ee14c45bd870909aa203c287844d02ee14ac1d6886710272204409453189be15b42b48517042e12c421481dd16e214c4255480f89aa14323c2c7850e3e2dea3c2ca83035a26141c78381071a466c83e915904ee052c1d6880f0f0a1efc09b8ff523860f240e090bb03aa44429abc1ad0e8a4d5638c876ca6a7192435148a78daa0f2a30dc8a70c354d46335876ca69f19b4189534d89c2150293cc1a724f14d2e2198f80a6931c5c3b653478866481a9a2c7090eb106b60d68b85034e06b493c8b8491a71e344695343896619fa93cc74524f106b692581aca4931d1492453418c96131c24f52f788d6191497b533d8cc62dc299bc2b10c7106b61ec81aca64b109424d476183360f320d6c1ad0ec24cdc10b85490efe2d94263856a8ec3085c3bd933d0ec20aac8df854916ca02f497682d9051e0ce4264856a8ec31d1430e86250ec24c920d6c1ad07b20aac1f0874521ce429c1e581b3267f1b3437084f88ec31d1436a876107954cf63a282b107c619cc1e586d50ee94cee3289290835b2e6c0d685490efe2d9499d927126694cee324831d25b70aac1ec9291817a0b620d6d2910f1a209499b877b172e18fc96d8af107c21dec5cb83230e8a0d342fe8719035a0e541cf83faa5b71d141f186730eea1c5c5bd84d525b54ce6470886aa66f4cbc5cd853510d61e5c46893078eb6181c3a745358a6e14d43089306a52321b44699290a66b2dc4999c6630eb549161559244a663234c46a8824a65f237c47187970f1a23444369290a65b11bc5b8532b89be146a994c19b26130f7c3a29308879b1d141a683df07994c9e27184e500651fee96b87faa64b0f843ba42ed8e921bb41768b8ca6471c7c0af839c8a3f069c5c245198a3e1b4c28c53218ab64c7e383865d0ead169e2bb85a6a63b0fa43b75319851a0a1c2cc52af8afe160c13748a38f2e228c30d45738c36234447088a2835f06bc5cb8745035a262c2b983d905560bb432592af258a18e416a857f0b060cbc13748738f2621ca2b9cb850c4618dc98c8029006208bc2b9847aa6334c645b2931b8c8a4c5e2a49316a63318dc4c5898726220d543a2819f027a13941e9838b02594c5e98a874924e723443cb886b11be49ca98ac46f0cc61abc359875526274a04299452191aa21b20d7c3d90c7e06b429092c5045e0bb41558657069a06ba986c479262506be23387451316261c1e880a30eb606bc5c292f7033e4c345b241af814606bc989c47700654c4623a930d88e200ca940d28110d91486155930d16ca190432b81ad0a420bb45c686ed0e964c3e4698675a5021d6a290c2530a424c345b2864116e212cc32b86230eb6237c3cb88ab11a219ec2de8674a61b19442b9c3d925d9148632b85730afa15fc5c68b930e0e16fc290530b84d22392984c34d07a54c1e35c8754a60b16042c18032a6071c243aa530191b2210e45988428ceb19d43a552ff91a6235445652fda47222aa97dc4df0a394be623592f791c61e3443688df0f2e23442a487490d6614ca977c6570ea94b9e0d38b650a922e1296ec34d0e8a0f7c15892dca5c30f7c969c2ab069a1d1496e42ed8afa193c95441ad8c3a06b414382890c5a4bbc17652cf817a0b5a2add2d711bd0bb630e8627035a0a3414386750ab6)) (q (ReplayFast.packedGroup 6 0x2324404487f91922222410c82110fd20de4108836910320844504869904221a242bc82110ad20f6410883c90f3220444f4805910220123fbc8810fed1fb644087ec8f07233c3c14831919e21e2416c8cf10611f4e46787d28f0323343c047ef919a1fba361c8bf0d851e8e45e86c28f4322dc3614401905a1002038c7a300e11e6e3d080708f331e6c03847898f3201c200cc78900311e2e3c580188f0f1e1c00c47838f0600629f4c18f07821b041e186190d76184c3aa886d91c62354436853a8b1715d42c5458d8aea16329eac05527a94f4e02793d2a71f1d049c74987809e261a9c6c57f27194b6e32892daa467015491948598e8a2162948c2a725214d463a09350a6931d049a452bd80a24af22d6c2890b594c662be9318a58f015496353e78cc64c0a090c74302414afe3a292bea5370a6494d426f80a609ba220c0550881111602a8444887f015421f443d80aa10f2221c055088548b602a922c8ee31d043b8476f8e821dba3b9c7410ee51db63a0876c8eeb1d043ba45fd8e8217f22a2c7430a89150e3a1854287a71d141e945418e8615022a3c7430a8d4d363a1934c8473160c11c440b8b02102a06dc04f01b5037e02780de8b7715fc2dd416180a2058206ec04f01b9035e02780d681b3013c06c45998afa16622cdc57d0b3516e62bf85b88b6f15fc2db45b58afe16d22d9c57f0b6509460208250884f010c21343cb8e8a0f2a1e8c74507a116762be859ca7af013c9eb480f8e86203a9dec0412779165e3238596a74b192c9d245358e8614d2957c053255d1e063c08018a7cb035c04e93e3813e18e29f0c4410b02102437144e989d213ac01953df8c6218bc0529304a6af4d5c1ca53dda1be460c1f89162a7b7153c23d53d98cba16929ebc0fd27a54f56203843ea7a7027c06c53d185620f7418b53cf809e014c18a53cd8de617b439a53cb8b0618c412882d6a337466c1f89110a4ff155493f51459ef20b948a253c1876a4f029e4c711278f1bd439c473f85560f640da82d88e7b1cf4362873ea78b05f439c53c38dea138437153c18766021a9dfc7130bf20ecc39b53bd80ee008c128508b9fca3c342538fdca0333dd48ea84a723953cf6845901903b63cf29ddc6f50e694ee691c8884a76f1bb4321874aa76b00f402082daa47748ec1fb47d18fa206529d9c29f24b14b5e15d863891bf0f849c748498e964b5c46f48179166212240ac81710294ec646e93af8f2a0fd2990d3210e954eb619e835ca7570b5c9d4c63709414e9e37a939aa74b00f4020832f27470a9c16b53a18c5a1aa29cfc29f077e0bbc9ced2d510354e6e3898738a73300fc02184f6a72f11549b7539584e637829b7d36f00e14e4e37a9388a72301c49b780aea71f19ac3b7538d8cd216d29c5d28310454e2638987348b2f15f42cb48919122232442345978de617b42cb488b9166222a3d8c047119a1ec406553878e821d1418083eea70b19742d1479d91821e7403852f9a5f201c273ac0711cea08fa9c1c6ed0c8615d41b9823b26d6162a9c0c8891192235a9bfc7b1119a4df63ee821c90c72304431852aa6f705f4043537985f609ba9bbd3550e714db642f87c9919a1f229aac18326a922e646a88b90d851e7e3cf8070a6bb08749ae87cca5cf21843dfc8cf0f7d330666092e70b7a4db29bac33d06bd4dce229852aa6e301c4054936fa6b21e6a9b6c6ed0c8615d436c86c709ea10342c4936b9112232446b874aa583043c0a847a7a5821e9a9b4c05100a60e729b3c6f11177232445d86c2a6cb133c04353639182218a9b0c8cd0f614d7e431935d91821f829adc85126b3233c3d35357840e0e629aac105010d4cf60838086a66b02e416c4cc19c8a330436786c70e71283e5088a0f010d4b3603882411ceb1f9c3cd4cc1a5ce17dc14c92cd198239d2997c6d90d8e13e23cfc79f026222a43e152cb8a563a2603892cb10c939d631486a90db218d436384f509f20da40c08043038a0b5c12880310046109c265808699831b6436392e5259a4b9c34f8e75063a178c1cf86331982127c74452f9a5f21e72996c45502ea14ac260930d90c64be646088529d134be42418e88a5f31d046018c0925324c7a973c6cf0d8e1cd23f4c8c10fd14b3636b86290d8e17b435282c10b314a6691d83f4a5230cbc946c66d062d49360b481770a190f3e1e183cf0a7548ce27384090879229e1ce8395024605f40b044fd84f608fa27bc4f70d9613f23cbc7430a8a150c315879690d7102420184f490b30f64926481f836e43921a9c35506a64c421e7c81f105621d20d7c7410e2a19bc3b741ad835a06bc1ec8b54835b06bc5aa83cf173606b431286210c3a0f84453876e9097232442c478d9106212a176c82b103d06be3c6865116ca48cc5cd928d05da2344470886b0a9e2e142ab846b035e2a0a946c5490a9e2e12919c64f171a1bb43258b970c76195c452864b172e195c3c6865116ca18ec3848b7b0eb64be42a68b848f1b1e345cd928d252248cc5c252918ca248d691a8b64a51b1e345cd865116ca13845c29235a6362dc2449c8b311251e360d686210c3a4d520d6c1ad0c962e5a0d6c1ad1736195c3ad878d246a2e1431d92f891bf237c40a87578eae491e35d83bea46b138431186210a8206b45cd85511506192c5cb8b710cc615345bd87090eaa239c45988490ca2) (q (ReplayFast.packedGroup 6 0x16fc12c5539889e1e72a9bc085067154d631f95338dde1d2aa98c71d0ce209b42da46d58c4618dc16a439b80a605e4130808687270e6c36a8392aa5f05c4087850702a554b632884a0aa57163c213552982521b8aa93c02f087954960878130aa470ab401955218f822002a8fc089015154761198250aa37164412855198b261812a8bc133001e02a2a87c06d00d2004400a950eaa2b1eac0575513870a0dec371438987121b8aa88c2410f5b1fb43d6550f81525436a598130aa1708b41205509822204c2a83c06900de0b94045825701564d643f855058a2610f2a81c8b30f9654063df8130a9ff1fbc3f247c58fda1f12a7bc08b29ed53f61a58032a9f7022c06654f9a9b61ed2a7bc0cb0f664d6405554f5812603dc06c4757a4724a0c3ab54f38dbe1b441cc54f1a9da53be30d881b11ce1d5aa76c6b70d7e53ae3aa94e9a4be0efaa73c28f04a13a360218e8ca9cb139c28d54e3a7021622a70c117029d537e0c083690771537604780caa9b71f340a754d9854e0c52a6bc71d0b75535622a8e70897b09cc25e54d3845a0962a68ce611bba168473f538781f60c049c388d4a99f1c1c98f930b1161533614f82ee829b116c0a654cb91122392a64c22d047d531e214850ea98b1d141a6927aa95f0d34a5754c381f20372a60c133297f1efc3e554bd8cca1d5279bc1db1e6d52ee404835ea97309fc3c954b78dce1d32a5ac34d07c25274a4f54b38f561f0aa58c07b067152be1ee82b107a552b63808758a9271c4ca4954ab84da0e72949c18f252552a607784c126b602aaa53c6450e9d52960918160a7ff0ec49ff530791d2236c98354a3831e495aa50c29f2479527e38c83e10edd527631683d2a9370d3437154938dee524aa4cc6fd0dc54ffe1a293fe916f1c6433988b6a92f0d3c13743c7853e0f1aa4ac60d0789524e1d88738a8f751ec1e25491854e0b6218bc2a7062d523e1538638a91b1c3439a548b8ce60f8c3ba5489849e0dd2a43c147256152161478338a90711bc33384aea80f1beca0354818e1e16eaa3fc429095d4f9632293e4a8fb093c2cc547b8c3214da935c6f924d551e6377874ca8ef031c33382eea0a3075482847a18f422342a3ac79d0f6951ce31b82d8a8e311bc063866709594a4e94983c0a8df1bf40a384f8a8db1be422d8426a8d713e427b86f9084d51a630c853aa8cf137c27c5465a5b214daa31c41b09e9518605e814703a1517e1a38370a4cf0f64933545da0de07647c6545b849e5166327859ca8af069c3c8545588e6512297cc651017a128a25ed2f90979029e053848ca8a7190c3768750a57f027406f42b785564afa15ac2b5056e4c9aa28c14709ed513e12382d4a89b11cc9a652ed8bc24bb2a25c7150cde1db2a24c651017a127a928d2510a66182c30887510ab61d52a23c1b309f1511691c85330c221d52a21c5bd085216caa20d1910a0e410aa1fc4e109e950f633885b2a8770cf4a1b5439880610f2a1bc74b286b48c41e05433838213daa18c66f0e2a16ec2d9828d0c0950be1148570a85b137c27a542b83aa4162a14c2b301a20c5aa13c42709e9509688090f7094e3d02a11c82b082d5086208883700e1507e3748588a83b2234461541ba20e43dc283901ea83322e44715417873e0dbaa0ac09b01ad504e46988c4a8230a642ff48958dd21704393485d88de135444788950a421e3442e853b095e076c287540f8f361fdc12a43cb85620f2aa06d3e50a6d502e19e83c0a813026c06f52ed8c9a4bb28cdd19b22f9501e127836ea80b416428391dea8070a1413b88c6a803109427a53ff8dee0dc29fec1530f921e229fdc6f924f94fe621284df0df213d29fbc64d26494fd604d80d8a7e719cc386876ca7e311cc2a053ef8c8a1d4298ec64d26394fb637393eb8c8a15249e193e5a5b21d429ecc0fd01b94f2e40b8870a78713549c8c549270b11ac2995379852e17fa9aac46f0a654cb62358536a63b1be4976c42524f94b462a684e70a814b0614f83c4a5570a5c301450b9096142a93fc0fb01b945568aa85a123fd053620184408297052c0a688e18f021e2246fc0352721235602793e4919f15f49e548a7a6d2229a466c0f3265914c638585309193015495548c78aee4f62460c71f24fd22fe3a193c2917b1d0446f48b78e824c72459c049258122c62bb93849153014c9bc48a1852a4d5227ec03909f9227602892d09137194497645898aea16222d1c5770b45090601c8240848700e4121423f807208fa209c03b0825104601d8410882b00ec20a40ad806a02b2054c035015102ae01a80aa815f00d405741538092054a0a8c04902a105560248154829f01240a74133806e04ca064c0470191033602380cc8197011c06542578096095a12cc04b04b10956025825484b7012c12d4137806e04da20bc03b082d04d601b8134826300dc0984437809a10da21ac04d086916962bb85a4910f235444347a191c21e82446c8e111191f5647087d4803322a400c4835915220d23fac8a90fe91fae45487ea8f5722a43d5488391522272401c8a910051ede45487b690ab22a442a483b915220ea3c3c8c10f0d20ce460889a9057230441947f391821fca3e6c8c10f991f0646087c0901b20ac40647db90561f6a42ec88310b91f6644187d88c3722cc30d489f916622c2200c8c90801222646488c69013) (ReplayFast.packedGroup 6 0xf2e1a683caaaef18f4abb56af81f24fd2b56c17b2d5758ecb278546ad53139c2ac8540a4171b9c45251fb9f1a482c25391faad4f19a42d95395821e4e52a92c1652a494af695e963b0dc55a962898160ad471e4cb50c8650a515a7e9ac9680aa53191c2cc412b825654a2b4ec4832d37022cb4d52698c9a49a2b4dc0e301555a6611682548f4f1e9c055565f811e597ab4bc20529e95a560f994f4ad271e4cb48c7e30439556607e80d885bb1204aac965285a70b4c31282dcaa03149ca808860ad1f164c30055d1aba21492b46c45d08795a2e07c80d8ad13574c12845918dfa1642b43c6c5070a0dc2b29c0ef2ca55a160779683890602aab40c08d015559fe0b381d526ba0542b3ec299010d59ee2708546a72b05949ca567983ca5292b3bc12502c10e3e1c3838f0dc54e5609887bd0f924e52b3ac10f258559ce08d820302c159c61c083770dc559be149929eacd74d64416966a927713842a14937927624dc043566d85320ee2b35c4850822004c0555539809a54e200ec01d0042021a00dc01b003e021ab34c4850155599e2028426aa1f01bca8782410fd21fac3d487c30152003c098436586ca0942b32c2990c01598e0b69508812f025c04c8638acc3164c213565f894e032ab2ec1db05ca0322b2dc1db29b91e7e01b879eacb300dc0b884550f3d595e0fe9414acab022cb29c481015557ce32595f2aca300f407f8086860b1b9c3a542f985f20c1431c55478222551ab27c1fb294959362838150ac97020404185af0c05592622f85af27a954662319518a6bf08749af85248b23164496256478096113c2d096458f361fdc12c5643807205ac0248459297159060b3811703aa4d740a7563f822258f60b8813125ce1492b1dc511024e0582b1cc02b01b558de139822d048558d614c82910b3158ce32484a0ac63027417c80daa58708749618130a873116ca1c528b82124a2ab17c2fd04de00a406d562d8076114c3c9562b811e03226f5cdeb07e2381ab10c6312c4158a61d895e6ac4f014402994f2ac4b029407d80d50671588e027807306360ce2672c0e519c9588616d961505b1587e33c8d90a72b043c0a74da99b524e546e3561d8f8604c2b0dc0f70126035ab0cc0eb2c2f023405456158afa160ca7356139a060d6c6da4da984fe09e46d45611845a39d2a8bc79d0f321ea43df9516ac1f0dacaf3560d8126036ab05c0eb011a580ab04c07d00f60ee2b03c2e519d958160418085077137e633c8df8a6db05449b68524ac0702a43d3c7a7043958062be857f0532180404183b8abcf15f42c195e69cef38543918e76abff4a0c40355fd809a012469a55fb8da21b742bf8581087e1472afcc3a516bd57de2be858305260942afac29305ad57ce19b86a8abe321e43cd55ef88c2109aaf6c33505321a92af5c8e324ba0f026ffce1d07e237faaf4c6d10d92119439a55e785220942700cda51c420fc470055e5865e1a92af1c083010217faaf0c87505da0f02a4ac8d911a2227c94194950cf5577e0d281a10065577632b95db8e021d52a3ec6fb28f9576605181290361575602495d51e453a267448524abaf20ec43255d580963d241c58f78aba7193c93e55d1906a2192ae7cf5507e23d7a1c4d2bd071157362ce829324f91076326841d0b39572e32882daaafb1ba4abe55c981f25052ae3c6990d1e18e2ae2c4d50a75570e1f085fcab8319a42f186a2a82f190c2e09416a933137ca4c46ad8a7621cc47493e68d571ab430e86aaab7f192426386a28a6315dc29855bd82f60582addd2d90a7156e63a894130e4956de44688d0ab6b236444f867aab67139c28b55b191a61d2aa4dc713293556be32782d8ab5b156c999549b8e8a526aa7ec2a9055a53f2934c6f924d156ae2a68120ab5315349f855a78eaa184c1df55a5874a4eb2ad1c5df0cd21a8aad0c66b26911e8e30d87a2a997532c3aa559f874a0cf445c88c50e4d56762a7876cab371b4c27187352b33118c213559789ea13dc36983690e71565632b94f0ab27178439d559188664f9c473958f902e12aaac6c18f28154e2e9c583f4ab171d0438c9589868a1b8aac3c4250b2d56162de931ca4d71944935541791ce239444588890b161c9c11d9416ab07061c92d558186da13daabfc24f0c9e0b52abec5d10b1155ee1a5813b06e1548e16e82d9048e548aabcc4e128dd55de2df8588aaeb1b4c39d494192822514a2b8b08aae7069c4075571884a13eaa3ec64f28f955be2fc94f7a732021a3ddc1db29ed08fe1ad823e824b049c09286e2802f005c00784a7019610d441e87baaac719c41895481aac61e22099c10f0265128e2ff94810c09127625186230939551e22483ff0262551c208556d8b42095aab5c2492ad3193c2cc556783a653d2ab2c83d0ff1558e3e487ef029e09540e982df01ad163e2c78495084d16ae2d5843eaac3189431b849eaabf1a443438638aa57118c324952aaabb01340249060aab719bc3ba48058f36201419455598822555e41b87aea2ab455491254b1810252c2aaac14f002a0952a9dc7e90fe608b4a9d55538f664d64054555186720a5414b873caa9f117c221554d8d8a1b4c27c554b8e321db2aa4c61d0c56127aa47c651291d551e41b87c6aa8b05c4a8455438e321dc2aa0d2832a7f208c1fb553d83860b5a966c0390b9216fc966553b8482)))) (q (q (ReplayFast.packedGroup 6 0x5ece1f890e4af6353040a755c38b8e1c0c393549d869a0f84a4e95c2af5f115ca3a57ad8cb219f2bbac5772ee95eae0c3821703955ea63fb878aae6b0d3cb9a56c389665b0abd3c3e729555e9614f83c2af47055c0c257a1912614c2bcfc3db017a558499d579d833a15442a1579b8aee197c30d579989ce1b8abcbc54d2b655e5632f88a2af2705640c246fb87b61beca2d947d049e464ca03963508c60b4c05c92b4af2315540af820eaf1f0d44019578daa62315abc5c3e729e95e2629c861907855e1e32c977caf0b061cad557838e0a1c9abc0c71d04da0e62ba3d5312e8e48ba76ec0f32c813b6e76e847f1db55dfe04180810c095df6259867aaeeb1c2c45d5771833a5dc2125c0bd2eea092a9c5c29f06464e2c1df57278b7a51f21a4c3492e4d5dee33787150b695de60c783ce90bb10cc42e8530aeef02cc0e6577587b6089c0a09760ab970a5c302807f0671092e328862d2a92572c9da824b252d5c9e1549726aee7188c31b82daaee3153c3cb576fa9ea0732bb6c1b1023a0742bb5c67307d217f2bb4c02f0361522609581b0a3271beca444edfa326120476f52a18c924a82863c0c71eb93d468638f5103b240babb3c46909195d960dc82daaec7091c16d4405880a11eab86c28b07713d9e82581d91ecd435686a970d207d5d8605e81d0856f0f5415b53438cb24d0abafc5c70cf95d7632d867caeb7178486dc70f0b693d967b290db03b241221e5c3dd07955d660ea90c6aeaf2b7c1d28a84aeab1744ba7575380aa10ec019575184da558aa55c71d29555d3e2e38c5eae9b0c4c4c3831aae9700ac06c5749ab9a180c93e53198cbe10cc42e85a6a4a74c642cc92530b394c4e98184d526255d1e14c845f0c095d1632586a8a89f0aa4a27574384da5c5c1ce8395005e5d060be8160ae7f09b438e9531072a16f41cf8726ae7b3d7c1bf8f22ae77046c0b057398ba25afab9bc0bd04460732b9ac2af04ce08e2919d531245e117c91992ad0a8d5cce9db88d1250648e43768643286e0f0c35d86130ea95cc632186ed0b155cbe38086e7104a208c4699239249e1d2ab5fc65b2d7d5cb627695df0a861514277972b88f200cab94c26b047113b627684770a8154b623980bd2a595196235854928ca514ab93c24704715c960cd9723868e499a94bc4c9252d5c86325971f85560b52a4fd49f0c5a5b4a3ffc6712a6209b42de87feae3b2294b82c8d10c265c12b8dc2a70c9618e2b8cc18f0eb61d6430986110d720f3ab8bd22f2a625c5622f843cab53139cad45713869a0f42a73c6512b96539c16c52718cca0c8c938875aa81b11ac2a4940ca6cb13349b252cdaa6648c49d9414b8092052a2e5c5cb259955be2fb956ea8db137ca3655d188a657429afc17526bd59d60b39674aa0305c4a80564784f2591ab11c0772c454b0e0b692c2aa770a14a9d55978dee565a9f0c05527c110761ed841cadcf1164b7356bf8c7e5afa18cc1db063159fe08b967ea4171c04905566b81d659aab2ec08f2cb91eee07187ba802f03a400b55918cc65642a76c60f29d90e6e01f839a919f187c46756e188b25b82b6ec16f2db95b6e23096daa67b014499e565f81d2597ab26c16b2c9959560749654ac5f03ecb1755ed8c9657b2b88c16d026155b613c956c847f09f411f48958e062252a46c779291910062bc8400ad1f0a4cb4756ef88be5bbab74c2932dd1163e232858e8b57117c2d5459588c21652a8dc2932a350d961488364ace705e4b39551985265462b30c4632cc1532613994c8aafb18f4abe56218c3e5882298c65f0a61568e32395a2aa0b1174a8254fb81c653eaa01c70728054bb637992ec918f1c1c46348b382ca22ca458c707116122a614488a8917b1c6445e55d5808e5752b06c0f72c19556e38a955aa8b71beca2d570f88ba4f52660c62119814b1e22d92c6ae1b07647ae570b86464ec4a9a56d387c249921a5c34b2da50d4e9888353033e0f42ad2c6eb2b495c2622c963cae0f4e2c9d95491865e5242b65c2ed11ba1d32110c70d2d95087e110821f010d5c1694183be883b1bec127889b083a0ab41548033069604ec1ba57038c0e1834a7557018ce216dab7fc2970c09166e37c859aadfb220c43256fb88ba110ab47c4632d1d5be627884f30dc507de0fb93f4abaf575c29256f78e3616e2b7ac20527b15bce024816b0f3958c613c85872a15555e3798598882703ec06d963127c5019e0378067015e555c20956f185660c349f156ef8b5e10fab76c0fd2dd707fc9fa56e98b260942b73c2852dcb05dc3ce56e38c961a9ab70c1770e4614aab6fc03b10561e740068410a82b03eca0a56dd86b604da43ec7ab10f9543e0eb962a80db01b4034950eadb7010c0818497010e009421356d981fa036a945c29725155b5e05180a10c715b5637c9528ada70d240194595892a165421356d1867a4eccaff835ea8db553427c84f728da1472b67c64508d61524243533d82f64cf2b66c45108fe5746ae88410ad971ddc9a856c9874a4edca098894a553499c95496c78346067c98256c585f203ec46a56c388d2121ab60d2ff0cfd5afe191867cad7b1b2c3698738a9f3117421f4319acb6045ca7c4311863218b418856bb8cb60bbab5cc5e12a615ade5a2922f18d55ad62ab855315515ace37788a4ad5b05ecb56816109de1502b58c2490471) (ReplayFast.packedGroup 6 0x63745eb877917aa1b9cc6f5325b1ba2f5c3bc8bd50dce155cc678bbb301e18ac9928ba527d64d345e15325b1ba2f5c2ab877b17a61de45ea863f301e18ac3a49325115a63964698304a64b18fc2ae973909624c945e558e3b1ba4a545eb58dd9762633c5dd870931ba2f2c376864331c3198c45258dfb19e4fac5dd58dd976263745d2931b2e322f0ac6ec6f9084a1934ae684f7134a269c0a1929725f1636e3be93ccb1b31be42cc58d7a76e2f2c37c98d50a9250045d258d5a76e2f2c4d289a70e9a1bbca7e8b50b1a70c8c1fc58d1af3a2f0ac67c4df11816206c40988d179563362de85d1263a2f2ab08c70d0ee9555613996108f9b1f343f99554b197022c06458c9845a591ac63c40d09ed631632484c70d4d630e212849c86a7194415583d9113602f4212824906a61282c60c6fd06e9517e1eb81470dfa517ac5fc4d526a962f622984552d9d560693484252b0162ee09784fa80074db40018e88b14b1924c5254fd87b6051ca2d98b12326107ca7e58b9821e1e7ac5bc2a7065e0f6cabf58498afa612299bc745266d4a863a192a0acbb039cb2e40178896005ac0ac6473029169e38385a6a9cb1534a7241a98c6206a2b94c34f2e51523637a948c86cb08cc1b2548180965202a0bc6ed282d62d611198b38aaa15b2c58c64f07b6051ca2d824f05b6464c20f80b3069562be03e8604b15b177c98e58ab82da1e7aa00c4df280162a6ace86d30a814d262a9934891c318ac2a040c588d212cc32c84ad0956030406288e0b0171c54c0558a784c661cac52c4c70d51628e2638568a7e3153c9f858a18c1254cac4ec0833139627e62f947d1729627603d84d0b0e3195433d55a18ef656829e7c19d04191b56325971b054e4e9419793cf0d4a1aa4c3886d4ab43154cad0589b853e0efa9a1c641268550d6a1a874cb13311647445897865e5b8ac4ac403084d624e37c95d2abcb192c33695e4b123195c33d52a38e8615fc33892a2b02b19a4c0a588f884a54b2c46c6f928014ea69d4933aa6db05ac9b657e18cf65f84244588b8df213e20a2c6fd09ea13e42108144b11308bcb7458878cc62c5abecc6452fb1621631584a0b107199414f861ab0b7616c40c5881aafa61de20684f4a5034a04c195719833a61da0a2c145010d4fa69f4925f2e31238621588e0b0ff0a9c336832f062561f626f946e8c23184429d587b8cda0c52c3cc5c70a6161de2a8893ab0eb188c31586a4b0e71c6c33885b485730ae41628638b0e30a4c9b245b78cd216dac37c5e50e3619a421c85b2b0db066406a8210b0d702d423a849eab5f0aacad75869818e520ac33d7031149618614f9860b0cb4a0c9d958638c961a92c30c3bf24621d42c2fc62b0629617615496e8b0b720241ae5859aea616eac2bc63f0ea1615624d84652e91614e14a92b4a97752ec46b5851818e5332a21c4690cf6510c255584f853e6102bdcc5592f7161362e385a2b097195c98158498afe17ec7485847867a0d82affd5ff06c1611619e870129d7199414f94ea86b3162c1ac8726b08702fc18d58418cce11a445157d388de5f4a285c50b11c960fe31682d8b07b12c4256583b8cca482ac1cc64724f960de32582d6ae5713b4b958540ab4f48e494195a6b06b099cba658338cc61d52c18c64b05b1169e32e85a6ae3b0cf4b81971d2a653dc60638f708f430cf43d09532b05f18f430d582d8396074404a81b0ac5f0a24b17582b869a60760d39266af1f0d3cbc756a9ad5218acc0e5829a37a47143919182ae7705e4b9d421587ce0852b9fc3e72e7d4e3638e938cb04f195cc12c63f11494a069409354a9db185c36188bb05da2394ad346178c2e53b2109c213041e026c06d56cbad964eca99bc66d266d5c6e336971aa33344348cc83f122f55e562bb846f2f29608e05d849eaa6f01fca9b5821874a5c2ac0fc3a52da160762ac9348b0370fac3b7c7190edd606638c981787d64e3ac0ac5df0d4d604e7b9905303b24392bbcc46f2ef160461ed834705564aa444d824706a5603e1f585fcaf63043c0b297b0b01b0a9c44d4141868a05041d78370b01719bc2d9575d86465d72aa0c3a52a824eca1f6c7170ce60fb2c04c7952f911576191980887db15741f658098cb619fa969c7170a2d235607c88d487cb0f9496958078ce60fb61f68774b00b131ca2a5803868a501ac00c22f05ad5ffe239849e89d715dc32f846f0c3504b60ae84eb02594c262ef95308357203446e41a98da20d341ef930903564da40d49304affb05f440857fba8fa1a7437d57f985065a4abfbd2832fd15fd622c96a2afe70f9c3ff57f1966209b462b57ef87b65cdaa03c3db280d5fb61a586e2afd705d4b0557e98c2e1afc1df54e58e225392bf3c14904a60e7237bc7130dee0ec439d57e588ae5a4aabac6cb2ae95f8e22b879cafc316f4206927cafbf1c3c2d957dd8096011c17857dbaed62cb2becc4690c355f5e0ed8f90afab1fcc12c57d38cce186abd7d4dd02e65ebabe8c5bd2a615f3e0c3940aaf9b014c02a85baaf9718dc16b47f584aa1fd43e757c98646196cbd294cd03ae0fe2bafc6552ebd5f1e042826e8fa71f2c0cac7d303295f16bb58af0af87069cb9157c1830e52ba9add35b09755efe1ec9456af7b08bc13757bb8caa171c38185a4af731c5cad957b7834e56aabdac18703c51e9e04680eb0f4d)) (q (ReplayFast.packedGroup 6 0xef4bca57f78e96236446897f731e515ce2ba86430ae64eda40ac81507894a2635e86b10d6e1afc94459358b1a64ce43f88d7276d53a62bf857d0c01212642499330d6a53a2c99c7550d5e2122c98c87311d221d41769246b25f16ec2da84072e293e7e19e93b30dde616a783cf9f03b23c1ac96c471266d43667b090d903b24112c95d04d03b23da281acf5703b240d2308d2392672135430893028a3f197c28f59298e0e2292928c709114914de26a870924a10dd62378536814f19142358549014d0adeb9181a3033e4c141ea82b7068e1bf43a2945f028e0dd412393272ce15e663a19798b24f169c44884aeb24b08ec0978360b2471b0435c86b32e0b5c0cc3397050e95648637e8041007e0dcac8fc5bb0c0a16d2c8ed23131351bee32786fab2371dec9a8555580965552c8cc77b271d4d4e3359352b22f1704298591589aa063c29d52cf8ca24b3a1e3c18f08de63cc40d8871251e0f1a960c557300d4a3e360853a8faf063c237928f0fae148492e853b0d824b02c89c18724655df632c977ca923192ca4859118c92131c24dc473093551d619387988ff7196ca3a80470ff5643e0f396ae9f1b440ca618f8cb21b1704458590b91a248e4aee577d8ba25df2a22d33928896426136987eb20b1c04c8259078cc6199457b5905a76e640e46892390eb164069db98ff91a263de9419239248f1d6c3ac8613248d5f9ebf3850eb1e70a7cbe957b98ef65ee2c76c4c70ae1605e3bd9816b1d7239c3c254c1821e0594a6054ef8cc611a4a7758e78b7e2b5a2adc55b276d635e32b875a8ff70a7c19193b70ff60bbac6ac5bf0a612176385885cb1a3061c29d5871aa6e537608484d0a99b16fcc3854758646196c31e8575053e4edc46c88d111ba4b5444f861b25061e5411b94cd0aba5d74bd283f507f209e407484a50ba653740b99474b19b5e94918830484971944125460588be0a4c302581190ea21cc17688db29451a4e34986388497092cc085881809a012c2d347d18fa21ef2bdcc66b2b3956e636586c50a9e2384ace53378c924cdaadbc7030c7e171cadc552d8c7e5eecadb8750a91319dc3bf53f191b2227cb5f5335a5b214ea992c70d27994876191934297af1c4439d4bd5883654b25e9c64b26692f0eb6b9488977748eca564bb1838213e25d2d4b32a492d46013816095ff026c0d849a5828613da3ead44d0ac251520f0c3a507e907763ea8bc3176207845e981dd134a2f543bc957917ae2d44ad69534934b07845e987d517862ec427081dd0e421dfc2a793f1174a12cc4d2946f16a1269631f953511b2227c2ae89a4934f13842a7854112765ee4963970f09ee06cc2b549a5aed62bfa3eac1dd0faa2f5c3bc8bd50dce634447198d511b2235c468884310124ce44d28ba531ce4fb42a4846b177614ccc3e86c109ba48745a898bd074a58f41af49a583ba1f545eb877917aa634446298d5115a1b9c0f08bd3134a2d441d298cd2d7e1c9c57f87052ed6154c5dd49a583ba1de45ea852d03c22f4c99289a5134e1bf4c4086e109ca0f6c37e814706ea0dc4c168291044e08a4043842109ed63565ea81e117a618fc18258d183c22f4c31f98e48fab07845e986570eb64bdcc688ba483c307743bd877d17ae2f5438087d517861d6497b8ba5098e07823eac1dd0ef62f5c5d887d5266507860ee877b17ae1df45ea87010eb2238c97b88d331e62e920eec1e1178607742a78bd70a9a2eec5d887d527cd2a46253906c8fab1f5447188d30e961bbcabc8b508fab1914c7b8ba483c307740f0818731da23443ea98d717751f563ea81dd264a14b427f855e8fab22dc0ee81e1030e154c5dd84d5176211bc29d88750fb61f544388817264a2a4457f9471179712c42b847d597624c945488217116e4a3c57f41e1a64a2a440ee98d511b2234440b92390faa2f2c10b822931d62eec9a28bd7176222dc57f80dd018e520c0f098fd8a0e3e3ac75c55317624ccc5eb58e7b1ce63aa5e5c1dd31aa234491c98e726722f2c5d298eb8a924f0c2998bbb0d7263aa5e5d67d179563ee2b8849709ed2f2ec6a88d9102e222c5a886ef31ee4c9454889a5134e194405e8bb10392050c09e98f9179663f4206858d0ae208ec258929728e22bfc15398fab1fb19449928a91134a269c24e84a109624a5c31b931128e2091457f98fb86560b5ac7cc6f9084a1274ae69296b1ef18fc3218bd3179663c626398c3817a630ac6ad8d531e263d632285490e9d63560ee856331e62e942a498d4b1e74edc05e98c3179563c65d2967d16a21bbc05e874b276e18fc5e58bd3084a63be263849cb1db4ce491c98e70a761ae426a8bbb31d7154c5d8983317ad639e2378bb0acfb0f6c93a41dd83ba2f5c9928a910e3222dc9a88aff17a62ec406383231f2e49fc8be425b88ca59f20eec753264a2a444d289a731ce2f0c49d8bb10cc647a43ad83ef11d20b7c3ec972d0456099c8ac825b0fe21efc2b68187042e06cc0ee95251fe963a67cb81d920f9639e9138549174a6344c518bd2b1a3195c3ad88e311a654d45a893b731a1637e2de98deb1c70e943758726b1bf0e7cc6ec7130e7563469358bcaa64b63745eb855731c61dec3bc8bd317aa18fc1f5932515fe19cc3ba86c50da663445d28305310323644459880b1a363745eb98e307d6155c9928aff0ce61dd436998d131c6) (q (ReplayFast.packedGroup 6 0x3ec19c96078da21b7c18082fd072938de36f86c907b60dc4318861f05b206fc6f5cdeb1b0d293e6d0961f1af9170e36886c90e750f1672186c90da2170a096ca4f025a2f6c529823d8c4e18bc36f861f255104b62be857f0da204b411e83c5278e17ea11ec57d18c608f4378812d0da21b74364877f0c861d2c39d88d90b7a343e44585c5b0ee162211ec12d0da21b2411e83c50b871cec3bf43c58afa318c2bf8c690da21b24b03423d973204b436486df047a0f140a38372878b15f42de8c630dbe1b241b69382847b1b2409686df246d04b62be8c630afe31a4096823d32962e6211ec357025a5884af38a53149e18c42c18581113602cc60980331c6e152462d81a10a6904b60969949076258a41da857d18c615fc634823d0b8617145cc82c7052a0f140e08cb58dba1b2427c43c58afa318c321833d0de20e7c5268a5314a2293c31785830b0260f40c381bb2bbe316cca68cb50ea2343c6cc80eb11a205b4941879d078a1ea415280a8b29b294c527994cb07b15f463186430de2294c527862f0dba07242a3812f18b660f4ca6c5491826371e94b9448847b2e641638295073e294c52786dd0d9265340438447047a202e23184f4847b15f463186f1067a0e7c3218a4d14a218bc36e861f197a371c11e99531b42653c689983d06be06ec40585471116316c2c48549081a128460959538c5e1b740db85471ae2316c0c7822315b9653e0b680eb0f3a1e4c3d487c30152003cb88594d863a0cb4b838b42b29315f4631857f18d2052c2e0994c825b15f4631857f18d2652409685fb02961704ca7412db2920ec4b14857d18c62e643788a53149e18bc36e86310dbe187c2c1858105ae02f40de80b3038a151c609803318b604b4ca8d3eb1891653e31786dd0c62187cca795e705ae02f40de8e830a8e304c2a48c5ab29f0ec4ca6c77f309165262be8c630afe31a4ca4994b8762052c2e085fb1c816526318861f2bce0b52ca2c0b32609581e39b814b0b823a42130c6270c62098418a4de1ac0e3782ca0c35b2235610e2be9842b27f2e6c5c785c1172964f6312862d0d49642e2a98770b0ab2b7c56e85c715b14f4633693d0b087137c37c94c48b4f4c7c98585a697b3137c5ec583da9761d4293dd78f24f55fb638687792b395f0632286e70b8e56d49f752118bee17e40435201a4223e442539200ab6f1b9cadb57b5a432481c2538f96acdf24fc0638910abb701540288518a91711a4ac854618cc6576aa00c43303b931b633787152f99319e88785a121e5318631f990b060931662f197de835706ac1b04c47817e60f2617c0412cdd21f6055887d0a9527ae4f789eb006530465a0876c97b31bd4a624b418c564d3256dc713117d1566283907c824315640904a4b84a6610a524c17d2c9d2166917886b2e2d0f9615583d92da50bc626a977482970bc45ec814b10b22b6c1f293e918b10bc60a583e518b2292c524993f25ee238c60888d306a66152150c40d025e13da0a5cc6d05422f641f0814a85d30bc430982e8854331b442c8adb07ca316438c814b07d22d041508c2f0fae085c5cb84d5188e154c2b64b97853e5de242cc85918da0fac0a54a478cca212242cd2e117b2648c42c8b970dde0cf4a768709319e311a42cc7530efe0f6c8e083db04460f9462c854928c230423edc54927dd0f961f28c6d0fb630bc331854d188e1c245258a4909c221645ec875511c6234c92d93b7030e318493b8547182218dc322953331622e5a42cca4b14925efa3edc93b030e0f9463681a717b264fc471925d11a6495a3bac39503f20e621f2c54f09da0f9449d818709c211cc60886450c56153c5258a490e321dd4bf68b970dde1d2c468928328160f845ec43e58a9e4d32150ca4b14921d9c1508c5909c25134276854118225fb432292cd172d0a8614f94a105da23749db994118c2152437c8c11280230bc62384d52ef1052e38c8753148e2164be08c2f10e221d462392d5102e224c3ed948b17b20d341f282530a3e319c136955b1682155c2a7866715b63164063947105e2520c1798321063e112c217829b05420a740a597b507a5522e3a9885910e6236c43a82ed291664f492b43e587ca155cbe087530e32216443988db0e820d341ca839d114e05f41e981610c6204949db994487cb5f043a9871929162f641a6949d07ca229abe0c7190ea6154cbb5948b319e2f6456d97c1293965063a799410e99651e2a7972cb28b1be463053cb88de62fc9e584aeb287075c7ba59418dde2e5c3768c610c8a49ac608593fa66630bac2ad3b718c12166636885917b26154a45993d8aae153c56d818f18b1522e6368c2f2ab61dd4633861d0c56194c339857716820a7cc9e88d911a25f649418c1131365134a4586b518b2318432197f6b27b0a7c6338577276e3184a458c110c8a5f643a5881b0d6a626ac2ac85917b231b4617993d2ab61dd4633861d0c56194c339857716820a7cbd2881b05da5f6446e8c11276e3184a45c6f9084a615498e485998da522c42c8187327a5f040cd8adaaf832d0461781d3018e50247ba548ba9165f04c9ec5530a9e311c62c92df185d64ee98f930b118d147e385851eafdb1bf43a1862f08f25fb2135c66f04d6535a92fd25f27cd60be2ba982ea73b0a7ca3b939d247964e607d8338b26f13949939311016a1282bcac4d52eea) (ReplayFast.packedGroup 6 0x15f42bf85a50532580430080790275169636e86c90b4a13d209dc03d016604ec98245a5830216940a383b88b4b189c2be8581010a0a54c62842686d7189c30f86a70e661aa2020c1ef0afe010436b85a5115e0dac511968f0ee9288e0f780410dae16944578367047a3902457c0410dae1694318861f07b60b6a2d2c1ef047a04b436886310dbe187caf3960105b60b5c2d2829510220cbca6f817d1a260e746a283ef03a64e5236bc12d03de0104b1486d70c62187c16b832f115e07bc1d8823d025a1b4436e857f06de014402a8993148a257c4db851d276627dc50597a1103522be0f7861f0c6258a409682d7063a0e7c6f1877d2732343a36bc33713690dbe1da956e80830f640f786df0c620f4411e812d0c5e187c0d382db276a0104b638e832682289c2a489de808315f42bf80412c525b1c03c966483df0dbc0f788af0d921b5c36e84f894131c0cb6449b58c62187c16b46d79bd618c430f86d6931f0a3413742f185e2235a457c23d025a22bc6d6495d81660b6a457c3d90dbe1b44096836f058e16941ca832f115e18bc36e857f1c420fbcc90898f148625744da935702be1bbc9d9833d0a82282440c82f114450dc614492ae83df04b42bf858314ae0dc40f74dad9c821a7472141ef94ae22bc1b79627025a1b44313862f0c621b7c30f839503de36b46f883ef276a4aa26f8c12d065e295a6d6c8af03de589c0e181b724920fbc9d285c494af187c1b7863105aa0dbc52b4d1984fa0a046d6436f847a04b41b796152bee34621b7c0412c4e04b436886270c5e1b7c30f8e37115e0a3c19792af072a0dbc0af99489a3337fc6d086270c3e1a942b386a6847b04b436886c90b7a346411e877d0e6d37366e883f11be216846e64dd19ba216847064db5838a0b5252bc6310c3e54f2454c497084d1dd636e86c909f50dc6144832f04dd0dbe2bf8583115222bcb1386d10dbe1b24b0a82c105860dc408d973b2ce61dd49ef423d8b7a187c0968627047a1a9c26685bd025a08f41b74a37a55e0e521b7c6270dba15f42c086c9318a509a11ec57d047a04b468c8a3718ca589c313862f0dbe187c1b787231c0e0b049548e2086df04b42be857f1c2638cc1d282c11c420f54c9f423d9a3237e436f86c9047a58541609236847b0dbc6da8d191bf215fc52b812d1c4234642bf8a572c4e08f21b7cd192c4e0dbc2bf8a5704790dbe11d8d191bf215fc4578a572c4e04b41b78e21ac4e1b4436f832f066a0b1c95785c507290dbe11d857f14ae18c436f857d0c3e1b241b78e07327e584c08d994505b537e66fc812c94af290c2e08a569bf316f430f86271bf134662de861f025a189c68c8df98d4e1b742be85810d92631426694269a3334646fb8147196937de36e86c91022060427c4d19863a0e7c6f193991a31378e2be8a391b934ec49db4d19825a16f43be8d0f8c4e187c35195e902124f02457c6d10dbe15fc2c18397115253ca433c1bf03664f7a2e2c6d10c621b7c30f82d70b4a0cbc19a839907de60f40ad820327bd1696318861f05ae0cbc19a92ae8a6b1c2c2d243c58b06160429a41f98dba1b2427a412d83f20f141d8812d0afe219c2e285bf172a54d446b8809076215fc2df8b950de2290c522839f0c4e18bc36e86df0c3e1b2427c812f06be0cf495481dc8b8b1b24433863d07621b742bf85c5172a1bc4a9a8d0f11b11716433863d0caa171468c867c8b8b22bc43f86dd0d921bb42e2486787620e7c4334d198c3e58a436e86310d920c7416a92e505ad219e2be8b8f2a6a235c40486ef0afa28e451b86270c5e1b7436f861f0d924aa427c8bd1025e4dd21e2c12d0efe0f12409cdf91d05202e14692ae84c301fc03e85fe83f304b40fc8d1910ce202c2bf857d03f23464b13812d0da21b7431886df0c3e160c2c086c90646204c51b8b3909f213d423185ff05260a3413082d70732024c08d8032902718fc2de86dd0d92204a433c57f0afa16f436e86c918be18f4409c6ed09ea1034c998588901719546f38df70b7a18fc33e88af115a09a446992e90d5e168c22681770afe15f42fd87210dba1b24a9a852b10ce204c1d68271101617fa68cc57f0afa07e436e86c910164de21e2d8490afe0f1229ad5df0a6932fe0dd813d038a4f7a1e2c3c50ba2170e2df8c6a878b15f42bf974f18c907e636886c90e760f14318861f0efe170c0fc82d5038238020fcc3c50efe170c68c9627007e046c98286310c3e07e405981c105b507e62bf877f025a3a441e285c31a32589c0fc815f30aa00fc08d9305011238846e48e431b4a0b1c10d8cbf1ca202a41c587a92a76378a0fcc11b007e5cec7348e43058e3944b3981f927bd39a670081ef1ca1346636886310dbe187c2bf8583072e53cc45482d50daf071416b45c38dbe1b241b9857d0afe3a446e48e211a320d6cc9f43c58da21b7c36b857d0afe160c36483c504a24b140428395073261dc091815d02b64f842e1877f24ce0fbc7488e211bc639a416f96b6b0ef0104b13930501660104b1393050b0615f41e286d10dbe4b141cc839504a20214b0a857f0b025884c3b93df0406170c3bf994b05be10fc7488e211bc639a4b5bd93f074a1684b5b594b8c4e18bc36f861f32934aa41f758778dbe1b441ca83c901361dd413083ee878b0f6c1e2583d8da21b7c2bf858304de0e543ba83eeac3f))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc01c98c8847b373411e495d8da207e402186df072a37c446748138da21b2439d8e771026052a1b8cdf307e2383a11ec57d0afe302c60685d11805051636886dd0dbe145cb9d967330da28da09fc0430dba15f430f85810d92109c27c986b027a4c1201fc03f196a07040df86dd28de588209dc0930136073a09cc11726d900fe0fc8371007e333c65a857d0b0204ec2318427009e010c317861f0b06365c0a28d91093e115407b80930066043408d8139027e347c74695f702d609c414682971aea35e46be8039045a03d4a4041458b0215f409d8d9708c6109c23e857f11521a6c963929b19ee32542ff8d8f1b0635f4138804d089a05dc11e413b809e04ec23080fd028a32d4c29895d1b41051645489b4827736840a28d7504fe00e402780430c62187c6c88457196a365c09d8d7d149e03d467796f31a3e046c982809305ad33be07a804f0086214c6cc813d09824c142418093192904ee6c8813b01de325404980fb01b215ac1048d88827705146ba8df11af208b407d8cb51b2e1dd46d08d9108ae09fc01c804f0086160c2c0813b192a024c019810d0236347c0b59480827735e40258d971b42364422b8d7504fe00e409d879310ca33bcb708d8299df36846ba8d79007204ec1168295256a116cb238d8e827735e41168d971b4205dc6c18295256a116c6c7813b08423534046857f1b32120c05581471bee1de43d4877d007a1fcc60592712ad926d64da8145996a33bc6c18da1028a1b4436487751b2e1cec3918cf305860b040e64cf38c4e187c52786a7029533beb078cb4828b013c02186dd0afa160423080fd084e257414881452bcd25766c1857d0b021184213847d1152325436e86c91b2e13e43ba8d4d011a02b43d493632dc10dc601f83711b49213e3d588648f770a6495a4527ad1e0b5a1b8ccef044653d42938cb4807f07e401f837103f202fc6c38cb503f222a4293c1c11c0d0dc62bf92c71b1e129c6c8857d0b021184213847d11523254b4d87a90dba1b2427c936311523254071803508c2010c2be8583028e365c22683711a3e141cb79816b04e2149c12887211aea53a413f8da086e3051c05f80510f7500fe0fc857f007e0dc49638d8e8f7732fcb10437183f215f42c0837108c222a4213847d1c8632bc05f86dd0d921eec69a80511a0613e23ddd69b0f521f043dd95251ac606cc6854197832e25721b8c1f9017e361a066c7ab015100fe05f81f9109e03347128d870dba1b2427c817f19e638f42be858108c2109c23e969b0f4a4d84a7d82df115210a405f804319f600fc0d9813d028e4f7c03b86d10d920ee42b38734807f15fc6f38e1d06e2374409e89e9007d33ee1b58e3d0afa1604230842708fa5a6c3d2936129f60b7c9ac87a901c600d402380430b0633ec99e92af028e09446d48799101605a469d4cfb808e02fc03b82710f32202c0b48d3b023600fa679ce3d0afa1604230842708fa5a6c3d2936129f60b7c3d4935901c600d402380bf0afe160c1728cf31bc209bc14582711c3a202c73f4cf38dba1b2422782830f3239c4454804319f633cc02893df02363412679c8a9008633cc09e93df00a637740b58d2499f73a0c0d98cf38afe160c67d8cf304de0a2c0b48cfe9d0706cc682ccfb07163412738c12f09f139a60b298b88f731fdc3dc4e3d9152158c65c4e258afa160423184271c4a1b442be857f0d92159c26385fb28221ce2712c57d0b02118c213862f289133de2be857f1c49202e22696e4819b15f42bf85811b2211844548427192a11f401a808b01c602ac3d487a526c2033416f8cf7101635e41728d7d1c4b1a7c9bc4cf79b42365c22780470dba1b24b7384f91b06583c6ba827f2de6347c1bf8d88909f213c6cc81f9017e12c46c3484f817e12c422581f9109e33dc6c3cd87037e32d26c3c62f0afa187c2c0849f084e01e465a8d03827a00fa67bcd4d19ee340a697c6770bfd340e0748c950116120c9ad80aa99ef06f46c3484f817e213c36e85810afa11f4364842709f201e40218cbf027a00fc6c3484f889603a425d884f26c2597c074808f0976213c9b080cd05be074c42893590156596c42987c1030e18c436f8cf707a238f46978e251c660fbcaa285532e76340a67bc6dd0d9233dc5d88c9499ef070c6cb9545038a33da728c6430dda4c82721c57f258d22a62be858108c222a271bc17b2cf138be283967e9c57014402a851c9c435c341ce4e0d9486309a703c1472c411dd602787749bf34d64b0b4df185120bf49574deb8f7e54926f1c3012cad376e07696169b5b120c0574d45811602a2689c30124fd343e02582790f3125760cc930490cf18c430f895c807f00fc4334a57807e32fa521c5c10b7e052a511c1d503ae331a457c67d25fe4ba23bac03f0b06160404d811d00651b5e31f864318c50bc637782f083df07bc72e413b8276363a2d2c5a508b2115c73645a5a9aa39fa1b5c44f089a39fa11ec0ed11bd07be73885a11bb504ee6bc85a11b4104b6100831a82034b9c2954041874a5c1a01ec04103de08f40968cb50276169401e84cd06d60b1c720403d8766060409686270dba15f430f86c9007a1a9cb6d84f4807b00f41cf831d0202378c9e045a583de04b40208cb502760ecc0c0803d0dba15f436484f52db60dac08082c724224a7c02789f71c5e38ac2538cde8277) (ReplayFast.packedGroup 6 0xc6a1f6d69b094e4d6a186c0fd257502762038ebd013a012c813955d0ca2192c32785a520f616c422e83ed20d20c344e945b1813a193c3258651008e3c7caae989520b616c483480fd09a116c6aae804b204e0274325864f0b4a41ec32884071d7a0c3424089d2880f101c023960d1e3d1696146845f0b5e17fa203c04b204e011c78f830b20a90fb622e845b20d2120482d430788b6625204ec0471e3e027407c901b01f640c4025902720aa0df41f8903e813b011c78f804b204e55746a0830701390c362e286792061027606d802b0052027404f92b32f8e10fa183c0471e3e012c813955d1a8234fc18382fd061a5bc4818863901b2592483d85a507da1a9ca98970e87db5574203846713da16c41f6971724590fb6023804b009a10e41f68a3d14a2197cc9345b1ac9254c49ea45a5808e3c7c02590272aba003402c8d411a7e19dc33c906908ba134423e906f0b4a0c1c1868639255a123c27f95d120b516962d280db0b6211d404e86388c3f0bf419c45c58cee012c81380471e3e0bf414499388b4b03f422e9639087d104e17e962f0b62104a2c1d2c7314e50e22bec85f0a49053e3fa814e897b52ccb4043c583b259d21cdc44b0f2508f6227879283f303ec6f14197801e1e7a0a2c0fb2dd504fe088879e80870a64746403f88aa12ec9868524807b00fc0fc80430dba15f42bf85810d9200f4231842709f251bc0a1847d2bee051445481b90176288c09f94e90bfe4a7c028804f008a014c390867710ce08f40cb8e6d1b8639846748ddd089600e425384bc832f23346b28e5d1c5e34da0a2c03d0dba51bcafb81f908c6187c2be8581084e18bc24f8cf70c620b5a01ec03f03f2010c36886dd0dbe15fc364803d08c222a427c8143078a01442d2814501c203c40758087191232849638df1052a0e54b0396732dea145a0a2c1f9008600f445486dd0d92118427c813d078a16042c18051006602242be842708fa00fc2bf814500d605d44ae8cb32c1e0e0c96380ab1b863774a6887a9045a5f520a2c1f9008600f445486dd0d92118427c8143027a0f142d285810b06014401980890afa109c23e946f0b8a05143ba819719da33a4644973b08b202ac27f836b909e14920a2c5810b0607e40218051006602242be8461084e11f436e86c909f222a401f86d10c4e18c436f857f27be03f4963808706d609c40a2973b0a2e5bd41cd8395052a0c4a0a2c57d03a608140a292c51026233c0268d630f4e32ba0a2c6d10dbe0e54b078813028a233e3cc9359015632e22e2c05103f204f4454803f042e010c36886dd0afe0dfc2e293df258e59cc28b96f50602158470045c58eea06ec66f45a583f200f436e86c909f20f14028946f115202fc52b9620878b07e401e84610dba1b2427c813d028651bc2be8581084e22a402186310b060f1405f85a5277a32fca7345a5807e03942bf81f908c257ec0a6836b10ce57f445488130b4a32f46598c8d195e3264283827f1d1116960fc88a9102600fc072857d0b021184213847d0086189c2c1808b2d361ea43d2879d26c209c46d485c500a60b7c019808701920424a1481d91a320df469543c583f200f436e86c909f204f40a1946f11520f140dd9620878b00fc0fc88a908c21b7436484f90afe57ec0a6836b119e010c2be85a5078a4ef49ef45a5807e03ac01a857f03f21184afd814d2bfa15f42c0842708fa22a40218583009e03f40198087011209c42d248cf991232cc6468caf0eea141c648813983aa04e22d2c8670b490dae1b58e6108b23992433c17502ce34ea2d2c7930f321f8c9ac821d015632340ea8c90878b204cafe8ced19d2334c6448cc719c611640ba827f01d607be2838e88807b07e451189b5007a010c317857d0b0251242138cb500f204f465f886726090516026804b1bb100f601f814503f20dc4027813f03de00f43bc8a3683df07bc01f814503f20dc4027813f00860f1451186270c5e1b7431886df0c3e15fc51b877d2552077465a946f027a1dd49828093119e5894c80857d0afe31349f48acc83df4c7c47388933102293c0fc8e43009e288c4da85a5007e010c36e8cb528de04f498280931026233c6f88da903de534407981752595293e0a281f9009e04fc3908a378dba51bcb024371842e15c20a2c1f9144626d401f821706e205142b84a23810a01dc09f49b58dba15f42c1946f04a10dc665a803f047a25742d281f906e233b46748cdb19a60a143918039144626d466f81bb1995288e026804519c6116c09f49b58f265a8c3f184ff043a074cb9d8a2286e332d401f823d12ba16940238371136a28dc6b48d711aa20a1401c879310ca5b8251bc5a5007e257411e8cb506e226d402381bb0372390440982850f262194b708e32936b011c7078e151c3a35646d8827f037200e43cc8ca526b25a724aec17502e6384a409c039006a32621b8c047007e07e42bf81d706e2087416f87dd0fc64d8496385c50f2600e46df965f1b79171613892af1b510dc60eb937f2a1d08f60798ce4828b32d40fc804f027e021436886df0afe160c0a294f304de0c2c1cb41458eea00fc10b804f0b02160c0fc8043027a00cc049813f010a15f436e946f04a21084721814512ba1d9c1c5823d2c3e49242e2423d8da21b2439d86270c3e1a9c6ff837101e6204c11e8483195e32cc6528c99193a)) (q (ReplayFast.packedGroup 6 0x10944e186450e961bbc01c803711ae2344404923906c60e7caba96bd0bda1de450b92ef144127c64f88a0da03628324f8c14709ee1b841d886f70b260dca4ebccdb0ad9269e4048cb506c124063aa88e324ba234c3a686b524dd21fe38697b890834c043a8448d883a28ec52a848d143a153c276887f140627c4222884090ff269c52a4841806a00e421991ad224a0b34778448d883a28ec52a848d13ae194405e89011a06210480d8a3090831be42128e9101065d22246c901006a00ec322854908d61234420884310fe23647778a311d062614377875094771c1c51d8a1d168227c24a7c6450a9230344a74b41a03628c448098332636238c4eb8e8306a626146ba89ae9477197438389011cca26bc80d87551462238c92e88d31aea495c4c2818728fa56ac2de89f11426280a514c4cf066e1aaa244c4690c8212cc2444a139be214c24f3c54f16825fb24e6c039007647b42c9912692fb1c44bcb494f806a00ec2358549091923f601c8037308d10764a789cd203628a420e81dd11fa0d4a4a7c8fd147610740ee901b1452253c4be86ef13ce19143a588d910863c742a48a12929f0aac01a803907aa0d1ca3e824f2afe3b2c88e82971b2e4bca20ec9e71476253c333829f203628a473f897d083a1ac435a83bf103649acbec89cc883b406c5148a3b129e39fc4be829f13ce199c47e905b2fd240c446c97d9083940c680d8a2911fa40c282dd01b145239fc4be88fd05da2374818c74b0c8a107620e89cc9cff00e401b86ef27660cf4aff4a3b807200dc80881dd1cfe25f4377833d035628ea73fd01b14520a9c73f501b8c864edc9c08eee9cff23f473f4a139cca284a808c3d9079528ee377874b276e4ba43228a29147663c44e64f378a9e513278ec03500765d9a606c84318193bbe01c803b0b1b1bb42c64eed822a04c276ac0ed04ea3b3e9b78dda9d934e64ca3421fa732087a75ed39924f53a469cc98f884974e641254353a7320d4a741d39929f939fe9cc98b09cef4e64c2c4e6da7325e3a734d3992e5539969cc97be83534e640d44e61a7325d4a72ed399252d390e9cc972c9c834e649b24e3da7324cf220ed39908390d2e9cc834a9c674e64a2b4e2fa732577a712d399251538769cc9522856b4e6415a44e9a73213a270ad3992781384e9cc937691434e644504791a7321e42707d3992621381e9cc93269c034e649534dffa7324a7a019d399006507be0b581ee947b37fc51e9173090245b251ec485147937fe76a8ed108fe3b3a443c53110ba223c50788872e6137de051847a9be7147c6f8d30b27cd0ade9cc82b69bcf4c3c9744de38ce619bc1374de182d6141c253803e873701341cd44139be2104a601c33d1805202e026880a9bbb00e4aaa4dd98c7a5df265ec4b31979374637793ac9b9b18acc97485d8cbe21726e3c6e72a5904ce0b281329b8709ccb4c4dbf8e2e642a2c0c581325936f607198ca82831bf40a04db18dfa55ea6d4c6fd2b150276024809c83cf079cae44da58dfa546a6d0c1810e79366637e94169b2f191cbfd4d918e3a5d0a6c7c6fd2705362637796ca9b0f5ecc8b24d8380a6588a6bec6cb2b35316632096c280271204b6f87a9015600240098c589af358ec1c4439b81e60e6a6bac8d324ba0cf493695329ae3193c37c842524d208ec1248361317635a69cc8425326d3596384970490b713542879483102e216a093c39d072a049cba04d63a0f23e4c0ec910c9ab341e40ed8f929aa3075c78e4d4dabba4ee4abe4d4189be331a69fc62b289134ee02a80510e224bea69bc5ed147134d636286cb0a3934ae76490fb090243ba692d4551375347e28391f49a3305d40b987289a17418425390689a0b015402790fd1e7e129c8794d03898e1dec33598a526a60a5c67fccf719f71274679ccf30ae133de23184250c0133ce0df84f6810f4e6405d80870f76089cc7d43738dfa0dca677c175043922d60be963b2a2520ee41d8ef5089a3bb241dc44b08aa3bba3c6c78d11691ede1a287b684b74e6412d47b78e3e5262065c7b71076032c009843499db0ffc224841499d30e9409b4ce589be1c4428b4ce380fe01f43014cdf8e0a196421985c71123168c44884aa99b71384a23893a99a70e4ca4b8396999f5584aa4849d05ae164cb714c558e021c1c62a4ccba3923dcc25391d2998f1bd427c4cbf8cb2227c40b84b3288532f62348659095532e6172913e996b0cec56d4cb38e224eea657d0eb07e2462205bc651055a02dc16b4ca5807252e2650c1e52d5d05460b58150993b2074176887311ba14e4305874e84a30b4c16c823104a119d699c92830ce932669cc8dc6992b433c79a84a72199324632385ed2aad32369cc805126f532262f286a298b300ec24084512841313630e862d05b5303646c874e98174fc4a9a4c038dde618252bc63f2599293e2de977a948f0cf4c2d93b2947b120c8b54a37867a53aa511c63f12b927b646992e893a705dc74449b58cd231624aec29f148d233e94c875a919b195c33e48a9809239a2433c6f50efa1cd2427c04927f91676323859c902715d49b347f58a9e5daa3bac63f0e9d1b7e322940c8dbb076c80d46d1a10a3cdc80846c98de65162318c65105ad18be04580e32aa6632a313c71f0dfa0d14bcc45c5867a619a2d8c05300a21b84369839c880f014c02786370c56) (q (ReplayFast.packedGroup 6 0x138c230849728fa109a7fcc14703a251bc27b86e109c6118424b823da326109a066c04d047900260b88459026e3fe43e180090199472633c831d1df2376c66d48f383b223ca8b6c0ed22d945ce75f8ddb200d26061a28980a2db585c08887a90f8204d280ecfb111524072459c8b3297e54928b5c47f2a8d44be046912788a20ffc16e512585ca18ba85fc04d009642fa88ad13704ea456a846c6390a7e2f0a7fec2852fc53ca638d851c9e2f3ff484281d91e511b4636881d703aa3c5a064c2e501911b7679f86dd03aa3c7a79fd08d0dba3cfa5d2cba5015143f60b7879ea1f73d542539170a1e73a742538ef2a1df09f41409118a1db114400950cf852e37fa866c41b006542f60c79339250651a491e47778eee4c922bfc6fd0afe1c74ac450818ada15a4837c183020e096a834c46f0cb215ca82dc6370c5a153cc54503188b20a1439196a2a0371b3437084f49ff300dca8b4fd781f207ccba5843c9e5f042434f846509a116b611785ad00a6118c2c982b91c1e599a796c1232e81049609295bc9e4b141c08795009acb0cf43778d649e3b564433c8a128a1b49341fb816702ea143236ec1d70db93bf6792908103b23fe2777d121230a0d6c7e94eeb82923cf40ea81d91e593b2e87684851d8d3b0622a852a9d4f03eca7b4df19be23aac0768fbc9be303bc07a8ea49b2f014402983929a07014c14694f69633196c32c86551631336e84c90b10cf242f265ac4332795303680281d91e5d0c2618493d70c711d1e30586b30e8e14ca5a0c2232a9a4d5c2b54a3b8e02638a51ac77d2925123623b847900650ede3be848d13e251bcab783b72d7928c60c3893a945b0f84aa14a1db1c648fcb84835e941b48fc3938459140f0a0c74449f5ab1e21c24ebc34507620dca4e8c0c718652736468874e938719c415883dd04da52bcba6809b063526e6149829906e51056229841493670cf440949a78bbe60e24c0c3db290d25f605981ce92e3088c0e8496d85525ac20a6c71f0e3a05324a7c29505220b4a47fc03501da1e4a47ec0ef2d011f36029822f1c85053e3279556819309d43e687b50192003c008814e91ef07c4b9d48f381c64dfc6de47378e1e1784379873691df1c3c2f493ba8f671b041e04195832a1eca476c46b0fb61524add48c7b0422d22458d82114e5221e35a92e88be71c7c995458d850e5ef2132c2650bce4e32252c04b2f52370a246c8670da651ba1eac3d52e460aac1a391930c9e093cbb242eba5120a7c31f865b06461d3c46c88d111ba4b5444f861b25061e54b5d82eb0aba5d74bd297c907f20fd407484a504f25eba20ec6ef11f906ae2f686a2800b123400281aa81771c44c6d4007807200ec321858c800b10740028007129e14b401c80bb0b7a17cc2fb85f911621c1c463983311ce221c4459731138d231e4a7852d110e26e2458c94f0a5a221c4ed870d2b42605c4dc89bd10ba244a443c77d13e200e4c768227044653dc4768d3b11ee221c47a45f3800a001c80d8a2c817710740028007017628b43218eef110a48e4a46931f149902ee20e8005000e1df405d84c71a7e56fa2cbd12f224e168488a40bb929e271c3218eef110a48e4a468cb313b626f432e9302800f253c00389d111e61df42cb8c910bda4f344f8873d0846553414892b4800f1bcc212931d0c9a561cae684f70be623fc0a194f701763a42002c94f0c7e1bd4002888511a23bbca9a8007010e23bc4b184250c9a49a4446c2491ad213d2043c3db28de051c3709192800f271c4bb8147006a00dc1ed80bd1d4d001620e8677007600d401b8005000e1de4a4684352822118c7eb8eeb038a46a2003c007203628d2003d239263d001691c894f000a523498e931f13b50016446894f0b7a001400384350ef217cc2fa85bd0dea00ec01a80870a6223d44dc84251c2a02ec77540878e8200f404389bd09be59c46df4087806a00ec21293f91dd623dc04340058caa001221ac6f50ef21c3439c400793b64fe4503853113e900164469239000e001403180610e0e60cc98194bd118e22c421a956504a925a6230895b8206134247ccec11dfa141c77948f188c213420d5c48d0dea107447c9579287e4b1c4be81ab12e2153c47886550c7e256c4b68a070dde64a24add57912e2153c37a895b12d2263450985bd2711256e31f86ef2642406c38989f5146a1cd421989cc91e355e40d584e1198e050c47888ef141a2602478c1ab12e2153c2708cc702861bbc47888fd1cfe201c91c931f120629344ad89f12ade57924b8c6f513ad23c64b886ef11e2240cab993210c8a23ca4b8c97d03561384663803512e226cc50389f51c6610cc0e28ef292e3197438386ef007a00e401b8755134e23920d5d5790ef21df40d58a4d11fe2604383865d0dde171473289a883571bd4a1f9579007a00e401b901b15b60cec4b886ef035654d24b8c34f12ee23bc20f8e2f1cda11e4b3d48f9883a270ca378cc712e2050c37788f90ef21df45108a170e0e1974c1248f992e21bbc37a8039006e23e450b953511ae20241b1839f273523e647c8a0d93e255bc4fcc71310cd27c6267942e938723e437a841d0da627c44b889c3028627e450b877d277e39044338571045255ba4fcc6ef007200dca9a88d711a2202491c8363073e5af43bc931f1441270e377841d09be27e438584f7141a) (ReplayFast.packedGroup 6 0x40b268fcd1f1d493a5eb4e917a9a3f3a5c76b8ed11d6603a468f4ebf81c63c2a75cd4870dc251ba74ace991d7203bc0748e949d733b1c0718f3a9d3303ac07980e51d3137c68478f4103b6407a68fc457115134567c581d920d923ce0b388f295ff013c07b94f6937303947c549819f423c222e9cfc11f7a3a9424185d2915f051c57f94868ba73efc7de8df11f3a3c146f08fba812b19dc04a83db028e26040e886fd28de13dcaa688af0dc2118c21289b9290e50442e987331c26041425b955093030f6c05e88af828e51bc27b86e109c65984c60468388fa5a6a340c227045253da2ffc6830c0e1a022f0c63f0dce22ba004c981076200222e9c3db028e51bc27b86e109c6139423198c1232659842ff80bd2676194431697cd1c3916562318403060e178421f40b18162042a004c009012b19dc1ed8094893f1884319849e89fb4edc37694e2896f19c4be6439b82da430a1b3c2b327c60c5204ac14728de13dc3709519318100463018c6d29ed002618e814706ae1654008800919b602541b386791fd2044409a87c30f5647221b3c3571e0645b47fb409586ce19e40048595012a070c8db4367801202540e191c480db08ac12a400989fa12dc04a8981002216540a38357039e0d9ca378ef7050619e40048d15073611642e98ef500da44a268ac04905060c746f88fab1d563f8c01a845902d63b3a004c2831f463ae4076800889fb051c04a898109fa03fc0e184b7050619e40c1859528de13dc37098c105223e2468a8ebf006e0594a9287c31a3e47cc19380cc9a3f54943e3886902ca11642b28d1f0a493afe0a385651fc934564c08095030603fc0a384f7038651bc37098c105223e241418679002216547d1900120ce417401b817108b2551402687bf28e912de75f8d15012a2604008814706ae073c1b3946f1dee03d47d481330f861eac8b984b7115209ec8488ddb1d9912de22a84b71df623f48594fa981ea3ac47f78fa91f6a3fb4241804904f605ac22a88de9def139426f82232b793afe4c080950022345477b84fd01fe070c07a8183028e51bc27b86e109c61394c6082911f123ec47dc806f04ea3f1c75f91529f8f043c2b2963d0a0e48127dcc10f009222a4b2c8fb3889647f27d8cf8901ea401c838811120c601347d84f8980aa116ca7b4ef7828e15947f94d15802216540a38357215e3f9c08881350f861eac68a8ddb1ded345619385951302025427e906b0386051c7f3946f09ee483427184e509be34544548275229a3afe059929e9a2b1134a1c91f689fb060ca3784e509be088c0b040119a2a004433c809509fa06d42ca814728de13dc26f832705060d5c00488a908b2113ca1c91f28013419c0048eb89a2b00441418679012a13f42ca831d028e06d4a3784f709be50e47d940119302165404a801101ea345427e81b5036e051c1ab946f0266138c27287c30f563afc024810f1f123bec7d8c3252cb13e2607a8ba5015e022424184b7253e22a413a91569d7f03d475f44fdb0fa38da008cd15036a06dc0c181470dfa0d5c7398ef724263ec4076906b2a4a2e943e180890022022c3d587eb09fa3e24057912b009e03e4242829129ee47bc22384f9083222a4272910504ea453268ac1b5063a051c6f88eb11a2a3fbc7f38483015e1ea49b18fb11f52051ca3784f71fda137c0b584550a4a141ca1c8fde9f6300f47d6c7b71c6d3afe75f8dad20ed2bfe14898c087370c9c4544095aaf216544c0831d028e0d5c33b987d0ad615c4a3784f709ca025433c82831f5a292457f81d107ae0d9c1cd810b1f7249eca1c8fb3006e3ec495b90bf21e93ece7ed8fb29f730a0c18e8357088e116c7d980371f62405402490f49f6737c47558fe31f4649b47ec4fada8de139437086d9028e13dc01e85710ad661f40e583671f5a05f494d4fad9f5a3ec480a92b721f24224b1f8507287243c27d8c35701e205b409b92970f86447c827964323a13eb67d58fad1fc63ecc7d28fa301e2590c0ea969095ff06f452494391f8e2bfc14180f1236648dc8234affa02a43c495b90f9021e141cb1e4095a8de13940a384f70b2a15c42b5987d2af2260418e835721fe02540e881c907ae0d9c524839b02162bfc93d943922463ee257fc677088e116c7d88325252e22a482b439b83fe2bfa04ac59521fe51bc27284e3028e13dc2b5987d13020d5c8a1836724ea025494f9439149240747e78037026605b43e18325236a0e6c8d7529f80a644128a1d46f0dc2051c1ed98c0a1ff03c407a90fea2470d5c09987c30fd619dc94b91432992448a94bc767252d4a6e37e92bd0aae4a5e1d8877e826704dc099817120e13ee67d48fed1d623ed47dc8fdf02d603b42268ddca517011c78c527b875e38022cac3db0b2949c60878152a4df50e421e840909f549b601a81eea49b601c06d41ef809207ba7d8cfb11f523fb47588fdf1f6a03c47d28049006a1134283827b1d1125c60788970a46f1164454521183b241ea882c34b006608bcc6050f5a18604dc3e1879311fe039c74a50c382e2059480b4fa582ce05d47d24fa183b23e827edc459089e3f6a80ed0c3220a43d4226901c9ff3076482b497181ce3d0239fc3490166381a2cac14713023fe48f681cf020e060c18e89712af251bc27b86e109c6139423098c10522165400d873f036147b60a3946f09ee)))) (q (q (ReplayFast.packedGroup 6 0x414c0ea90a484bb097418a43339f22075c85a433186620ccca7b4ff7866a0cdca7b4ff38e0e506498f43178cda034e06983169fdf55243534feda8a6190cc7988d89fd74c54939874c86074f4c17c42f785ee0c0c31c4f3fa21241d40ec8f909e731b341ca4f2b9ef241640ed90a89e3320e421b4c0d981a3ce480981db210d30366068f2b03b23ffa606c1d703aa3c6236ec6dd181a3cfa7f3c3db25893f8e9ac96189fbf63a488847bdaa4a1ef43e48fa49fb70a0c90d4fd99cda0e5a7e7c0ef21d9379e32b8de6824f1b8409343ed88960fb2125c3db04953d9e7b390dc9b5b03bc6d642fb85120bea36ec1870db913f632184fc9d8305d47604fc78e164c627e1c27329a53e960b292708beb05b47d2428784e6542a0a7c5f5029d08be143822e9f831904bf0400382d6000a36ac66d0da936663818d98999f193c66748918cbe22421f6c0ef07d9171637785c49f7f1954be04e778e3639da792cf2523ad3dfe02680471efd3ef6310863309413eee6818312995f32bc8b44fb98ca24eaa7dad06120f6168481340c9a1923d0407380c8897b03bc25e4fb18df255c27cec6ff0e021c0c382943d18893b6e00e91869d8b4bbc97e88cc9a573b146954ecb9db6120c242918a9d8b3b147654da3849a3ac2085c10b1f39364e196832b29ed1236246967a9aff364c6bf86791b45053e126814e9da33b448844fad892e23c27d5c1bd27b93ea607480f51ea93e9e3778fa09d9f3b3c8874de19bc2443a7d1c0ed01de45d27d0c63f2d824ba27ced5f529ed3b16241847f1d893d8e7b181d9208d3e1ec9590de9efb20843e34f4f8df2193c5e14f4b81ca03ac74e4f3da0664e547e240c9a1923d0480f80c92189345668a91009d8f3e2c77c808b1d8d3cee32a865b14d53cce32882d89e4b19e48f54f1b817a072278bc65105520b5a788c61d3109129611684a49d9b45d48a7919520da3e2c0738ecc9e173d2c84a81db20553c267c590b103b641b26accd59216d3c1677e90ea9e073b6478186791df13bf6a1590a89def3bdc7e24efba9ea072277bcff70cf23fa277ac1d71ef13bae90a917b0cf248a26f8cdf11dca3cc40ec90089dcb075c0ea8f229daf3bf476b81d703aa3c4276bcf3303b6402a769d02f2eb2425a763d06d1fd22e9477c42c5858a42626a8cec71dd6354479e45eb8bd653da165c2cb22c93b4685a81d520e93ad62418eb49d9f48447ca4ecd82d20322052c4750149102e70790cd08150bee17d83389d43012475042138ce61d941094ec79dd6400a6f1c4ed1d25361e6c39184845f08bc6f14cb985924b5a080c29702010b2e65c8f72857b0af416586389d7f188ca394ebb8c3a60fa75cc7412ef6602c95692b29d67027c06f401da2ce0fc4873401b803a006c0d84eb18df255a2442c6232f951bc6378858930ca2212205c0331c0e102a756c1c9059a072a755c2e30c5d3aa60e482c703953a9e31f95b52a6904fe0b6813e9d4b0a441dc4cd38052334a751c1d91edd3a86026928a83fb07f404d830b01bd3a7e749847a9d3700dc01c80351d413a4e01597689bc342e40ea907a9a3f347c56885c71599347e2e898e699a700b40d849b989ca1384c16494f8e32334a3e0c7190f8122be53d83a515911f0607b8093249a53d239fc407072516c602485b08da3075485345d5adae00ca2e9c3e9072516c6026804b2045101e029828929ed0f8e7aa909903b640ca17fd64f21310b768648f5503b240ca162d0c903aa40ca15ccf7921d6076482c40138902594c00987a90baa508a123c0ef01c63e2a09ac0f3137104ce22882dc8203013c753409581c23a5402794f6802b1b4478b4009812a51f41ed8147007a19dc7528009020e47b475c81cf129e060ca3784f70db21b8427184611f5a6304af794f70b62123c68f833906060ae2004cea5012a51f41ed8009028e0d5ca3784f70e7e1b8427184df039e22bcc6094871c6e091c0c182291f1204cc00a81010ba65e7c7638eb3084e1f0c03c87ab2a3e381a00ac14707b651bc37098c1048e04cc4578ea50cee08a411184df2af20ce400a8569116e157a099c04f0276381a00acea50cee0254a3e814709ee1cfca3784e307b61b8445798c1290e060c2b2954d04523e2419c943d05be0b14111824709be073c71b84e50db255e437e803d06ae0f8c03c8447056e381c5e1808905fe0c0c339877f0e42001400a8133026a02a43d293611e1a422ca7d413581de3afa099cead1d3e3aac7518eb11d523a4c074827903dd005609a84071bc22e9405487a90f821fcc00a81329bc312e40718f1b1efa3c947c344079d7604dc3e388690a563b921f1cf8905be109c00d94f71c0211f4a2481b1080e0f8c3bf8721026a3f947ee8feb1e1a3abc7d380ef1bc104d674d8ecd015e1ea43e087f30266549400ac137026a05c400a905f2ada4092766c83b1d7604dc3e388690a563b3477a4ebb82e2059475d4ecd826e1f0c3e3885510d212ec29591fa9d3701a403281370f861f1c3d588690a563a6cb4d80ef1f0d3a6e77a80e91d353a9604a947d07b6051c0e8873f816602f41ed814728de13dc27184e5253e109c03c873e9a3f041c004814706ae13dc11385670ac63e247e18eb30f7a1f248bc90332a5e45c2080cea51dae3b447698d1f1d66115c0b885db02013b1e07180ef1e9d3acea92813702e2) (q (ReplayFast.packedGroup 6 0x189431686a2a57b19b4c4b510f8dce443a873d0e715b9220e44196a0a56f05f47005297807a1c449e48cb3116a165428e4a07ae7600522e7c727140e1ca21d4c7030752173c393522b8eb21e14a5692969f7f0d141cc4dc78dde1bb45af44b98dce615c46b888911b2227c31f95b71b8e3efcbaf95c3009609d425c922aa317462c4e652b3916e2c5a957c657261e1dd24e6c703255d19d633a89cca45705dc915529f980212cc6124349a53e0d22181d27f007a03ec18152b190e2227cbc352af8caa6132881d45d22054aa655f93e715654a9ea9881dca03b00f480e52a5871653641f742f7807a0b2417b529b976a12cc5d452978e122c9a947c7010e122afa945c7010e4d439e55384b31569401680290e6a4f7094cc9d438f807a0e3a939c30f07dd338e22b8ce2911b1944446514d8cca453288fc69f223d034e19680d2a02b138c80a44058cb64b8a093c6d3024d026604c84049dab152497b92ef0a671abc23586b927ca14ca5a0d33f1681004e22880129d3f00d476a4ce982da33a20f7c44d03dd3a463268e908147028c74f42138ec6084a252c03909493c6678c8788a4e311fc260526d85220b528ecc2072e7544563e781508d2716341c946898d121a4a79ac1731e69433670384f8871b0fbc1c694d8a02f1d0c952500da19a4452759ceb30c713cd60b48177202d3c9e79391d91e6a076c80651d983ae075478950cba3c647643919184812f0afc04b8404a06b40d486552518d9a574c1b2524d89c251aa91dc6492ffd415ea35846309ed3ece22b84551f6540ee2f5903b20ae434291bc71f07310b66169985d05b1489638094cb0e5119e633c920ea28b081c65746798cf24892400c7f3100141ee8a291689f9318949d04faf8a3a0c1c27a4235846a6002249c5af131d101624984049f37149498684be8beb05dc0b78fc8873717d41cd42bf857e0b4431c40038092000a1cdc39b1f5e05ac7cd4ce38cf213021e9c3d30b5e338a2f5c17520f517a686d85e90bd52cce2e385d1166548ae22a8e888a531154294522989c213e28ddd1bb0a0e412a909c22f05ad09463288250a0170e94380900aa2871c041d2833d2b4e54fa134c6e109a610cc385884b04d2450a908c1dd2a62641a0d5c64703550d664458358a407102422251fd873a0e5cb028e00888300c422045358b7a14d28f9c70b0e0a31aa8f7c6e70dde2dea8f6d2691879292e32f8433102e224c2578a4b0a3d455e21988d922ae235a871c65f21c5223637a9269084a22328e8c6712fbd472637a8e07293546d637386ef173546be237846b1739464e1ac98e32b0a2bf27f9c5771fe5462ea0e95c29b4311bc6d0514d853e53c288fd4b11c4943fe3738724856b48bc15a94aaa1c710cc2bb84d526aa4f2c88f8871017e0a6c44990ff06353686c98928f21c53276c918c9d24ae4b648a64813a4d262341248812844b1df413285e32b8239041da8157044a36840c25173849254a28b6c7012979459e40d989a93a718fc37385c70e064ba42f088d911ae224c44f88892f76168c33d95c30e4a09d421684b513a535a694197e9309d204e3288d6886b32224375863d0ba20d644094fed8aea3fb2069c67101a5455e449884b2285454e375959ea29b1eccbc45143afce147a895c57909ae22ea894c4331979448e43988db294d447e23792f1317d444e37786dea223138ca3142b58292531a0d4c3df069a06a415a871326d132fe3208cbe912310cc4484fbb8b7a284a18bc3e7065e0c5c7dd510f8e12190c45251058cd21c742f296e308ba5a9a87fc2530a3d43f62e385e0a1f31d0c270857ea1eb1bbc92847a18dde1e82878c70f0de6564a876c66d065e5d12871d5eb0eb54376311862b0d453f6633c92089e4b3c948b446d18da2439a6cbcd971fb13ebe2fa839b1f5d433613b82812265423e14080e721f90ad637a949b069a0ad21e9c45f2c96340a15ac2b507a5414684790e08be3414487145ef8be217bca7b50c5811a023c74e4699a7ae1a6434796c4a187188c31586a6814b0acc05250bf809a011c7c050b989ee1184a3550b7a8724ab4b194fef8c923fba85ac71320bd42ce2318d02a15f0d1495850a785ee0fba845d55900565a32802d943214d1b4684586d12009425e398872d0dc5425675d96e2a123189431686a6a11f42840ea904ea117075482a4239848a08e2828d0512145422670394630065421e7ba905503b2439a841c6430dda64d240ac6ef067a205283dc16b20f541fe1429538a0f705dc806503b82e6059c81d5079a44241e42839202a0ef1b3c36d83968d5b135423786aca0eb1b4c27a4ebf8ca23afc99d84a1055a0aa4866507189c2331a835c07f315d419e2e381dca0c7113c8f9505f8dfa562282ec34f0731415e0b490169eb707647ad425d855e0972829c70129961c9a374c6e90e4d40be3778de6a05b1bd4a1f5029867a409e1d294baa04b1b2c3698734a04755bc39a501f855200ca80ed51331b9405637a9462832b045c0ca486d88de21b4c19469590e614ea345c68b0d291aa6311862b0d51404e68993d90d51402e91d94bca0130a0c13d82752225401eafc8c06a00719acba25001a0ea5f5c85a46958d2a18e27ffd06520fe16848144ffba40e48ac2d091588bab334c74981230ba93eee15395e50cda3eea793cffb1e4e07648414f91a1ca) (ReplayFast.packedGroup 6 0x10b621685cd299d2a6e26f8ce50dea2a6c80e859509e92a6e67284df0c521bd443584f508b64b1c21390f107065d6a284c5090a0241ca281d1ff0a0641924dfc4ad102e63aa3d1c70b0f4526f613d80f106525484b3147b3a506063c3d990bc91830a7cbfb86b10d6a5f4c8b347e3877a14ea3c7c6ed25d11d1e3209786876f08ec6e843ad81ca03cc256423782e60fc499988e31aea4974472888911ce205c96a846f3262496c331931b0c2e08743ee87e126c21fbc3c783b7095a12acb159883313608dc3a386bb068209dc12c83ad086610b42d0935f0e490ede0b9821d0fc621543f0878f0fba1fbc9b083f12666238c6ba925d11ce227c449881725aa496c3318617076e12bcb159883313608dc31f86bb068209dc12c84c10b4617341d643b782e60fc422584c10c7e5eb4630828507590bce32a90fc8147088c4604041876e2fd44de80a305e62e7c4278bf71d622a6c020830511a236a4bb584d30a9e42f45f649bd81460bcc321863f17de2fccc5b8040876f028c4e083b6814726f45fa80a317e618fc1798b9f16b60cf4377884f17ee3ac454d80410ce650dcbf69386937b028c5f98bdf0cb20bcc5cf8b5b067a213c5fb8eb1153626fc4e089bd13a654d45f888d711a2202494195a528160efc11d818f05365ca47648bec8147213c5fb82f30e82028c98a80408147028c427871917ed028e5ad8e8317ea119c4278bf70ef60bcc5cf833d0e823ac454d938f2f722fb4051818f07822074176887311ba14ec26983050c862fbc37c930d074a426a741c84f17ee1dec4e0870d0eee4f1ca4689f10bee1eec583d66709ed0bce4278bf705e62fcc51bc77b11790bce4278bf7146e0bcc5fa4a3780122d6ca9a88d7111228dc75883a52b862fc44e1970b160d28de4278bf70dce1bbc5fa8b5b076210d2427ca3717e6379c377884e946f3ac454d8a37173e270402093e917da496c0c38bdf24664ccc5f888e31ca235d47414a37a4c62fbc9db88d1247228da931d26317ea1c043738eb1153626fc4de972f07aa0f645ad83cb074a1d6458383f707ea2394332832104322224912905308b2173a931c71331b50ede00483b717e53ac67588b5b257e3ac45ad92e1271a2fdc020926317e23944c5b8beea4c74b8402083e732113ac69708b9f271a2fdc6ba88e3146f4ccc5ef4661b1ee35d44689262875f4cc49db4041973e2c1c0208bef0c860ebc5fa895d05e62fda1d7c643053e0c144ae92cd11b223445fb8b5b113e4a0c6d4973917e619ac9c48a9b247a13845f64041960e2e7c51b8bf51d620ebc0208b5a875f2fd4a3e85bd075e2fc42ef8bf30cb617821d7d47d28b6118c2de834517ea270433085e117e6501c37d83af1fed3ac65cf8a3717ea2c1c18e832317e63ac42de85df17e21c0c9cc839f074a600c5ad53998dce270439388c524ba35d4c4d8b5b06761bea758d47d16b60e947cf823b1d6128de58386f327364e641918bf32ba651f43bb8b5b17ee28dc3838bf1287226d29ccd39b27320e7c1d8970716b54e6e2de85ed17e65afc4568887a4ba234c443989aa7331bccc6e538da71a2fd43bc9294a71b4e34583871925814e364df89bd17be199c9c4866f0cd62fc44e98bf2a713155cc0752bf80122fca759d2bf1d65213e0048b5a85e71de445b8b0705e621fc2a78bf3145a2e7c52b949316b50bce3bc88b7160e2f7c94a8a9b018e26f45f681e3173e52d41f094091ef1078e2378667018e528414f818f273a1f5c40d881d079e03c496a88170fb21374179986928e2078c13a844b02ce213a9c3c18f17d93a0e5f78e8316b54e0e38886f52703137c37147a38aee135423792850f454dfe26a90bc9b7b0cf437794bb2a691ee617282550f7236f2285c7092606135428548a38cb2228a835c6eb074a48925eac8d1030e1842599cb3314862cec2e88b3c96672cdc5998b348343203c0d08bd5203f0ab480f44cb899641aa9bdc495091e18e2065c0e9094e032a9bcc16b021e540a8c7c507231d3f267e48314a6ef191c2f786a2a6df03ac9af443f8c8e10fa9b3c45926bd4d96322864317f14b96876931527ae4a42460c55511821b8438f815f07ce61b42748267073946ee04d96d890b710cc42d51ada37646b2448c4df25a5139e3858890887f0a6c31c430f89ce133438f95b30a3610fc0ac92e486134f641878308830b0e640c28d02a6b703f49fa501781ca11349af403d807a405a9abc03d2abd1a2601e8688812f00f404b4eb3807a3aca46ac03d11a90afe01e82bea39300f48e45097807a425a853c03d214d1a6601e8698a16b00f485a42bd807a0af2345c03d0d15417e01e905e8bab00f42ea533d807a59da65cc03d19713d3e01e8f4ea11b00f48464367807a0d9a184c03d0611049601e81248b5b00f42d64d79807a35e245ac03d11691ede01e87b6a66f00f499b5327807a544a313c03d0c4d2b6e01e8ada9d7b00f475e5325807a5e625e1c03d17851b5601e86d4a63300f4b6b52a1807a4a8298ac03d2e354c4601e96f885f300f417c412b807a04aa986c03d2ce14c2e01e95c6871300f41c45305807a523a6d4c03d1b514bfe01e949aa5e700f4a6252f1807a4e1a45fc03d117d047e01e811ea59300f49644639807a18e2371c03d0dc54b9e31f9890a5cb09947204bd9807a2f62971c43330d14b6632495c0a5af))) (q (ReplayFast.packedGroup 6 0x79626f90b8807f004c8198e3709fe07940bd812322f6158cb529175321e43ec01f848305b90bfe11f915b006e004c81990c90ada15c40369711207a3eac09b800b07c65a4c3f083a710c508fe00990330f7e1f7c11f90c90ada40f41f1423fa2b60dac76c87c710d25b848bf87c30fd6004c819817b01fe08fc23282fe847f08fc009903322b60dac76c87c710d25b848bf87c3006e380c8ba856908aa07c429284ff2b7a0f14aea8793201a43bc1c5859107224b221e2c013206607c4a7a423fa2b60dac76c87c710d25b848bf87c30fd608fc8ba85692d2a3ea211fc0ff002640cc0bd84651c7a340c1499133047e44621b5c7c710d25b843df87df0f861fac162836b01d60f14864436ba2fe004c81983e306d643221f1c06d04390dae232817b020e0bfe71e8d03052644cc88c835b29910b163e388690f861eac8bd8013206645d42b8856908aa120c0bd852511fa04ce27f82fe81031ea4b0b4013858a0f140408fc500263e8c20b4013878a3b048bd91790ad202047e2801322ea115484c8117029204cc9b681d307c65a54b458ed901125a0a099c3c51d8245ec8bc80811f8a004c8ba845502d60daa009d17508aa05ac84c84ff0a0e45c40df8ed91f46023424180ab0f5e215ca1c84c122de04cc00983fd2e2a45fa20bc1bf1db10206760909922f6059408b83c522ea04c43e187ab22f215a422a963d09fe141c8b8943922de11fc47e8ed901fe5a547d48081082d3b0676081b31f893b068bd83c522ea643c7aa8165021e0b7441ad50d2d390f162b1917c85bb06d476c42c5a19201b48be857105ba45e48b782c528723b048b88fc50a0e4de216ed0c902ce01b48bd917905ba3d5407283c5043a3f143ef88351db206e4b20909885bb45f48bc90c900da0524b76909905ba3b64a7a82091e7a07148d342c58aaa13fc2b190c900da05d416280691f56087481987dd0f920552162c563219201b47f48ed929ea0b127f4c563219201b49b74ec19d823b640dc9099287245c4226850702713b0603680eb287245c4226850726bd0b768bd817500da03ac10e87df106a45bc3df87dd0f9255147e28ec12066045cb3f964d09fe0b72760c06d1f56237c674c4ff26bd237e8ec9168906b114cb35451189fe50e216ed43922e10b167aa81fd81ca4d7a04dc0312dd101b641a8ed903fa074c10b806d058a0b74819917d2dda45d4288809b1fd201247f08ce9030245ec24188df04e25454432814707721c84760917899d345ec03690331f8a043c41a8ed9042e0b748be82c52dda45d4b8887c30f5636b241ac06d042e559c16e41fd80da40cc8be821705ba074c16293dd22d206ec7e2810f2dda45d4288809b1fd20124c5581fd2019144622a917880db45f48bc806d09fe144c8b88ce9213220d47e28037207a11340268fe10a223a2281ec0eb01ca3b64b4b8f548a23074c0368511207a380c823915b201a0a14877917f0b2205641c4504780da14440e98e0302fa22d41c1837b0dfa44cc13c917f212e59b241ac217037620d2674d17900da144c8b8844d009a144427f81d31fc2380c0eb8f5522d20dfc67490471f8a0e3c279916f00763a240758fe901263b62823d179089a58fa674c38b201901b60e982172e7601b48ba8ce92dda5a5c0e44ce9a2f201b48ba8fab03a65cec81e816102fa3f14aea8f5501ca45a41c5900d19d13eae229844d22de45c474bc4032a0933a68ad80371fc2035e3c987c319d24b2a036c1d32e7640f40b0817d22f23f8410b845500da00ac74b95d51eaa075c84c91690716403406b4e9780f60362036d16922f2115407981d3207a05840be973b1f8a00dc03d80511fc2085c1c59133201a012c3cd879d0fee1ea40368f5503ae426406bcfab01e63f1401b879d0f523a5c76c406d80da024c04d8ed92c2e4262036c0d700660b7c036503d824642640eb8f55042e009c0e980d901fa15c27f4c0e101b13f860ba91789eb72dfc2a48b5e906b4f742ebc37f234d020603a808101061a0220bc165021e22a409882710f861f1c6ff8f89106a21a48bf916f082e175c9b94f1f853237fa11fc22d1e3e08fc7e24f1f838a458a1f6cfe91e1e3fc47f0848307d93c368c791969a17342c78f489b9eb640f23afcf0d05560f6444d82330ebd40c60bb90309fcb091c46f475f87b20aac44d92db051e02f43af82270d0239747eec42109391d7e1ec82ab11364b6c14780bd0e8a5d840a18e5d093a10849888ff70ad615c43af87130efd0d561aa819f24cd3c3615583d9017a0d4ca734eb58012052a757c9f31266281442e8a1e9983133caf948678e1a605a413cd5107923d9205dc0bb07e61df466086f509be1f5c18386f119c91f5e37a942c8de3155494b43f387e6219c2fb85f90efa1a04c7643f3817a219c2f685bd0efa131c96c8eaf042e3ac41cf83b1268215a491d849d0d5234ec206831d0446157c45e88b70de20fcc41392d511261f5c298865f1292267cc28891e8faf1f5c50a46f193ca251c4cd896b0c861bc23ebc9e9125a25443eb81dc9d631c4c3be93c690cf3abc3be84c721ba4d0443381bf2a993abe3be98ec9d0703ccbf24bf79fba3abc7f283ed1e192fd60d3848c97e7411c75a904897e3153c7498bef8aa610f25f6c5c70b7e2f3a5efd3c526792e7e97488d911a2237496a928330112d6e68c83ab07ed) (q (ReplayFast.packedGroup 6 0x5fe247fc8ff0dd126162e0889511ff0e7c6c748fda4d62e0a46fc3052a6a218e00480c48f9f4e2c1fa86b513da20921a5c6fd06961b8a3d1c54f0a8a150c31586d32b391e3633592a08c2f031c90e878d0a1914f638c97b88a1b196423484b309590ffe33180c7137d0f3650381ca85d71a3c75d41ada61a1ce2066c29f0f4503161e68b852e322a0c1e68b85035a2d544c2898907fe2e6cc91861724b60bac3e781870312205c44f854d16f62dc49a2870911ca238c475884b11a61e5428693b7171a203cb3d8b6508ce18ac32294ef229a0a8c57880c508ee03340a540c5896662449a18cbd050610bc06240cd96ca19141e68b8509c206b45aa8b710a9a2dec066898b198214f4af285ef028642e23e7c3cd170a06b45aa8a3124b50ffe1e68b85019a153cb5484ed28962dec2228b71268e2e4a1e6c0cd079a2e6c94a83ff16ca152432281ad16aa19d454144418c7e23021ffc3ff15060f345cd80cd25290ffe0d68b55031e1ecc46894a3276e20745c6887327f22dec96f8b70879b0f3457881ad16aa0334c9193e91506088cc6783e716f647948758709268a152492d88e511d62d944258795017a14343d38ee8879b06b45aa895d0c8a18fc3218b65029663c45c641ad87b211040d683cd150506b64c58e33170a06b45cd81d307fd11064c58e33170a06b45cd819b07ff0ffc97b8440835b03340d68b850a9e28b20d6c0cd293e0334a5a80cd035a0f246df81af16f62e4c2248b6516e2232434ac433239d11269e18549224511063af8b64819b03345aa83d90ec2262c0668b550ebe2d942208b9b019a0f945aa4441819a2d5434a8b8525ee0ffa175c81b11ce491a066c695170a03345cd8449246903363e782230d2a2e144c289890aae1dec0a5856b096211045b28549294e0bac46c8af110864b0406696ce8f9f1a545c28a8327d22e6c3bd814b0c7e1f3a3e9c46f082d110634a844117091f3e33a854908822d9234ac98b0d2a390c3e78b9b0ef6052cb8c934d12762a0c0d38b550fa61b943769229171a06ec0dc82492ee51f4e5cf97c48f9f1a543e7927916a91f3e3a9877f0f9e2d94322869509da262c7218b710cc61f4c5bd87090a7a2294266869b0dca50fc8b984268fa7560cad547cfa89a1a562a78b9b0d2a11245b246958a9e2e6c5b8854d16f615844c586450efe14f47328b548a7b1c2433181ad114a25743768af1171a19b419798150d4e3eec5c940cd881a0332224c7530efe1104c028b848883262c3af8b55017a11045cd877f31ee131c468849d276e10945c6444196e211bc4c5875f16aa06b43a0877b029618fc4608af10ce60a9c31c8441082e2a0a220c2232582155c066848f0ad5105e0c787b311a2495c974881d0d661a521ffc785263e2bc44e18b9287fb4384751904e87c70a04142867c87231c7c1c843c5a1d63bd485443679d660d9c06c43a789be3eba1c8ce2b1d790ddec8e874a84e7138485a40a5816a0292066c6c520e9019e0288f231ed2019c0668f4104e63c3c0e281bb1e6237c416290c5022e1f4a139c0551f0a0144791810f1f1e141c226963c819b01547c28f69036e3cc40288f230382033478740679ed201547c280511e46019c0e081b71e1e3cc4066cf970ac63e2c7c7844b0a0e58fa033cf69019a3d7c02a8f8500a63d240288f232baa3d040b38377074e0e447878369038a06ec74e8f31078a0b1401a80670f9e3d0c1398792874f3d2c07882c700250e4602893951e450dde0288f231e82059c1dd8f6900ea01cc03b807903a637c47ef82b90436006c0dd853d1e1e00dc0668f5f00aa3e140298f4900a23c8c03a807719e257541c0837720be0ee439090971f323e3c13c85072fe90bfe3d480ac80cf00d49de858500a23c8c0b380551f0a014c7a495d500ce3dec2c98f991f1e09e4283989880cf01547c283c5006a57541ff8ced105a1e6403384851f2503360288f23072203341d382ff1e1d0f162268f8e874f051c066839100a201544b781538e3e4bea066c3a71e8603341668f68819b0d5c01183a71e860e4402980511e9209dc791816900aa3e14aea8e9d006a054c7878fa50f9e3da4160801301da23fc06684491f325ba47bd41539d3a0e440288f2302d23e4c1e28f4103663cc408b8f9702a61f2c9ac8dad0ac63e2a1e2cf69074e3d0c1cf82c12b9d0e9e1c880511e460d6c7878f69038207140dd8f411e9659fc798439180a23c8c02a98fd1f090dae19c801285ff53047d242dd821e5c42162c16729c108fe22f84930b5e1102036c04d00761124b49403f81c600d49cb969c8027004c819803f22f205d4864817722b605c47e2811b00da42640b18e0322fa158c0f896a5116a45d48b884f3037e45bc8978ed880db01b416e90c880db3f8401fd17922fa004c819803f1f8a01b40d9909922f623dc2b184ff22ea11540df85251db221842418fa32d3d01b60099033219215b42b8806d207a3eac6748013206615b401f88df1f8904ce2328d02807f004c819823f02fa00fc864856d0ae201b481e8fab25864d7c0888132807f45f40099033047e00dc701856303e222d48ba8455007e4264aa281112c7e1efc16284ff1db256f401683832266012c17f879f1a1e09cc8bf8da522310bfea7a8fa8807f158c8ba836b007d08fe11f954521320b7417f436bb21e3ea216ec1b722c5) (ReplayFast.packedGroup 6 0x234c2e68a0513b24fe4447d3b71465173601f801103be0d1c237931b0a5a00fc00881df263e239c44587530b9a223c44a839f00a661f40a38b410abd225698f88e511122254c3e804124d627f22e6c03f0022077c20b807500ee0d5c1dc86e7007e00440ef8417263e2394444880911ce205c32e87070aca0154022804f07520e94c7188e9247e32542e6816b075a3a24454803906c5223e02a805112de259c69a942d084a10344bd85c10c86507a1a3c417263e238c46985651472223c4cc80150a9a515492089c0802b266498f865d0e0e1d4c03a80730042007c027805100ee01e44fd8555124a0d1c0d889a1002a64142e283ef141e62dc4ba434787b2268c1ea83471b3228424d1c075009e014403b83b912ea0e9481a4999943e1534502488fa63e238c469925d0866223c50f855112662d540c381a724ae26c2447ca130b7a10cc98f88e311a6239c449807500e601dc03c9917111e283c98e92411389223e2a8888f12564c749208914911f2d540c381a724b6268c98e92411331105e2cf85650042007c01180250e421df4002841713d6223c51cca1b0a9a1544500892f08662d540c381a724b626b2447c721263e239442588e71126205c32e8707008a11bc69d8a0114261354219851f2b22142c28784af04f2115c0b580e92595105e31f931f11c6234c473889f0cba105c33e89d52f0e002418e953500a6013c5c689671a7e536220bd31f11c6234c4ea931f11c6234c20b8d3b111d2756a9a800912d5223ea9a800912dd105e2df85bd263e238c469953511ce205c2198cbd001225ec98e896683bf004401f81df082e1de45298d3b0012282c4c9953511b2205c449888f147227542de931d13be44a44fb49d5aa6a2364449853113ed223ec6a89f6882f01dc008859f007e077c03c86030aca013c028888f0ece1d8c2ab854f0aa6105c4f9814b12663abc1fe8a43096628cc98e89d8882f01dc2cf80790c06008400f8023004a1b9c20b89eb125e286c50093eb10ba2754521931d145d105e02a85c7082e2e4c48c843323992e4e02a804f00a247748748ff91e42141c7c14417809e01444fd891f13c211bc20b83fd133e12cc15583d90082360c99d488f802200fc0ef877e8a3b1e844db41df8aca01d40398055009e01dc03c877b0efa296c4fb851d141610cc0ef85512af224dc1dc899311d20e9464a81d91eb1147652d807500e60154027805100ee01e469a855530fa519c49b83b913260e9481a81bb1e4d077e51389f714b61b9c9f589df3186296c51c99170c86639444740118022077c5b889e883bf00440ef877913ee27a402a8053096e1c3c2dc85bd13de251cb5f92fd31ad077e0088b9313d1004601f851d03be1dec3bc801106b1077e52281df14821df451f8b9b205e25fa5cdc009147d077e52281df28c2238c46993b7248228ac98e89ce83bf518447288890e0215942de98e303bd14765b8851d172731b43bf451d98da0154029877d096e1c3c2dc85bd0e661474529895f0012302c4c9451d80aa014c02883990dc20d141a693330a3a239c471889f11a62e3450089ad1aca260a5c6d6bf2a6a24f20efc97f07b6077a474c07500aa013c028807706ae0e941dc9039206e129c789415380aa01440a9486f8b7a5afa11ec05500a2291411e8a0a8fb301540288d3509be50b4794840d1482353498d8a2b27f2273a1accc6d0aa627fa11ec4df1e51077e0128079028e5d8499f823d09ed00462b2807500e6013c028807700f231b43b385570a9e004451f8a41125a2854382801508de4fb426a8187139e5714004931d10e221bc4bf8359145500fe03a805500a201dc0ef8c6d0ef61de401f8a3f1482576c00489ff077225fc1d28f0d207d00fe027805503be1f6403a807300ee1dec03c87790022014c02288e917262e6c7c0914723ea09e48fd816b171a07640ed8d05215606d4900803f1de12e362b58223125e171c49948e980aa014c0288fb48fb301d403980770ef601e43bc801118da015402889e913de27cc2e395db001227844b583b9074a3c3482041df99d22fdc5c695db0ad601540278a0b0cc6085c111891f0eb6238c474901924ba234c3ec94a3133e0f7448f8949018e492c0ef4b8d99d201545fb804f00a2342c90085490ad646b48fd8507171933a6aed8bf719d2289c4fd866319da249468189a1009e01540288d0b23f6141c80c8f8107ba031c4a54d038e12015402885c512ea0f6c8d64ced809e0144111820d030e066c92d89a099d3138449d944d004a01e42b58cc1836651aa606c04f00a2088c9e74bf793ee2fdc4f1893b030e069c92d899a97ef27dc5fb89ef181a576c4f04c0db096238c00488d32a6a25aa5fbc9f70efa27cc38095db13c213549f689bb0ad6088c48c875911c6148492e88d32946266ca24846731a249225cdc053009e16847a384a722952e4e02a804f240a3e542539216896f1c3c25b4b8d80aa47d40278f8102d6070c0e08bf71de2043c41a4b8587623efa5bdc21707f12dc602a805316cb19a4a6b4b5580aa013c0288c0c86d719dc039807705be0c8c1b54af1aa9a519c27b851715071be41834a318ad215b40d981e4945b1decc8d856d03665532503cac71592174456149ed87ea4cc492049bfaa6e4aaa4c5c3a50dce1c146ba8825118a2d6c1fa83f731c648fc078898988b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c4219818f2159140e63689e9004a008c00f802113d60a1c4f985c700ee01e4301805500a60f1c4f085531ff50f1e02a805300a248248aa85071ffd0a1e010801f0046009414389eb116e0dac4a34287850e0f1c28183eb125d140e28583c7082e0f84636805500a24a54488892d0aee1c2c21985030c7e1e84004890e882f4a5448f43c78a160f8463681d30b42153c2db8a0113fe267c4fd8577082e18fc1e345b783a60f842d0854f0a16013c2db8597082d16de63681dd142a135445b8b9712a1168602a804f2f69167e02a804f2695142e02a80510aa6146220bc3e1082e142c4a4441787c2105c285c2e727e5105e38689570a1621744a5854f0ad10a1e1438dbf07c231b402a859f082e247c34a892c882f0f842cf80550042007c0278051082e40622cfc021003e013c02889192a86105e2a781b11e550f8638c83e1082d165e06380668a1716f42df87350de62532254c719271d005600a801123ae01548e7844b009e019c074805120b212a433b91df0a0e05ac7cd443f809e019c02a8051087d12a600a801100aa013c1ef8066887f2a4483243dfa3ae129c8e742878aae088c2b74237878e63cc48a891f10e24f0a0fac5750aee28aa0d5c1ab139624544e28643078d06ae14f86672fb2206c43893b3278625d209ac54d144d00fe02980511709005600a8011009e019c03a807300ee01e409a803f07be27da01fc135007e004402780670cd61c3411081ab03ea08dc14383bb05ce24ac32186ed087e37241cf88b700a60144484839906760dda21fc053009e0c741728fc912110b9e027806700ea01cc02a805100ee01e42a7801b1e12129c83281db21590a1e876804f00ce22f4b3741f5802207d445e899a83eb2464008866b035627949db88d10f6621fc4f141358022606401f801513ee0f9c0088237009e0154bda81f5284a04d4100806700a2257c173828700aa26d4522865f009e019c02984a7095216842b98d37243508de027806700aa014c8a484a7229d00fe00a803f13ee0044027806700ea01cc03b8079046e0f7e49b80c721da257a11bc0550022013c00a803f13ee5ed40fa8201009e00444fb8055284a04d40288237050f4194b2090ac846f013c008813500ce0144253906d2c8242c201fc53d2b4200fa061c04f00aa509403380511a2a07642539064807f004401f935318da01dc05e8cf7093900fe636866b0e82007c012847b007e28144f0804113f627fc37384690c8a1f6c46c979b0536192c31c403f809e019c02a803f13765ed406185571229030e06388b7128900fe00f802508f6013c0338055007e278cbda8557068e031c45b894a807f19ac636874127da4fac9e189f314821ac437688710cbe5f6421f8a32802b142c00885cd2666239c4718015007e030c03b8079046e0a1c5b88600850f234c02a80530b6e4edc515423791260044027806700aa014c022805100ee01e42cf842d280618047ff816907be23ec11b85a123f203a47fe879b0f521fb4008804f00ce01548fc80e900a6452435582870b2e0b0c6a28ef28b43129c2d0914e846f08dca6743df8b82643411bc4a72435030e28580152666238c469888e807f198c061803f14661bb4321992881871b9c82985bd0d560c7446740158022568c285801514821b9c061839f074a600c4bf40c38cc6013c033807500aa414c47a85bd0d5651f44084015a66623ac3ca850b0022013c0338055002a030c47a90ed12b2031c499807500ee0ee41ef89b112ba0fd4322831d2f3e2762061c50b0022030c87689588187004402780552f6a019c063893303ea509410080c30e0e198c11b88a512ba1bbc4d89723018908de499864513b2515450f83df046e26c2474d63729fe370a00ad33311ca2224473850b0022013c033807500aa01dc00a85bd28fa0ee447488f5a32a129c8c848e980aa014c2de872322a9005600890ed085a1b9c38385771126198c02780670e4e284ca6790ff32760e7ca018177094e0054c7188e8802b014c0288015129123a6008804f00ce014c0228051018e030c1738ecd1bba5f648968fe505863be22e6c9f30dce52b438088e511c6222446993b713ca1734393839f31c6600c4b545cd8b7a437447188d313e64fdc92089ba8a17004402a8053009e26d42e697b5240e456490c850b13d2168447388e31ff6222c46985ed13ca514c37686430b1211fc1f989ba8b9b0fcc3a98011017617342af8895844615c22e6c02500f241c48168571036659ec213862b0355142e98f933313d1105e1a69368868f24cc48a93ed1249077e26f8e2a807f2dc45204015a46e1c7c3708e2a802300fc00881df082e1d4ca44803f0022077c20b931f11c6234c92e85650042007c0118025068e142c4f589f313c21b9c2aa854d002a1f6c48c94a31376266c9fc987d017a0f6415594e68a170d1c01f801103be105c98f88e311a6142c92089f28a170d1c69283470a16119ca2489ba8a1713fc01f81df0ea6157c1a3803f0022077c20b931f11c6148402281d311ea27cc4dd89e30dce1354ae28ff3030e0cec93397ef1336262c4b54347802200fc0ef931f11c61484472884b11ce205c32e87070ea60d1c296931b08de173427f8a1309aa10ccac895c50abe143c28584af08ae045c0e9816b01d21304a6d88528b9b077c01f8011068e4c6c98f88e3082e) (ReplayFast.packedGroup 6 0xfc00880230042131caed8a01001240bc4b74023abb6061c01f89fb034e084a010c5492bb6213a00fc19d0336069c0d58187007e0044010801f004600940fa89e30a9218444dd88d1098e27544f541f5807e4f9c47388e3113e148446982372b8a07d44924237807e198c00884b10c1611bc23489c5098e286ca9a855d0cfe25d44a5831d07ae0ac499d41f5807e4f9c4718521002212c402a95c52b220ffc50a922f129506760ce801b181a00fc0c3875300220154028925b1222266c9f388e7112607d41f7922f03ba167c6f98531086616f490390610ace076463341f580aa01448e590550a0e476a0cec03f030e07d200dc187007e006c0ce819b0aaa084c0fad25b13421ab44cd401b8356061c0fa801b034e153400885630ac200fc3a98055009e014410982b900ce506c1f781d9245e419492d94011335084e92d899e803701dc03a807900e6006c01f87530abe01540288d350e8a007c01284df072107d6008803f0ea6084c4928549122a131c49789190abe00249fc8d3b121e24ac4998a090fb106ae0d5823703ea154410941f5835608dc0c3803f047a24940cd855513c626844fd925f03e908f611b8187007e08f448c837510e64c1a11ec0110356158410091e48427061c109803e846f06ac0088563035600440278051044315846b141ab809e01440d58f3f002208362b39226835706ac0c3803f041a2494109c1a724b62442106c1ab041a576c48f420d807e1c2426a9281123106ae01f805500a206740cd81ab134214644cf870909aa4a044cd41ab833a061c0d582ed11ba00fc008820d098e3274a5389c4841b0bb446e803f193a1dd450d41ab835607d601f8053281625d41ed97332f4a44e450888e9049e446a0d5cc9d007f004403a807300aa013c028807700f200fc0d585610ace1464505821313be07d479f8937181a08345138187033611ac26a8539136e21d443982ed11b6495a109c1ab0022131c52989f70cb212c400489930dde3a9c7d085bd063a0c8c98e895f0ca202f49de93a283eb06ac4ef81f50a92289a0fac01100e601e4268803f002215842b3804f00a201d403b807300f206ac606893722061a6c3be8ecf14b61c8cabc83b921a906ae01f80110ac25dac01f80110ac21dec03980790356513426841ab80e600fc1f0877b002201442b085670ef231b425881ab0426603a0d5c021003e013c02881b10dba24bc79d893312121b9c022c3231f4100fe02283e1007e004425881ab07b64a5445b8c6d00aa014c027805103ea18fc58c806706d624f44a8893f12121bbc19e8ea7286e16f41f641f5a52a22dc010801f004600940278957125e165c4f541ab807e22dc94a81ab12120dac49741ab80e601dc45b8339252a008400f804f00a207d40d881ab1e1626b4191893e83eb153c8e141ab8042007c0d8909f031e286c1b5894a807f606429e803f0042007c45e81b0807f22f401f871926a100fe01f95a10022131c3a0801f004a158c2a793db262a06ac1ac89fb008227844a4899f0aee191411b41ab809e01446f88346807f568400884c718da1d0403a804f00a21c343bb887f044207d42b1823d0daa00fc0d5423d804a0044af79597003e009423d81f5009e014498a81ab9be22464484891f0356244209ac713007d0116022801100ea01cc02a804f00a201dc03c8067026a08f4910907323fe441c0ec816701ca087449b87df0aa215549ac882d13ee289c5058549085610bc4ef969b082223e424b91f0847b01142b681358022158c9114045802201540288045098e277c09a85632bb6282c2ac9206826b1914027806700ea01cc02a805100ee01e42b68135047a282c00a8549144e55e4b8c8993126e07646f88d4720ca069c28285090a3908f603a8073009e014403b80790a9a155451389370a92358a09ac56d00aa0144886941b0a9204d45054045802212c4529800913261bbc481805500a60114028836b2a6a257c46b8889047a1c8425b8a450caa3e847538327050616f42e492cb02d63ffa11ec99300ea0154028807714b60ee41d294412b8608f2060ca150866278a00ac05500a241e2008c011002a0a1c12382e70182277c1e38a270a92485425989f6878f015402789f72f6a10fc259854d23f20f1c50540c180220a1c00a82e7048e030432b800912ce030e98795348183004400a8287048e0b9c027806700a2140c2858ed513c612cc06180c11e1206d40d98ec68a17140c31f8895124a4c5c48c45038012140c817896a8a071384b8c80090cae18fc02a8025009e014403c97b50966153420b80c319823c2220bc90f21ea247a1f6c1db1ffd091e0088015050e0b9c1b5804f00ce0154011850312be4be44fb843f017a0a9c20b8009084a091c0458ba511e6539c1f681c12849140ec618011002a0a1c17398d70012238c46995350f1e25ea20bc055009e43cc77c43c78a0e483a0d4c19b03510b9e4f78a5305ce052ca3088e324ba234c1e38895125d0f1e21f804f00ce015406381db07be255c92b83dd13590b9e69d8a5300aa013cbda8a010e2600fc4c18d65135a0f641a68761303a157a143c011002a31b403b8079050e180c28192950a1616842a982e71266105c49685c7078d0b9e28192950b420f84173450ba52a140c1f08055009e5ed449789ad18da28fc02a8021003e154c2a78a011436)) (q (ReplayFast.packedGroup 6 0xd44371431b8ce209b491785e9063610ec06a823c89df13bc01947618a1a18bc7e0475f8ad606fc24e46fb8a9a56ac2768a308d5b638ca0992408d2b0cbc15398368d0311bc4514641837e12822c0c5d10bc1067e99b8581056252bc33683dd08ea067cc1a8032822b0454088853880330064b0e45e387b25c822e6c0091691057645b877902b904aec16812b039512e627c8d7d09ed10e62e085c71799057633993890ef6181421c87f50ce617340ae8bb9177a12e43ed81dd11b21c54bb5922f2a6232fc94e845f17dd05763fa84390ef618142e683e90bc60572302c6ef0dce3ad406244b9977226745de85490971178e9f58bc50baa2eba2e6cbbf27d62f1a21cc5532ed5097e320889f197e419cbc3415d83ba3644b8b922f0d9a21aa09ac43902ba2be412f85cd16021b9c09a8af52af24fac57d413587b6051c32586fd098e02f4c35813509d11736004843988722c042e68afb15c2097c0ae8af909aa1c14a9a844911b2235c57a888b1112464a21cc25f02ba2b841d285cd15f610e4582877b0cd62be4382844915ea6294adf831d0b7a638c9d788ca8b9b097c21c8b050a9e2b840ae8af90e0a24ec9a6944d15ee188c31b8af52482235c44498e30b7a28b458085d50ba2077457e8eb90df2108c93e443984be2b841d286eb02ba2be421c8afb0b9a2bdcc838af528c2414cc4788e70b7a2bf444985d1322e2c040ee871d322250e4b53457fa8c2128e47188d3248110e60ae8af904be2b841d286eb0e0a4fac57a990720a622942de8643263a2bf20aec25f0bc62c046308af70bc62c0412f86e7160a137c251855325a610a4390918b03ba556c21d84390cde1c5c99587410cb215fc1c7815d07162b8437c85092ef618142de96ff2e523a9c73b84b3016e2bd22f1c5e315fa568457b864304be2c1438086e731c1178e9fc8af52b422c142e6d9070c8a482c12f44a384be0e946d48ae084bf2c0c2518b05320e097c05d83f315f22bd438485cd146a2b8212fcaf72666238c4698b012a6a097a251caf713ce2bec25188672b42297c57c948d0b7a178c42e81dc89471de425184df0aa61f5c969944b258d128ea468435053216f43bc89e715f62be43408af5202a0dbcb8a855714be21740ee866f25da23bc0d7837d09451a064f38afb15f22c0431f948d0b7a4ac49e1425f80122b8211cc25f047118461f790ea826b0aa4bb140278056009c05981348c0b19bcbbd860529ad071ebb681cc823f047c09581c6896b0e945bc42e9868a1bf4b9d968726790a76a3b9869018e12d414e964705d1180e11d92c5149e5cc2300c669099a32222f7c18f067a5784ae245e982be5e9a2eac6e725d661e2125c24b0a311736377864511491726410807082ab059c9ae81548b6f115422c91f68b43107c019459f80aa4c122cbc323002515663d195b90ada06cc914434b853e2052008c0110695147600888128a3300443af40a38022028a285c01117e9068600881a08a13004480f450580224dda187c011061d140e008906e89d3004486644d1802217a225bc0111119123600891c888f7004488f42258022089221fc0110bdd10ae0089852882f004484444118022408a205c0111d7d0ffe00885d48663004419843ed80223fda1f0c0111b250f1e008848c8217004408543918022102a1bac0110d010dbe00890808087004402142b780220ada1b5c01119310d660088d7084b7004412d435380221eea1a3c01106dd0b9e008956e850f0044764421f8022087a127c0111d21092e008824a848f00441a9423d802239b211bc0111cd1084e0088e5c83eb004437d41df8022390a0d5c0111c6506760088e4083370044b284195802238ba0a9c0111c4904d60088e1c818300447464079802213a203bc0111c2901d60088e1280e70044450406780221e4202ac0111c1d014e0088e0680a3004495a4033802200ca027c01129ed00fe79a85eb21a1009637a98dc804356d4182401b8cb2274a00ac63d2999004601280110042131c00d804f00a200fc4dd80530ac2158c6f88015123215242a889e280a724ec4f1854927da489c3be89f2807f00940088021003600fc258866327ce239c40b80531276019c234931b00aa12aa033c01b00a624ec01280110042131c01f84b100cd014e01f802500220084263801b0962013c02885610ac637c402989150aa2019e4e2846f2b222dc44e74053807e4f9c47388170cc613fc00884b10c8a11a498d84ab00a601565b880c080a700fcb8c9579082d00960088021098e006c01f804f00a2054c4f08041263627ecb8c893b123e15842b18df08043008401f802500a6260c19e86ef1aca5c1450086ff03bd014e008807300f213440128135029600fcc82926b145d009601f8021002212c432b80090c7e2124630895d0c320094062893d1a7612dc4b7897f2b2225aa012c03f18c218fc02a80510dde014c9908d3b09be3ca452040218042006c0338025249226b2012cd3b00360094029c63f007e195c00884b100aa014c3778fa1114a3a9c99083230e1216f44ff97011291008600d8067249201dc03a83b9007e1d4c3bf801b002212c44b089b1135a1bbc1d2865700423e82033d723001226b2010c04f00ce014c028909b208644dc04781db00410096924896080471c04b824021832a597200fc1bb2451006e00d81ab003e) (q (ReplayFast.packedGroup 6 0x34e40358d288c2b355c6b3860988b210da2bec4bb043a1f8441981bb1aae01ac6b3425980e2079465d8e591c36398c0e0825885a3012401a857b0af2206a12cce7d1b3e05dc0dd8d6f2c1607547458e971a8501c60f2810900e232ec72c8e7d1c3600d4230817705a2096407581c11b3d0b4613e82c11b890966226804d0af615dc3cd81510fee350c0bc840704b2377a038c1e5021215ec2bb844f00e21184168857d194632c4142806b112e20e43f7882d191605e42038259193515f625d844f009a042401a80eb0afa10dc304827f0c1f0b046d74609809a113c21b857b02a234a40bc84072c8e373a2bec0eb006a12ec227804d0af615dc2ba8e11050a1e6c3f68879058217746e083a5048512ee0b981751c210b461688415006a12ec1c281770a5307046c044bb870a113c02681c11b0210de14295f100d50b4616884158382324a168c0e305a20e160e08d9485a3113c2bc857703823604666806b112e20e421b882d09fe3474b9d82051b3901c6227804d0af215dc6558e091caa00d4142817700d6225c440883900e210dc41680eb09fe34c46c588f71cad0796084857b037610ac230845d1caa32ac72c8d5f1ca600d40e08d8b01d605d4b2096471a620e0c6eb41518092141c409413985ca095a04bcd170ac23442007c003001e04e416881c518e6025c66182c7059a33f40a88d0c812f040c24b809329ea036c47897190cda025a0a8c0e7008e15ec2ba8cf904f6090467c8039092e040c3f38151080634240e1844d19ea05d43cc41518fce33e401c954d267e31cc23095ef03ca1be4c6c81511a1211343cc8163087e23c20a8d3e10bbe4aea09cc1c51a0d02b61f88e08801f000c007857b0aee15d416382cd1bda36e413d87c5048238243f287eb0fde1f0ca928d31070609646eb400f800602b424b8461025e4cbc007809329ea256cb6c971901324c52007c171020606f4230857b0aea0b1c16681c302721f140a8800f02621f0c3f5824104f635540478cd682a3054401b857b0af20e1400c810f0222346c1bf8d5c870b00dc2bd857902a20e146ab4151809601240238cc519b24adc66a40ad80060b3416381c3037a02b46e041399a9e04e40478cd0815b02b43f587c31b2a598c6b34139806e15ec2bc8d4f19a235cc088804702da0062056c57b0aea090413d8df480cb09ec120406189be2bc2001c4bb00c23404718852902721f246c28003194e06d42be8d5a8007018468084bb02721f246c2810702a202b4696810f00060124032857b0af20064044808b01b233720a8c1d3027302b469680611a02043c718852902a21f2c0568d2d00c237ac680406180c238c2031c1090855018629484bb015a34b40318ca700c236143e480eb02a901863ec8529097602b469680611b0a158c71d40638a5202b469681b91ab601840df8d8480c359fc034813880bf1134aeb882c800712ec20a8e27015a34b401b803500c2018c02f8d01194e06fc6c287c91c62182400144bb897638c2162c7830f960b122bec0ad1a5a0124032857b022e00dc2bc8019011e337404488b303a65a2a25dc0ad1a5a12ec6c2857d021e045c3ec8d008afb12ec6c286151c5a11540568d2d009215ec2bc85290afa356c3588cdd0f26217c3c0808b0c1d1ac671684bb1b0a14a42be990f1ab515f62be8d0108aa58fa2bec61508aa0194427857c8c2b00dc01a87f51a01183e0da8ca6897738b422a84bb1a0202b4696810f0a5258f225dce2d015a34b441581d51ab638d40dc8ca7097614a620a8e27015a182469644bb815a34b471181d51ab6076466e81f91bd203cc22a80650d6e183c30a86b1006a120c35e83f110ae20f443484bb19c620b429484af0e4e2224423482b905638b2416c5790aee141c21b482b81e6115420a8e27015a34b49af860989fe141ca1c8e28882b38c42ba85790c1210523e4c0ad1a5a07540ec8d5b19ba5bb471d4493adde00c424946098c1238c235ec0ad1a5a012403281d503b2356c66e8e2303f237a40788071050209d4702837d1ba518264328d85106e1f1c0568d2d0c120b746804609905e21946c287c91ab620ac43d882d10c2019430a86090d7a06e471a8ca7090a152c9b9933506091f263e480ad1a5a01940ea94e090cb20dc3e380ad1a5a2194a928d0090cb20bc01d884f815a34b4024857b0af206fc0d98ca71ab6206e04681170f01204e2bc8577089a3c623e2c27d109e1f14b6e479380ca14921d0c72308b2220c035413780d65bf4b70400b806e1494b1e886110ca002c3df8793074204da1c2c111003102b6056837f1c4502b61c28dd31c6215ec2bb8e0504ee09643f8882d015a204c71340ad9c0a0e146e982770af615dc12c87f10fce206c680884f1b6642bc71887f9110201ac71f87bf26b20194b7480312cc211f405e8131194e003c056484f8af615d41ad8242903738141c28dd304ee31fc40d8e2709e213cc1c78e2290430a5c060481b8af615dc1c28dd304b21fc44168e31102715e42ba8414870b0e2c711406b8aee15d4391828508b21772032c0651b0a05d4718406580ca01ac2bd85771c6205c40b581771a0234b470281b306f60e0c1c28d5b1ba609643f8935918fe06fc71a8ca7011a59a49888e268feb06fc65347d98366356a3ebc57b0aee09623ddc2fd28291e469db8b63010e30123bbc71d0877) (ReplayFast.packedGroup 6 0x328c64b836906a6164cb74823300624c44acc872d099505a60dd8465029a355c6a7816906d20d4c2c996e90fe203f4018935919921a0cacc416988ca15ec2bb8d571a9e0d4c05680fd1aa6332409cc2750271053616887a52c3104de2328d29191606ec0c083530a06346c0a980fd1a3a349c66281d700e2348405691251a4501c62bd857504f65444b0c406b808e01ac03881370382347209bc17902a604dc0e08d7a826f05e42bd85750502105409b835703820e1421b817702d2053412087ad1bb505a6232857b0aee0a4c2c996e9015a013c0188d7701fa56640258e9f199a11f4a83413788ca15dc2ba8137029a0db414985932dd208cc1188e3d171200c427984f118ea566437185a926f505360e08d72826f03b4140817908ca15ec2ba82430fca1fa43f787a9026e053414690b31c7a03f46a28ccc829b35dc0d996171aa504de14087d680e301c4645817902a60fc464f407182e600d40758071026e05340bc815307e2372c13b81691bde3a5c6fd4169809615ec2bb844d2c8905366918277074215ec2ba814d05820904690414d8af615dc3f287ef04ae0b7c23d4137815a04dc0a680ad1a4204dc2bd857504821fa43d496190376346a0a6c0eb0af615d40bc90b301fa05340dd82410fd21ea4b0c81519a8a33220a6c17902a602b42be413784fa0544690817902a501c669c817902a604da035c04700e2079424a806b02d20bec0dd8d5280d7011c0f2849500d605a40a682fb08ba07641f88d551bf65bb466b445d82d202b40a6815105f603ac10e87df0fce06ec2bd8575091d0bee075845c829b042434f82fa80d702b424a81e500d604dc0a8814d0b5e4b1a2bec3f11b55054613e82811b550536075803502d205441f88dee80d702b40f2849503823934075803502d205241cf806b0fca20e4168857d02a23204724814d1ab915f60a4839f00de09f44168c771a9e05346dd406b80d609f46db449580e207940e08d77015a35cc13e8494829b100c2d5858f263205346cb4495815a35cc2bd857504821f94168843683cb01c42328c9b051a0794649810702fe013a0f2c07119360fc464f81090d3e0bec65440ad86da6222038c0710afa02b43fb83f103ca10da247c2411a9d10de0dd81c11a95079601a80490af615e404681170f1501c60f28c9f091e10dc01a8465020e013c1498dab036601c46aa448f82fe10de6bd80eb2c8206ec6aa41e5815a1fc43f382770af615d40a9817f03ca0b041208dc083cb02b43f887e704ee01ae0b4869f021215ec2ba82bb0582090464b8d7318ee00d407581511b76100c95d85ab26f5011e2bd8575195600d40238e0900d637b40a9817f1b1603ac0f28dd704ee02b43f887e7058209046dc41e582a605e46988e5502c61a7c70482c11b7209f40a88e530b4a1b241e940ad84ee1f5a035c06b015a011e23281bb06a6357c07080471a620dfc723404785a21e94b0b403f8006003c04b803f03ca37b472a804700d707046c540479cb211641418cab0aee15d40ba80471c1206ec1b481811abe01ac2ee87212c1258147008dd703ef012c74f406b9fc62262023c17508b232ac0768035073e01ac21b86b11132011c9ac8ce101fa07dcb0c8d5e83cb000c007803f012e079464f848f092a328c2bec1c107e2324a24acc9f038206ec6478c6f192603c424a8c8b097713cc2789326892b59fc27f8507287232b2247c00f19610796001800f007e025c0f2848f09761252288cc75264d12ee27884f306fe320499344959c3e158470c448f891e070424a81bb030212ec2be85111a3a5fac68d451181da00d4024816b0a22352c4c48d6e8a2305ac02480ed006a15ec2bc808d05a2045c3ee878319de14446cf457d9af6355469380eb19de0b443ee44bb897635ec6aa81d51a4d12ee01a80ed0976378422c82831a7a01240b5878905a235b225dc4bb0ac2351a25dc0ed006a15ec2bc804902d612ec04681d5022e367c3c1851188b20a0c3cc44bb82d6074c2308d4b1ade07641418cc902a203f49ec8d610b06013a24ac0351bca386c69485eb1b0203b4141845900921e24b4982d103b2355c70c96ed19b1123e0e08df51a72365407681670376359c22ec2d103aa4df20f2c003001e00fc0f2809687430fc469342598e2e4caa0f2c1e5070a06ec0e08d4b1b3e35ec03580ed1bf222620f2c3f102e603ac01a8df51bfa182402683a10a2237ba09bc3f11be901c6046804b0af615e42bb8fc3022e5ea201fc09703ca01c412c803f194604dc658403f8382117401f848f0ac204dc70c448f8ada396c74b8e6688bb00fc72a8e5f0806541473d403f838200d401f8e5f1c1634cc6c684590bd601240758436807f00d422e8d8b1a3a36546c0803f080601240358609112e038c1688ccd1a965a3496391bb05fa61ca22ec4bb0afa1adc72a8d390092100c64280eb0976117401a80ab19ce5a3418684ff092a123cb3f82f923761852055c0eb0116076410e87df26b202ac23e94dc8d6f03ac01a86b108061adc69486bd19b2022c0ec96028d7b31f4201968d061a13fc24a848f2cfe0be48dd8d568d6f0e8427f968c8d63382469880490c1115f607580350afa12ec0e986b70d62321469c869903b2339a35bc1d318fa34a434c81d919b11ac630483a1009213fca1c8d308afb03ac25d821d0afa1f743f082d11066)))) (q (q (ReplayFast.packedGroup 6 0x108c21f9838808f46248ef872323d500fe37c84232d12166a01cc6c51e7100d62a98258801f0bf493f400b8016003c01c90de801f002c07091c3006a3da40f996eb001d00d68e180650015003ea7a8035039d002e007800b209a00d43de8fd0801f46f4005904d006a3f440878165009213fc28391b102621f0c007962d008d003e005904d006a3f44087816502621f1c43487c310aa46f428391b1238613fc722806f0a561c8400790df007e460cc14828104ee117c8b1913d255a08fc1e982f50d1100fe0378271030600fc8e282830bb6458c0828f890ac646a48db9271238100fe0c1800b209a00d47e8810f02ca140c22f91b71fae066c01f400f8016413401a8fd1021e4b0c10b800b209a074c7c381d5213e469c0079408807f3da47718835238100ee22580ca806b00d48db803b0ac6470a01ac0570076017c84f803501c203e407f8f691dc646f401f84a7236250e48d4805b0f964d64b2a405b80be427c01a803b01f23da48de800b209a05ac0ed94e0807f002c826816b063100d68de8455001641340b5805f213e00ec0bf8049238200fc7718035090603bcb4087a90f5e4d8c3ce885704e2130402785250a56141c2ed91b108be4712007cd130616003c0094057a386002c82691bd02d613fc01d803f1dc6158c8db84550a4a21849ac805700b5017e0d9803a80b706cc84f4057811a158c8db9685238100fe0df803ba38600ec77191c121be00e4005904d02ce46f42b8803f2dda427c0ea967f0f4e13fc28384852362011ea1c91a8807f002c82690df02ce3da47c3808b2c0500ee01d90df0072002cb20904c807706e484f403981e646dc72280f101d603948b18ee31ed2017cb06849109320be2005c00b2385003e13a913c8017002c00780391dc603bc02d4039801e00ec01c91b08077002c0bd81f12d2a5a947b4802f01d2018a01cc0392352002c2eb918300d606fc84f8fd1237a47040bb916b00b500e600581f10bae460c035800f037e427c7e88111237a00e48b195450f8e21a40bd8563236e03a4b708f69238a118c08040399fa2015c034908f1ed204ecb45400fa37a002c0078ee3037e01ac84f8fd10222175c8c18177007246c4026844d0f3e0a0413e91630586447201cc06b213e044400580ff0bae460c0bb817b2d2a00e4aea879f04e20a146ff91c4801f175c8c191bd02ee01ac84f800b02f607c401f91b10a2600e4b5288f7005e04347e89505236e003c24091a9008e00ec3cf403f8bae00fc035806d213d00fe035909f011a175c8c1800b02f60a04142803b22c6471401f8153236d01b68de80352306202c040406b8bae002c71b81b309fe144c8d881b51dc632847b4808b01c646f4226804d1fa200dc8c185f50ac63a248db803b007d0196074805b8ac646da01fd1272351002e2eb80652362002c86f806b230605cc8de803900da0814a1c908b29ea5cec8d491b71dc600fc02d8fce80db01948d891bd0072437c005806b2baa01b401f406580160194036d1d9234d01968de844d21be013403585d7007f3f4401f91bc8077460c13e803a807f437c01b918302ea035c8c18277227a0e2c8d3403b807e4472005c5d70076144c8d890df00d6460c7e891bd089a437c0ba84ff001500ee28a90df00d600ec2eb80648077391401d91a926220e1c8d3406b81d6039477196971ed101968c191bd0a2646c4226804d21be05d427f80651d1205e408d8e4504ee0a1413e913d238a44742c88d7880cb081c8d3403988aa00e4031d505236d017e04980f701b6018c325830d2362017c00982cf223a09ec07b94f511e2074c03591a880c70a9c02f801301ee391416a94f503a6018c8d48065238a5794141830d236201ae8de822321be03c40ba806c80cb074c02f801308ca0a4c10f8aff21be058c07883f1043a460c3ef818102fa1efc7e882dd2099018e23088f12bca4c542c9966680bf03dc161911d2c1a3cbc16f832f05fa4714478830d227a46a48d8822d2c6253fcab6403fa306391413b8281050a44f48b1803f2389011e0269439236100fec448db10b5900e622684532362100c8d4400f897a5422001c00f0006025c01f804700d600e40bc815300be379463d84ba80bf00e402f8ca30a5205e40318cd901fa03041498daf00e20792031c0ed0af615dc04580a90f521fa43f980631b5e02b409c8dce80c715ec2ba806480bf11940dd83530a0603f402f837f1aba018c13a837f07063752031c4f109e60e0c2bd932718e231bc63c81d70f71017e27884f30a2100e6232857b0af215d409b80490072017c03181bb06a6140c6a580fd192602341688117199a00d43c387e50f6a59746bb80ad00ca35ca031c05f0af615dc2ba8ca31b02041c0bf81330182373c13882931b5e09043f287ef05a2095c6ab82df05ca079c66c405f80be37946c0817f02a5017e0c0850302a635ea01cc13708ca023c02f803900c6183c6f24063837606040a9814d1aa9017e64f8063194500e601c8217009211942bd857900be06ec0c0835302a603f46aa8ed7011a045c162405f81d6059c2328de50d3e38440558cd90d7a382c283805e811f15ec2ba80f102d200e413d808f00e209043f487a902a207960dd8d5682a311940dd835301fa0542047c04908ca15ec2bc8ca303760d4c64780fd03aa045c643808f058905a6232816918de) (q (ReplayFast.packedGroup 6 0x9a4468933911ae222413e8ac9115e281cbc1427dab8a1864305846f102a29da134d3b725d22b3a0bbd3392b8904ae03180450256153c3b185530aca158438c877b0ef21d0430280f3045e04bc0bb8ac9157e4fac55241778a9e154c0bb826924822af448d891d2d6a006c46c8cbf157508be0e5822f039109a60bb924127da235c53d88af10124dd20bbcaa314ea40a4974412b8aca59f2031c7630ece15942b0804507ca1dec3bc8062815f1bf41ed81470255018e2a785530e321d040318187031e06240c58605015e2e7c079815b02ee08bc0e4973b20a23e442418ec31dba3ada117c1c50133026427b4177aede0f320adcbff16122f8402080390baa2fea079cf1b289202f424e847508e205da057c14b015e4edc9208c4f31862ff2057cc210c0a236446892d525065fa4057829f28ee199c9d997d9063a2e0cbcf8bfc815f235c40488d91126052c61b870518421c643a08b2d0072314c28f805b20be2e0c19e95a52256129201cd717245e00e437c886a80c7153c2a9871902b6052c07980af11a24a0c3d997a50782308461b8b2d0d820cec0318d9118a502be2a78e930dce1c643a092570e964904941863b10462f0c98c83ff0dfa06c46cb810d023a0e7cb02960907360fdc5f796eb0436260486c83fd026206f43e188550f561304057883a81e71b9c85090852146429484e821901e6115411788d124ae1d2c920881d0c161304439885310a24d8c4188525322a152a117d2830f66502c1ed8b8282b718fc0f988d9113e056a0f9c60525d1056e96a88d111ba4a0c3d987952f920f0ca05829b0c2618640048b6915d22dd452587ff1701033e9bf84d52ef2234492a40458ef21dec02280cf030e0fac0f983e50296088c1f597710e324b042ab980f03a6633c0ad84b1045e09a45de8b25319a191413bc6430082147461e42698ca609dc13481dd02922eca13bcb1b02922cea134c4d5319a0a7c12cc60b079d08be61b8a19165a285c5e298cd0c8a190c4c58bfd11fa313a0adc5570ad5011606783eb0ef21dec0f983e5030e088c1f597710aae603c32987192582633c2b584b1008a056c108c5c70041056e373863f03ba63340108b2b16462ccc9f5851d1619011631f8211008a056c0ee88c11679011659786050089084631f8bb5163a002496680c482b705245df88c1164d0526237843313ea5712010c63f0041033e11183eb2ee2155cc0786530c5a1c6496087490ef21dec0f983e50422083cbc880bf0f8205240ab81c9025e051c067831d05ae08ec0ad856b09620c8c09a822f018a2cbc59e8b2704af54d419e82f0845f18fc302874b11b2235c44f88090cf656942e38aec82b708ec1f2877b0ef2052c12b86eb074a0d8c40488d702960e9411d93b702b609341dc8eda82b72f347cf8b34819f1dec1f5877903e6155cc078749044608443e083e5039a1c6496097712f22083c0e48147045e04bc0ab80bf0ca6096406788112a6e0b04955839531b20cec0ad814b04ee1bac81393b682b715ac2588fa6819f088c2ab83eb04221f04c07820f0392051c0ab862d0e921de416b8ea50aae603c31683e504460fac10887c10ef61c6496097712f22083c0ad81c9028e1d2416b823b0ef207cc05f8259045e04bc0ab8653072a0cec1a782690066033c2b584b120361184b74804f1b463e9c0a586eb06c2202446b93b704ef2f349cf8b3484d300acb6c856a845f18b4117962f05ad09660a4877b07ca1de4062825705e607745b68aed08822e0212bcb7916de2e0c5c88aef0e0a216a121c71923f908fea58964e8133026415f42398e1e16e2119c2890c3d02d605a8390846319dca9b422d9526031c5d9421f89d6239c98f4207ae4a1462102ce8331a507ce2ab955a83e32b3c1d286e72a6a235c44495c3159a318456981f111ba1e5446c889f0c7e249c4948721007229a4191855d2d7e0fec22b85db01e6154cb498ab90e0a346201cc7150e820fa4917826d2a625d1c2e980392efe4b24b5241f1874a5c2cbb58a6883cf0e9437392e90e9649045678c050c1a309c1ab80bd0a322f3419e8d75077e2094422881907ea202418e93ad047607944428631096215849a682a7189e51c459a41e5a89202f44424007800e249a0cdd47d0086516a035c06b0bd248bc15782b306a239820c1c0ff086905fe1f6974482ef08f4988416989be4bca0b3c54d2b5613b403081b3061e15aa04dc09b2cc105964e88b4482a324c41d2890a829b49141f7413b8ce2491209cd44d249904deca09180822f106c27d41078efe002a080c6f50e7503de2b280f701ff1df41f980ff02021cc42f684b882031df408380ff8efa03fc0c0877d020227c40e081bf05ce64f4c1841018dea06043be81050201043e32582da820f409466341018e261042077c10101de27e2080ceb10efa03fe2b884cf099a01da07bc73d01df17dc2fc837481d70f7c7bc40e387da618a06bc70909aa5114468874f0c0e182c98940cbaa9a13e427b8a830b6502b61dc881124d902ae3bd935281531decc524097a166010c1cc4093852e63b41ba80bd08c663ba047c5bb2e2a16d2045d0030abd02062c2860280e30c8c3e7406f82e21492036c0bd0815015e37c8056807f021401f406b87ce0c6a013c3db004d01a622685b680cb0aa411c40638e16455a02fc65d2421016e369826880af) (ReplayFast.packedGroup 6 0x2374190880911121e541af83f70d76086450640919e6e4fe45e28bcd276e236440b9869176500d63bd80072ed6006c01a80910c8a190c090877902961b9c02287410f6e04ac37c93f928ce2d8c097981e8257190c5c593b32462079a090cb0f27f22cd2048c77b008a001cbb580350ef2052c00d8741060a2344941809114da1edc577940b030e063c09097da81231dec0228007006a1de40a5801b0e824b34c6687b702b900d600d8007008a1dec3bc80350646024431f8887259a1ff445680c5080a5d7437382f304a616f45cf977b14fd024600d87410f6d00d63a087b72ed61c643a08091018a297437384df006a2244974842911b2224c4e68aed0cde556c572838f07161f4c37c991f15d20a1c9a686372e510246bb5833d2a6a1bbc46c88d7111620240bb8a6f09be0e941af812f00c213dc7d8840d2afa07c200dc0072ed6011438c877b0ef2006c048812b02a2056ca9a88d7101210740bb8a65040b29bc483898a82ef1bbc31f833d286e061c0c7817712762cba0bbd53511a24a0c92c82a30c261bbc31f833d286e23743ca88d710120e94ad283f507ee0d7c13d82172cc615ac3e184b10fd600842e8824082b703145738a5d0c7e0c1446c88d126fe2ba49a68f3715ca18ac57185d5197e2bb20a8c12b0646196c52b80c50c7e1b9c4438b9f00e23e842f08825115a054448683e307560812095c14b02561b9c0ad8b79096a4b3452386450c8608ec8f6804082b7056c322864302ee550412c417782b6190c32287050dce085c0bb97a510320bb4404888911ba34643a68259067a0e94942835f09aa3bb47be854a84b32d8c28e8b8a82ef056c32287050dce061c0ae833d074a362494296d109a614bc09785431e362ff20aec187150224ec0c78b8282b70c14c6692cd11a2061c540937f12762e0a095caef12aa254c59286ef074a35d43828825118a2d6c1fa83f731c648fc078828308b22012048c7790ef600240a58da90036001cbb5804509a613840488a6d164a018c5964091828e024432180af016a2e5c0318c18816b021c62740af810e2b3a048c29f0dce0c14c66837711b2235c46888dd0d762224941879516b60244558923d184102461bb834306821afc14f86672fee186c50c8a17012211b400c83db1f99018e0c7937f11a20c14306825880370f94003976b026a01143bd87790036061c6f19409016a0c8c0ae812b2ab617f40ee862b00c64d3405788c70b8e031c7bb89bf1e9904ae3bc877b07ca0114003976b026a057400d8de3281202d40c387190e821d940bb815b02562ed40578f370c2e2ea2095c323118e04ac0639319047a1b8c37c9821169e17447a995cb1f2905dea0481870d9613845e180af025622c2057cbc7018a2ed45df846f015e54d2095c8c7025660845a5412b818e185c0958651168d05763bc877b07ca0114003976b026a006c6f19409001202d638c814b177a2ecc1168f750eca04ac5a98da909c202d2095c357074a3d741be9605011e10f49a581dc80370f94003976b026a011438c877b0ef21d0449d801b0256052c5498bbd178a2ecc5a9860527d60e945d3803903ba19bcaad80bd0ca23acc863837d011e535c6e68403094104ae3bc83e5008a001cbb581351276006c095815b91622a52095c3e5000e5dac09a865b06461de43bd80451276006c302812b135e2f1c0628bb52a6a5c2c6058fa111b20e8c96a8817053904ae3bc877b07ca04d4302865b064624ecc108b4d16922d2c9f585d5168e07740958581169d04ae3378741084a193427b8eb32e761d7c2b386dc80371de43bd83e5008a001c00d87651b521c6405ac3450012051c271814b15262ef45e28bb30c0a4fac5d3803903ba023c1be948706e656047f3403990ba16f498e8438803736a437e976b2ab617f43cb812703ba163430e92530bf604ac21c91e6800f01141f2877b0ef215842b287670aa61d8c2a78007003600e46d4812704a636a4004814709ca2a4c5de8bc51766072427b84491f8e50e45d381dd04d602d201cc7790ef60f9402285610aca1d9c3b180070036153c2a987190e8200e45de8bc5089203cc5d340398e321d0401c8bbf16962eb4a9a80f311b2097c02040398c0a1c643a092e901e623644498039175e11245ce40398e821c64079860502b604d40ae8039175261e40ee415b864619647d080f3045e4a6c259973b0bc22a1c5a385f10e465c2a057c17711a1006e2a787190e823d3c00d4063952a2a4c54585d51511006e2a9854f003602bc38c874104d2056c031827d09ee5cec0a18e21072d09f674993112ec2109a0adc01b1d26576480d815b2892109a0add33f2e76406c0ee80852c0a10844a785d305be05741298a87174e056c0208fc7173909a62a78e930aa61c6413e806320361084134427d97e250c2134d4392b3216ca057c54f1d26154c38c874103764cfc27b8f4f114e1034a1c8fe700c6109c0f29431063a0774057812b82962f1c5da8bed177e217454a40af88720bcc27e8bcc80c701fc041964f23f9006e6d4812704a600240a3814b15262ef45e28bb3137213dc9f68fc728722e9c0ee9581084250c2003c54f0aca011438c83e50e8202bc02280630256061c2a787630aa61c641f2877b0ef21d043028f4f04d22364468888b2506001cbd2827d157e2af448e96b50036299401c8aba84fb))) (q (ReplayFast.packedGroup 6 0x1c141358c51276e235c444898511fe315c2de871d2d4e50e4a28426b820e021c5c3416d82da1df408c416d820e093c5c3411985f2041e1ab81190a320f646008645020e05b462d86f504d60f2c598426baa6a236444f970b2eba0e7c2de957525fd05b6083811907b21df4005410786ae046428c8c0107b228845128c5d020e002c0b682e1187505b6322830511ae222438298e3247e116429188dd0f2a20241d286ef13da0fdc18e80f1050609ac2f141198dde2f241a78613053e0b5462d953511ae237444487950232317412083a52b860a342de8ea707ee12c41b8411985aa316ca9a88d71012236444f888b17920d3c14f8b3105460a94309860d05360cf43778a21144a50dc08c8c572fe654c4b5c8acb0b7a31440c48ea70cfa13f42c580f5063a0c94228823b02da0d7c1d187890f02103c9678c0082db0c9475380f52a6a23743ca835b07ee3a9c27e8451315504665e4833d069e183437782d5286e061c62d953511ba1e5446b8809053e2cc41518613144a04641cf83f507ee37441af8327042e05b411d812f0b965cd475384b10ae21cbc0e480b309d1046616a8c5b2a6a235c4048bc9067a1bbc08c8361025e35046638c3b09a65dd208ccbc9067a0d3c30686ef05aa50dc62d953511b2224c46b829f054a184c11d811918760d3c30682d518b654d446c889f0c261bd45eb85bd1d4e19f4258831d03ca4a7a08cd7750232135c37a84a50a6a637216ac36517920d3c14f8b310c1a0a6c377874b11b2222c1bc839f070a314437a832f0c9663742de973104761a5416a97350166071427443858de617b4c6e43798dde0d3c306874b11ae20245e48d75104a0cf4a1b8677053e0fd41fb8dd1137a0d7a1b2cbc9069e0a7c5988c5d0c1a0c1446b88092b4a08ec34a832f0536192c16a81c3037a1bbc1d2833d06be04bc336822e869f2f2419e86ef24b2206417688dd0e964edc3228c51180220241ac42e19802191426f946f170e1bbc3a588d710120b8437c9467025e610c5e4833d06be0d841d2823b19223172170c4df28de2e1c60086450dde1d2c46898cf159631443be8c5d074a282462b871b184a11a41a789c30e8a30946288b871412315c33483a50aea19145658b31018e61044f682e1063a192c1ec85e31d664b147a2434f98ae19a4377874b11ba1e54468928311b2205c5e492cd07ee5fc4a05925903ae16ec309947e847302ec2af856c83b742ec83e81db1f2d04360c381b10a76043435c86c11439019632c888b113e162c33d97ad047612c418e81e480ab194405e84a1093a0154032821283df4f4cb75967a83571ce4281873480231d0c2778010834b00a4016834882d703b49b84017802e1cbc91481bb059d02561a781de802f0b3c397943f09c21d0c39588bf0e6648a4bce901d29ca50e40c0836503561c840d981b9034a378c20c83b3261a0de42b08077047216c404a8005002e03ec0f79009234201a4965817502d6403a0f7d15f22c2445c8ae902b04fe07ba0d2c1a50565005e8d09045233a467c86c80171ec10d9639982cf034a0e341b2838524a10e3639588be870f46cc8dc84831dc10e1620f823c802f141c00b437788ae116483143739ef203a48eb436d92fa014a1b4c6cf06120e32032c34f00c90d4600385532b424d24a25861d0c56224496382290ad213dc32092ba867f0cf447288e31176234cc504137826e3f2a0eccda71a92076467840ab898e19ac0548297015500ee82d878c802f00ec00b91148663209cc09431b8d1a1a5c98c4319a7b2530c2b8430f8cc6156c3ad41ffb1de131c679412d83fe04b2186c6ef2e390bee18a978b06250976336833104b90856133905c83331534ad485f302ce2a6c12086fa81ab068c933407987ce4c8c13380790332035410a42f998b600245c342f58c321f8a098c1110fa204c2024c04d0092143a179c28f2a390bc60438c64845f4cbc11742dd8cd2013c2f380e285a356a437d42cf95b60d441a783c6858b0ae4a048f04857f01dc5eb42b3847a2b6a157c5bd0b824a9a14ec71f27010a36bc68b308513410c86b964121350a1e33781af071616d2142cecb1dbe4632140d717172904a6ad181dc812356ac2a68129012109f62de85c704d1029606a80a484d71e6411d87bf06ba0d8c19f971084d34a9c09a425fa5321d620d6c71303590906003877e83e319dc12081f10efd09061208862849f0f6c0054241846e2a54a9a88d1250648e40f8924715bd08de1ec800a83e3001c33b81f10ae212c455986050cb23e84191824083e308dc5598553157e07c456486770c0a4fac5528009018a001c1139535001623640e081c3112613dc127943908422b44a1898d515ad08de55980070ada07c456480070c7e08dca4e8253952a2304120c8b714dd08de0db800a83e3001c2a7944b15ae5aa42768abf156611149a341e7adf615c20bbc4f703a2125c4b4415d8866031c7b641298dc20d3c094823682b719cca428c4c82a3014cc45813d0df200cc029841f09e904ae3318da082434ccc61040918e3e4c92022c6e7250a4a1c18240358a9219d200dc1992eed001e1f28007006a1de43bd804500360244bb581350c0a196c19192e91f42237425887950ad6085cc694091aed604d427f874102962a4c4d489ab0dce1edc4488b5308520e940488ba700c249044f6812f11ae) (q (ReplayFast.packedGroup 6 0xd24029425780121462121c6f525fd07ce0a197a283cf144ca9396a483c72d4406c414f866644220a4c2df1ee22274a0494c30be1040e332810312022344357874c82630aac327814f25ea5c7a092c149018a078c0a5953511a248e49418131189604949238bbe83c704945df8131189603148f781e3320230fa0f1c125177e04c462581e3008219144ae8b2726124c8462141e3824a2efc0988c4b067a5c1438398ad188505260988c4b024a2efc1ed800b0482078c593895d0c8605220f1c13118960f6cc5b9491187e02e47288c43068a0504a98922f1e3e521a098c007116e2c9c0988187024a2efcbd282ed11ba079c335981b157e280c29e81e31871079e0f9814a83c7078c60d415d800e1e8a0a4c645187e49ac0204131800e093c09887a3187104c68f780c502624a5455f4131824a2efc19e9293031e1ecc2a49437100e01043218359187d049609297c318720f54b91824b187e061ca328040824b306c1f28c4b0a3260ac020931b1871040e14f86650ead03360f8814a815f002453b4039800e22dc0039295000e12a40818039015e04c456340af8072040c00381af1b7e02bc0988c37165a314c21980c70ede550c06694c30ac60572066c1e71f0a43dc44e94091df902be01c81030262308201cc3e50206001c0d78dbf0e8200e45368ad515622af454986670aee11bc0668433053e2a040578845095e12ac25883df24061c6482f40af88de199c9218643015d00e600381af020614b401c8c2b16362ecc0c78257215202fc66991e50a922f9c12191eb131e41ec0a481250571090e2de931d291a383201cc0071b7e040c2378039026a2c94c0899148073001c6df81af0206199c063825703ba2ef4121885d0a9216f40948039291a052a12bc18f1ef25024854415d8c3a2b1c5968c2102ba031ca1c88c91ee63dbc7b5847f17f9090e09a81dd045a2ecc65a8bbc82bb30dc5638b2d18420574629423f978a0cf45c141bd958e15245514149820a001c6df87410e326464a58953704e64cf4039873e819b1bbc19e80cc824b001caa18dbf047e001c6df973b1d51040e003929507ca001c09281af037a040c0bb8229044e0ce4aa882c105920a5c8f58d1f0b321c641394103837a05240038dbf0ae2040c0e481092a6e5cec215810929621cfa0dec007002605243d18242829305240da81bc8487049400381af1b7e05dc1ed8323026a29945358a6704ae29720dec007029208a40db815b0edd040e00381030ae2070c005410382063eb40bb81c509ed05de003800a8293001c2b8831502ee001c0d78dbf0ae215b42ab83190a9e04941f28cd3163212c40c3814904de06f41938243294a1dbca588324864f0c5499f43258c5a1874003856d0aae0c64909907a84df01f4084826f20f5090e0038dbf0ada153c2ab8125035e2c642b884b1030e0524003832307b6004ca589551048505265328a6b14ce05245314315800e06ec005412583a6001c18c8125078a0ae400395431b7e2924a5294b1195d0496003876f045204940db81b502b504960038125001509ce37e86cd062904960038dbf03a60c6479595bd005a1d0438c81250dfa1b3411382292a86158c3b781c304e60c56a9b9551080e20441ca4273800e18b430e82d71b4a3c920adc15b1d7504c6003854f0ee21dcc36988e080d33ecc1bb8069241900463a1866d0c964c54153832f21da4b9423b847927ae0c541b48267002104a603a8bab022604fc3138041268a238c4698129276e2e8a094c113027e189c0208129174e04c4a3e413f80ea2eac09f8a8704e6044c2968129174e26544cb8b4703320104384934511ca238c475888911a61e543a680ef17520e9491f98e316b62eec12f84590a960a0c10d85c884e7044c3a186e70dde2ea41398b46826316f42ef813103b904feb8c8112826301d45d58a131739044e5d0813f00ea2eac16a8ba9150e0be40898131168d0be638088d711ca0b869278304826320244448088822701d45d583db010e2e8cc678223276e01045ea9274811301d45d582d517521b9c38083a531c648fc2de84590112017c452408980ea2eac16a8ba90dce1c040948ba70c0e182c32187551746238c37c96d522e6148411d836306ba04bc08981712c7a13a4ae28089026104fe03a8bab17420b545d486e70e0204a45d38995132e1d64b9788e511c62024444852111a62d6c18293b70c162e8c37c8087168e0e94c71923f17760fd42de828308b2086ca9485cf0476571409f836285ab04a416a41d5b19e0102094c075175600248178b4680eb04a45d3800700ea2ea40048b4730420be2094c71905c22e8c323866b000e01d45d4828d008209ac543874132325ee45ce8ba1235e22dc09a8eb3018e04a4422884d0a421e5404395c5168e0e941fb81d52e790be645b8134825351c497184b102510b86335800700ea2ea4146804104d62a1c3a0871932325ee45ce8ba1235e0b8446c88d1102e224c99c99172b8a07740c388b704ca04d4c3484290c962d94759860107160dd46f842e18c8601d41828ba880eb001c03a82d581de2e9a146c0070aa60d442b6426b800e4a5203ac70d0dea4f1ca468299116e19dc09a8323002661c4a9b80750ae105b60829550802f1cec00b87348233624c6d1988b0846050c0274107820e2e1c08c816d18ba0d14c3e81471876) (ReplayFast.packedGroup 6 0xa2c324803b098e11ccbff849b081a002c16384c70d5616f427e93f715a50a2e12b853d154d095ec02800b0e021b9c1ec83db02525c7453a414d95920534552803b098e11ccad48adf2552238c46993b727ee2b420a6cac90a7a002c56f86450e8602a4234866304ae2a544ae94f10c960f6c537829b018a19b419790ed25ca1bbc1849321029a2b5a12bc66307ae5edc062928f2d6507f61f4803882ab0a340aa86e50dea1be406682410df6008431f874b11b2234444f923903fa2a9c6ec8ad283fb51840664155851a0244010987d28ce04bc048815502d361f414690e706b22a9a0aac35502aa0e9403e80cc82ab0d54377953511ae2344404923906be1aecc19407d815202ec14686f5012205a4c3e80210006439c2598a750cc204a2010cac7037a3fac56e40038152137c0018cc7042e00840c0807d0be615ac54d83b3042501f6001802103fa32cc26f8cc703021bd4a16871109fe158412b845b258e144c03e86210c5218cc14c90db074e608c700407d89be331c0c086f5285a1c440aa807d052a0a2c14884d10c3a18b4b1a92cf074d055637a84df09fe3e24070930d02aa413a14cc6211cde39ccb1a845926be03847c44257800600840fe8cb30ac21bd438892fb06fe392c45a41fd89be331c0c082170dea50b427f87330532010c1a48571042603f47408cf10b2a07f42268e6a80431c4437a873b0b7a50b420680910012196475384fd150a0d549fc8a7c800707fc05480210c7e000c12b82e311b2239c97786af0e950b8e31f80a90dea0244a168659102e227c33f867b063a16f419182e308524b1c255846f06b754c453342e38dea2f5c659871119ca4bec2b085651afe22d212bc63f0dea0244a16840d0e2219645538acb27f211bc56986ed276e23644458817113e60bc2c49577095612b433f82e30b7a2b64214943d14e1000e01086f501220024001825706b30d643778a8484af3b5412b40038c7e1bd4a16840d1a8204bc38886591086205c44f84890a1a32f433f867b1d5610a42de8bd72fb2339497d88b50006320a12bca7b0dde236497440218cb219dc066802106b615241b4825728c10da600486e706b22a1456586f9305656ac5698a97030e1744a9a833d29290d6e0108677019a1b9c31f875111b256b444f83591bb21be45694359a85a02442068acb2d9e4c043ed42578cee128c06640218cee033431f84df0cb2008412b86f927f22a9ca3088e7102e227c33d85bd0b8e2a84a3380910e362a7423784ab028604f421496f71e5216cc314838884af2b4ca3088e311a60b0a010c5d1004107fe05486590cee07fc12b835900120d6cc2588e311a60da4066863f24150da69769535276e29f21add02f14f10d6612b81ff06b22aec28e8e5115710d6612b81ff01524f9c473889f06b24c7421285bd25ce12c497c435984ae02a49f388e311a64edc161c63f001254cc53e42578586095c0ff434b8152623c565846f15824c742de855f084a2b6427384b10ebe13da161ca9700122a1456081ff01520b0c5658009150a18fca9988d7067a1bbc26a977515b22344941880911b20d6456993b300ca5f4453842c38c7e54cc46c889309c2623c93b8ad3030e63541a58ad9254629c20ffc0a90cb219dc0ff82c321ce2a9c0048a850dde4fac565982b06d23a9c20685bd06b50da60548009150a11a431f8659152e54cc19e88d911a2210c40b889f2506122433f84ad1d560efa1b2c63f108231621add89315a6174481680cc86ab29d498d8a7a858707fc05493e711ce238c4698009058612cca45953514fe227c3a385bd102e32f421480090c7e19dc182921d019a474452e42c3801254d453a41ff81522b04020931b156e002453c866130562a2a057c33d074a502c1fb966306bd02a605481ff07ca2ad41a6874515623184559938315521c24c1386ef015d07fe0548ab10c7e245c54481ff156a001c45b8a630ff64b344438aad14ee22b4437947c83ff02a45588a890cc202ba054c355153207fc003866b015263b418e82c3042e2ab41d783f883ff0d5454c84c701de2acc55a870106ca52f453192bd06aa2a6455a80ef15661c041b294bd14c607fc1ad85bd0d3a0da4c7794f527a10da6206842506d107fe33681ff2b7e103421285bd06d313f4556436586aa0d9454c435b81de2acc55a870106aa2a64544835b14c652f41b2c8e311a614749db8aac86b703bc559870106aa2a64c918045067a29dc1ad88e311a64edc9358aac86b71bf4888931f155e61f4b8b435581de2acc23e835b155256840b38ab515561b9c1aa87da86b719140778ab30dce0d6c003836915690d6e1ad8365156a03bc55986450dce0da63a5835586aa23421b2c54f0ab10d6e0778ab30dce4fac5554355a4724a0c98f8785248e2abc53189c315110d4e22c845309f9068e2638229044e070caa48504824f52bc1ee83cb0376068c093826709d10d46c71923f074a16f422c83f707ea5b5410d828304761e7c1b1434f91ba23ac93041ab8ace06aa1a4cd410dea50b426f873308c60d4c1b7857109921bc2161d269084a0b0cc774339830e0b3a01fc64f07aa0d549fd8da3007e107c1ba803303465dda199d249030e4cb2193c33717a50c961e5834d0262035418ac249091908e63be82388593192c0a386fd07da09cea27802709d109be0a384e309ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3042101c661150104860cc812083db1c24a5e8b2c83c70f6c5cc417b8cde1cdc1be975a82bf061cbf7400f8aaa003a05fc2a7149502762a081b080f311ac2378bea80bb1c04384812480b309d407382e5281d012ea0291ce803b52bc1e581bb0dea2f6409384f8801f0d140af871f00f2146a006c04b013a0e0c025801d001e027400694c307163b6a006c0bf00960074007809d001a0164026830b1db647a407c817b03c6159c27f91cb23aa478402e96cd238d02fe025801d001e027405f91770706465c1f891db06163e3202ed2c704c63e2200ec09d040607b4025804d0706472c7279187003a03ec119864b0825012e04e805d009607b4a61404b80960274145804b2182017493f91310096027413c914080bb012c04e805d0517080c8a0405d80964504025805d21820c04145913080bb012c04e805d01f2643c0bd909303c613fc8a8913b038258fc7db428b8096027413cc3f106fe44d2136d8d7295a052a12bd059272a3f5212acf1520420b94815424d90020ca20a8c71d0b65045ebe1825281a3034437682f123690346019800b01a20cf41ed80c481a3045c3a588d12506236444988d701a22b7c16f8033286e0efc0c3818f03160a8c08382d1024a30cc9198254822f18fc145814a81a300cc11198b3024a5c6462e83e718660344376860518ca19b4145930931e231ac60a854921c5034661983e72e32317426a822300664fac60a857131da12c40a580090cb24ba40628fa111ae0cf4153831d2eea5d44635403384da045c120826d05320a2c12b8bdd0dde0cf4a9988d711a22024941803301a20924126940b0162061c0e482270452015c1ba40d1ae6a1a54058c0b302a100ce37c812f028604f41b0823b2e6a5b542ce869d0d3610fc20f822900660344058426d8532090412b8bdd18ca1bb49db88d710120b1c062833d0c960a9c197826d025e0d8411d8db50d2909b663293b704ae2f7416380c5067a234494188d91126235c376829904824964a0582a3054a061c13681252b56633c62e87b315bd09b619782a70cda0b7c619825504ca09b488282fb06ea072212aca5914aa31ac8f9851f0a625dd4895827904aa1364bd442c785320904139c1470dfa192c19783db04e50a66120828b04ae2f745a292cd018a051c1ed808718ca4edc46888dd215e4a0c3ca839f2f4a5eac1fb428b8c8a190c60a98f118c9095e15b825384a660ac0834253869a0314933824b030e444c60a41fd8c6e617a0cfc00702ce0c12044c115179656840c180cb022a03bc008819f2202131c0548aa728c261f44728a75101222248a1800b07b202220cfd5a101961b9c0c184ff022a03bc00898ed12262a9c054870108de518433188e711ca205c44483ad095612b468c821d0fc2405c392907f0e51060e077810d00221914055411581de085c0c18115044e08a400581c30382067c9a08aa503fa19ac3368aa714c2402c1ed8a7483fb03bc5528011015618ec32186a5087e2a7a0cfc62b0d5261d4c5284cd087e2c1a08ac00b038203bc00885492442152423594a711a24ce47f8811511b2210cc5e93c32c79060e10b80ef00220c740fe81830a92067ca5341fd8016131c082822703864d04c77882121b9060e00581c1063a085c1138183033f20a446e4183a76e0fb454f842309ed04360658adf024a043456492a911c6234c9db8ad1311e2a94322874b0dde045e04380c4821b035c2a48aa531e22b443218116819702ec0a68ac915be02a498d8aa531e22b449db88d1247263dc3c28a95033e29ba055c117015202ac18288d711a2237499c92390f2a518444488090dce1c84560987d2eae2a1408680cb15a61be4a33812f06be610c19e8a9681972a9c2a4987d150a1c84bab84df0dce16145048ad90cd21c6cc3781830e4e16f4b5380cb060e04bc0a183630b0e09941dc918c830719a4542852d0d721aec476835f04ca061c0978375045d0436560987d150a1c84bab86e7015211bc2968649098e63c4c358ad314122b64334986f03061aec1af8265025e0dd4125810d045d060e324986b0dce1ca439383530b7a1a9c18e898707f64d7c05e8e98822f02a405584ff09aa03bc0c183050e0a4fb446c88d711a2224c91c9833154e63c4569991715b2092c54b88c1136629c4542922f2e2e1bf40a38409022d060e0558adf0e124c6c3318aa5114a63c43768ad081571d040c180392b42001c1298a37002211bc18288d12672095c9f695c5030e07f409484c701564d4cc518cff0bca1da41ba80f283fb060c003801104a6568451b825709aa1c1418288d12506002c46097e90f4207f41ed8a5c84af2a2c46088b714c9094e0c18007002228dc129424787ca059e3218645154e2b4c9fc98ad06950536ad48166807700440038acb0152198c90586450c862a741238ac2802302a412b803b0c8a05343738011156e1c14145829931c22b2a14cca8d0dce22dc53382978c8a35a43ae428b829a00ec12b80110afe22f456540118afe004429e8ac0802360ac29e8a9709c211a432286e70e962364468881711264a0c6b48a710516061c008428b8a8e48cc56c84330cbe14c425585bd09624372008ca972816004454242578152568401d847d02ce2b2c331803b0c8a482c0a6403b829a00ec54e98ed098e33ec12b95bf314a0a5c231837484af131c69f403b84ae) (ReplayFast.packedGroup 6 0x601400c42eb85d6006205dc0bb0031110633b989c887f4d3c00c4439a1da006221bd3570031109e91d8018884760c400c441dad4e006220cd0dd003108961128018862f0c5c00c4415a16e0062209c43f0031104634c8018881f425400c440ba1860062204cfef00311016848801887fb1aa400c43fba51a00621f9c68b00310fb6809801887d3618c00c43df87da00621eed3cd0031098633b826087af19dcaf143d5946a00621e9c9f100310f3e514801884cb099400c43cd934e00621d9cccf00310ec6c9e8018875f4f4400c4347868e00621d5d86f00310b9e1738018874f579400c43a3a92200621d0d8c500310e5ec768018872b1b5400c4391b16e00621c7d81500310e36ad08018871361fc00c4385a62a00621bcd5bf003106760ce801886ef5c8400c4371917a00621b7d6e300310da6985801886cf57b400c4363aa5600621acc67729610d4e948801886974ae400c43498bbe0062120c67704810cfe2f38018866f179400c43358efa0062197c69d00310ca634d8018864b1a5c00c430b8d220062180c68f00310bee346801885eb1a1c00c42f18d0a0062172c66d00310b8e335801885bf19a400c42d58c960062168c64900310b1e3238018856717e400c42af8bee0062152c33700310a66197801885171a8400c4287898e006213dc6770bf509e6267801884ef0cd400c4275898a0062137c4cd003109b6353801884c71a8c00c425d8d56006212cc82109ed093e37386ef018908b67ec91f8835f2cbc59b9465162105b60b69551021215c20bdc6ef067d04e6276813881ef03dc0c6410d82f606ba066c10d0199080e1ed826e83df0f6c0a041ed8aa207ba042c08504b9078e36082f4837b1c64143418d8efa15c20bac53f1bed015e041805682971c248f9400d801a42fa09fc71300ee0e52093c1753131048637a84b882270c0c1b340758cba443a010c2af026900660908127022600645a983e517310066093802103a6006409f8007051a0f945de844900ea147432880bd179a2ecc9db846f11b2234440b9339116e571409a818d045a61a4a38844b096252a4c3580df1d3904fe089812717b604fc92586ef0dbe006209fc1130a32304a093c113004200640c78127027e0a3413a8b9911a24a0ca05413f804204fc00c818f16f21bbc19e9435286e152413b413f80420064224937f11a24edc12c85ef0c1654ca093c127000e093a093c1130042006413a87b311a104860a383db00164ffc12041138032044c97b87590d7202d2089c0210242006429693e9022614745e6830f1765048609088e311a6006497b93b707b20adc28c800b180a0c9412041218042074c3c2934504da2f6437a92ff024e2c9205ac549260e21cc9c2402180424b8405a40218042633c05a402180422ecc05a8223024200846188c1924b635940c3967d16dd048613580b58152008600c852d04f202d40908add0042002c12583db04062a4a090c0b504f20064296875307ca2a4c09081bd0a3a2b3c32188c103d9048605a828d157a0f94549827900324a24c5f8871024222dc53640b584f20a642ab80b5316a04fc0d4826317b504fe0d4827a816b62d430282a5016a304c020800b07b60f645b18d65027d02d6c5a8605054a052c00c846f0a3a02d4331946111c6234c14540b58032312405a86d7040e1354382857517b6002c3d081e28517081c14542a580324c6cca8429984f2088c2b6427984f209040d48279000e0064296824b004109e6003801904f22a4c56e931b15461474c808ace84f309e412098cf04f7006498d866308de4ccc47188d304f61474145c28b276e30f2145c0192606238c29095c5030e5fbc9db8bcd1aca2e2a13dc04105aa35943c84279800e2f6c12098cf04c709d4468933911b2006462493c3016a15d432198f304c62d0a13ac019276e63d405a42638032312423793392786571405a8c130c861bb49db901511ae5c5cbca8c6883db29b445b8adc824300647f698f3159e191428e8aa2816b304c28e8c62803300640cc801903da2f1405a88e3051a048462d423fa7660e94ad280af07ee0fd413d87c30436200c19441ed97b2090411b4019803207b40c38c3704ea08fc1d8843518b6517c92d8bc4847f052c12086e70016098c468823f07ae2f1213acc3717061bbc13188d1247208fc5e283e504e9098e9db874b189e191413141ed803230dc0f688d1276e313c28e8bfd0c8a49043a5814b0dde2e0c37b814713ae164c27b41eda47208fc5e283e5295e07b462d423fa50648e411f827598b64f9c610423f877600e400383e900162cb4c4d83db047d02d64698d75276e02d45c142638a3a2ff200cc01904c6203c02086452cf608cc60c847908ee312415986632416052a131c1870466312492d81a717790066b8c82333056098c5ed84e10e86006463186d7276e235c444827517320d1487c90b5028e31a44c2814a84eb4edc4689283259a502c5a18187059e48cc0a58a0918d1006656e8a51149a14746098645010e2e64377833d259a54cc6ba94371686235c4688825118a061c0c4818b10124a0c1679233077e052c8f982a3074a2d6c895801906bd098e9a288e311a64edc13a8263101e14740c3925b179909d627087430c8a49043a5814b0dde42d4167958316a5098e46993b7174e30146b2808704b108ce38c80070a9e)) (q (ReplayFast.packedGroup 6 0xc0538a9701022a541c68007151600449f681150251029e010800314e6020454a870105f2222451d85bd014e238c46993b724822a3c98e8128814f52f404dd31f04d102060778075810201d41f28bd903fd0206120800b07b201d6010800314e654d446b888900ea2a5404098e3304209f2040c0030e021c1454b828d151501d60018075152e195c01080c314e501d600388b7026a05b42cb4021801261f400182b71516000c15b80ef152a020454b8021151a43e405481dd00ea284cb938a8e80430d1400182b701022a5c0778a950e024fb417c8129028e22242398a8f0c8623fcc1d80208103020415b800301de001c54a80ab0021020615b80030c861914547926b025101f6c4494d72d1d000e03e810d03e2000c1ab83db02820204174855f20965ec40a38fcc81030d1437e807d053900961c283ee800704340f88003004a029c0408acb150a1bbc9f58ac10c8a05a405580ca8103648c33080b514f5009608680a70c8a07c4372809b0e9603bc46880cd24724a0c92380ab1595000e08680bd0a3a000c24e8025081a05542de84fd15a6198453e4003821a020425882870482000c0ff4025a22202f4328807d021a07c4ab0986b093a08f414e818303fe099413b80ef0a4e0554328802530d65124238823d017a127403e810d03e2102413b8183853a10842af816786ea15aa0aac651004a61aca248471047a02f424e9549015201f408681f10d8a026c204846104ee4c442108375045e061c92d8acb02ce2304538409b81120202012c081050e130c264824100ee009203ec10d01021b1c31986d902aa01f427a946f01361524053842128920a1c2648241057e07fa053caa70cc229d204dc6d90d8e13e471c8e7903762ec40e28d6b1b365fac65b407d82aa04342de809b00fa2b0436c86c709ea103427e8ad3084a1124553407d813602040aa86350d8e043403e942d065e032c0cf93010b7a103427e8ad327f2164c55380a708a101f6086809b0b7a1b1c040824100fa50b425b840d09fa2b4a04dc5bd0c6a18cc31486c7021a02040c1942d28ce10340a184fd0136090403e84b731fe0b0a04dc5bd081a13f4c3e8329065e032ca248023013629f422880b9058d060e0aa99230db218cc0868081030603bc19480cd2892008ca3780b514e9060e08681fe82ab07c4086810701020554066802314f6060ca3e8ac30c8639444ae835b1589060e0f8810d020e02040aa80cd004629ec373824103062b0c321895d04e6299a0c1c34924d62b1454e86452641055636d86d90d9e1b1c077863f12ba331c27a8a67081a060c2de873302aa5cecbc0839924f62b120c1c6f72a6229ec56286ef264105562de84fd00fa12dc561410d800e0202044c6f50481020600581f107b60554040808914f624844918ab713162b22044c0810112055401c88b7021a060c53289050409060e6c492cd1cfe152431d863f05c60fb4aea8115154a262c020410d810202240aa800b07b622dc52e8a79018a04349f68190810302240f8800b07b622dc38c818301022974077810d8c7e2304054408183e2022438c88b700160f6c0aa81830dde0cf41518a6509aa03bc97488d911ae2344445977526724a0c53583bf021a4f0c14d8a6914c202040b692ce85474b3431f80ee830729ec53392cd0c8618fc1ee8ac282ab0a34044c08902aa4abc07780111fd602a20aac08903e2002c1ed815501de060c06680230323045453a415580160f6c63080cd0cc229ec2a48a75096e29f43768de68113002c0f88acb0112152455383db150a02a437781150c7e54d40ff88d927f22b4c03285bd0ba232cc0664115822a0e5a044c1f1159624d449c800b1d0e0f6c542842d067a51e456088d126724a0ca3d8193032202a49aa808902aa136c31f868108fa02f41518eff0f0e0bfa218c1b70ad910b6542947911a24ce4c5f80a883e310c40f8842d2a6a234494181ff2f9e56aa218c1f1085a18fc19e86ef286e061c0ae442d88da07c407780cd004624e449a814d13162b02011c33d0dde008a0f8c1f108da03bc06686e7088a55e45428a750e02191424488a483e300241198a85085a318447181f124ba234c19c9256885b18fc54292ef0d5e1aec38494372f0a29e21d6c2e32a95016621688eb0f2a239444488e7102e1c041d48b5b00b210c43c18799075a0fe407a80e709590166475879511ce224c40b85a30b4e12ac2578e8300b20fe2244c66301510b1e02b82c70826013cc6c828f04d912161ed83450337501c0fa8141054a066a240c40325f511fe2748053027a168427a447b844662d42aa8241050e15aa00cd87b003105b633b816c82cf059c00c4011802200620b4c67702d105360a6801882ab19dc0aa40ab8156006208ac115003100ee01d8018833f067c00c408981120062139c2730031032e065801888e763c400c41a3834600621a8c3510031060e0c18018848f091c00c415b8cee056a11cc239003104c633b8130864f0c9c00c42c985920062042c085003111b629e801888c719dcc9c431b86360062230d2bd00310b7616e801881df03bc00c40ff81fe006207bc0f70031117e33b991e831b063400c445d93f20062087c10f0031038e071801882ff05fc00c445ba5ae0062045c08b0031015e02b80188127024c00c44538c020062228d8370031112e33b8604888b) (q (ReplayFast.packedGroup 6 0x25a027c33f066e013a028c0510116072c0e4846d05c61d0404c408b800603c40288039071a476404580071be1022e05080f100720e34003846d0e82344c053808a814300e400382e30142344c1f440a18072001c078838d23b20384028c0f108da01440dc80070ae21d041cb8e9302ea06ec0e380a106d2108a028c0f108da3a4c0038051072e05d41718741019e0fa2028c03901e21da43a0846d05c6001c2b8830b17860e5c36683ff071a0f4c2b88e9302ea10dc05081b1023a09bc028818481e3001c1d640e19be2000a047c715011d033e65c82bd03a102b631183030159030e23080dc816f089c173845c815b4f5c1fe40a5aa9a13dc97d840328d9027e0e98d4120e2157a040c0c3162501a619a801080ab027cb6c4011856e0aac1ec96d30021014e38f84df0106050c0ac84f7090251aa008d2e124920f6400880032022014cb97824f00aa60ac28c818700d22394471880911121484469830524824edc3058081015a0e9480380a516b902b630586072e5e1c04912872717760fd42de821b063e00fc9b289c71392571409340818e022d6c4a0894315c62c2c29d84dd06a101a600894ad00a701a4040824f002214641a6805324ce238c0c3852111a64edc3a58c070c160296c2195c50081020612780110fb6234491c805280d3093cc1580110a322ffc322806880db4b8400140698e96234491c93331845004612780113056041c3ed854911a24ce419940118a3201545b38c1505560f6419393290796000c58980dd074a00447ab80c717d500461ec851900160aac932932900aa0c9c16a83cb01ba2c4c001834d01aa2d9c60a824f06fe0df4056822702863d9c2b08011276e302437c896d08fd00461d283d911ae23743ca83f507ee0c74190831f1e0e3d8c1bb8255115208ec22a801080ab0f64086403f8df20f64ab5803e80a70f641e5922b0a320d34a569267030e0f641e5981d30861e140d7403d82fe0b541c283df04ba18b4a04810a8043069c1f7401f817a033c01e8053003e103424e89a5098602da00fc01f014a033c0298055065600f437a873b00420ed4109402180a6008401e80cf00aa0cac19686f50e760b0400f80bd0ca21274aa4986b093e108403683e100e632346a084e91d36072493781630ad608ac03481451d2a3a84040405580aa007c052c5bd09f9015606790150a32014c1ac823100420aec160803d003e1bd405e86510e760a540398463042615acaa4986b093e03cc846823d037608040fd805509d23a6c1ce822b014902de24e84f70212054c2158100814b0d641188407020a038439d806907063a841cd8081a10613f413f8e7480db04f4b9a859e80ab4e0c21e405380aa00f401080cf003e1bd428e80bd0ca2014c7f3806d094250b46e6406d8476103484140538dea02f47dc86311e2e02dc20d86350a12014c3bb4055807a033c37a80bd00aa3ee43188f17016e106c31a850900a610ea02ac03d019e1bd428e80bd0ca201b404084a11f7a11d4238823d0dc6139439d83b500a90206206823b2106007a036c29304c20f5c04080c108ca127201ec713019d00860678713019e1bd4036851d017a00843148c4d1e22552414782f308420424988804f044e0742010c6510042138493b944d034200f2010c0cf0dea1464036831d0042007c05e80a5169a2e1c3c7973311ba061c3ca8b7b0399029628c80cf003e00840528b57061e2d22052c01f0dda033c01086f500da0c7431e851d014a2dcc32c88c10fa641a47d08af300060a6c258980d04465cdc962812d0ad50296b9993e9030e5cdc001406d817a3ccc03682a9055a04f427440218dea147405e870d014a0084169825105221cea052c0a5202a1c343a085190dea02f4328810502b603c40e79229178607a40f5961081e302f408287410a3a19440a1813d0a120b6c14782f3009e4c44261849c814b405438687410a321bd428e80bd0ca2073408f806d0a120b6ca7382f3005222fc13581b0803f1474052801f16fe1f54005401f819e1bd428e80a516fe138400f9276814b14745b580cf0c7e25e428c8b4f12ee1bd405e86510fa62304237800315d6088c13582a7171e63dcaca812b104622ac0c383bd1bce3c6c05286af028604f401d8417063a08d416b824504260dacaa4856b03fa082418940cf8a3a146406286e701e22d3c6308b8f051a3cdc01c8b7716fe0fac5b580cf00050436120800a81e318f406285d10dce02f4078941f0b16103411d849d1f7212c418e85ff2b6222b2078c63d26d5034e962845e819b195410840cb854e48bca9885af01a6433cab140c3ae160c8c6e48b8e816b1b44107800281570b5422982dc81530fbc1c58018814f0c2c1844081852634ba03ac02f2b790146001857126b63f7c0288371034e157a028c0030ae24d6c15c83811fbe0764137828704f20b54012855f1d260b8c1b38bc30d96014485c40258a7e153c012403b8cae5c0c1fc83f51d8a19fc0b983e31d05008632880bd05b24ea2001c0210076000c03a83e5150901d6010803b000660ac03a8355015101d60108519000500ee03a80a7000660ac04080cd00760d3493381870042093c05480ab074a1c045dd825f0cc621b4078905320d613549b340ab8102033403a80033056020401d82470155029e1f2800280230e94404888906ba1aec91f400380ea) (ReplayFast.packedGroup 6 0x198492d834f030e0bb492388e311a64edc01d805100422d741c88bf880a318fc46f403b81de0b3c0048b5c801f003c11197190252496c33081872cfa2d72007c00f00762f94023c70702524c7cc67804109aa05ec5ac800907aa2fa4c82808717c500ee1f3806b005f48bca1c89a50195003e1f3800f00d648bc020943909aa1c249f388e51096406c15a400f88de5c640e981290ea6003c39080a3000a010438484d527ce03bc47388e311d605ec31f8009005e227c290879516c2087c78e81e30075003e2378223008e003c02093e711c61484ae281872cf9011e23783e70252093cc6780410e1213549f3982711ce05ec17280bf16c1006e1ed86fd0446051c00d820309f100f60778010806300c40d24037ae763bea017c97312ca3b544c84025884e0122006c229001a02dc008400d844e08a4055822300a200941378563033a0f7c1388013005e110c7479223001a481c226803d1fea05c401b8f0103860e541f791e8806f00dc076819702d500f674782d500065cec0df81b30382076c17583a311a900be03084df037e070438f851705d60b4c61783e8804b088c001822900a210e42b483ef23ca477c8eb845501ba3de41b9802509fe00bc28980eb097e214c428936326b201bcb4e8fd5037e3ba2017c0a503663caa012c2230ad20084028855e80430144003854d0aa2000c0248067007a00942b18097001610e40db8020804b0094270803d00ce0124003855100061534028857121725cec0a18df1057206740ca808507dd009601e80670092001c2a880030a9a1d0c028802f006211dc1e38047004a0e1415c80910c225cec8c483f100260c040674047809215c201ec0070aa21d0c02480ad2cf607b403f807b008e09e4a7a803c80cf025402481a700cd025e27096ad2e7611dc82b8418812b138400380490aa215342b8827903da0254b9d90b9005e00c42854095800e01242a88003034e37c2047c24f0e95012601680070a9a0cd402e85510006023c00886630eb2238c46993b711ca212c296957900ea093c3a5860b0c8a0104094854b3246171492d970510ee01244b18b5f0312062c1a086f90f0250fc217840d0801023e003802d0a9a0cd402e875911c6234c0089579049e1d2c303864516b21714094408d85ca0a64952835280cf1384003856300ce59ec23b84190382415a023c00701f207b2016c0070aa2000c028802d3056023c1d383cf07de03747bc80ef02ca01440038551005a023c1d3982b07de0f3c06e82d50a9a011c04885630119024600182c51e5a0f12047d82b05aa00b400385510a9a01442b0833500661184046d57900060fbc0468beb00822d9c0948b130e0a0cf46ba80c70cce4b340a48045108a182c28084ae811b1b9c322924111ae234446e880925061e54048808f011a2f02048cbb7047e2dca047c469248223743ca88d71012236440b88d10c8a1b9c0468b57026a0e94063866713da12bc18e843304da0b7c0ee408da50608fc6b48af281070acc838902d07a6050c060402d800e00b407b82b320e2050c0ce402daaf201440168c15022e03143228bdd01a2022a016d5790b7a001c2a68051305600b438287430dce01345b38b7316ae490414b88d915e6224c1c2853108ee0a02026c6ad31c604a46ba88c4805b010460e91ef16fa2f0432286ad052e1c0ca1d8b2932263112014cf031dee3bac66d80131f4604440468679045a21f40b8804d09063f6c3cf402187de3caa003c029029a001c11181df005a56f493c82330042001c11181df2af224ec0db81b3234a553409c83ef2c0a0852014d82b004209048f4800700420904119822303be00a4b4583ef2e6a099c00582c1036e023a010c09515b5001e003871f0c4e1d0c0ef92d109da024404a86370c5600849c1856b0df256cca7c80d32e5100860a680078106025c0ef802900425b649e78003210e1b740d3856d000e0fba010d7190ade001c04b81df0052020c00180df0dba00848434097812e5c640ef802901b203f42b5409783be5cd4b8c80830f9a000c7b382c103fa4d32041d7190105023e0fe854481075cec0ef802d02c2020c09c407780ee03445ee40778c7e0c14468928311b2227c06681dd0786184c33d85bd0ba2627a01cc007116e00e4028863f000e002c1ed824f0e9623743ca88d12506235c40488d9113e0f9404c809700060c64aea8077042e086c10c85710962157409a87b325662ba432c95a5015e3a9c3e185d9194901dec6983f7026a0e943d98ae880870ce4a1d403980a2001c0058039013202843b580430ae2001c45b8319051a00e41f2870d0e82000c37a948d086a2f7c0d6846506fa37c427180771e9e023c1304043800e002c1138229291a10d402194328143001c386856d0ad21bd40d54099800e05742a7843080c713540314097851a0f9404b8bc7000e09ac001800b07b6093c5cf88b7165d025e135809707ca049400184490252001c005863f07b6093c5da92e908de236446888dd11264ce43ca851d2b8a2f3cc6a8065116e07742de8135063206f477298d2812f09ac0018125000e002c9bf83db11a254d4062408b968a4b345ee4075849e1d32028c26b07ca01d402881c102ed01d6028800705c601d407885630452089c16a825904c501d60288229044e0e3400382e32a9a1db41a5856304ba4cfc27b836300ea)))) (q (q (ReplayFast.packedGroup 6 0xa9c00581bb030e000400196ed013e04ec03b40418a7e000c8eb96ed08825aac15c403796e606640008003101e003c30b8af316e6203c00784b32cf6119c5be82cf2466031466f8b94803b0004001863f007a1bbc19e8d75286e209442288ad118a061c0c781070e860664407800f09c259ec311847908ee011c005801d0df22ec4020803731b20b3c11e83ef0b7a1b8c06886ff0d5900760078107000e013410b856303820fdc00e8121074a30ca026d67b03320004167803707de48cc068827b245a0e94ae18f9d2eaa1ba462f403780060f1401b8f04808f0b3c1204041aa6a235c40486ef04760d840978eac807b18fc1f2851907b20044155982b001e041c2a4846b0e9e234499c834d07a2061c29c84d3048500b632b970329da0fdc33d86e5073e16f45eb4001801200b46f3802d25d2235c46c889f0002196413597190c7e041c01e8fa1268619f4258800f040e02f4328851d093a127cab0986b081a106c21080412eaa08f40238bd118ca317c46086f50e264e0c59c86e318820f9c02d40478a3a5d542de863f0b7e420c2e181dd04761bd446092cf31ba2cfc1da83e0808300b497480010cb218fc46c889f0cfa3e849a1800f017a12c424e95490b7a0544c679438807b5c641358107007a1524007851d017a081c191831d00820004237802d25d2236440b86590446633c02382a7259e4b141f383130622311caa4404788de4ba4468933911ae202409a8b2916720cf4ae29069030e0a6c78d9925259d00f61918001005a5c64135810725d2234499c88d9113e196431f98bf007a003c28e98cf1652310415380650b7e5fcc622403dae3209ac0838001005a4ba423788d9102e210c32c863f03a612cc01e4041800200b4b8c826b020e007c007854927d60d945be840d316a0224a16402d800200b413580090dde1b94020801f001d010631f854926361d3c46c88d110864ce462c98bf081a50b45be402d8dde0004135971903a6041c004844b005a06a45a6402d8dda1bbc0048b7f0d6a1abc37286590c7e257442495a725de186441f88ab003e193c473800f102e12cc3b04001ae3209ac000802d020d00be377800916d100b6004902f16d10006016800104d6010446b800916e61bbc96e8bb7067a0f9cc678c1d09aa5dd40178c2c808b50e44d24041aa6a00245b9402d8002010415383e7008a155476a800f008e01340af802c808f195c31f88ad11c61ffc023402d91a600b2022c00107ce088c0289791016a055c065804711c6234ca9a80450ee9014600082a707ce010432b863f030e013445688e30ffe028c023404da4ba234ca9a92e90d6a0f042e64047b0964c7c60b40458a92003cbf7801e80834b74000d2e104d6010458f804103a60114191865b0c7e0a7c44380710ffa209445683e32fba0bbc1fc867f0cfa03a40b98457043a5a4c3ee80010f6101161358bb6808301048178009003d010676a800e807f4b8409a403d891618bc256402daa6a007a014c01107b20d341e580d5062a04c200ec747197a4d0c2de8429089e0c742b881b703860704014400f805a04a415b802d025200f402082410dea00fc00e8041048200ec0078b6716260204c6f8c0a807f00ec0078b67007a0104120802d025200fc2de8c0b162600761589329005a00740944041805a08dc094403d805a00f4094402d805a000c0ea800f007601140048b672a6a234494193b31626235c19e86ef00821bd401680032e32300427f84d52eea2164607404581de0102021c3d308ba02dc0418238805b00ec020800f17d600b460087d301dd00b6007802d0c7e010401d800916ce1bbc02140418076003c60a86e7008e000c0288b67067a0e940228041033230040c7958d286e206426f8643101230241af86f91ce1011602380030076003c60a805116ce0e941dd8d75104a0fdc10d821907ea231419e86e713ba1c14031804d008a1ca4600845905061364016879f1b79014601d80470006003c60a83db00160904c3e802d0082018c60040478076003cb8c8c0117d600ec0078c1513b627740e98047319e01044c58b67068a0a7c373866708de5fdc2b9863f00b23022023c03b001e2c4c0ea803b001e5c6460084d5182a1c1427f83e7008e00bc60740478076003c60a86e70aee011c462805116ce0cf41d28a0922a61b0c60485bd101a1be41db956880a300ec0078345028e26140438c08808f00ec0078c150dce234c45c92e9276e0cec19e8299181207d45b3403b84d600e2007c00f007a00ec6f380091b8d00eec6b88e7113e18fc00783d90c9e00fc2de88cd063a5c7cad782490161003e0078047000604a49f4803b00a201040cc8b0917fe2574c22806126c9014601d8129008e000c9f48d65268a238c46993b700a200845ae848517f101661ed819a807704a4023800327d201640208d6524b6061c01d4059801e04a40cc80bb14462c22023c1d500ce1c24111971903a604a46b2806b0c1a181c30586432e061d5c48087550d6a0d041a188d101de238c92e9257030e59f45ae896512c603147ad819300de09e4152838f16c20164023406f8df2088c0378119312655ac27880b1039101be11185bd0826414c1cf81f280d704a46b28709001e257457183d50eb22c44c7288e280cf003c094863f001225746b28ae280c3021c5ae400f8252003c00193e90252) (q (ReplayFast.packedGroup 6 0x1182026c0010016074c0098461281100b60fc87bb0725002e016800b0097074c01cc043302500b600581d3007200b42b291e10087000400a829900ed00e600082270016158c0ce803920020a3c021402d8002074c005802d0026116c02581b71ab1012e0008137037e043a016c001002600b420c8229044e0b5400a83a701560254349400b8002004c025800b0ac6159412e400b8002004c0258039200206d40058567081d012e79f800100963544c098f5103a6004c6b183f11eca15846cd83c908160302025c89b21a5011e000801308b9010e0d98136806f45b45e3401ba7ce034a009c00106ae004c05d8037008600cc04c80a500d2006c035800b00e2022c14b8643001e01bc0d183968087000400980bb0022010c38380370026198400080bb176a07741a4830f179d010e00080370026066405d80110086000c1868bb5178e4c6c23d800e8087000405d81990022010c5e38c23324605ec9994043800202ec3ac93e925ee2ed4007830f27f22f3a01bc5bd006e1c0451d88c51186234c91c82e0806f16f401b804331c6231492e88d3060a4edc00a860d24b2014201bc5bd00260664050803727f2003a021c0010026066405085bd006e003c35c80bb08f6000c0238043065e024a023c19901420c149db80150c1a011cbbc80508087000435d8037001e0a1c1d286eb11ae20241ae823b03c900de2a485330d59004e0008013003f111401040138002004c2de801f04f200dc09280430692012c46288d324820a9405c83b3001d012e51d80b131c5010e009801f006e04941d286ef0b7a010c3a588d71012222451d98e3009a1aec27e82a106bd010e303864320a6013201bc001045209e40c6401f8002004c2de801f066a04941d280cb0086050c4d2954d081a13f40268473006e003c06a808280870004209804f009a2824041401f8086000437780130b7a003c322874b11ae2344444933901de04943568a3b0d724e440314013800213fc00f807d0042004c033856d000201f4010800f044e08a4173804f012e1bbc32293eb014202b44524013803e088c2b8800101de004c03e8f2f0446007c0258caf0402466a025c01f0446004c0e983572cda05f40c0856d0402095a009c01f00fa088c1ab856d0002012c797827904460154173966d228a000413c822303a640ec0638209002501560008f2f05ea088c0e9802102c6055c02a8209002606041174013802625c414483f10192124ca0d40558002055c13c82d50446082cb0680db00aa07241568639030241da025c0011e5e09bc27f8317054e0f9c0ab97512a9e012a021c001050e15c4021856880fb0004143801f2892024c1fe401f803e000419a85bd001e0084377807d0e124fac00880de80fb000400783350b7a00cc38286ac803f0004197832905e20cd427f835703ca02f424e801f00f9037e6b286ad178d03762a480a081ab1c0c35640d3984645b458b40d1817a00a41ef40cd80ee4792065c6e72516414c46286072b61031e12d8133072503061c28076817f016c032833b2e7d02de6a88565200102d646993b7179d02c63818082815f34ac1f88284815b198c32e8c1e8153000407740a380020a1c1688d3f04c5010e11180668063000c84383ff2009009e37c956b08fd006e05180688013005402183db028e00c400482d50dfa006c27c932f09d226e41b6802706360032021c1ef07b6002405e8029059100ee01d8042811700ec045408d80760232053c03b015101e601d8078806700ec01940a58076094a051c03b01a1028601d8106813f00ec9394099807646d204bc03b0295025601d90a6812300ecc9f408980762642043c03b1319021601d8bc0810700ec622408180762ca203dc03b16f901de01d83ee80e300ec5a2406f80763192035c03b186501a601d8bdc80cf00ec2af406580762bca031c03b1875018601d8b7280b700ec5ca405980762d5a028c03b17a1013601d8c40808f00ec614404180762ce201ec03b171d00661be801880733cfc0db9000806f000437c8349079a50e420e402f850a34ac1f88a3c805b18843148262805309d47ee401fa872105413a849c803b08a405b4015855600041ec8327002201a400a4017855e117200ad3a7068e4e4a000c00900020054c15824b1bce4abc37686ef00523d6a000c0090002007400a4001802a195c3ad88e7113e0d3c17680091bce093c37786b50dca003c0008713003e1d1c2de8016803f173419c83c08003002400a8001003b379c377801e800300546f38015001e3b5432b86b30d5e1ad437686ef049e1d545bf8b4d11c6221c57496b9170200bc00a86570002000c3aa88e324ba0f0431f88490c3223ac3ca88e7113e205c76a84b32686143478e81d7005a2dd200ac009000200e401e801d16ae54d446c8843113e2edc01b84b30e8e48742de801517a21be4ae9956b081a107cb678107032a0b3c13e8bdc802b2edc90e87470b7a12cc00a8268806f003c28e8bd1001e2edca9a88d90dde18fc03285bd0ba216fc5ee81dd0dea1c3c39d839f2e1609a200ec01d0002000c01b81070fa62dca01bc01d000206640038b7316fa00dc02082410ac241c481681b903765ceca1c804728aa003a023c4b3070e2fcc28391aa8083001c00e80370a7e2dcc0cc87430002000c01e800b036e007c007861709662bcc02082f70ae2) (ReplayFast.packedGroup 6 0x158423080190036003c02485490c8a0284c1d86610269006e0008023002e158400d80132892102c18e801908c20e94b8384731b920102011c001002e158400d80132892102c18e801901de00441d284731b92014200dc0010026005c2b0944908160c7400c80ef0022006c02f83a5119d006e01180198002004c00b856108c203bc00880330032198400080ef026a1e14471847301690066000800501de00cc00785490cc200aa00bc0170032006a00bc0bd002d006e0008005001e152401080a08033000400983a7000a009400b801b0002004c1e783a701de006401682df015605440298044804b000400983cf074e03bc05980bd004a006401682df015605440098027060e2692016c001001e001407780110dde1524322802b12ba64a459e402b800200845e34025800202f400983a7000a006e000800f0a921914c1d920b0042621a00cc6630cca2c7200bc00100260a1caa4837880170284009809a800b0004005829900020014001800b07ce0b94b8c801306ae00640078017004a0cd4b0496050dde191400d93ef014201e446c884308c20e242588e01090e0604c6340258002004c1d3800a8037000400980050006002c1728019001e54c43778645004a006c7f598cf2642305a012c0010dde004c002800300160b9400c800f0c8a1d44468923925ba54c4b8c802500564f9c6b28bae80574c8461a401b8dde4faa00cc0010741005e002800300160f9c1118d868017001400198cf0016006400b80811b12021200bc00b0dde001400197190142005c00993eb0146003a005c00500064b8400d800500065c64005802b1772040c590402b80020014001971900160d5c05d807511a248e499980d2804b0014c6780028017000400d8005000651e47f582d511a248e498f800b0176089460b400b800a000c012800b007d00966c4916d1769006e00280032e320d5c06b804700ea234491c801a803300140364017800a000cb8c8015002e0284000800500065c6419a835700ea234491c80191b12008c597401980025c6419a8037007d005e0008015066a004c1ab8017050e5124205831d003201d47f588dd0f2a078458e8103176900660008335006652dc46e879503c1005e000800500061bbc19a800f0c8a633c00b93eb010a300c0404017a7de234491c931b0a6e0174a5e8b148017008c58e40058002001400581d30026005c1bf838306f60064143827904de04fc01286250c6a18b41d881130ac2159c024801100610096000800b002e0dfc002838303a6006421f93d9059605f40ce829104e2459489f91211ee6370c073824c8033000400b800506ae002c0be80ff07720a44009840508a2000400b800506ae002c0be80ff07720a44b02837f0706004c202843f03a6586c165916523c6474c89f912108ae03d46e187f910ae12fc66581e723c1005e00080050016074c009801700321014012802b037253d40e29713014e361a015c0010016074c00b973b0026001400c825d0dde102400793ef11a248e4012871f017600ac1b784610ca601dc3ad90cb006500ae00080130812003c3a2834d262200ba012c001002606fc0e0840e8033000414380190ace003200cc0010016005c0bc819d04ca09e40e9973b09be1c7c08d80190ada145cb8794f9005621ac06c86c7029e0fcc155809c803300142b09198802f000400b80050016074c00c8025075e4d6ca5740258002004c04683a726b653d42b381c88033009400a8018804b001400b83d903a601dc8b2918507e243942b191e0802f013c0008013000a005c20280250002005c009800506de45948c291e323a63bbc7e983f105be115c2c682cd02de207c89f8ee703ee4292012d2650031005e0008013000a097419a81d3080a002c00b8011014d005e000801304ba0cd400880010026027c1b74005802e001200cc1d300ee468a00bc00103a6005414c8043005a0332002c025000a074c02190a521ca075c7b94005800200e40e9800b007615c400294550091001600081d30016005c0128039003200ec2b8832505f600140bc979300cd0016005812303a6004c0b096a509fe06647bf815107fe385c6758e791b363a140728723000a40c201dc001002609bc145830101c60004180801702f25e4c03387430a7e033a01cc0010ad60a2c2b640198026006400840258002074c14c927e8033000422e401780020d5cbfe83350075002e1ab800b0032012c01285710002089c03980171021009600080250032002c0e98357066a204411380388097000400c81d300960a649ec404b80020064005826f00e6012a00cc025003201342b18220809b0064012820d1e7d006600080250026097405b8001002609740128019302600b62b291e08033000400580250026101400c825d03a601dc0168565066100b6000801300160094202801903a601dc1e491be8033000400c83fa804b0004009802506ae002c07f960903a6030a012c1d327b201340008013074d002e000800b03a6004c012802d04ba0e9c9ec402d8002002c0e9802d0822344c83b402d8002074c00580fb0026030a012c0010016074c0268025005a0c9417d92f107263e4483b82fd11a901360e985610ace4d6c76840258002013400581d3002653d40128409001e013ca618ed11da607247c8806700ee1c7c3a2834d262202ba027c0010026))) (q (ReplayFast.packedGroup 4 0x11cc05e81e5093a127c204802904760a4c206968f06ea420c5bf8b4f16d604ac0c3871d01e5002e0028009018a1c04c819240800f002c000800701a1002e000800707be0004002800f0012001c00580c5063a09bc006832f248223743ca8b7b000a0024003800b018a49044689239007252b400080050012001c00580c52482234499c88d71112093c03f8057088e004405080870112005c9f58549075615549c2809100b6000c35c910b243e0ea468c821b1d11005e002800900220284009d3eb00f50036000800d0ae10046000801e8017000422e800b04f20b9a005c001003a0632003c005001202a40628007001e49044689239295a000400280070042003c00480a9018a028402993ed00f5001e0028009015203140038015017a52b447188d3276e00040028227028611cc0e49583169d001e0008005001202a400380a100c22694239840d007a190c27e85bd012254c403288c1002a0162003c001088900160008013000a0a1ca24840b04ee02f400b802902cd001600b8007000a003c06e8001001e005c003800501de004c1ab800b067a1524322895d011e2344008953118aa0c32008c00101de2cbc38095a68017000400280ef0022003c00b800706ae1524322802b011e1c044689239297a002a00bc001000a03bc0088013002e) (q (ReplayFast.packedGroup 2 0x11cc01e93b711a200343d98002801b000400280090152001c005800f08e600f49db88d71112236444986430aea031400a805900220284127847b00f613543828061117663ccc8b80be8017001405480070012005402c80110142093c32280350006633c0094007802a00040028009000e0044005800f050e) (ReplayFast.packedGroup 0 0x8005002202a400380a10012005402c800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37273 : (runProg 6 (evenMask 217) (s37273,get4 s37273 0) p37273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h62 h64 h78 h86 h91 h96 h103 h106 h108 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7182,(R u1 Z4 1)⟩,⟨Z747,Z4608,(R (R Z7827 u47 47) u110 110),Z747⟩,⟨Z1680,Z5686,Z1680,Z1680⟩,⟨Z2716,(R Z6490 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z171 68),Z3756,Z7295,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),Z4948,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z5918 u31 31),Z1937,Z1937⟩,⟨(R Z2884 u64 64),(R (R Z6688 u64 64) u108 108),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3962,(R Z7478 u64 64),(R u68 Z372 68)⟩,⟨Z1163,Z5231,Z1163,Z1163⟩,⟨Z2191,(R Z6129 u30 30),Z2191,Z2191⟩,⟨(R u57 Z3000 57),(R (R Z6882 u47 47) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4297,(R (R Z7693 u30 30) u110 110),(R u68 Z586 68)⟩,⟨(R u91 Z1374 91),Z5392,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6305,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3317,(R Z7019 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7217 u30 30),(R u65 Z25 65)⟩,⟨(R u78 Z786 78),Z4645,(R (R (R Z7845 u64 64) u108 108) u110 110),(R u78 Z786 78)⟩,⟨(R u106 Z1749 106),(R Z5728 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2739 117),(R Z6530 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R Z7364 u31 31),(R u65 Z218 65)⟩,⟨(R u53 Z1039 53),Z4997,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1975 u110 110),Z5982,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2905,Z6734,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z422 65),Z4089,(R (R Z7535 u31 31) u110 110),(R u65 Z422 65)⟩,⟨(R u32 Z1190 32),Z5277,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2241,Z6177,Z2241,Z2241⟩,⟨Z3052,Z6915,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z632 78),Z4392,(R (R (R Z7736 u30 30) u31 31) u108 108),(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),Z5524,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2623,Z6342,Z2623,Z2623⟩,⟨Z3357,(R Z7044 u31 31),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,Z7246,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z887 u22 22),Z4700,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1815,Z5806,Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R Z6562 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z290,Z3854,(R Z7420 u47 47),Z290⟩,⟨(R u86 Z1113 86),Z5028,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2056 u48 48),(R Z6028 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2928 57),(R Z6763 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4206,(R (R Z7602 u31 31) u47 47),(R u78 Z478 78)⟩,⟨(R u57 Z1253 57),Z5307,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2342 u110 110),(R Z6224 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4480,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u78 Z690 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5558,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2668,(R Z6381 u108 108),Z2668,Z2668⟩,⟨Z3415,(R Z7114 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,(R Z7275 u47 47),(R u4 Z150 4)⟩,⟨(R u91 Z948 91),Z4925,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),Z5857,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z6634 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,Z3881,(R Z7455 u31 31),Z334⟩,⟨Z1130,Z5194,Z1130,Z1130⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6069,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),(R (R Z6843 u30 30) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,Z4260,(R Z7650 u30 30),Z541⟩,⟨(R Z1313 u30 30),Z5358,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2488 112),Z6265,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3244,(R (R Z6992 u30 30) u31 31),Z3244,Z3244⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R Z4520 u103 103),(R (R (R Z7791 u31 31) u47 47) u110 110),(R (R Z730 u31 31) u47 47)⟩,⟨(R u91 Z1592 91),(R Z5655 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2694,Z6442,Z2694,Z2694⟩,⟨Z3471,(R Z7157 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7187 u64 64),(R u1 Z8 1)⟩,⟨Z751,Z4618,(R Z7832 u64 64),Z751⟩,⟨(R u65 Z1700 65),Z5697,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),Z6501,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3778,Z7301,Z175⟩,⟨(R u68 Z1002 68),(R Z4968 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,Z5954,Z1947,Z1947⟩,⟨Z2892,(R (R Z6700 u64 64) u110 110),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),Z4056,(R (R Z7483 u47 47) u110 110),(R u68 Z379 68)⟩,⟨Z1169,Z5250,Z1169,Z1169⟩,⟨Z2204,Z6141,Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R Z6892 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z611,Z4303,(R (R Z7704 u31 31) u64 64),Z611⟩,⟨(R u91 Z1381 91),Z5403,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2581,(R Z6314 u31 31),Z2581,Z2581⟩,⟨Z3323,Z7025,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7226 u64 64),(R u65 Z29 65)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4673,(R (R Z7851 u64 64) u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1765,(R Z5742 u103 103),Z1765,Z1765⟩,⟨(R u117 Z2743 117),(R Z6541 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3823,(R (R Z7369 u31 31) u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5003 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1990,(R Z5993 u31 31),Z1990,Z1990⟩,⟨Z2909,Z6741,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),Z4099,(R Z7552 u108 108),(R u65 Z430 65)⟩,⟨(R Z1205 u22 22),Z5284,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2267 u48 48),Z6189,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3075 u64 64),(R Z6923 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z637,Z4405,(R (R Z7747 u30 30) u64 64),Z637⟩,⟨(R u32 Z1412 32),Z5529,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2644,Z6350,Z2644,Z2644⟩,⟨Z3375,Z7051,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R (R Z7253 u30 30) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z897 86),Z4710,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),Z5813,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),(R Z6573 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z302,Z3861,(R Z7433 u64 64),Z302⟩,⟨(R u86 Z1117 86),Z5033,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u112 Z2071 112),Z6037,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2932 121),(R Z6789 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,Z4220,(R Z7617 u64 64),Z493⟩,⟨(R u121 Z1270 121),(R Z5329 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 Z2356 62),(R Z6232 u64 64),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6970 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4491,(R (R Z7778 u31 31) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1476,Z5565,Z1476,Z1476⟩,⟨Z2672,(R Z6398 u64 64),Z2672,Z2672⟩,⟨Z3422,(R (R Z7132 u30 30) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,(R Z7280 u47 47),(R u4 Z154 4)⟩,⟨Z956,Z4931,Z956,Z956⟩,⟨(R u53 Z1874 53),Z5865,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),(R Z6650 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R Z7459 u31 31),(R u4 Z341 4)⟩,⟨(R Z1150 u31 31),Z5200,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u121 Z2123 121),(R Z6082 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R (R Z6855 u31 31) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4269 u103 103),(R (R Z7659 u31 31) u64 64),(R u4 Z554 4)⟩,⟨Z1326,(R Z5365 u103 103),Z1326,Z1326⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R Z6274 u108 108),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨Z3256,(R (R Z7000 u30 30) u64 64),Z3256,Z3256⟩⟩,⟨⟨Z734,(R Z4536 u103 103),(R (R (R Z7795 u31 31) u47 47) u64 64),Z734⟩,⟨(R u91 Z1597 91),(R Z5660 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R Z6453 u30 30),Z2700,Z2700⟩,⟨Z3491,(R Z7162 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R Z7193 u31 31),(R u1 Z13 1)⟩,⟨Z755,Z4628,(R (R Z7837 u47 47) u110 110),Z755⟩,⟨(R Z1734 u42 42),Z5702,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),(R Z6513 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3787,Z7318,(R u1 Z193 1)⟩,⟨(R u68 Z1010 68),Z4974,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨Z2897,(R Z6710 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4068,(R (R Z7487 u47 47) u64 64),(R u1 Z392 1)⟩,⟨Z1176,Z5255,Z1176,Z1176⟩,⟨Z2228,(R Z6157 u47 47),Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z6905,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z618,Z4311,(R Z7717 u64 64),Z618⟩,⟨(R u91 Z1387 91),Z5408,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2601,Z6326,Z2601,Z2601⟩,⟨Z3335,(R (R Z7031 u47 47) u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7235 u47 47),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4681,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R Z5749 u103 103),Z1777,Z1777⟩,⟨(R u117 Z2748 117),(R (R Z6549 u30 30) u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3829,(R Z7387 u64 64),(R u78 Z256 78)⟩,⟨(R u117 Z1064 117),(R Z5008 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z6009 u108 108),Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z6746,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4109,(R Z7575 u47 47),(R (R Z462 u14 14) u42 42)⟩,⟨Z1215,Z5291,Z1215,Z1215⟩,⟨Z2304,Z6201,Z2304,Z2304⟩,⟨Z3093,(R Z6931 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z651,Z4412,(R (R Z7753 u30 30) u64 64),Z651⟩,⟨(R u91 Z1424 91),(R Z5537 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3382,Z7080,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R (R Z7260 u31 31) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z914,Z4719,Z914,Z914⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6598 u31 31) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z310,Z3873,(R Z7439 u108 108),Z310⟩,⟨(R u86 Z1122 86),Z5044,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2079 u103 103),Z6045,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z515,Z4236,(R (R Z7624 u47 47) u108 108),Z515⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5335,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2431 112),Z6238,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R Z6978 u110 110),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4497,(R (R Z7782 u31 31) u108 108),(R (R u78 Z704 78) u110 110)⟩,⟨Z1498,Z5576,Z1498,Z1498⟩,⟨Z2677,Z6406,Z2677,Z2677⟩,⟨Z3441,(R (R Z7136 u30 30) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R Z7285 u108 108),(R u4 Z158 4)⟩,⟨Z970,Z4936,Z970,Z970⟩,⟨(R u117 Z1903 117),Z5878,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),Z6666,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3918,Z7468,(R u4 Z351 4)⟩,⟨(R Z1154 u31 31),Z5205,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 Z2171 106),(R Z6100 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2955 57),(R Z6866 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4281,(R Z7672 u64 64),(R u4 Z561 4)⟩,⟨Z1337,(R Z5370 u103 103),Z1337,Z1337⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6286,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨Z3260,(R (R Z7004 u31 31) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z738,(R Z4541 u103 103),(R (R Z7811 u64 64) u108 108),Z738⟩,⟨(R u32 Z1623 32),Z5675,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2705,Z6466,Z2705,Z2705⟩,⟨Z3500,(R (R Z7169 u64 64) u110 110),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7198 u110 110),(R u1 Z18 1)⟩,⟨(R u32 Z764 32),Z4635,(R (R Z7841 u47 47) u64 64),(R u32 Z764 32)⟩,⟨(R u106 Z1740 106),(R Z5721 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2735 53),(R Z6521 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3794,(R Z7342 u64 64),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),(R Z4991 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨Z2901,Z6725,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z405 1),(R Z4080 u103 103),(R Z7511 u64 64),(R u1 Z405 1)⟩,⟨Z1180,(R Z5263 u103 103),Z1180,Z1180⟩,⟨(R Z2237 u108 108),(R Z6166 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6910,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4376,(R (R Z7729 u64 64) u110 110),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),Z5414,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2608,(R Z6334 u110 110),Z2608,Z2608⟩,⟨Z3351,(R Z7036 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z7242,(R u4 (R u1 Z38 1) 4)⟩,⟨Z859,Z4692,Z859,Z859⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨(R u117 Z2752 117),(R (R Z6556 u30 30) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3835,(R Z7395 u47 47),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1103 86),Z5023,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2046,(R Z6018 u47 47),Z2046,Z2046⟩,⟨(R u57 Z2921 57),Z6758,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4119,(R (R Z7593 u30 30) u110 110),(R u106 Z470 106)⟩,⟨(R Z1233 u96 96),Z5302,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2320 u61 61),(R Z6213 u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3101 u108 108),Z6939,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4469 u103 103),(R (R (R Z7759 u30 30) u108 108) u110 110),(R u78 Z683 78)⟩,⟨(R Z1446 u96 96),Z5551,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2663,Z6369,Z2663,Z2663⟩,⟨Z3388,Z7105,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3719,(R (R Z7264 u31 31) u64 64),(R u4 Z145 4)⟩,⟨(R Z941 u27 27),Z4727,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),Z5832,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),Z6621,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z329 u103 103),Z3877,(R (R Z7444 u30 30) u31 31),(R Z329 u103 103)⟩,⟨(R u86 Z1126 86),Z5050,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2099 57),Z6057,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R Z6828 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4244,(R (R Z7631 u47 47) u64 64),(R u91 Z529 91)⟩,⟨Z1290,(R Z5352 u103 103),Z1290,Z1290⟩,⟨Z2439,Z6250,Z2439,Z2439⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z6985,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z710,Z4504,(R (R (R Z7787 u31 31) u108 108) u110 110),Z710⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5581,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2683,Z6422,Z2683,Z2683⟩,⟨Z3465,Z7152,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3743,(R (R Z7289 u64 64) u110 110),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),Z4943,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z5902,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2878,(R (R Z6676 u108 108) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),Z3942,(R Z7474 u108 108),(R u68 Z365 68)⟩,⟨Z1158,Z5226,Z1158,Z1158⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6113,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6873 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4291,(R (R Z7681 u64 64) u108 108),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),Z5386,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6298,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3296 112),(R (R Z7008 u31 31) u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z743,Z4589,(R Z7822 u64 64),Z743⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5681,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2710,(R Z6478 u110 110),Z2710,Z2710⟩,⟨Z3506,Z7176,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R Z7184 u110 110),(R u1 Z5 1)⟩,⟨Z748,Z4609,(R (R Z7829 u64 64) u110 110),Z748⟩,⟨(R u65 Z1689 65),Z5693,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2717,(R Z6492 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z172 68),Z3763,Z7296,(R u68 Z172 68)⟩,⟨(R u4 Z989 4),Z4949,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z5930,Z1939,Z1939⟩,⟨(R Z2885 u64 64),(R Z6694 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3970,(R (R Z7480 u47 47) u108 108),(R u68 Z373 68)⟩,⟨Z1164,Z5232,Z1164,Z1164⟩,⟨Z2193,(R Z6130 u30 30),Z2193,Z2193⟩,⟨(R u57 Z3001 57),(R Z6883 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4300,(R (R Z7696 u30 30) u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1375 91),Z5393,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,Z7220,(R u65 Z26 65)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4646,(R (R (R Z7847 u47 47) u64 64) u108 108),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u106 Z1752 106),(R Z5729 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2740 117),(R (R Z6533 u30 30) u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R (R Z7365 u31 31) u108 108),(R u65 Z219 65)⟩,⟨(R u53 Z1041 53),Z4998,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1976 u110 110),Z5985,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2906,Z6735,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z424 65),Z4091,(R Z7537 u31 31),(R u65 Z424 65)⟩,⟨(R u32 Z1191 32),Z5280,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2252,Z6181,Z2252,Z2252⟩,⟨Z3072,(R Z6916 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z633 78),Z4400,(R (R (R Z7737 u30 30) u31 31) u110 110),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),Z5526,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2634,Z6344,Z2634,Z2634⟩,⟨Z3359,Z7047,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,(R Z7247 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,Z4706,Z888,Z888⟩,⟨(R Z1816 u103 103),Z5808,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6566 u30 30) u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z291,Z3858,Z7421,Z291⟩,⟨(R u86 Z1114 86),Z5030,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u112 Z2067 112),Z6029,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6784 u31 31),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4207,(R Z7603 u31 31),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u57 Z1254 57),Z5309,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2344 u110 110),Z6225,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4481,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u78 Z692 78)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5561,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2669,(R Z6382 u108 108),Z2669,Z2669⟩,⟨Z3417,(R Z7115 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3727,Z7276,(R u4 Z151 4)⟩,⟨Z950,(R Z4926 u103 103),Z950,Z950⟩,⟨(R u68 Z1860 68),Z5859,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z6645,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R (R Z7456 u31 31) u108 108),(R u4 Z335 4)⟩,⟨Z1132,Z5196,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6074,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2945 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,Z4265,(R (R Z7651 u30 30) u64 64),Z546⟩,⟨(R Z1314 u30 30),Z5359,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u112 Z2489 112),Z6266,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3245,(R Z6995 u30 30),Z3245,Z3245⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R Z4524 u103 103),(R (R Z7792 u31 31) u110 110),(R (R Z731 u31 31) u47 47)⟩,⟨Z1594,(R Z5657 u103 103),Z1594,Z1594⟩,⟨Z2697,(R Z6446 u64 64),Z2697,Z2697⟩,⟨Z3472,(R Z7158 u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z7190,(R u1 Z9 1)⟩,⟨Z752,Z4620,(R (R Z7834 u47 47) u108 108),Z752⟩,⟨Z1706,Z5698,Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6505,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R Z7303 u110 110),(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),Z4970,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,Z5961,Z1948,Z1948⟩,⟨Z2893,(R Z6701 u47 47),Z2893,Z2893⟩⟩,⟨⟨Z384,Z4057,(R Z7484 u110 110),Z384⟩,⟨Z1172,Z5252,Z1172,Z1172⟩,⟨(R Z2210 u47 47),Z6142,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z6895,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z613,Z4304,Z7706,Z613⟩,⟨(R u91 Z1384 91),Z5404,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,Z6317,Z2582,Z2582⟩,⟨Z3325,(R Z7026 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7228 u30 30),(R u65 Z30 65)⟩,⟨Z811,Z4676,(R (R Z7852 u47 47) u64 64),Z811⟩,⟨Z1770,(R Z5743 u103 103),Z1770,Z1770⟩,⟨(R u117 Z2744 117),(R Z6542 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z7380 u47 47),(R Z250 u14 14)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5004 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1998 u47 47),Z5997,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2910,Z6742,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4100,Z7555,(R u65 Z431 65)⟩,⟨(R u86 Z1209 86),Z5287,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6190,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3085,Z6925,Z3085,Z3085⟩⟩,⟨⟨Z639,Z4407,(R Z7748 u30 30),Z639⟩,⟨(R u32 Z1413 32),Z5531,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2645,Z6353,Z2645,Z2645⟩,⟨Z3376,Z7062,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R (R Z7254 u30 30) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z901 86),Z4712,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1825 4),Z5815,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6580 u31 31),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z303,Z3864,(R Z7434 u30 30),Z303⟩,⟨(R u86 Z1118 86),Z5035,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2072,Z6038,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z6796 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z500,Z4224,(R Z7620 u47 47),Z500⟩,⟨(R u121 Z1271 121),Z5331,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6233,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6972 u30 30),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4492,(R (R Z7779 u31 31) u47 47),(R (R u78 Z701 78) u110 110)⟩,⟨Z1495,Z5572,Z1495,Z1495⟩,⟨Z2673,Z6401,Z2673,Z2673⟩,⟨Z3424,(R (R Z7133 u30 30) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,Z7281,(R u4 Z155 4)⟩,⟨(R u91 Z958 91),Z4932,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),Z5867,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2834 117),(R Z6652 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R (R Z7460 u31 31) u64 64),(R u4 Z345 4)⟩,⟨(R Z1151 u31 31),Z5202,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2125 121),(R Z6088 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z6862 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4272 u103 103),Z7661,(R u4 Z555 4)⟩,⟨Z1328,(R Z5367 u103 103),Z1328,Z1328⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z6280 u110 110),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨Z3257,(R Z7001 u31 31),Z3257,Z3257⟩⟩,⟨⟨Z735,(R Z4538 u103 103),(R (R Z7796 u31 31) u64 64),Z735⟩,⟨(R u91 Z1598 91),(R Z5662 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2701,(R Z6454 u30 30),Z2701,Z2701⟩,⟨Z3493,(R (R Z7164 u47 47) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7195,(R u1 Z14 1)⟩,⟨Z756,Z4629,(R Z7838 u110 110),Z756⟩,⟨Z1735,Z5704,Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z6514 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R Z7329 u47 47),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z4975,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,Z5969,Z1957,Z1957⟩,⟨Z2898,Z6713,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z395 1),Z4073,Z7499,(R u1 Z395 1)⟩,⟨Z1177,Z5257,Z1177,Z1177⟩,⟨Z2233,Z6162,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6906,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z619,Z4312,(R Z7719 u110 110),Z619⟩,⟨(R u91 Z1388 91),Z5409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2602,Z6328,Z2602,Z2602⟩,⟨Z3337,(R (R Z7033 u64 64) u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7237 u64 64),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4684,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5751 u103 103),Z1782,Z1782⟩,⟨(R u117 Z2749 117),(R (R Z6550 u30 30) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3830,(R Z7390 u108 108),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 Z1065 117),(R Z5009 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z6010 u108 108),Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z6752,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4112,(R Z7577 u64 64),(R Z464 u42 42)⟩,⟨Z1218,Z5298,Z1218,Z1218⟩,⟨(R (R Z2316 u47 47) u61 61),Z6205,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3096,Z6934,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z679 78),Z4417,(R (R Z7754 u30 30) u108 108),(R u78 Z679 78)⟩,⟨(R u91 Z1429 91),(R Z5538 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2660,(R Z6361 u30 30),Z2660,Z2660⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R (R Z7261 u31 31) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5828,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z6601,Z2806,Z2806⟩⟩,⟨⟨Z315,Z3874,(R Z7440 u110 110),Z315⟩,⟨(R u86 Z1123 86),Z5046,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6824 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4237,(R Z7625 u108 108),(R Z517 u27 27)⟩,⟨(R u121 Z1279 121),Z5336,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2433 112),Z6241,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3211,(R Z6979 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z705,Z4499,(R (R Z7783 u31 31) u110 110),Z705⟩,⟨Z1499,Z5577,Z1499,Z1499⟩,⟨Z2678,(R Z6409 u30 30),Z2678,Z2678⟩,⟨Z3443,(R (R Z7141 u31 31) u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R (R Z7286 u64 64) u108 108),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z4938,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z5882,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),Z6668,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3926,(R Z7471 u47 47),(R u4 Z352 4)⟩,⟨(R Z1155 u31 31),Z5207,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2182 106),Z6102,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2974 121),(R Z6868 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4283,(R Z7674 u110 110),(R u4 Z563 4)⟩,⟨Z1338,(R Z5372 u103 103),Z1338,Z1338⟩,⟨Z2507,Z6293,Z2507,Z2507⟩,⟨Z3261,(R (R Z7005 u31 31) u110 110),Z3261,Z3261⟩⟩,⟨⟨Z740,(R Z4544 u103 103),(R Z7818 u108 108),Z740⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5676,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2706,Z6470,Z2706,Z2706⟩,⟨Z3501,(R Z7170 u47 47),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7199 u47 47),(R u65 Z20 65)⟩,⟨(R u32 Z766 32),Z4636,(R Z7842 u64 64),(R u32 Z766 32)⟩,⟨(R u106 Z1743 106),(R Z5722 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6525,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z212 65),Z3795,(R Z7352 u64 64),(R u65 Z212 65)⟩,⟨Z1023,Z4993,Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z5977,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2902,(R Z6726 u108 108),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z415 65),Z4085,(R (R Z7527 u30 30) u110 110),(R u65 Z415 65)⟩,⟨Z1181,(R Z5264 u103 103),Z1181,Z1181⟩,⟨(R Z2238 u108 108),Z6169,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3039 121),Z6911,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4380 u103 103),(R (R Z7731 u47 47) u64 64),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),Z5416,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2610,(R Z6336 u110 110),Z2610,Z2610⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3647,(R Z7243 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,Z4693,Z864,Z864⟩,⟨Z1805,Z5795,Z1805,Z1805⟩,⟨Z2753,(R (R Z6557 u30 30) u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),Z3837,(R (R Z7396 u47 47) u64 64),(R u78 Z269 78)⟩,⟨(R u86 Z1104 86),Z5024,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2052 u48 48),Z6021,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2922 57),(R Z6759 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4120,(R (R Z7594 u30 30) u47 47),(R u78 Z472 78)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6214 u108 108),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3102 u108 108),Z6940,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4472 u103 103),(R (R (R Z7760 u30 30) u47 47) u108 108),(R u78 Z684 78)⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨Z2665,Z6373,Z2665,Z2665⟩,⟨Z3390,Z7111,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3721,(R Z7269 u47 47),(R u4 Z146 4)⟩,⟨(R Z943 u27 27),Z4728,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1848 68),Z5834,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R Z6625 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3878,(R (R Z7449 u30 30) u110 110),(R Z330 u103 103)⟩,⟨(R u86 Z1127 86),Z5051,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2100 57),Z6058,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6831,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4249,(R Z7642 u64 64),(R u91 Z531 91)⟩,⟨Z1302,Z5354,Z1302,Z1302⟩,⟨Z2440,(R Z6253 u30 30),Z2440,Z2440⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R Z6988 u110 110),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z716,Z4509,(R (R (R Z7788 u31 31) u47 47) u108 108),Z716⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5583,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2684,Z6426,Z2684,Z2684⟩,⟨Z3467,(R Z7153 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3745,(R Z7290 u47 47),(R u68 Z168 68)⟩,⟨(R u4 Z982 4),Z4944,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u103 103),Z5906,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2880 u64 64),(R (R Z6677 u47 47) u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3950,(R Z7475 u110 110),(R u68 Z366 68)⟩,⟨Z1160,Z5227,Z1160,Z1160⟩,⟨(R (R u106 Z2187 106) u110 110),Z6118,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2981 121),(R Z6876 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4292,(R (R Z7684 u64 64) u110 110),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),Z5387,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6301,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3298 112),(R Z7015 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z744,Z4592,(R (R Z7824 u47 47) u108 108),Z744⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5682,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2713,(R Z6481 u47 47),Z2713,Z2713⟩,⟨Z3536,Z7177,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7185 u47 47),(R u1 Z6 1)⟩,⟨Z749,Z4612,(R Z7830 u47 47),Z749⟩,⟨(R u65 Z1692 65),Z5694,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2718,(R Z6493 u30 30),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z173 68),Z3775,(R Z7298 u31 31),(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z4951,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z5934 u108 108),Z1942,Z1942⟩,⟨Z2890,(R Z6696 u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z377 68),Z4053,(R Z7481 u108 108),(R u68 Z377 68)⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨Z2197,(R Z6134 u31 31),Z2197,Z2197⟩,⟨(R u57 Z3002 57),Z6889,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4301,(R (R Z7701 u31 31) u110 110),(R Z595 u108 108)⟩,⟨(R u91 Z1377 91),Z5394,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2560,(R Z6309 u30 30),Z2560,Z2560⟩,⟨Z3320,(R Z7021 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7222 u108 108),(R u65 Z27 65)⟩,⟨(R u112 Z791 112),Z4647,(R (R Z7848 u64 64) u108 108),(R u112 Z791 112)⟩,⟨(R u106 Z1755 106),(R Z5731 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2741 117),(R (R Z6534 u30 30) u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3803,(R (R Z7366 u31 31) u110 110),Z225⟩,⟨(R u53 Z1043 53),Z4999,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1981,Z5986,Z1981,Z1981⟩,⟨Z2907,Z6736,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),Z4092,(R Z7549 u47 47),(R u65 Z427 65)⟩,⟨(R u32 Z1200 32),Z5281,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6182,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3073 u64 64),Z6920,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4402,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u78 Z634 78)⟩,⟨(R u32 Z1407 32),Z5527,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2635,(R Z6346 u64 64),Z2635,Z2635⟩,⟨Z3372,(R Z7048 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R (R Z7248 u30 30) u31 31),Z88⟩,⟨(R u86 Z891 86),Z4708,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1817 u103 103),Z5810,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6568 u30 30) u64 64),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z296,Z3859,(R Z7422 u64 64),Z296⟩,⟨(R u86 Z1115 86),Z5031,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2068,Z6033,Z2068,Z2068⟩,⟨(R u121 Z2930 121),Z6785,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4208,(R (R Z7604 u31 31) u64 64),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5311,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2345 u110 110),Z6226,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6961 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4484,(R (R Z7768 u30 30) u64 64),(R u78 Z695 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5562,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2670,Z6393,Z2670,Z2670⟩,⟨Z3418,(R Z7117 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R Z7277 u64 64),(R u4 Z152 4)⟩,⟨(R u91 Z952 91),Z4928,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),Z5861,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z6646,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R (R Z7457 u31 31) u110 110),(R u4 Z339 4)⟩,⟨Z1135,(R Z5197 u103 103),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6078,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2946,(R (R Z6851 u31 31) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4267,(R (R Z7656 u31 31) u110 110),(R u4 Z548 4)⟩,⟨Z1316,Z5360,Z1316,Z1316⟩,⟨(R u112 Z2490 112),Z6270,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3246,(R (R Z6997 u30 30) u110 110),Z3246,Z3246⟩⟩,⟨⟨Z732,(R Z4532 u103 103),(R (R (R Z7793 u31 31) u64 64) u110 110),Z732⟩,⟨Z1595,(R Z5658 u103 103),Z1595,Z1595⟩,⟨Z2698,Z6449,Z2698,Z2698⟩,⟨Z3488,(R Z7160 u47 47),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z7191,(R u1 Z11 1)⟩,⟨Z753,Z4625,(R Z7835 u108 108),Z753⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R Z7304 u47 47),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),Z4971,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z5962,Z1949,Z1949⟩,⟨Z2894,(R (R Z6706 u47 47) u64 64),Z2894,Z2894⟩⟩,⟨⟨Z387,Z4059,(R (R Z7485 u64 64) u110 110),Z387⟩,⟨Z1174,Z5253,Z1174,Z1174⟩,⟨(R Z2212 u47 47),(R Z6149 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6898 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z614,Z4309,(R Z7708 u110 110),Z614⟩,⟨(R u91 Z1385 91),Z5405,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2585,Z6321,Z2585,Z2585⟩,⟨Z3331,(R (R Z7028 u47 47) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3625,(R Z7233 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4677,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5746 u103 103),Z1771,Z1771⟩,⟨(R u117 Z2745 117),(R Z6545 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3827,(R Z7382 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5006 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2001 u47 47),Z6001,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2911,(R Z6743 u108 108),Z2911,Z2911⟩⟩,⟨⟨Z436,Z4104,(R Z7556 u64 64),Z436⟩,⟨(R u86 Z1211 86),Z5288,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2295,(R Z6193 u30 30),Z2295,Z2295⟩,⟨Z3087,(R Z6928 u110 110),Z3087,Z3087⟩⟩,⟨⟨Z641,Z4408,(R (R Z7751 u30 30) u47 47),Z641⟩,⟨(R Z1418 u27 27),(R Z5533 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2646,Z6354,Z2646,Z2646⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3688,(R (R Z7256 u30 30) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z903 86),Z4717,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1827 4),Z5823,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R (R Z6581 u31 31) u108 108),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z304,Z3866,Z7437,Z304⟩,⟨(R u86 Z1119 86),Z5042,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u112 Z2073 112),Z6041,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2934 121),Z6804,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z506,Z4232,Z7621,Z506⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5332,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2428 112),Z6234,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z6973 u31 31),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4493,(R Z7780 u31 31),(R (R u78 Z702 78) u110 110)⟩,⟨Z1496,Z5573,Z1496,Z1496⟩,⟨Z2674,Z6402,Z2674,Z2674⟩,⟨Z3425,(R (R Z7134 u30 30) u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R Z7282 u64 64),(R u4 Z156 4)⟩,⟨(R u91 Z961 91),Z4933,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1883 53),Z5870,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2836 117),(R Z6654 u108 108),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3898,Z7462,(R u4 Z346 4)⟩,⟨Z1152,Z5203,Z1152,Z1152⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6863,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z557 4),Z4277,(R Z7663 u110 110),(R u4 Z557 4)⟩,⟨Z1331,(R Z5368 u103 103),Z1331,Z1331⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),(R Z6281 u47 47),(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨Z3258,(R Z7002 u31 31),Z3258,Z3258⟩⟩,⟨⟨Z736,(R Z4539 u103 103),(R Z7802 u64 64),Z736⟩,⟨Z1599,Z5672,Z1599,Z1599⟩,⟨Z2703,Z6461,Z2703,Z2703⟩,⟨Z3495,(R Z7165 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7196,(R u1 Z15 1)⟩,⟨Z757,Z4632,(R (R Z7839 u64 64) u110 110),Z757⟩,⟨(R Z1736 u42 42),Z5706,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2731 53),(R Z6518 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3791,(R Z7333 u30 30),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z4976,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨Z2899,Z6716,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z396 1),Z4076,(R Z7500 u64 64),(R u1 Z396 1)⟩,⟨Z1178,(R Z5259 u103 103),Z1178,Z1178⟩,⟨Z2234,Z6164,Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R Z6907 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4373,(R Z7722 u64 64),(R Z620 u14 14)⟩,⟨(R u91 Z1389 91),Z5411,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2605,(R Z6329 u108 108),Z2605,Z2605⟩,⟨Z3339,(R Z7034 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R Z7238 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),Z4689,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5791,Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R (R Z6553 u30 30) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3831,(R (R Z7392 u47 47) u110 110),(R u78 Z263 78)⟩,⟨(R u117 Z1067 117),(R Z5011 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2040,(R Z6014 u110 110),Z2040,Z2040⟩,⟨(R u57 Z2918 57),(R Z6754 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4117,(R Z7585 u47 47),(R (R Z465 u14 14) u42 42)⟩,⟨(R u86 Z1221 86),Z5299,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6206,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3099 u108 108),Z6935,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R Z7757 u30 30),(R u78 Z680 78)⟩,⟨(R u91 Z1430 91),(R Z5539 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2661,(R Z6362 u30 30),Z2661,Z2661⟩,⟨Z3385,Z7093,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R (R Z7262 u31 31) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z938 u27 27),Z4725,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),Z5829,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),(R Z6609 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z321,Z3875,(R Z7441 u47 47),Z321⟩,⟨(R u86 Z1124 86),Z5047,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2095 57),Z6049,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6825 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4239,(R (R Z7626 u64 64) u108 108),(R Z518 u27 27)⟩,⟨(R u121 Z1280 121),Z5337,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2434 112),Z6245,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6981 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z706,Z4500,(R (R Z7784 u31 31) u47 47),Z706⟩,⟨(R u86 Z1531 86),Z5578,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2679,(R Z6413 u31 31),Z2679,Z2679⟩,⟨Z3460,(R (R Z7144 u31 31) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,(R (R Z7287 u47 47) u110 110),(R u68 Z161 68)⟩,⟨(R u4 Z976 4),Z4940,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5894,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u103 103),(R Z6672 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3930 u103 103),Z7472,(R u4 Z353 4)⟩,⟨Z1156,Z5223,Z1156,Z1156⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6109,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6869 u108 108),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4284,(R Z7677 u64 64),(R u4 Z564 4)⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6294,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,(R (R Z7006 u31 31) u47 47),Z3263,Z3263⟩⟩,⟨⟨Z741,(R Z4549 u103 103),(R Z7820 u47 47),Z741⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5677,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2707,(R Z6473 u108 108),Z2707,Z2707⟩,⟨Z3503,(R (R Z7171 u47 47) u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7200,(R u65 Z21 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4637,(R (R (R Z7843 u47 47) u108 108) u110 110),(R (R Z780 u14 14) u48 48)⟩,⟨Z1744,(R Z5724 u103 103),Z1744,Z1744⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3797,(R (R Z7353 u30 30) u31 31),(R u65 Z213 65)⟩,⟨(R u53 Z1036 53),Z4994,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1972 u110 110),Z5978,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2903,(R Z6730 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z418 65),Z4087,(R (R Z7530 u30 30) u64 64),(R u65 Z418 65)⟩,⟨Z1182,(R Z5265 u103 103),Z1182,Z1182⟩,⟨(R Z2239 u108 108),Z6173,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6913 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4385,(R (R Z7734 u30 30) u31 31),(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),(R Z5521 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2611,(R Z6337 u47 47),Z2611,Z2611⟩,⟨Z3353,Z7041,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R Z7244 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z879,Z4695,Z879,Z879⟩,⟨(R Z1813 u103 103),Z5803,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z6558 u30 30) u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3839,(R Z7397 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1105 86),Z5025,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2053,Z6022,Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R Z6761 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4192,(R (R Z7596 u30 30) u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1242 57),Z5304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z6221 u47 47),Z2334,Z2334⟩,⟨(R Z3103 u108 108),(R Z6942 u110 110),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u78 Z686 78),Z4477,(R (R (R Z7762 u30 30) u64 64) u108 108),(R u78 Z686 78)⟩,⟨Z1464,Z5555,Z1464,Z1464⟩,⟨Z2666,Z6374,Z2666,Z2666⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3722,Z7272,(R u4 Z147 4)⟩,⟨Z944,Z4921,Z944,Z944⟩,⟨(R u68 Z1851 68),Z5836,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z6630,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3879,(R (R Z7450 u30 30) u47 47),(R Z332 u103 103)⟩,⟨(R u86 Z1128 86),Z5053,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2102 57),(R Z6061 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z6833,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4250,(R Z7645 u30 30),(R u91 Z535 91)⟩,⟨(R Z1310 u30 30),Z5355,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2446,(R Z6257 u31 31),Z2446,Z2446⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R Z6989 u47 47),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4511,(R (R Z7789 u31 31) u108 108),(R (R Z728 u31 31) u47 47)⟩,⟨(R u91 Z1590 91),Z5585,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2690,(R Z6430 u108 108),Z2690,Z2690⟩,⟨Z3469,(R Z7155 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3746,(R (R Z7291 u47 47) u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z984 4),Z4946,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5910,Z1924,Z1924⟩,⟨(R Z2881 u64 64),(R Z6681 u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3954,(R Z7476 u47 47),(R u68 Z367 68)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6121,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6877 u64 64) u108 108),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4293,(R (R Z7686 u47 47) u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),Z5389,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3307 112),Z7016,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z745,Z4600,(R Z7825 u108 108),Z745⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨Z2714,Z6485,Z2714,Z2714⟩,⟨Z3538,(R Z7179 u31 31),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7186,(R u1 Z7 1)⟩,⟨Z750,Z4617,(R (R Z7831 u47 47) u64 64),Z750⟩,⟨(R u65 Z1698 65),Z5695,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z6494 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3776,Z7300,(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z4967,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,Z5953,Z1945,Z1945⟩,⟨Z2891,(R (R Z6697 u64 64) u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),Z4055,(R (R Z7482 u64 64) u108 108),(R u68 Z378 68)⟩,⟨Z1167,Z5249,Z1167,Z1167⟩,⟨Z2198,Z6137,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z6891 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4302,(R (R Z7702 u31 31) u47 47),Z599⟩,⟨(R u91 Z1379 91),Z5396,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2576,(R Z6310 u30 30),Z2576,Z2576⟩,⟨Z3321,(R Z7022 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7224 u47 47),(R u65 Z28 65)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4648,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1761,(R Z5739 u103 103),Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z6537 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3806,(R (R Z7367 u31 31) u47 47),Z228⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5001,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1984,(R Z5989 u30 30),Z1984,Z1984⟩,⟨Z2908,(R Z6738 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4097,(R Z7551 u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1202 32),Z5282,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2266 u42 42),Z6185,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3074 u64 64),Z6921,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4404,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u78 Z635 78)⟩,⟨Z1409,Z5528,Z1409,Z1409⟩,⟨Z2639,(R Z6348 u64 64),Z2639,Z2639⟩,⟨Z3373,(R Z7050 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,(R Z7251 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z895 86),Z4709,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨(R u117 Z2780 117),(R Z6569 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z301,Z3860,(R Z7430 u110 110),Z301⟩,⟨(R u86 Z1116 86),Z5032,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u112 Z2070 112),Z6034,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2931 121),Z6787,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4212 u103 103),(R Z7615 u47 47),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1268 121),Z5328,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),(R Z6229 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u62 Z3175 62),(R Z6968 u47 47),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u78 Z699 78),Z4489,(R (R Z7773 u31 31) u47 47),(R u78 Z699 78)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5563,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2671,Z6394,Z2671,Z2671⟩,⟨Z3420,(R Z7131 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3730,(R Z7278 u108 108),(R u4 Z153 4)⟩,⟨(R u91 Z954 91),Z4929,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z5863,Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6649 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R (R Z7458 u31 31) u47 47),(R u4 Z340 4)⟩,⟨Z1141,Z5199,Z1141,Z1141⟩,⟨(R u121 Z2121 121),(R Z6081 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z6852 u31 31) u110 110),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z551 4),Z4268,(R (R Z7657 u31 31) u47 47),(R u4 Z551 4)⟩,⟨Z1325,Z5362,Z1325,Z1325⟩,⟨(R u112 Z2500 112),(R Z6273 u108 108),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3247,(R (R Z6998 u30 30) u47 47),Z3247,Z3247⟩⟩,⟨⟨Z733,(R Z4533 u103 103),(R (R Z7794 u31 31) u47 47),Z733⟩,⟨(R u91 Z1596 91),(R Z5659 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2699,Z6450,Z2699,Z2699⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R Z7192 u30 30),(R u1 Z12 1)⟩,⟨Z754,Z4626,(R (R Z7836 u64 64) u108 108),Z754⟩,⟨Z1718,Z5701,Z1718,Z1718⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R Z7306 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),Z4973,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1951,Z5965,Z1951,Z1951⟩,⟨Z2895,(R (R Z6708 u47 47) u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),Z4060,(R Z7486 u47 47),(R u1 Z389 1)⟩,⟨Z1175,Z5254,Z1175,Z1175⟩,⟨(R Z2215 u47 47),(R Z6154 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3027 121),(R Z6900 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z615,Z4310,(R Z7715 u47 47),Z615⟩,⟨(R u91 Z1386 91),Z5407,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2598,Z6322,Z2598,Z2598⟩,⟨Z3333,(R (R Z7030 u64 64) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7234 u110 110),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4680,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,(R Z5747 u103 103),Z1776,Z1776⟩,⟨(R u117 Z2747 117),(R Z6546 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3828,Z7386,(R (R Z254 u14 14) u22 22)⟩,⟨(R u117 Z1062 117),(R Z5007 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),Z6002,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6745 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,Z4108,(R Z7566 u64 64),Z440⟩,⟨(R u86 Z1212 86),Z5289,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2302,(R Z6194 u30 30),Z2302,Z2302⟩,⟨Z3091,(R Z6929 u47 47),Z3091,Z3091⟩⟩,⟨⟨Z644,Z4409,(R Z7752 u30 30),Z644⟩,⟨(R u91 Z1423 91),(R Z5534 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2649,Z6357,Z2649,Z2649⟩,⟨Z3380,(R Z7077 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R Z7259 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z908 86),Z4718,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1828 4),Z5824,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6592 u31 31) u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z309,Z3868,Z7438,Z309⟩,⟨(R u86 Z1121 86),Z5043,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u112 Z2076 112),Z6042,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2935 121),Z6821,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4233,(R Z7622 u64 64),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5334,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2430 112),Z6237,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z6976,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4496,(R (R Z7781 u31 31) u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨Z1497,Z5574,Z1497,Z1497⟩,⟨Z2675,Z6405,Z2675,Z2675⟩,⟨Z3427,(R Z7135 u30 30),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,(R (R Z7284 u47 47) u108 108),(R u4 Z157 4)⟩,⟨Z966,Z4934,Z966,Z966⟩,⟨(R u53 Z1885 53),Z5874,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R Z6656 u108 108),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3910,(R Z7464 u110 110),(R u4 Z347 4)⟩,⟨(R Z1153 u31 31),Z5204,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2128 121),(R Z6098 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z6864 u108 108),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u4 Z560 4),Z4280,(R Z7666 u64 64),(R u4 Z560 4)⟩,⟨Z1336,(R Z5369 u103 103),Z1336,Z1336⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6285,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3259,(R Z7003 u31 31),Z3259,Z3259⟩⟩,⟨⟨Z737,(R Z4540 u103 103),Z7806,Z737⟩,⟨(R Z1603 u96 96),Z5674,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2704,Z6465,Z2704,Z2704⟩,⟨Z3498,(R Z7168 u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7197 u108 108),(R u1 Z16 1)⟩,⟨Z758,Z4633,(R Z7840 u47 47),Z758⟩,⟨(R Z1738 u42 42),(R Z5720 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2732 53),(R Z6520 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3793,(R Z7339 u110 110),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z4978,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z5973,Z1963,Z1963⟩,⟨Z2900,Z6719,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z398 1),(R Z4077 u103 103),(R Z7502 u30 30),(R u1 Z398 1)⟩,⟨Z1179,(R Z5260 u103 103),Z1179,Z1179⟩,⟨(R Z2236 u108 108),(R Z6165 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3037 121),(R Z6908 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4375,(R (R Z7724 u47 47) u108 108),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),Z5412,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2607,(R Z6330 u108 108),Z2607,Z2607⟩,⟨Z3341,(R (R Z7035 u47 47) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7241,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),Z4690,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R (R Z6554 u30 30) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3833,(R (R Z7394 u64 64) u110 110),(R u86 Z264 86)⟩,⟨(R u117 Z1069 117),Z5021,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2042,(R Z6016 u110 110),Z2042,Z2042⟩,⟨(R u57 Z2920 57),(R Z6755 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4118,(R Z7587 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 Z1224 86),Z5300,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6210,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3100,(R Z6937 u31 31),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z681 78),Z4420,(R (R Z7758 u30 30) u64 64),(R u78 Z681 78)⟩,⟨Z1436,(R Z5541 u103 103),Z1436,Z1436⟩,⟨Z2662,(R Z6365 u31 31),Z2662,Z2662⟩,⟨Z3386,(R Z7104 u47 47),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R Z7263 u31 31),(R u4 Z144 4)⟩,⟨Z940,Z4726,Z940,Z940⟩,⟨(R u4 Z1837 4),Z5831,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2808 53),(R Z6617 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z328,Z3876,(R Z7443 u64 64),Z328⟩,⟨(R u86 Z1125 86),Z5048,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2097 57),Z6053,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),Z6827,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4240,(R Z7628 u110 110),(R u91 Z525 91)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨(R u112 Z2437 112),Z6249,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6982 u30 30),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z707,Z4501,(R (R Z7786 u31 31) u64 64),Z707⟩,⟨(R u78 Z1532 78),Z5580,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2681,Z6417,Z2681,Z2681⟩,⟨Z3462,(R Z7151 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3742,(R Z7288 u110 110),(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R Z4941 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5898,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,(R (R Z6674 u108 108) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z3938,(R Z7473 u64 64),(R u68 Z361 68)⟩,⟨Z1157,(R Z5224 u103 103),Z1157,Z1157⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6110,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2976 121),Z6872,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4289,(R (R Z7679 u47 47) u108 108),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5384,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6297,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3295,(R Z7007 u31 31),Z3295,Z3295⟩⟩,⟨⟨Z742,(R Z4552 u103 103),Z7821,Z742⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5679,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2709,(R Z6474 u108 108),Z2709,Z2709⟩,⟨Z3505,(R Z7172 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7201 u64 64),(R u65 Z24 65)⟩,⟨(R u78 Z785 78),Z4640,(R (R Z7844 u108 108) u110 110),(R u78 Z785 78)⟩,⟨(R u106 Z1746 106),(R Z5727 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2738 117),(R Z6529 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R (R Z7361 u30 30) u64 64),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),Z4996,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z5981,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2904,Z6731,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z421 65),Z4088,(R Z7533 u31 31),(R u65 Z421 65)⟩,⟨(R u32 Z1187 32),(R Z5267 u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2240 u108 108),Z6174,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6914 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R (R Z7735 u30 30) u31 31),(R u78 Z631 78)⟩,⟨Z1394,Z5523,Z1394,Z1394⟩,⟨Z2613,Z6341,Z2613,Z2613⟩,⟨Z3355,(R Z7043 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7245 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z885 u22 22),Z4696,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1814 u103 103),Z5804,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6561 u30 30),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z281,Z3841,Z7416,Z281⟩,⟨(R u86 Z1110 86),Z5026,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2055 u48 48),(R Z6026 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2927 57),Z6762,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4200,(R (R Z7601 u31 31) u110 110),(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),Z5306,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,(R Z6222 u47 47),Z2336,Z2336⟩,⟨(R Z3104 u108 108),(R Z6943 u47 47),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u78 Z689 78),Z4479,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u78 Z689 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5556,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2667,Z6378,Z2667,Z2667⟩,⟨Z3413,(R Z7113 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3725,(R Z7273 u108 108),(R u4 Z148 4)⟩,⟨(R u91 Z945 91),Z4923,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1854 68),Z5856,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z6633 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z333 u103 103),Z3880,(R (R Z7452 u30 30) u64 64),(R Z333 u103 103)⟩,⟨Z1129,Z5055,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6062 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6835 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4252,(R (R Z7647 u30 30) u108 108),(R u91 Z538 91)⟩,⟨(R Z1311 u30 30),Z5357,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2453 u103 103),Z6261,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3243,(R Z6991 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4512,(R (R (R Z7790 u31 31) u64 64) u108 108),(R (R Z729 u31 31) u47 47)⟩,⟨(R u91 Z1591 91),(R Z5654 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2693,Z6441,Z2693,Z2693⟩,⟨Z3470,Z7156,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3749,(R Z7292 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z986 4),Z4947,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z5914 u30 30),Z1935,Z1935⟩,⟨(R Z2883 u64 64),(R Z6682 u108 108),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3958,Z7477,(R u68 Z371 68)⟩,⟨Z1162,Z5230,Z1162,Z1162⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨Z2999,(R (R Z6880 u64 64) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4296,(R Z7687 u64 64),(R u68 Z583 68)⟩,⟨(R u91 Z1373 91),Z5391,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6304,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7018 u110 110),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z746,Z4604,(R (R Z7826 u64 64) u108 108),Z746⟩,⟨(R u1 Z1663 1),Z5684,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2715,Z6486,Z2715,Z2715⟩,⟨Z3540,Z7181,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37273 ok37273)
