import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35162 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 7674674284960909033504) (lf 155653)) (node (lf 7046766629) (lf 1080958476085723180) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353681) (lf 1026940568519524428) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735143) (lf 91268860657676) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 98964972421172) (lf 107763951239216) (lf 13624254603)) (node (lf 62125695672337) (lf 119852807847982) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 9372081016405773746266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 8053686279) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 8265105214304626065460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315872) (lf 1022439170734014478) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227907) (lf 7969822183543728963604) (lf 3227907) (lf 3227907))) (node (node (lf 4228079631) (lf 126452763656294) (lf 4228079631) (lf 4228079631)) (node (lf 7047028807) (lf 1144037459110920246) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 1022439173552586808) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260741) (lf 8191291199919214952470) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3473789) (lf 990896382364074016) (lf 1335443)) (node (lf 3959791659) (lf 9371927868729675431980) (lf 3959791659) (lf 3959791659)) (node (lf 14698569875) (lf 1144040757645852748) (lf 14698569875) (lf 14698569875)) (node (lf 16175194321) (lf 990896381021896716) (lf 16175194321) (lf 16175194321))) (node (node (lf 94567463469188) (lf 1135006071070359604) (lf 127555697705016) (lf 94567463469188)) (node (lf 12550840499) (lf 1035947767908483118) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1035953266674679908) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 7674638246268285353998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 1080981567239487574) (lf 3825475609) (lf 3825475609)) (node (lf 4228341807) (lf 8855464075059188760628) (lf 4228341807) (lf 4228341807)) (node (lf 123709890896033) (lf 1022418280549646358) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 6789095455934860443670) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 138546787581957) (lf 6509830169) (lf 6509830169)) (node (lf 15638143177) (lf 981886979388571706) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 1022431477776384068) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408215) (lf 990879889286758426) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 94566925910060) (lf 96768029491236) (lf 319495)) (node (lf 11068532859376786292772) (lf 1135001672419835948) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098999269854691524) (lf 1008923972329013334) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974899) (lf 7010429358823966933006) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 126450682740741) (lf 118761215164496) (lf 5436088337)) (node (lf 134702322458773) (lf 1080990361923141678) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224362949183415074970) (lf 9372081028500401651824) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436586065756268) (lf 7969885230639977381902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3959644179) (lf 1144034160575987719) (lf 3959644179) (lf 3959644179)) (node (lf 1450145) (lf 1080966172666970166) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 99517145063587) (lf 1008900880973807660) (lf 99517145063587) (lf 99517145063587)) (node (lf 12249124496039062568972) (lf 8855419042361449857082) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941675) (lf 7010402336126691033100) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 14765211674) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 5100650501) (lf 96768163708966) (lf 1646727)) (node (lf 1062944631225090188) (lf 125351036895278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 8855446081551400173658) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8559964868217642598414) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 117656804573260) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 98964100005940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604055) (lf 999876089734742028) (lf 8523604055) (lf 8523604055)) (node (lf 17114783935) (lf 84672327663636) (lf 17114783935) (lf 17114783935))) (node (node (lf 156132798840852) (lf 1144037459110920197) (lf 156132798840852) (lf 156132798840852)) (node (lf 15369576645) (lf 1080981565829988406) (lf 15369576645) (lf 15369576645)) (node (lf 135805726957799) (lf 1044959919126413348) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 7969822184643240591382) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 1026915279751790636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071978771065127054) (lf 9371981919621785370682) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389501029) (lf 84671790792716) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 90170691190816) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 104464342564896) (lf 548899)) (node (lf 11342766245) (lf 8265105209906579554348) (lf 11342766245) (lf 11342766245)) (node (lf 5839151171) (lf 1026943867054456908) (lf 5839151171) (lf 5839151171)) (node (lf 1974511) (lf 7674638245168773726220) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 963869285229969460) (lf 14765391920) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 131948912148526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769369) (lf 9371972933313251541088) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 7305631307199385174030) (lf 8121147447) (lf 8121147447))) (node (node (lf 83573018345606) (lf 138546787221511) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276715) (lf 8265123228703135580212) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212121) (lf 1022405086275698708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 118757188632596) (lf 3514795) (lf 3514795))) (node (node (lf 6375530511) (lf 1144040757645852677) (lf 6375530511) (lf 6375530511)) (node (lf 5973352521) (lf 1135032458745249846) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 15235334214) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260743) (lf 999920073622405142) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8560172043696106668064) (lf 1089541)) (node (lf 3959775267) (lf 1008900882584829996) (lf 3959775267) (lf 3959775267)) (node (lf 14832787605) (lf 138546787582028) (lf 14832787605) (lf 14832787605)) (node (lf 16175177905) (lf 990900779068473356) (lf 16175177905) (lf 16175177905))) (node (node (lf 3154239499) (lf 5100716039) (lf 1044956072177893432) (lf 3154239499)) (node (lf 12550824083) (lf 1144034160575987758) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388194831515674) (lf 9298240002412830916708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 113643491687329514818043960) (lf 7305739393590442262542) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 1035926878395613236) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272225) (lf 1022439171270885398) (lf 15101272225) (lf 15101272225)) (node (lf 3375389) (lf 7305604289999667413014) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 139646903238776) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 1080966172667117626) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 1044959921408114758) (lf 909411) (lf 909411)) (node (lf 3211609) (lf 90170288537626) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 963864887183458348) (lf 101166076067876) (lf 1368199)) (node (lf 11068532859376786243596) (lf 837768490630152238) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1098999269451923604) (lf 1026938370838528086) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 111830139851395718072385586) (lf 5903633721598635327502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 138547391594550) (lf 14765719640) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 131949449314350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 1022399588180606988) (lf 16980386013) (lf 16980386013)) (node (lf 16980549869) (lf 990910674807488526) (lf 16980549869) (lf 16980549869))) (node (node (lf 120409073868939) (lf 1035951066443415559) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 117653516156982) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022425977802244128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 8191075027137100775446) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 6862999537914772619308) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966988999) (lf 8412724206189379584058) (lf 14966988999) (lf 14966988999)) (node (lf 1958059) (lf 6051198665889813790732) (lf 1958059) (lf 1958059)) (node (lf 3490145) (lf 7674701303260138422298) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646725) (lf 123154228576302) (lf 8560118003799113007142) (lf 1646725)) (node (lf 34637904994343) (lf 139646432886830) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441649815) (lf 8855464095949909688410) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 6789095451536813932558) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 123151745384453) (lf 999920077514719312) (lf 10403111059)) (node (lf 66524279136309) (lf 8264979113515059462196) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321431) (lf 1022399588314824718) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 6789122476433113088020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214813711) (lf 1035953267547095140) (lf 2214813711) (lf 2214813711)) (node (lf 12027736542807803314182) (lf 1008926169741606966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288167) (lf 1022421580158320678) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 114359276273686) (lf 3277113) (lf 3277113))) (node (node (lf 92370185240710) (lf 1135001672419295276) (lf 92370185240710) (lf 92370185240710)) (node (lf 62128917192781) (lf 1135009369001230394) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 8191048000041778364428) (lf 8389500973) (lf 8389500973)) (node (lf 3391851) (lf 6789149504627947126816) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 118757993938976) (lf 1335429)) (node (lf 11879653541) (lf 963864886311043116) (lf 11879653541) (lf 11879653541)) (node (lf 1761491) (lf 1144037459110920268) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 7674674273965792755724) (lf 1974385) (lf 1974385))) (node (node (lf 5167489035) (lf 1035926877187244037) (lf 8191291214212866113584) (lf 5167489035)) (node (lf 132503030833297) (lf 981902372551442478) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601495359512) (lf 9371981940512506298464) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798647) (lf 8191075022739054264334) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 139646433067015) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 9298140896832749518900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321433) (lf 1022418280415428628) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 990896381558767636) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844508694) (lf 131950321795184) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14027399367) (lf 1144040757645852726) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487591464) (lf 15235481688) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391821) (lf 6493974574551758274586) (lf 3391821) (lf 3391821)))) (node (node (node (lf 565253) (lf 3506559) (lf 8191291205416773091360) (lf 565253)) (node (lf 11611234443) (lf 1026915281094344748) (lf 11611234443) (lf 11611234443)) (node (lf 14832836757) (lf 8412697199984778100822) (lf 14832836757) (lf 14832836757)) (node (lf 16174948529) (lf 990910674673270796) (lf 16174948529) (lf 16174948529))) (node (node (lf 1140973581) (lf 119855693643830) (lf 14765506622) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 123153356161070) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610379350171) (lf 1080990362460094566) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007707) (lf 122055320911886) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 1008926172224684122) (lf 12416393365) (lf 12416393365)) (node (lf 17047216314) (lf 1135006070466347060) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1130507970409906202) (lf 843875) (lf 843875)) (node (lf 3359007) (lf 8191048005539336503318) (lf 3359007) (lf 3359007))) (node (node (lf 12013838499) (lf 1144052852743716988) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 8043744288718243676218) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1022439175700070488) (lf 811083) (lf 811083)) (node (lf 3342681) (lf 7010555466210603302938) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598033) (lf 1080958477495304236) (lf 104464611000356) (lf 598033)) (node (lf 97318390243469) (lf 98964099989550) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 9298194958719975735382) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 82472901722126) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 127558247841886) (lf 14026940557)) (node (lf 34638441930791) (lf 139646433427502) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701915) (lf 1022408384273760268) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 1044956069359321102) (lf 2089087) (lf 2089087))) (node (node (lf 119859250946186) (lf 1080987063388209159) (lf 119859250946186) (lf 119859250946186)) (node (lf 1613893) (lf 126450682921014) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 138003474546720) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359023) (lf 7010510428015306260502) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113556504708) (lf 810742498980167724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966939791) (lf 9298167921729048674362) (lf 14966939791) (lf 14966939791)) (node (lf 2056363) (lf 8191020978444014092300) (lf 2056363) (lf 2056363)) (node (lf 3391845) (lf 8560145018799807512602) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384601) (lf 126452763508782) (lf 7969876236634862157862) (lf 1384601)) (node (lf 34637770711055) (lf 1008908577555300398) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653068487) (lf 1035947769116541018) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 7305604285601620901902) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 126452763508812) (lf 8560289168072744091736) (lf 14161240211)) (node (lf 66524279119897) (lf 963869282075770932) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587351) (lf 1022413881966198798) (lf 17114587351) (lf 17114587351)) (node (lf 2089201) (lf 990879888884105236) (lf 2089201) (lf 2089201))) (node (node (lf 4228128791) (lf 125353252028516) (lf 4228128791) (lf 4228128791)) (node (lf 15503777987) (lf 119854821228598) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 15235153968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 127553416003606) (lf 3440955) (lf 3440955))) (node (node (lf 126455045701766) (lf 8412553061706957799468) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192721) (lf 1008923970718318668) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 7010483400919983849484) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 8191102054232423186464) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 7231979448788838760480) (lf 1335431)) (node (lf 15637815465) (lf 8412697176895033917484) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 1144039658134208588) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 14765096972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 98964099989509) (lf 104465953177656) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 117655797940270) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 1135030259722158176) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 91268994875406) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 1026938371710943318) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1008905280631341108) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1022435872601735188) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 999920073488187412) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1144046255204073477) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 138546787582006) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461608) (lf 15571116136) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3539277) (lf 7231844337501482516506) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1613957) (lf 119855693643783) (lf 999920074293493792) (lf 1613957)) (node (lf 1417261) (lf 1035922480349102124) (lf 1417261) (lf 1417261)) (node (lf 16443482309) (lf 9371927891819419615318) (lf 16443482309) (lf 16443482309)) (node (lf 958547) (lf 5682263785514463297550) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 123154362794038) (lf 14765555780) (lf 2214731789)) (node (lf 101716973740181) (lf 1080989262411497518) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245001371) (lf 1144040757646000230) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 990896381156114446) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 1080983766262743130) (lf 14564139161) (lf 14564139161)) (node (lf 1564849) (lf 981886979388424246) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 138003474497562) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 6789122477532624715798) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 837764092583591980) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 963872582892437562) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125)) (node (lf 3473755) (lf 104463939911706) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972404782) (lf 127554355527716) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 5100716078) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215052822) (lf 1135024762164019286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 7674521152677973508110) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 1135009369605242938) (lf 8560181070686570725444) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 981883680853508148) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620447) (lf 1022425976460066828) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 6789077440436839301140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214813709) (lf 123153356161031) (lf 2214813709) (lf 2214813709)) (node (lf 97926681079912863791333380) (lf 139646433067062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1022418281489170468) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 7674638250666331865110) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 94563100704812) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978771065159878) (lf 9371972912422530613306) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194661) (lf 82472767504396) (lf 7584194661) (lf 7584194661)) (node (lf 3539301) (lf 999920073890840602) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1006739467) (lf 138547391594542) (lf 7231952435987167510576) (lf 1006739467)) (node (lf 1450033) (lf 102262634922030) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 8191048001141289992206) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 131948912148487) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 1035926877187440692) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018337) (lf 1022431474152505358) (lf 53332690018337) (lf 53332690018337)) (node (lf 1974497) (lf 91269397528596) (lf 1974497) (lf 1974497))) (node (node (lf 6375858209) (lf 1144039658738401380) (lf 6375858209) (lf 6375858209)) (node (lf 1646665) (lf 1035951066443415606) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15235219512) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 3825541159) (lf 981879282807177260) (lf 3825541159) (lf 3825541159)) (node (lf 15101206729) (lf 117655797940300) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 7674638256163890004000) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 7969822190140798730272) (lf 548869)) (node (lf 3825606697) (lf 94566053675052) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898621072) (lf 1080983764853276748) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449927727) (lf 7010510422517748121612) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 837768495663366196) (lf 108863462883376) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 123151745384494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 87970459942926) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 9060679756) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 963869284357554228) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457250336) (lf 1044959917650018318) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260675) (lf 104463537258516) (lf 3260675) (lf 3260675))) (node (node (lf 6375563279) (lf 126451891093511) (lf 6375563279) (lf 6375563279)) (node (lf 5436416069) (lf 1035953265466703926) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 1044959920468590648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 990910675344359446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3506557) (lf 8191210140623480274976) (lf 1597587)) (node (lf 3154468899) (lf 8412724198492798189612) (lf 3154468899) (lf 3154468899)) (node (lf 14832836819) (lf 131949449314380) (lf 14832836819) (lf 14832836819)) (node (lf 16175194289) (lf 8191210129628363997196) (lf 16175194289) (lf 16175194289))) (node (node (lf 94567664820356) (lf 1144013270325116980) (lf 990910677626060856) (lf 94567664820356)) (node (lf 12148170915) (lf 1080983764853276718) (lf 12148170915) (lf 12148170915)) (node (lf 12765696389844703002698) (lf 9298194966416557129828) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496543863466164312) (lf 8191147080333092323342) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 1080981567373705302) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 1026919679140855860) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304993) (lf 15234940950) (lf 15101304993) (lf 15101304993)) (node (lf 3162391) (lf 84672461881366) (lf 3162391) (lf 3162391))) (node (node (lf 6509830161) (lf 138547391594616) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1008908577555447866) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1044959921273897028) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 8191075029336124031002) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 94561624227847) (lf 7674638258362913259556) (lf 581639)) (node (lf 90673421184014633310388236) (lf 1144008871808794668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990910679371776148) (lf 9371954913417183887446) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 811091) (lf 990873291411587086) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 126452763508790) (lf 14765654096) (lf 5436219409)) (node (lf 828761849185206420) (lf 126451891093550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 1144052852273938552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 208915598884980) (lf 8560181040999756775438) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 6107389979) (lf 1026943867054456839) (lf 6107389979) (lf 6107389979)) (node (lf 104465954111648) (lf 102262634922038) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076771388835266596) (lf 1022418281220735008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 7674566193072293806102) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 94566053429292) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531337228) (lf 981886981401952314) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958115) (lf 7674485122781442850828) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 122056126218266) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187973) (lf 8926101550) (lf 8560081975002093977638) (lf 1187973)) (node (lf 1062946280693858444) (lf 131948911968302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 1008926171352268890) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 5903651735997144842254) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 119855693643852) (lf 990910679236673616) (lf 10403094675)) (node (lf 1515577) (lf 1144013269854765108) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026390) (lf 1022439170599796748) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 17114718431) (lf 7010456383720266088468) (lf 17114718431) (lf 17114718431))) (node (node (lf 156132798840844) (lf 1144037459110920199) (lf 156132798840844) (lf 156132798840844)) (node (lf 1026930679425286276) (lf 117655797940278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 1022413883576811558) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 990893083158052886) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 1035922479140749356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770662473870) (lf 1080966173204283450) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315693645) (lf 7010456379322219577356) (lf 7315693645) (lf 7315693645)) (node (lf 3539303) (lf 7010501426313609642016) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 107762877497376) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 8412679162496524402732) (lf 11879653543) (lf 11879653543)) (node (lf 6107586627) (lf 1035951066443415628) (lf 6107586627) (lf 6107586627)) (node (lf 17114718439) (lf 990888684440387596) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 981883683739484212) (lf 122057602613296) (lf 13624369291)) (node (lf 11879686313) (lf 8053686318) (lf 11879686313) (lf 11879686313)) (node (lf 12691900407449987498056) (lf 8855473106447699329120) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523800679) (lf 7674566188674247294990) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 138547525812300) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 8486484157588052852788) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321437) (lf 1022407285298987028) (lf 15101321437) (lf 15101321437)) (node (lf 3383707) (lf 14765162516) (lf 3383707) (lf 3383707))) (node (node (lf 6375858199) (lf 1144040758115811430) (lf 6375858199) (lf 6375858199)) (node (lf 7047094345) (lf 1144039658134208566) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 13959454800) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 1044956069896192022) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106501) (lf 3408255) (lf 990900780410650656) (lf 106501)) (node (lf 3959775243) (lf 9371954890327439704108) (lf 3959775243) (lf 3959775243)) (node (lf 14161584277) (lf 139646433427532) (lf 14161584277) (lf 14161584277)) (node (lf 16175145169) (lf 7969930265536739541004) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448974183116652550) (lf 117653515976709) (lf 107764890763326) (lf 9961448974183116652550)) (node (lf 1482805) (lf 1026943867054456878) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 9372026978707803340900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543862660726840) (lf 8191183109130111352846) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 9371981916323250487348) (lf 8523341879) (lf 8523341879)) (node (lf 15101206689) (lf 1044959918186889238) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 7674539171474529533974) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 139646433427463) (lf 2886000675) (lf 2886000675)) (node (lf 1663171) (lf 102262635069498) (lf 1663171) (lf 1663171)) (node (lf 1007727) (lf 1022435876628267088) (lf 1007727) (lf 1007727)) (node (lf 3227993) (lf 91269800181786) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 1008900883591462956) (lf 7231952429390097743908) (lf 1630343)) (node (lf 97318390292645) (lf 98961147199534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269854576788) (lf 9371972927815693402198) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023669) (lf 6124994650483552600078) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 139646903238710) (lf 122060286967896) (lf 14026940559)) (node (lf 1098977826827436180) (lf 1135039055815114798) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138553499295962) (lf 1022401787203895308) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980549853) (lf 8191327224318187470862) (lf 16980549853) (lf 16980549853))) (node (node (lf 102264984453258) (lf 1035951068658057312) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 119852807847990) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1022431475360464928) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 8560009908611962896406) (lf 3440941) (lf 3440941))) (node (node (lf 6641602578041397330052) (lf 810742496027377708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027382927) (lf 8486511182484352008250) (lf 14027382927) (lf 14027382927)) (node (lf 1859787) (lf 81373255860236) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 7969849208440028119066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 123154362794030) (lf 104464745218086) (lf 1253521)) (node (lf 26941189316623) (lf 102259682132014) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 1026940569861783642) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 84671925010446) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 123154362794060) (lf 1044956073788506192) (lf 12013723795)) (node (lf 66524279136297) (lf 8855274923874838855732) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070935) (lf 1022405085873045518) (lf 14967070935) (lf 14967070935)) (node (lf 17114833137) (lf 87970862596116) (lf 17114833137) (lf 17114833137))) (node (node (lf 4228128795) (lf 1035953267681312868) (lf 4228128795) (lf 4228128795)) (node (lf 12027736550504451858438) (lf 1026940568519524406) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 118757322850326) (lf 3309881) (lf 3309881))) (node (node (lf 1035920284480454790) (lf 1144008871808253996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750395921) (lf 1144016568390189114) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315497005) (lf 8559982881516640485388) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 91270202834976) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 14765260832) (lf 1597573)) (node (lf 12416524453) (lf 9298122878036193493036) (lf 12416524453) (lf 12416524453)) (node (lf 1794259) (lf 1035953265466703948) (lf 1794259) (lf 1794259)) (node (lf 62129856913457) (lf 104463000387596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3020038157) (lf 1035926879268028468) (lf 8560226095687728234544) (lf 3020038157)) (node (lf 16174686377) (lf 1008923970718318638) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 1080987063925211232) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 8560009904213916385294) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 139647037456460) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998013082) (lf 9371927873127721943092) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179297) (lf 15234924564) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260681) (lf 8191210134026410508308) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613844508686) (lf 131950456012912) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14564270279) (lf 131949449314358) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 1859804) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440973) (lf 6789122479731647971354) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155205) (lf 3539327) (lf 8560226086891635212320) (lf 1155205)) (node (lf 12550758563) (lf 9298185928430976794668) (lf 12550758563) (lf 12550758563)) (node (lf 16443449541) (lf 8855419057754612645974) (lf 16443449541) (lf 16443449541)) (node (lf 8892402629997261095088) (lf 999920072951316492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731791) (lf 123151745204229) (lf 122058542137406) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1135030259721961518) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439131) (lf 9298240003512342544486) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007675) (lf 127552879132686) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 1008926172358901850) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 1144013269855305780) (lf 12819308721) (lf 12819308721)) (node (lf 1876195) (lf 1022431474957811738) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 8559982887014198624278) (lf 3408159) (lf 3408159))) (node (node (lf 11476983971) (lf 1144052852273938439) (lf 11476983971) (lf 11476983971)) (node (lf 14698504331) (lf 8265105217603160948794) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051)) (node (lf 3359067) (lf 8191147086930162090010) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335897) (lf 94566926450732) (lf 114360215797796) (lf 335897)) (node (lf 130304007577765) (lf 1135006070465789998) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 1080981566367072342) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7010438366023221690382) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 8191327250706466537534) (lf 11879587985)) (node (lf 34638441930775) (lf 1144052852273938478) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510338139) (lf 1022413881831981068) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902529118) (lf 8560289127390813863950) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981886983751221386) (lf 1080987064931844192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505150531) (lf 131948912148534) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 1022439171941974048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 7305658333195195957270) (lf 3440943) (lf 3440943))) (node (node (lf 8412526040113757855876) (lf 9297969755648862617644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966907023) (lf 9371954898024021098554) (lf 14966907023) (lf 14966907023)) (node (lf 1663147) (lf 5903633720499123699724) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 8191237158922709663770) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646745) (lf 131950321729582) (lf 8560226090190170095654) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1026922976333217838) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976533143) (lf 9298194960918998990938) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 7674539167076483022862) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 126452897726540) (lf 1044957174105440350) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 981883680853688372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144037465621479638) (lf 1022418280012775438) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089185) (lf 8191075026037589147668) (lf 2089185) (lf 2089185))) (node (node (lf 6375612439) (lf 125352379449351) (lf 6375612439) (lf 6375612439)) (node (lf 127008023044291) (lf 1135026961187029046) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 16845766704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 7674701301061115166742) (lf 3473723) (lf 3473723))) (node (node (lf 1384489) (lf 837764096744439852) (lf 1384489) (lf 1384489)) (node (lf 12396644407632368042000) (lf 1026938369496236108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484325) (lf 7674566187574735667212) (lf 16980484325) (lf 16980484325)) (node (lf 3375473) (lf 6789194540624220913696) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 7305766425083811184672) (lf 1204363)) (node (lf 15637881001) (lf 8486484153190006341676) (lf 15637881001) (lf 15637881001)) (node (lf 14430134467) (lf 1080990361923141708) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 122055186694156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95117487743115) (lf 98964972961844) (lf 114361557975096) (lf 95117487743115)) (node (lf 3691421747) (lf 1135024762163740718) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 1144037459111116896) (lf 14564384921) (lf 14564384921)) (node (lf 139654554501334) (lf 7010510423617259749390) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 2214797333) (lf 2214797333)) (node (lf 34638576148527) (lf 9298167918430513791028) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305049) (lf 124809334915092) (lf 15101305049) (lf 15101305049)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303))) (node (node (lf 794657) (lf 1144046255673950320) (lf 794657) (lf 794657)) (node (lf 15638012101) (lf 139646433427510) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 138003474792510) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244369) (lf 7305631313796454940698) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 94566925844524) (lf 1044956070567280672) (lf 1105927)) (node (lf 24741897609229) (lf 9371981911925203976236) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672917) (lf 8412724221582542372950) (lf 14832672917) (lf 14832672917)) (node (lf 958515) (lf 5903624714399380570126) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 125351036895237) (lf 127556503011396) (lf 3288473613)) (node (lf 99517816152213) (lf 125352379449390) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 9372081023002843512934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 8191210130727875624974) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1080983766396960858) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1008908577555300406) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 1044959918455324698) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 87970996813846) (lf 3260709) (lf 3260709))) (node (node (lf 88253503491431971867082756) (lf 94563100639276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 9371909862027747311674) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941731) (lf 6124958620587021942796) (lf 1941731) (lf 1941731)) (node (lf 3490139) (lf 107762474844186) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187975) (lf 8925921326) (lf 990906278237306916) (lf 1187975)) (node (lf 1062946280693907620) (lf 117653515976750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038389123694614) (lf 1144031961552978006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 7969669057857863204878) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1144016568860000314) (lf 7969930296323065118788) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1008905279020384308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451415) (lf 1022431474018287628) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 82473304375316) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812111373) (lf 123154362990688) (lf 1812111373) (lf 1812111373)) (node (lf 11953940559313576148996) (lf 981902372551442486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 15235055652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 8191147084731138834454) (lf 3424565) (lf 3424565))) (node (node (lf 56628003282983) (lf 963864884029079596) (lf 56628003282983) (lf 56628003282983)) (node (lf 999913480043151502) (lf 8855473085556978401338) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389533805) (lf 7010438364923710062604) (lf 8389533805) (lf 8389533805)) (node (lf 3359079) (lf 8560289133987883630618) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9597722763) (lf 139646432821253) (lf 990893084902883376) (lf 9597722763)) (node (lf 62125695688749) (lf 1135009369000722478) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 9372026973210245202010) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 6051252710184853962766) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 131950455947340) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 1080962874132234292) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332689952801) (lf 1022435872199081998) (lf 53332689952801) (lf 53332689952801)) (node (lf 139654890127584) (lf 7010510426915794632724) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 1812127759) (lf 1080990361923141637) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 1080987063388209206) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 8560145016600784257046) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1008900880974053420) (lf 7046766631) (lf 7046766631)) (node (lf 16174948553) (lf 1135024762163740748) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047)) (node (lf 3482023) (lf 990888685782564896) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548875) (lf 3506547) (lf 990893083829141536) (lf 548875)) (node (lf 7046832169) (lf 1144008871808434220) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 119854821228620) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 990883186882166796) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 98964972601396) (lf 114361021104176) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 125351037075502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 7010483402019495477262) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 138546787221509) (lf 5838921751) (lf 5838921751)) (node (lf 11585104749883086422042) (lf 9298122882434240004148) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738332016672) (lf 1022399588717477908) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443))) (node (node (lf 6375858203) (lf 1135033558256893957) (lf 6375858203) (lf 6375858203)) (node (lf 5973286981) (lf 1080989262411497526) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 15235268670) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 8191327228716233981974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3539325) (lf 8560145022098342395936) (lf 1597603)) (node (lf 3959808043) (lf 8486511174787770613804) (lf 3959808043) (lf 3959808043)) (node (lf 14564352149) (lf 1135039055815114828) (lf 14564352149) (lf 14564352149)) (node (lf 16175177961) (lf 7969876222341210996748) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 102263507337270) (lf 8191327247407931654200) (lf 1171471)) (node (lf 12148170899) (lf 119854821228590) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844703002650) (lf 9371981942711529554020) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543863466164280) (lf 101164599672846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 117656670634070) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 9371972909123995729972) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 1022425977131155478) (lf 15101272273) (lf 15101272273)) (node (lf 3211543) (lf 7010456384819777716246) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 138546787581959) (lf 15100813457) (lf 15100813457)) (node (lf 6107537483) (lf 1026922976333365306) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 1022435875957178438) (lf 893003) (lf 893003)) (node (lf 3490135) (lf 8560009910810986151962) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1171591) (lf 837764097616855084) (lf 990888686051000356) (lf 1171591)) (node (lf 11068532859376786292748) (lf 9372080991117006307372) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098999269854691476) (lf 8486529212276024311894) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 811059) (lf 8191020979543525720078) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 131950321729590) (lf 122059750096976) (lf 9731956877)) (node (lf 1098979476296319140) (lf 1135033558256893998) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 1022395190134030348) (lf 15101305051) (lf 15101305051)) (node (lf 208915598884972) (lf 990906276760911886) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 6107389979) (lf 1026943869403299936) (lf 6107389979) (lf 6107389979)) (node (lf 4765294659) (lf 1135009369000722486) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 15235022880) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 1135001672419229740) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027415751) (lf 9298140900131284402234) (lf 14027415751) (lf 14027415751)) (node (lf 2056431) (lf 990869992742436876) (lf 2056431) (lf 2056431)) (node (lf 3408225) (lf 127553684439066) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253509) (lf 117656670355502) (lf 101166210285606) (lf 1253509)) (node (lf 26941189349415) (lf 8053506094) (lf 26941189349415) (lf 26941189349415)) (node (lf 122610110881943) (lf 9371954915616207143002) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 6125012664882062114830) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 119852807847943) (lf 8191327260602071187536) (lf 12013707411)) (node (lf 31339772813353) (lf 837768491838160948) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025195735) (lf 1044959917515800588) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114718399) (lf 990876590349172756) (lf 17114718399) (lf 17114718399))) (node (node (lf 156132396138508) (lf 1144037459715145824) (lf 156132396138508) (lf 156132396138508)) (node (lf 1630279) (lf 1135024762163740726) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 1022418281623388198) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473719) (lf 8191183113528157863958) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553286) (lf 1080958476085542956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7674539165976971395084) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 990882088712699936) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 108862389141536) (lf 1138821)) (node (lf 12416524455) (lf 8486466138791496826924) (lf 12416524455) (lf 12416524455)) (node (lf 6107586579) (lf 1080987063388209228) (lf 6107586579) (lf 6107586579)) (node (lf 1958119) (lf 101164465455116) (lf 1958119) (lf 1958119))) (node (node (lf 7453250302387237781643) (lf 1008905281503756340) (lf 127555160834096) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 138546787221550) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 1035951067651424352) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 7969714093854136991758) (lf 8523800663) (lf 8523800663))) (node (node (lf 117657945956486) (lf 139646433067013) (lf 117657945956486) (lf 117657945956486)) (node (lf 105015911211163) (lf 8855419039062914973748) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 1022408384810631188) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178761) (lf 122055723565076) (lf 3178761) (lf 3178761))) (node (node (lf 6375858191) (lf 1144040757645852679) (lf 6375858191) (lf 6375858191)) (node (lf 7047159881) (lf 1080990361923141686) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 15235416144) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 8560289131788860375062) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 3441023) (lf 8560181050895361425440) (lf 172037)) (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 14832836805) (lf 1144052852273938508) (lf 14832836805) (lf 14832836805)) (node (lf 16175145137) (lf 990906276626694156) (lf 16175145137) (lf 16175145137))) (node (node (lf 79174434898054) (lf 117656670355510) (lf 114361960628286) (lf 79174434898054)) (node (lf 31339638464533) (lf 1035951066443415598) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 1135032458745413732) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 104463134605326) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 1144031961552699397) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 1080962874669400116) (lf 8523341871) (lf 8523341871)) (node (lf 8302034753247350751392) (lf 1022418280818081818) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490077) (lf 7969687076654419230742) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 139647037456504) (lf 11208532131) (lf 11208532131)) (node (lf 1794251) (lf 1135009369000869946) (lf 1794251) (lf 1794251)) (node (lf 909387) (lf 1022439175163199568) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 7010510430214329516058) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204817) (lf 1026915281966759980) (lf 990893084097576996) (lf 204817)) (node (lf 97318390292621) (lf 981883680853491758) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 8855473100950141190230) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 6493929531958414721038) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 139647037456438) (lf 14899970142) (lf 10805715085)) (node (lf 1098979476296204436) (lf 1144046255204073518) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 1022405085738827788) (lf 1826911) (lf 1826911)) (node (lf 16980484317) (lf 8560262105793049591822) (lf 16980484317) (lf 16980484317))) (node (node (lf 119857170497674) (lf 1080987063388209157) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161600707) (lf 123151745384502) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1022435873407041568) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 90170020102166) (lf 3457325) (lf 3457325))) (node (node (lf 8412490009117514285188) (lf 8043591158634331406380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845521) (lf 8855446063959214129210) (lf 16040845521) (lf 16040845521)) (node (lf 1859755) (lf 7010429357724455305228) (lf 1859755) (lf 1859755)) (node (lf 3539297) (lf 990896381961420826) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1384593) (lf 125353251864622) (lf 114360350015526) (lf 1384593)) (node (lf 34637904994319) (lf 963872580610506798) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609976631495) (lf 9371972930014716657754) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 7010456380421731205134) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 125353251864652) (lf 999920078051590232) (lf 14161207443)) (node (lf 66524279136281) (lf 837768494790950964) (lf 66524279136281) (lf 66524279136281)) (node (lf 140202699612375) (lf 1022407284896333838) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833121) (lf 7010483405318030360596) (lf 17114833121) (lf 17114833121))) (node (node (lf 6375612443) (lf 1080989263820882020) (lf 6375612443) (lf 6375612443)) (node (lf 14430052551) (lf 1035947767908483126) (lf 14430052551) (lf 14430052551)) (node (lf 135805189808295) (lf 1044959919260631078) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 14765178902) (lf 3359035) (lf 3359035))) (node (node (lf 1035920284480454790) (lf 837764093791649836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418129) (lf 9372080998813587701818) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 6493974566855176880140) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 7010510433512864399392) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 122056528871456) (lf 1138823)) (node (lf 15637749925) (lf 9371909854331165917228) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 1080989262411497548) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167521805) (lf 1080962874132037637) (lf 990910677089189936) (lf 5167521805)) (node (lf 16174686353) (lf 1035945568885194798) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987383320) (lf 9298240000213807661152) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 90169483231246) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 981902375437156438) (lf 2214797335) (lf 2214797335)) (node (lf 1126002723126591642) (lf 8486511179185817124916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321425) (lf 1022425976996937748) (lf 15101321425) (lf 15101321425)) (node (lf 3293449) (lf 990906277163565076) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613844475918) (lf 1135039056419192944) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 15638012103) (lf 1135039055815114806) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 2056412) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457357) (lf 87971265249306) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 8925855751) (lf 990910676015448096) (lf 1220741)) (node (lf 12550758539) (lf 9371972904725949218860) (lf 12550758539) (lf 12550758539)) (node (lf 14564237461) (lf 981902374564741206) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 1044956069225103372) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 123154228576310) (lf 127556100358206) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 1144037459110920238) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733373595) (lf 9372026979807314968678) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072827) (lf 7674701296663068655630) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 1026940570734198874) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 9372080995515052818484) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 1022435873004388378) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 6125039690877872898070) (lf 3490079) (lf 3490079))) (node (node (lf 12013854883) (lf 810742494416715820) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8486466146488078221370) (lf 44535388921925) (lf 44535388921925)) (node (lf 614443) (lf 1044959923018727518) (lf 614443) (lf 614443)) (node (lf 3391835) (lf 101165404979226) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598041) (lf 1135001673023848492) (lf 14765293604) (lf 598041)) (node (lf 130304007577741) (lf 1144013269854748718) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 9298239994716249522262) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7231799294908138962958) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 1080966174076698682) (lf 8560262132181328658494) (lf 14027071633)) (node (lf 31339772698647) (lf 837768490630168628) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 1022418279878557708) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529086) (lf 5682272796012252938260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 123153356161029) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505183301) (lf 8053686326) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1044959918857977888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 96767089967126) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 16040648847) (lf 8855464078357723643962) (lf 16040648847) (lf 16040648847)) (node (lf 9224444023323630321834) (lf 6493929530858903093260) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 8191291202118238208026) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646761) (lf 131950455947310) (lf 8560289140584953397286) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1035930175722176558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068439) (lf 9371981937213971415130) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 7969687072256372719630) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 131948912148485) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 1008905279020564532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 15234875406) (lf 1843297) (lf 1843297)) (node (lf 2072817) (lf 6789140490831622602772) (lf 2072817) (lf 2072817))) (node (node (lf 4228128783) (lf 1135032459349426276) (lf 4228128783) (lf 4228128783)) (node (lf 15503909063) (lf 1144034160575987766) (lf 15503909063) (lf 15503909063)) (node (lf 9076843046387410583718) (lf 1022431476434206768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 7969849206241004863510) (lf 3506491) (lf 3506491))) (node (node (lf 2751782949) (lf 9371783753541599313964) (lf 2751782949) (lf 2751782949)) (node (lf 12396716465226405969936) (lf 1035945568885194828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 990879888347234316) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 96767761055776) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 7674701306558673305632) (lf 1335435)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 126451891093580) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 127552744914956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 774698310208405636) (lf 98964099989511) (lf 14765457464) (lf 774698310208405636)) (node (lf 3959857203) (lf 1144031961552699438) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905540248) (lf 9372081019704308629600) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528306077785) (lf 96766553096206) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3825410069) (lf 1035945568885194757) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 9371954894725486215220) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961569) (lf 1044959918052671508) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 6125012669280108625942) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 1144046255204073479) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 1144052852273938486) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 999903577525436478) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260753) (lf 7674566195271317061658) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122887) (lf 810742499852582956) (lf 8560289137286418513952) (lf 122887)) (node (lf 26941055082509) (lf 1080958476622889004) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482261) (lf 8486511197877514797142) (lf 16443482261) (lf 16443482261)) (node (lf 974947) (lf 6124985643284297842702) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 125353251864630) (lf 14765572166) (lf 5435957261)) (node (lf 101716973625493) (lf 1135032458745249838) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1135039055815180400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560145012202737745934) (lf 2072701) (lf 2072701))) (node (node (lf 483355) (lf 119855693889626) (lf 483355) (lf 483355)) (node (lf 1515697) (lf 1026922976333217846) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 1022407286104293408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 7010483406417541988374) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 963864884029014060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12248998395249496195084) (lf 8265123232001670463546) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056429) (lf 6493893502061884063756) (lf 2056429) (lf 2056429)) (node (lf 3539291) (lf 114359544709146) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253511) (lf 102258474074117) (lf 1044956070835716132) (lf 1253511)) (node (lf 8707655931444491223180) (lf 119852807667758) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110882003) (lf 9372081014206750490710) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 990874390923231246) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1144016568389681159) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1026919677798301748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087639) (lf 1022435872064864268) (lf 6376087639) (lf 6376087639)) (node (lf 17114783983) (lf 7010438369321756573716) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214764557) (lf 1135030259721961477) (lf 2214764557) (lf 2214764557)) (node (lf 11953940561512800755716) (lf 1008923970718318646) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 1022421580024102948) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 101165136543766) (lf 3473717) (lf 3473717))) (node (node (lf 30239724199971) (lf 981879282806997036) (lf 30239724199971) (lf 30239724199971)) (node (lf 1071971074081079438) (lf 1035930176930496570) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194637) (lf 8191029985643268849676) (lf 7584194637) (lf 7584194637)) (node (lf 3408231) (lf 6493992592248802672672) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10403029131) (lf 139646903238702) (lf 8560118009296671146032) (lf 10403029131)) (node (lf 62125695688745) (lf 1144016568389681198) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1135026961187274842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 8053686277) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 98964100186164) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 124809334865934) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 96766955749396) (lf 3162371) (lf 3162371))) (node (node (lf 4228079639) (lf 1080990363332509798) (lf 4228079639) (lf 4228079639)) (node (lf 5436416071) (lf 123153356161078) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 7674728322658879438870) (lf 3178821) (lf 3178821))) (node (node (lf 3288670245) (lf 1026915279751970860) (lf 3288670245) (lf 3288670245)) (node (lf 16174948497) (lf 1144031961552699468) (lf 16174948497) (lf 16174948497)) (node (lf 8523751535) (lf 990882087370522636) (lf 8523751535) (lf 8523751535)) (node (lf 3506545) (lf 8191147090228696973344) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 8191183119025716002848) (lf 548883)) (node (lf 7046897705) (lf 8043744281021662281772) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 1144034160575987788) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 96766418878476) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 98965106819124) (lf 118759067680816) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 126450682921006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 1026943868396666976) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 7231844330904412749838) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 138547391594572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 9371909858729212428340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401054597152) (lf 1022401787740766228) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 114359142055956) (lf 3416479) (lf 3416479))) (node (node (lf 4228046863) (lf 1135033558861054054) (lf 4228046863) (lf 4228046863)) (node (lf 7047028805) (lf 125352379449398) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 15235317828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211591) (lf 8560262110191096102934) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 990899680899006496) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 8855446056262632734764) (lf 3154468875) (lf 3154468875)) (node (lf 14832787653) (lf 1144046255204073548) (lf 14832787653) (lf 14832787653)) (node (lf 16175177937) (lf 8560172032700990390284) (lf 16175177937) (lf 16175177937))) (node (node (lf 3154255887) (lf 5100716037) (lf 999920075904106552) (lf 3154255887)) (node (lf 12550824099) (lf 1135026961187029038) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844702937114) (lf 1080989262948466788) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872496543863466033208) (lf 7010591488410552565774) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 117656804851798) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 8855473082258443518004) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 1022435872735952918) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 7231817313704694988822) (lf 3277079) (lf 3277079))) (node (node (lf 123156108083344) (lf 139646433427461) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107521091) (lf 1035930175722324026) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 1022439174492110918) (lf 892971) (lf 892971)) (node (lf 3178841) (lf 6789140494130157486106) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 94566926090284) (lf 8560081973902582349860) (lf 1237127)) (node (lf 11068532857727317475340) (lf 98959670804526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070428668052) (lf 8855464093750886432854) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 679987) (lf 5682272792713718054926) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 8926462006) (lf 127557308317776) (lf 10805715087)) (node (lf 1098979476296319124) (lf 1144040757645852718) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 1022398488668962828) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 8560226076996030562318) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120409073868947) (lf 1035951066443415557) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570601027) (lf 1144016568389681206) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 1022424878290599968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 990879889018322966) (lf 3375405) (lf 3375405))) (node (node (lf 99517413531813) (lf 1144008871808188460) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966989003) (lf 9371927876426256826426) (lf 14966989003) (lf 14966989003)) (node (lf 1958091) (lf 8190993956846249820172) (lf 1958091) (lf 1958091)) (node (lf 3440993) (lf 7231979445490303877146) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384581) (lf 119855693643822) (lf 7010591501604692099110) (lf 1384581)) (node (lf 34637904994347) (lf 138546787041326) (lf 34637904994347) (lf 34637904994347)) (node (lf 135804250415303) (lf 8486529214475047567450) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 6493947546356924235790) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 119855827861580) (lf 8560262142076933308496) (lf 14161191059)) (node (lf 31339772813337) (lf 8043618184630142189620) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321435) (lf 1022398488803180558) (lf 15101321435) (lf 15101321435)) (node (lf 17114587327) (lf 8191048004439824875540) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214813719) (lf 1035953265466703877) (lf 2214813719) (lf 2214813719)) (node (lf 12027664485213765386246) (lf 1144031961552699446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288199) (lf 15235072038) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522871) (lf 104463671476246) (lf 3522871) (lf 3522871))) (node (node (lf 127004935774371) (lf 94566053494828) (lf 127004935774371) (lf 127004935774371)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 990876589812301836) (lf 8389501005) (lf 8389501005)) (node (lf 3359083) (lf 6494001599448057430048) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 114359947362336) (lf 1204357)) (node (lf 15637749927) (lf 8855401020266358947884) (lf 15637749927) (lf 15637749927)) (node (lf 12470404365078690807826) (lf 123153356161100) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2089199) (lf 7231952416195958210572) (lf 2089199) (lf 2089199))) (node (node (lf 1155085) (lf 1026919680013271092) (lf 990906279042613296) (lf 1155085)) (node (lf 16174686381) (lf 139646433067054) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987498008) (lf 9298194964217533874272) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8523800631) (lf 990879888481452046) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657878806662) (lf 139646903238732) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126004372998078634) (lf 981883682867068980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 1022413882368851988) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211529) (lf 127553281785876) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850932691550222) (lf 1144040758250029158) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13490512069) (lf 126451891093558) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 13959651408) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 6125039693076896153626) (lf 3375437) (lf 3375437)))) (node (node (node (lf 303109) (lf 3473791) (lf 990906277968871456) (lf 303109)) (node (lf 12550774955) (lf 8855464070661142249516) (lf 12550774955) (lf 12550774955)) (node (lf 16443482329) (lf 8265123247394833252438) (lf 16443482329) (lf 16443482329)) (node (lf 132506789224625) (lf 8191291194421656813580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 119852807667717) (lf 118760007204926) (lf 1187857)) (node (lf 11363716797751741530148) (lf 1080987063388209198) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610379350219) (lf 1144039658134372452) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040507) (lf 14765113358) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 1144031961552699399) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 15234973722) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 990876590483390486) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 1144052852273938437) (lf 11476967587) (lf 11476967587)) (node (lf 1663115) (lf 1144016568389828666) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 1044959922079203408) (lf 909355) (lf 909355)) (node (lf 3293529) (lf 96767358402586) (lf 3293529) (lf 3293529)))) (node (node (node (lf 335889) (lf 1035922479140667397) (lf 8560118002699601379364) (lf 335889)) (node (lf 95119232770189) (lf 1008905279020367918) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 1035945570093285462) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 6789077437138304417806) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 102263507484730) (lf 15571058792) (lf 11879456909)) (node (lf 31339772796951) (lf 138546787581998) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332690034775) (lf 1022407284762116108) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703836) (lf 999920073085534222) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119859250946194) (lf 1080987064797626464) (lf 119859250946194) (lf 119859250946194)) (node (lf 8338874188302428700867) (lf 125351037075510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 124809335013408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 91269531746326) (lf 3522861) (lf 3522861))) (node (node (lf 8412526037914533249156) (lf 8264952087519248678956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966988943) (lf 1008908579166224442) (lf 14966988943) (lf 14966988943)) (node (lf 2056395) (lf 990873291277369356) (lf 2056395) (lf 2056395)) (node (lf 3375461) (lf 8191210137324945391642) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 126450682675205) (lf 14765309990) (lf 1646737)) (node (lf 34637770743847) (lf 981886979388424238) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609976631447) (lf 8855473103149164445786) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 7231817309306648477710) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 126450682920965) (lf 1044956074325377112) (lf 12013756563)) (node (lf 66524279119913) (lf 9371783757939645825076) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587355) (lf 1022408384407977998) (lf 17114587355) (lf 17114587355)) (node (lf 2089213) (lf 7969714097152671875092) (lf 2089213) (lf 2089213))) (node (node (lf 2214780943) (lf 125352379449349) (lf 2214780943) (lf 2214780943)) (node (lf 14430036163) (lf 1080983764853276726) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394310) (lf 11811971120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 122055857782806) (lf 3391803) (lf 3391803))) (node (node (lf 126455112851590) (lf 8264979109117012951084) (lf 126455112851590) (lf 126455112851590)) (node (lf 62128917192777) (lf 981902372551442508) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980517101) (lf 87970325725196) (lf 16980517101) (lf 16980517101)) (node (lf 3539307) (lf 990883188224344096) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 127554087092256) (lf 1204359)) (node (lf 12416589993) (lf 8265123224305089069100) (lf 12416589993) (lf 12416589993)) (node (lf 1728659) (lf 125352379449420) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 118756651761676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167751181) (lf 1080962875541815348) (lf 8191327243009885143088) (lf 5167751181)) (node (lf 1080961228892078224) (lf 1080981565829988398) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272279) (lf 9372026976508780085344) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 7305649321597894688782) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 8855446060660679245876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321377) (lf 1022431474555158548) (lf 15101321377) (lf 15101321377)) (node (lf 3326217) (lf 8191291198819703324692) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613441822734) (lf 1135039056553410672) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399365) (lf 1144046255204073526) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461640) (lf 15235530846) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490125) (lf 7010483408616565243930) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1351813) (lf 9060139013) (lf 8191327234213792120864) (lf 1351813)) (node (lf 837764100167843978) (lf 8855473077860397006892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16443449493) (lf 9298140915524447191126) (lf 16443449493) (lf 16443449493)) (node (lf 958563) (lf 5534689832924518449166) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 123151745204231) (lf 114362363281476) (lf 5435957263)) (node (lf 101716973740197) (lf 1035953265466703918) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 1135033558257041510) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 7969849201842958352398) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 1035947767908483077) (lf 14563942553) (lf 14563942553)) (node (lf 1564857) (lf 102259682132022) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 124809334964250) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 6493974572352735019030) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 94561624244268) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8855401027962940342330) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 5534662810227242549260) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440987) (lf 8191183115727181119514) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598057) (lf 1144008872278605868) (lf 122056797306916) (lf 598057)) (node (lf 130303739076749) (lf 102258474139694) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 9372026971011221946454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 7305586271203111387150) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 102263507845178) (lf 999920076306759742) (lf 14027202705)) (node (lf 34638307680279) (lf 98961147215924) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510338135) (lf 15234859020) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 5903633724897170210836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214813717) (lf 123154228772960) (lf 2214813717) (lf 2214813717)) (node (lf 11953832472922519257092) (lf 138546787221558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1022408385884373028) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7010555464011580047382) (lf 3244337) (lf 3244337))) (node (node (lf 30239321546787) (lf 837764092583657516) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845455) (lf 1026922977675739194) (lf 16040845455) (lf 16040845455)) (node (lf 1941613) (lf 6789077436038792790028) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 8191327230915257237530) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7379454317793767374980) (lf 8926461998) (lf 101166881374256) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1080966172666970158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 1080983765390327898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 990876589946519566) (lf 2072821) (lf 2072821))) (node (node (lf 3556974613) (lf 131950321729612) (lf 3556974613) (lf 3556974613)) (node (lf 12416622761) (lf 1026919677798481972) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 1022425976594284558) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072801) (lf 90169885884436) (lf 2072801) (lf 2072801))) (node (node (lf 6375612431) (lf 1144039658604183652) (lf 6375612431) (lf 6375612431)) (node (lf 8486466154191170060422) (lf 1026943867054456886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1044959919931719728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 990896381692985366) (lf 3522875) (lf 3522875))) (node (node (lf 3288670247) (lf 963864884029259820) (lf 3288670247) (lf 3288670247)) (node (lf 12396716473473078722576) (lf 1080981565829988428) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980484269) (lf 8191075021639542636556) (lf 16980484269) (lf 16980484269)) (node (lf 3441009) (lf 7010555469509138186272) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 7969849211738563002400) (lf 1597579)) (node (lf 3154485291) (lf 981879284820557868) (lf 3154485291) (lf 3154485291)) (node (lf 14698569923) (lf 1135033558256894028) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 7674701295563557027852) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174300680324) (lf 98965107179572) (lf 122058139484216) (lf 79174300680324)) (node (lf 3959873587) (lf 1008926169741606958) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 8855473108646722584676) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 7010555459613533536270) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 8486529193584326639668) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305041) (lf 1022408384944848918) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 6493947550754970746902) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 1144046255808168048) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 963872580610654266) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 1044959920871243838) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162451) (lf 7969714100451206758426) (lf 3162451) (lf 3162451)))) (node (node (node (lf 188423) (lf 94561624227845) (lf 6789194542823244169252) (lf 188423)) (node (lf 11068262641749675245580) (lf 9372026947921477763116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16443285653) (lf 8855446079352376918102) (lf 16443285653) (lf 16443285653)) (node (lf 974931) (lf 81373390077966) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 125351036895239) (lf 127556637229126) (lf 3288604689)) (node (lf 134702591025317) (lf 1144039658134208558) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 1144046255204139120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436586065756268) (lf 7305793436785970806798) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 745499) (lf 1144034160575987717) (lf 745499) (lf 745499)) (node (lf 1515681) (lf 1035930175722176566) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280644) (lf 1022408385615937568) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326245) (lf 7231844335302459260950) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044227608580) (lf 981879282806931500) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124497688531386380) (lf 8486484160886587736122) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941707) (lf 78074720927756) (lf 1941707) (lf 1941707)) (node (lf 3244383) (lf 118757591285786) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1384583) (lf 102263507337262) (lf 6789194543922755797030) (lf 1384583)) (node (lf 1062946280693907596) (lf 123151745204270) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 8191029986742780477454) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 117656670355532) (lf 8560262135479863541828) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 1080962874132054068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604059) (lf 124809334849548) (lf 8523604059) (lf 8523604059)) (node (lf 17114783967) (lf 5903651739295679725588) (lf 17114783967) (lf 17114783967))) (node (node (lf 1279039888104259596) (lf 1135030260460388448) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 15369543875) (lf 1026938369496236086) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 1022424878559035428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 7010591492808599076886) (lf 3522869) (lf 3522869))) (node (node (lf 56628540203047) (lf 1008900880973873196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978771065159822) (lf 9298194943326812946490) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194605) (lf 5903651734897633214476) (lf 7584194605) (lf 7584194605)) (node (lf 3424615) (lf 6789140497428692369440) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11476770955) (lf 139647037456430) (lf 104465416306736) (lf 11476770955)) (node (lf 62125695688721) (lf 117653516156974) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 1144034160576233562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 6493974567954688507918) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 8926462028) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 1144013269854945332) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315920) (lf 138003474399246) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 6375563287) (lf 126451891093509) (lf 6375563287) (lf 6375563287)) (node (lf 5973286983) (lf 1135030259721961526) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 990906277297782806) (lf 3195205) (lf 3195205))) (node (node (lf 3825541157) (lf 1035922479140929580) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353737) (lf 1008926169741606988) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 6494001588452941152268) (lf 7584210991) (lf 7584210991)) (node (lf 3539313) (lf 101165807632416) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p35162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6459883a302761ab48f28a510c0a1b6441587070f6a129c8f95205966247949028b3323521ab490387b30f6a1c2c383881910561b5c36c86350b461afa903c3a30276435c25384b5161d48162e985c70d761ba432c830ea40703a408752018bfa45428ffc6d10df547f633b8444a3f71bbc59851f985c609e41a151f794a2181435891e515c20ca436d882b0e0e1ed425183a515f947762f491dd0da5105e20a8417004d47d608283271ea3077c7a851f3875a2c3a8f2d1f31606479459984d708fd47ce8f28b330c1e47945998697099a47c635d832f0dd147be05283de88ff1bcc58c447988fe195c23c51ed8c0a1abc34783290da947ae30485d4a3d3203c41651e7875e0eac01351e589be1364587914d1631478e35786bf23564786357868b0c021b522afc5310abd477e29a860d06ea1a642bb51dda3561b128edc20f0412153a0f5c5350a7207aa8ecc70b0fce16da8ebc0971c451eee38487baa3ab20743da51d38766473a8e8c08b028e473e1d88026a28345043da51cd804605328e5c5f704b547263ef882ca38f18fc36951c58a6e14e401351c390421e563fd8794a347468c36951c1a35217f435791a30da946fe30c881b103a1fd28ded1050fe51d462ef91ad0c321d448ddc8290fe546e61d286af236f20ac38387b5104e1c2c40c86bf0c72128a8dac5fd23671abc36a51b18a6619d42f9854ea35f14cc2fa917283cf183c59981e7235329448d2c32915c1079e2dc91a503ce2cc42e491a90bd246ba8d5d18f104d46a62dc85c3234a083c10481e7166246a43078b3323461ab42fc86d522b6209a8d4c6670cde153c59141e783ce227c30681f083cf079c37a8b2c83cf06d48d28a5115c246ac0f38b290d2208241079193164614bc2fc81d5235246c42ae87538ea61f7e40787dea3570c6418d91aaa36346942fc85c90b7207548d691afa2ee27428d6c21f04f609ca8d5d1a715d946a62bc857b23262c8a8d3c5c90b8a0c3a3f4c7e90b6d469644f860d03dd468e3478ae0a34316dc3dc87fb0fd9467e35884a30c721b0a8cec29f05fd466e112829f060d46660968108a32f176c8cac6ad0d7d464e2e185b923251b4e35786d2a32719d42a751918f66463e41488188eab1fec3aa518d8eaa1fec41741e9809207a28c5c7690e271fc438942cd806e08240d681ce85870b0c32882cc81cf039c0728664a3130a8418751878cb2198c23b518588ba118c3325183806a04c403b51818cfa0b1a8bfc1ad039945f616382c30cfa08542ce517b8cfe0b1a8bcc5330a6e0d8a8bbc20b0412096a8bac14b0d7645ba8b9c6bb045e17528b8c0e301fd45be0a5814d061a12e42ea516d81c604c407f446d88e211b4332516b8c56100a8b4c04b072a01da8b1c03322c5459e07884130299459629a86b70d2a19928b1c0e3057a03fa8b0c337067a3fda04ec0330139457e1048049035a07b23c2c8150f091cce18381970ede2074399515d8d5a456425383010f6618ec8adc70b0d8f206436351598d5a1db43ba870b0e1220643dd9157894a129c31c85a50d8d455618286470951454e117826104b60c5403e80cf013d4546357868f06561b6a8a7c39f00ed453620984c5224b1ae42739124a2971abc1929131222e1b6a8a4c8290ed9451e357829f0d1e0c1c88b86d4a28b44b427f514390521f0a8a0c707105544fe33184c2a1eb43d4261513da156384c1dc90aca2771aec1178312a2731abc3b787750e0e1c2441587bb0da616b42534c1b8bd6306a89bc5f704bd449e29786730bca449a89ac2a105951536299854ca2670c4418986510b821b3a888c6b92221445609f9114a2631abc192813d04420c0a897c145060d44b688287c2946f28dc658512b820a0642894c6b9083213ac892c3ad0975448e35c841909d60eb426151218ce217a436050f98d5e43e288fc4d90d5e04f487cd0f90e16206436186350c761b5c1809117905643fe40e876ea1f31abc3b688270602190436b4c1b812e091a5c6c29d05fd28de88f8cb3146e19ac64f85f30cce1ad427a86cf098e445c6374a37996a448487c8bdb223e32cc35a8cb50d061364357897d0dae2e3459382a10cf244942e085f7061e0c5460d8a3721fe04ec63781490142066c04b9123067637d2892d11f19661ad465a84d90d5e44943674b8d996a136434186af0dae209c3858809223e32cc89486a705d22e32894c8270e161f3c35a8483090a313433b8411224a1b3c22085d70be617dc1a88c9f146e14bc893c1b90a8544962639123027e31ba87cccb509b21a0c35783250dae20ac383876f027a43e4180512390561c1c3da84c718364454637511f996a1a0c26c86af223e206438588270dae44861958b8ca23f19a465a86af0d8544761cd859e8667096c19982c4a2371abc3d987b50e161c1c40c882b0d7e168c3695119828a08942528647060d445e87f8c8aa22b0e9425351138d5e1b5c41587070f6a0e942f5910f0c86128a87fd0ff183544461d684190985443e3578605043e1b54886c5b710561fa640e87e8a21719a42f386c0a2130a7c18251078d62051418151059052209a881c6770d9d43fe3588cb509a20e9487f882b0e0e1ed4880c13f094d43fe5c6868f06561b5a87ec4c10cc60c5287dc09702c543e614f8b8ca1ef130487ac41f0842009a2ccc4c70975165e2cb80750b31) (ReplayFast.packedGroup 6 0x1292360c6c1231e1b52855d0b50a7a42aa923c4db0da549169228def02b63e52922c15702ba37828add15b0ed9117e22f86648fab1acc112831b05fd1d7615787d50ff61d72921c7d3101e1d2a920c7550ee548fe0dc8d5aa47b07d46b6523b8c0e15c291cc7fb0fa948de300855a8e23201c3888058a33b0fdc8ce8058a46b1f4c407881ea3f704ac03b4723902a1c8a38fc8170e3d10062008076968b2d148fd8b9ca467203c3b152318ce6200e40788030c9148be345860107be0f7426683650db647242ad522d86362e72915c31f23f70c8c53351c181aa01da8ddc4d118611d8687f8760a3471254389c0590e261eb28ced19d0e211eae3d5919d900e1e6a39cc8070e7125e64bb897900ed054609c8076829f054400d814ea2ab0a54149807688970c0c88084aa8887110c327844aa2871ae430783ad0dd2195c25d5115a2ea13042ea8421083e08c41168026a20f066c28151018eee1dec3de489d8d660c7c8ab48278a061ece8a187b28fdb1a4c88a47a3901e1e8a2ccc4130b311f9e2db861723761f9a3f0c6b3028645523b7c77b0eed1afe3fd87e08b7b1acc18f919c89cb1acc14f831d05fd079e0f38b330d7e2bb42728b0f0b7a2cb42f885ef13a22cc41109101103220a43b68325220d16f657e85bd104e20a440c889d164614bc41787fb0fda079c59985fd09ca2c3c35f8aed0d5e175c1d285b7044227442fb876e913b079c59986bf15da17cc3b7d101166116f60f391c1166513960f38b330d7e2bb435785bf0b7a13942f785f70d9a2cb44e885fd0442104c2cc84c1099a04ec8d1882b103a0c943b7830289cb079c59986bf15da16fc2de8b31220248ac4e885f1165a1bec2fe91fb16061064272889ca457079c59986bf15da440440c882924551b56413876d0d5e1b5432082fea4571db40f38b330d7e44c457651fb903220a441381e7166611fe34684e10da5079e8fd847f161e13bc0f38aed08fe2c3c570829f063a104c35985bf0b7a130c09d9101060247968a4881888ff11fc0f38aed0dde2cc4880881910521ecc57e91c7874a1bb2880c6b30bae1b12385c407099e128a376c6b3028a134c25341e7a38e2c3c09f85c1238e2c3c0f384f11606101c2df86ed16621ab48f285d7094a1ecc41488190d891bb635f8b330e161bb458c470ba38e2c3c35f8b3303ce1c2c35d86e70dc61754330830e8e171ac48f285d70bde17dc57e8b2d13a20e941f48097077e1e3c38587b3220148a68e285d4a44320743e251c783ce1afc2778b32a3531c2c4138899a35222628d2c68b0c021b4a44cc6af113145d62e5865f0981445608282e08e0f1f248e346bf8d7e294236cc3e90a051afe36c870724424454587814903ce12c48d2889b10361afc8ba8b31245219bc59185f515fa02844e89227812e38628bac6bb244d1afe9109115161e051c0a481e70962469435f860922e9489637a8b308d7f488488a8b0f028e05240f384b1234a45d48d29221222a2c3c596814903ce12c435d86bf244e2cc235fd221234a079c88a8b0f09624894915830b1136227c0a38149238a12dc36886af0d76176c35f86670cca183434d522b9606227c5709203020a3dda8bac89b113e47140f39175216148a635785d70d7d489e44d91030bde17dc57e8b2d13a2028413d80971c420ce4705522589d6079a88ac6af23ca1b6438387b522291b668d286050d5e479441586d8a4470e6c03b5221a3ca469430286af0db220ac38387b524422c3c88ad11515f948868d286050d5e079c8f2889f113643f4257922116621b64413870b10321b142f485db0bc227445968b230c1246ba910c89b113e131c87ec6bb21ee0c5487e82a70552474a90fc71300b143de35d85d3046608d487b521d8f5e1dae3e0876aa437101c22b5209892e482290cc70b0e8d1b1e2fe86c6a33f467c36952178bfa1b4a90ac7ed0b6d484e2f89211875a47aa8e7c6bb0cc60a9c15491cf0985483e20f8026913b131425d41e7913a2c3c8a681e6a41b1c1c40d489d827e22728cfc6b1104e20ac385870710321ed48cf85a50d8946de35883a50bce46da905c6f316651b1e35887c90d8e471a8f4d1e90f454826208847aa40f19443318444913b1ac40f391e5113a2cc43e486f30df22ccc59691c70bb617f4363c7b30da61c2c31a86c6a40b20a43d951c78d62129c25285ad238d227637b81e7913a2c3c3588b190336079c8f292070dde1bd45998b2d0bfa1b64413870b0f86140c1f48afca27f1aec0a483b3227e47ca44ec89d098e079a8fbc6af0db147ce35d823502920c52899c06f00e6069a44ecb190336479481c92070676435a44cd15715c1128635d913283cf481c0f38b1916621ab48f2889d11320cbc19c833b066e2ccc5709157104e1c2c3e184a09b3b18248b944a183363ff48f9900683cf079c598913b13a217a48f28d9d1f9e1aec18983110b92174c32c8663098629443748ae1161e2ccc347910f094247da8abc68f0dad1f26356882710561c2c38388190f6a455a0f3c1e7240e4812384c7090f91481e528832715c148168f290b2a3e7080c281850101860e24092918b80b2462c17a41e7863247cc09d8b310d5a2c648f2832f16660ce419d8a510c0a1b6441388310e161c243e1873503363ff4281819304d60f940528ff103ce0f7a8f9d20523e60cbc59951f3a40a)) (q (ReplayFast.packedGroup 6 0x2dbc0dacb7b16a61bec35a8b9717261a0c20883a5027e129c3dd8831234a1b4c51b85f90a6a1a641ba86650ade06d42bb52d38d7a1bea968c6ef17294aee5bd8b6f099a2e4c2788b6124df101c95d445788ae49bc25252cf845e4622966c233259708d420b52c980fe0272963c1c304b54b1636b832d14c54b0e41192c18e5a058a959d2b90a0115d61ba8574a237446c25185a50b5a4aca0dac20f036a07a295fd11b0e0f04fc38352bd890a140295dc4850f6547a68f48456a5731f143e1920d220a46542d186d2a56f04fc87d52b58f761292959d2af0da54aae90691948aeb15bc2ba85b923b64aac0f452b188261102957d1ab23294ab60d881caa55706b42a752a9a32a47941805261827a4982953c60b0d2a0e4c1d0856ea54b182c34a85770ade083c2d052a388221102950c36308814a7e10781e8a53b4754251529b86ae1de402c5299810e0f7294bc79d10114a5617182c48c931eec324527b8be649ea949c08301594a46906880aa51f03a4946c12b02114a2e335857d0d494a263e087b6a50f1d643875285826203fa941c29d06014a0607380fe850f1c3c3ac82868f67066c09f87b2a4ff041c93ec7230e0549ee33a854ca4f303a40a5470b874a1c2a87dc19b21f51ece25287b30a0149de2f39194a4c3089493052758cd249ce2f3923724db46448ca5261a32a4794181525b81aa069a925c461093948de203922f874a128a2cdc2190b354856146828b00ed47760748108a37304fc8d6c3a5094d466e38787590511463e24286a2a2c3089418351578432167a1edc5c707b5454e1a48376a28f1bf4381512f8d5e48ba88ac6b92229112e359844aa2331ab48ee51098d76454a399c6b30e6543d61909118810f011404347e1874a1f823a8c27b0ea12e3635c90f49053176c8dc481d8d6644ba40bc31f228d2056357926c901f14c4930480d8d5e496a403c6b3171920162989236900317c492547fb8be2463a36ac6af0da91c2e358870a8ff317fc8d647f18636466a3f7c6af22ad1fae19f91608fb701f48b343038d660c0a29fc52f0a7d156e298855a837b00bc0de41bb805e06ea1acc03106b10d5e018835686b700c41ad409980560262083c03f020d03e601680f8815700f405541e38082078a0f0c04103c10d76018835c837f00bc0df41e5808207923e8c6b322110da6021836886cf010c1b3436b80860daa36bc6af0dad1576298855c8e9320743a4472b903a1caa3c8c81d0f211f2e40e87d08e2f20a438b479d90521f6a398c8290e61002e3f8800a8f031fc43c0473b8fe21cea3c4c7f10f391dee3f887888e03201c3804743900e1d0a3b3c77b0ecd1d7e3bd875e8e9f1dec3a747378ef61cda397c77b0e5d1e963e587a48f2f1f2c3cb47358f961cd2396c7cb0e591f963fd92148fa71fec3fc47c1901e20323adc80f0eb51e0e40787d28ef31de43c147b18ef21ec23c6c7790f191e7e3e087e48eb31f043ac47458f821d1239ec7c10e791bfe40b86fe8eff205c3bf440f902a103a37ec8150df91d0640a87408c9320143244717900219222dbc7ef0b6d1c563f585b6881f1e7c20740598e2e0162387c71500b11c3638780588e071c3402c400b8e06002a382c70500151c06380800a8dff1bfc00547778eee1dec41986da8f6b137c19281450602191c35783030b6a19042d786db105620743da84aa85ff1acc17f43078d660c1a180c6b306010c1635983048d8b1ab4362510b8d5a442a36dc6af0db5129e35884a689571ac425544a38d62128a252c6b1094912a635884a88a8314bc2a045438a5e150a8ccc047233148ee29a923aa28713bc8a15271841207a2881c6b52205476e29991daa39708bc8e55203808e480a8c4c6bb231145fe104917ea2db00d48b65171806a45c28b1c13122c507b602481ec83e301240f8437780960dda374c6b70dd107be02481ee839b00dc0e644bf8d7212fa25ec6b909790c5e35d831689871ae426144bb8d7212ea260c6b90981166635c8598814300cc050409f8066027a1a7c537069d03fe01a80fe8aef14d42bb410b808e042a087c047021d0436023810c815b011405640a38066028a084c0470211153e299854e8aa714cc2a945758a6a15d22b9c5350ae515c629a85708adf14d42b741cb806e072a0e9c03703a5073e01b81ce83a300dc0e8436380720d8a187c6bb061d0c4635d831086271aec18943158d760c52890c6ad2241154629985508aab14cc2aa46cf8d6a1b3a92ec6ad24b945d635c917483d701240f55179807245e2937c1670a0149b619684e124b51bf637e800a810f02b404280870ba949ae258814ea4d30ddc29b834d0cc9023633280f30119499e2e6823504661994932c41b083a009a046c5cd0b9602348e25263a0c241dc16a8f54a4c318042ae518da31a09da92fc5e50372090292ec6b10d5e320292dc6030d161b6a92cc6050c022b12813d0270a7a3f9292bc411088d49560ab815d1bcd3cfe7438f3f02f63e62929cfa11e8e05ec7475251802a005c0a6515b8d5a456a927d1050f9d493629886030d224932910c66f044a486619192189037488440d524d83be1572925c28f04c5486630286c18d5a1b023b6d2190ed91d4e3a98272a49319bc2f09194a31f0a3c117825c8ec70414407876305b91d363fd874c8d871ab43614b8d844a2e3236ac40709b6) (q (ReplayFast.packedGroup 6 0x4cdc63d938d10561cac19584f326ae1b2c63b937f20121b2c63b937f066e0ce42388b0d05d23ffa238cc03082224ec49c86bb05420b1c07a843b01f64e9450e809702be04ec9a6831508e2174c1198235069e009a9d2c22f226e0c549d1c07d02994dfe19d833f26fe2c341749098a6ff0cfc19d82a126fe0c4407182c6a743020c0a6539f818a028a9abc1d726ae31e299bc6ef266d4e760bd8e84a66f13bc99b539b874a0f029c3d21f270d4e6658b8c850372289a9cbc6830dad4e1e3d68490a7070a6418a537d8bce1b129a8c0e902154cae14d82dca5eb06dc1a88554a4df1a0c9ad48f98cfe19921d4c68f0369075e9be926f03ae142c09f83a911f20c9497a93410c7e191c89c9350a5eb1ef43dd876f10624e0a47ccba9074a23d625387bb10620b3a1d4c13f17ce4e1c3de876f0d6206d43f88acc859f4e340da41d78a160b3c0da93390aea4dac195938d105a20c491987350e1204fc9a0840b081a191c25383a5075223d447c8c0d0336140428181930912121c05b81d68aeb46e461342cf893e13cc35a87b90f6e1eec902923924661f0441887c30d9a1b2c0da9339271a325c65f8c270336140416786390c8e15d465585e325ea2cbc1749396a5eb0a8456692f505c61a8416292b7836e15022bac99b0f6e1f04919849f09e64adc2ba8b2f05d22b3497ac327265515d615092f4859f1eec41881b5271a325c0cd813f0f7a1cdc3db87c1093e13cc3588575195614bc3358803159a0c9c0c882cf272f1a949458579272b32d49c9c60d0d320dd42b74575893e13cc208899b036a1edc35885330aea199434c8cb5256e44240e48b2f053619b499445758f820a6432c82a1165e0ba433686a5265215e42ba8cb4a56f1ef43978c97147e4adc6135391874216829c7c1b90ce615029c6c32b0fdd4e2e14d8802a71316d4183538797ce325c8e38c26a70b0cb436b526f893e49ba9c1c32523ee1b5c2d78641060d4e06196860523ed4dfe1878311046a05329bec49f0dde4cda9bdc68510054de606981a6a6ef0c84112881ca6eb0c8411287bd0ede20729b9c5a723294dc60a28304a6df06e41574a018bce28029b6c5e10bd228ba9b5d1b918454da60e482caa69711b41ee52f583924422937d2f524de06d463c8be5028a1ac456587f10eea1eec9a5526f836a4bd499b8c7924de3304195868f0dae20ac8ea813f2697129c1d28c24a4df0cbc3798cbd192a49bc9a58c54a6c7450425352f5a66e4bd49ab9362a6cf077c3f65365a3ce17529b1cbc1029e4d8609e8fc2a6af4bd499b81b526ae31ec347832b0dae20ac906935f98ee4d7633486c2a6b746548d586d6a6af4d5c1938aa2a6b3066c8035357865e42ca97ac1b525ea0cac3479324a69b499c18a52f5a69a32fc3348c27027e179c1d292f4a6ab19f42a653538b62128a9a3c13f268d4d4625385b5074a0c1c5d4534f8bce30329a6c6f309954d2e34b93498c1e1ba29a3c14f1f9d4d162f49194a6871a443448cb0a68304fc252533f8c0a2b0299ec67123290cce150822f0cfa0724199830ea67745643da53398d1e1a2465f53378a16132a987c29f261d4cd6349868918a54cce0938108a6630a8418a532f8392153a996c68f0f6e1eec40188310b524542500c5e9140147268e4924ca6571a2435282db0af207540ef8cb50c1a1a642b853298a621a44401532785420c42380c31d17cd075e1fa879b0e221c0417581d705b54c9609f93238f921b5a990c23506254bd697a9194a63f15e42b8440f881e1c0a98ec13f094d4c6e33886c2a6331f04353531782ce05ac7ba5315821e480c0758310a6270d24223531185320c3a987c29b15d54c362e9825ea6170414349921aa61304b40865307864e0c7453b5305841a07ba981c06d00e2069a980c5790a9d4bfe0ef906a968304d40d3806d05f506d65a092ff036948a60a48147061a48a297fc6ef0dee2e5c26c8b7aa57701bc1b141b596824aec0da92fd875a16620dacb6f16821bdc5bd86ef172619dc5a983a5033604fc25392050f86140424281b516c14bee22284430cf60d8a97cc41108894bd68c884a696832d043798b9725ea137c8a68b6ea5eb2d048a692f516dd4bde19c830ea5eb2e545a08b930cd21bcc5cb92f38d064afa978c41325d14bae384881296831bec5ca92eb16f64aec5a052ef821249860358402a22304f41804b4196a6179c5c9910b0cd2206441187310e12444426b8b610d2e183c3748319065e298c9308b40a223066c883850107ca12145b083ad0c1e1a5c88883df0dd204ec052831903254bae97586faa5db0a8416352eb96f62dbc5ca92bb09a62e4c334813f25d61b0c18c8819240a1294203860f16c21a5c37452eb89a6066c09f86c31032208c39892050e120644252850102021014203848316c21a5c23d52e9875a12ea973c3390dd14b967c2816f1d954b8e0948108a5c30ee40b152df839217d42aa52c5865e4b3a95dd2bb09ce4b12968c22106054b165bd92bb25a22e4c5cb8683099a066c2758b61090a14043e1910525894b4696886bd25764b7627786faa23f0c9488f52db845e0c3a96cc2a10cc94b5640d8500a5772dbc96c92d5257619dc5ca52bb8d7a4aec37d52d596de4b5496cc6f3172e2e4c26684e916c2101c88d86f717294b5e3dd88310dad446e341866922354b5626692bb09e6) (ReplayFast.packedGroup 6 0x17dc32686cf0cbe529c15e825d0a3e534468d94a9073a111aa68c5cd067a097a12ec33d04b9343e66b815d1a250976a5382bd0426097429a853904721bdc0f685351a1e35546a58d491a7e35042ac86150dde503a687c94d0a6a36346b3804129a2345468e8d0f0ab20df430a897b19160684a5c54d180820304016811b1b320e2c6b886152335533e00a805b013d0a162e185cb07b109762fb864d0d9e173412e8285067a096ca5bc2bd294d45de6d784fd1b65097602585cd0a6a14dc28f839106ee52a4130825f006e084c06b825d296e01da142c5f70b9a14d429c82851a1345dc0f64285867a0a121fbd4410c310a162fb864d0d9e173411c825f299a142c1e994a5129a250c1fb8d631a9a35546848d4b1a8234fc675811f005a030c30a80410509358e6c684fd1b21250e6c6838b071236ca1fbc943129a358c1fb8d4d1a12352c6a08d3f19d6047c01680c30c2a0a121fbc3f71b19358e6aa83f71b5d25364a68d7703ee35b24a6c20503f6358a1fbc0c1129a00b408d87110f360fdc6cc86151ae1250e02089431ad925360608d191a3a343ca678123128618543ab894d0e2152961c994a4a99f030468e8d0f0c2a0a22a66c5c30b96532e06283de9b5b01ec0564d539b5a35346a984f71a9536b6a658dab09f236b2a65c4fd09f636c268bcd1909fa345aa64cd4b02ae34ca682cd1508a63412a18c5d92861531e5948b23298b15ec59654c3964215f45935497824e525aa53c5330a72529aa60d4bf1906161464554bf8afa15fc64254bd8036027a6a3c53d1a8d52ee3c08726a97302fc8cd54b7825652d632a865f08fa0f2423d409b80ee026c8e254b38a6614e4a58c215039d52be0a194ad899e101c25254ab8f3e1c3aa52c5350a6e11841bb428584d60a12994c39706c5353e20393289a6f00d4a524d1b872e52a266fc82b21fe0c024a8cd4f19be05740ac8d1b28fe34da4a1c5330a6a250c4a4857b12a152a6068840284bb04e403b821704260972a53c213039d369e339853d055d34a66d38db108a634a2a52c0e300fa4712a51c6750d9d52862fe868323654cbe33e932ea93f136c2688bb2a93b2ec426a8bbca9371c4c24654998bea1532a4bc0e101fd5256350853d12e5524e1d683dea92308340f6548f81c2049c085548d835a072aa45ce0105b23762a44c1cf059a08542b85487854e08cc18754858aee4a7c2b754838aaa08542a64fa99f5237e40ad8ef6a9030524990547f826645c2a0fc66b283d415e70d9057047a422aa3ec631068551ee0639292a41f174c119920f0975473e33191cea8f3174c119823517194c6698c882ca8ef1a3c8d954758a6a1a6447cc41111f151ce0c38e82a8e304a408550f78cc612b425b90f7062d46468c884a8a523465494886a2a8df156c3518365090611daa36c3752726515c24085772332083ca35c02103d151a6a208616a8cf04147a4546586ca0f941ec546382560432a30c79d1031517e41087d30c2d51760358108a8b71a5c27691f18c1e47c28e7c4c30766473aa2cc41908ed515e1ba94558d3211da923c68d248d514e25b90fca8a317d412f544f8b0a1a8aa26c07d0625512e2639102a79f08b411893cea8931dbc41991b2a88f04147b35445a36616bc17f54438d4a51063e087f6a87f47643a3543d8a7e0eec3ebc7970fad1c5e14d8716a8770e6c1b154398bfa17741f48616a86f088417f54358af209e430c54338bfa1a0c26c86d2a86317f43418585282246caa17c25b04c20a3404f52cb8cc650249658314a2570cac8955295905e20b491c87c10a821a940db9294a85b19641625417a82e20baa15c735032150a62ed86c4a84f07242fa825aa84b1f2c3fa5423a77a20b2a10c5850a825074352541f8b0a14faa0ec7cb10154ade91c92b6a83720c43849106a83310ec16147ff8e9e1ffaa0bc7d30c3150568de86d2a827176c99e532f8bea4cbaa08d1bd0c2d503e51b8c8aa81b100c06583e2a81703b40758664818b01ec06280ac81bb037407c5409854e08cc18a54078bea153aa02c02b017a1c0aa01c56708ce0ddaa00c67d0aa94ffe1a2835687c303d422343db87b60f829fec60b0dd10a16387875905094fee2cf93f980e212729fbc0d708054fd6035849ca7e7192c32b8444a7e304dc24e53ef81d246629e1c5db27854fb617b8342a7d717dc9f4c6790d9d4f9e08f80dd08a6041a9f2c52508054f8e15282faa7c3149424e53df81de19929eec1b1039d4f6e15d80fe8583085401080e705824f662a381cea7af15242d053d58ace16729e9c07d013d4f46044814c83c70b540d481e2a79f0a9401353cda3664f2e88b82fea79301fc9e3c0d1013d4f1610881cea78746fc8ca4471a3ce11c2911c0392445001e90f80590e4e1e34083800706cd4f061c484fd018246729dfc41908f54ef63e086a4a237136c88d50cba196430427d9010a77719fc20b8446a773135426d8c5ea76f02d40598ff8a76b030405b8e7e8b271e7c2c950959ff6425427e908ea7671964331847aa2a70e3c8a953b1845a17529d7c7c110594eb60d481baa75709440e651bb989646ec61d5337a3ee44b428141d783ae131c99b53a9865606d299bd3370a161bea9d3c5e90d8946ae8d5931aa74b01bc0d3537f8ca20c529abc0cd014524ee094810c88e318342ea41d7836a075c2858c610336)))) (q (q (ReplayFast.packedGroup 6 0x41c0f28451014e547ea8f908aa7ab003c0579169026a3fd406080b32a094eee00d8017001e00849dd477b872a006c00b800f0042152420b81cf054a19fc9ea866488673bf4011877b0866421ca809081291b0e6ca46550188a6044c01083450e4a037415581cf0a760d6c38f877c8e4b114c38e871f8f0a0d9a219c77b0e3e3bf401083a108664204a9695010e4a073aa96c101002e003c01080af00ee04e40f49262aa0314ec1a28113007e00b402980590ef20d6a9f3d5011fe91dee1bf837b210e10cc840471f9dfa044c01f802d00a61c7c84383a1086642041a2877b08aa422ca9680590ef24f9c29d835aa7cf00849f381ceaa5b005c00780af00ee04dc7fa80c101664214a5dc3cf1d391dee1a280db020e1c9c3bd8366a7cf3bf438f90870e4b0a941d08d730cfe0b1c28894750b3910ce0108549039e0a94219917a8e3f044c06d802127ce1c9438f94bb210215240e782ab01f152ee9f387250e3e044ca5d80dd0a760aac0e7552b822600fc029801b073e4214a0282498492381aa5dc34527ce52ec1ad405380a641dc0f981f928d641829f1c13729d115962b281ec88670e6c6b981390a2210cca9293e3059651d4a94c5490b39549e0b98ff480a7014c7aa833f1fea05c419b907eaa4b04e417d55238ad607b2a8ed51d07a6545aa90c1e920c1547e1e98e9caa030574a808e06aa3b05cc8455519868a0d9a9ffc39506ed144609c83a10a2212723c0c1cb2932073a076c15b0a8e381a029c1f301da41dc09580528ad3005c00783972381151e066809e81db081c84681f3004207e483081ed03fe41046b88d730ad2502c33f854680af055c7fa405385f604ac02980ed1ae235cc02b906103ea410415b86990219015e0f9946a80a707cc0108053211a07eca8c40538556038477e805700a607cc06d801b1ae235cc9ff940b0cfa1e042ce53ff81c203a47d780eb0c960b1c9ff9503867e3fd29ffc12b02da540c23a908a8f0301bc1ca839f0736420c842908101f21c843c093ff0772546e04f8e06aa3307b483055179d3a54560b781691eaa03a47d755138d42543aa88c69709e24d22a87c33f20ed54361be8366aa17104c26055098772541e844842d2101541684283cb1d39540e0b3810d1ea953f61c3870c8a2353f4288908aaa0305bca7fc0c51d3953f62948ff5092e53ae0b681731eaa53ac7d754fb882612f2a7cc00f002e01da15fc00d002a01da15bc2bf056e19921a5c34b06c553de0218345253545ae1cf851f22d553d615b81cea9e7086c2ce54f18c1a15c2a77c07f0102175290ec46529d50bd624a921d05e952362a4836284130824a464369868a15641b454ed80f20ee404c54eb825a4d42a74c033019a01da9f2c39d27c90d5e1bd834506ce0d5c3bf8786a7af19a48ca424980de027a11fc23f0b4e09223b5c39b27ad1c3e28681a68a8f151c16642f38e1e1dac179514f8436084c2a740038ef6487c001836681af035c8a754e780620e1490f54e58b9a14cc29c9179013e01b406781cf04b534ae2298d2aa9bf15043e587dca9b736cc27c8db4a9af020c8e24d339a6a13f469951798b9a45e2a62d4d71af148f60598cf8a2f309849e2825e9b4715ec60e4da18a6614d458f8b230afe2c826abcda11b460e0c6d7462d9aae48f46b0425d8c5a165a04dd4c522f2537ca72825d0bee173412d94d129b6071c2fb85cd29c203f407d94cf0135536e2998539039e01b403894da84bb539433094df0c9a531412e8251058a5344a4b8d2f02ce348aa72d4df298a538e697815919ad537e2e685f729be538c130821104bd538ea6f806d27a5537ea6f805b27a6005c00a85f70c9a1b3c2e6866104be131c97b8152a9bf14cc2fb864d0d9e5354a62825d0b9a5384330853929ba538c0678261039e0b1c2188d791b3236441c694dea9c717dc8bc85cd29c201dc9e985f704ba14cc32694c50b9a5384330853904c2073c16380e3024e47140418cf502de348aa70c037006609828bcd4d5298a09742fb864d0d9e0184034806f00ea0de48bc8d991af24f4ca6fc121040e1734299853904c2343c66b81cf01c600ac05c82ab238a10c40418d9119ea1a8401e918aa9bb173433085330a72193412f825b1a6e53728bcc07529aa531412e85f70c9a1b3c2e685330a7253446bc94df04be096c8bc81cf055604840378d991ae2361c05f8031013e081c1bc807b19ea10c401e8d910ed3487c350876905e9537ea6294d100e601bc12e864d0cc234bc0ac8cd704a20b14a6dd4bd01fd5316a6283411a894f1629985392789531629985f70c9a1b3ca62851b0862198412e82c70b9a14e412d81cf00da01c40d38d44a98b17dc32686cf29b609748bc94c50682350aa62c5f70c9a1b3c12e94db22f2173433085330a725314130843b0422537616381cea98b19842fb864d0d9e0974a6d917904a210ec16294d70dea0d04a628d4ca2f3173433085330a72193412d843b22f20b1c03a81cea9b717dc326865f0b9a1bdc6a2834104be0334a638446a9b30334a63c12f034d531629a85330b2e350c6aa85330a6a1a84a634b29a98a2ca2a6bcd13055a356a12ec25d29ab14d429994d38dea165a6abc20103f6355a6afc031005e357a6d0c38b070e3682a68cd1302ae34ba12ec33f0dea097268dc0b90182336a12ec5f70b9a097419e825a84bb) (ReplayFast.packedGroup 6 0x6a40de53df8c1218cc2df83dea7ab15240e753ad8be218ca24ac1250d4212529d2c0cf08654b660649292a54b05dc728527181a24f4a932cf3b02d239428ecd2a50b2d47062dc85c904b5035e10c80d6a303022c04485d486cf19ec1b3517d81aa100a896d1db03d9421e15180268a97152c1b15083804a07320d6c1ad24e141865c68d73828e009a3d4c5e7074a0eea3c6c12923811d8614f82e10ec20bfa3bdc6bb25b11cee06480868e4b01bc9fa47238bfe09d2390c5310bf6476238fc5f3294519e68c486790b271704367456b86764d222b4d12b0e6e20cc8a8451d89c21472290c8212472150a282d217225a141228ed38d22561cd441845138c9619641634511803e008c20f814b0981124e066843380fa02721c0c225102d0daea3a80fe86cf17b42a740538c96111a004c0531eaa038477e800900da10ca1aec16d1f5d0adea55858e84c753c41bb424981e24f7a07cc24f0ba9014e0298ff5001201c403682491d3a062407c4249801201b40ddc01b0159014e004806d02ce3ebca8a92931d39002600480e301c23ebc7aa805302ce3fd2029c009025e014ca7c80e31f5e03847aa80c702f63a72076d4bf281d014e029908700de00240978529034d014e00480e11eaa038c7d7805301da420a07cd08b034e143484440ed82fe05eca8f4053801203847aa837901da4214010845301f242041cd908d056e03847aa811906f201bc01f805300365014a8d40f981c23d542298379068a1c7c01880e11eaa046401f80530a2103b6004812f01aa422429081a681bb031ca7c40579f5e015c77e400980123bf42b5800901d23ebc77e801b02b60922049c78d00b100267aa803f0012423406e9087071a03e477e802d00a600840dd908308a6024c7fa8263210203b40578703056f1e141b585592a41098e06e908708a60024846838d01f23bf41a29501208214f41ad877f0f52544c24840ed8012423406e9087071a03e4029802301da42142b48397026a41dc35090890a42100c1b184910c2214ec2c987ae81db002484680dd210e03e477e801b04c6546c004908d01ba421c01f838d01f2014c06d8021280a1c8c08381e901d9098e01f838d005a014c00d809f1c0e02f490f87ad034e13d4a89849281274234843838d012506ee7aa803f0012423406e9087071a03e477e8263089a024c0dd8ff4812700b4029801b02ae057415b8faf1c0e421404984fd293506ee7aa8efd03763ebc0ad817b06b906ee7aa833b20fe061c0dd42639eaa098c84583d31d3a54540bd81871fea3ebc83f90890a1a12c4935832f09e5098e0b9817f03123fd47d781bba8f63a7206ec0dd1fea06ec84195171fea0f4c84581731eaa11a4a7541bb81ba3fd40dd9085073a098c7aa812d29f2032ca8b426381ba3fd40dd826321090ade0ae93c71c0d098e0b995152976422a0f2c55903c906ee06e8ff52a0e010c0298009211a0e0407c8efd005a03043818785004207a41b4906081bb005c007813704c63d5406e908b0a2606ec03b80c71d3a061c19d907e837704dc9d240dd856e420c1318f55007e002484681bb210a0e2c09b80f91dfa00b4029845501ba0e64840834506ce1e14288c703280a02dc1ae40dd802e003c03b80c701b90ade1318f55026e005c007839300ee031c74e82b70312422a15bc393026e1184289849c84c73bf40748faf04c6056c7034263826e0334844851d034d06ee1ce82b681f33bf408e90770236540a076c129026a498a06ec1891d39002677e85110ad63d5400493e6812702bc9e940099dfa14442b58f5502260374820802d00a635c46b980ed1f5e03c4077877b1c0e422400494f9015e03548428093210e147424e842f2a1210b4332908108ce0e0ca7b90828127035484280af022600fc016805301b60e2490f872101f20ab4a8740099dfa0374288856b1eaa1dec7039089022600fc820802d00a6036c0108137026a421c83b82c3055a03e4390873b012606ec9d6800920c2098ca91908284c70dfc392409380a6024c04b921f071242142908af5090e2bf212cc2590b82098a3bdc1132082014c06d801b002e0084a7480cd013a04d411c9077055a03e4390873b275a5482076c01b01d915ae00b80e91f5e055c0ad8ff51c0e04a4a74451180de14442198f548a230e84843839b21020e548418345073e42141bc84532a561e14a864433803603a47d7815b2a35037677e801b01ba3d540748faf086603b47fa443381ba3d540748faf02ae3bf21aed4ff1c0d03766b88d730866420c3bd908101ba0e148438383210a0f2484583952a4e0ade09b80d529f103766b98d710866420c3bd9081072a3bf4089803f005a014c00b802100460374a01835d00d602bc3888719056e54747fa94e901aa031c70390851d3a53b411c81cb039a0a948c042b78036005c00780211ae235cc2889265056e0bea1aec00f22d204dca8e8ff481bb35cc6b8843321061dec84083951dfa421c06e853b0ad614ec089803f005a014c00d917d06ba1dfc386809f1c0e02f40589504a2fb006c04f8e07077242248b590848ad7044c01f802d00a6005c05780590ef20d742b593e68e3b01ac17d456b80d653a406a8e070772421206ec43321060e5477e8113007e0404016805301b600840e782ab054a037438e87210e461d0490f93d522fa155c2b5906124c6)) (q (ReplayFast.packedGroup 6 0x57d688b8306abe71a641ba94572be34fbc24055ef83be1572af6c57f0ab557ae3419216abd31b548a09246a6a746040a9525f8d621b4c41693531055490e2ec827b271e490c92f55e784f635daaf2c07d0a8d578e19691b2a79b0c8c3028225279957868c0814a99bf04f41928cdf2365577e13d9416abbb450425247898f120fcaaedc5df0bba27eaaecc8030f6e128aaebc3050f9f45243e755d582ee3ab2ae9c5c904bd57462f6854cab9f13845495521aa3e548425d5445903244148a49444901f15f440755cd8be2097aae5c57d271d5726300855ea43308842f49218a31b46348d955c78b0a320aae2c4cd269147e62bf957923f21862ae1c5d90fc9464e0e595372325570619094f6a6db4db48ca55bf83621992adec6970cc95476110951cab7713349ad55b982ae3c22adbc037006a0b2aadac4ef269156ce1ba86990c1a5212ad8c37529094436300910cab5f0d941f155ad8cb21ba29a6c699269956ae2ca9392985f138461755a983be157a9a9c80323aa4d4aad3c605236556962fe85db0801568e3b8882d28895016a028806aaef4604abb55a18cea1552acfc5950c654da675c8f7702de4082980c1b70cea4c023d9d18126d10dce1b994848e2f134c3d9460b8d121c5a2b7c60b0add567633a959b8be61552accc039006e1552acbc69708ed56560638086ab2717fc1fb55919bde403c1dc900aa6f714c49bd558f84a20b0aac6d4ef0141562e2e58664a3a70a8c8e943598a7a0d62ac4c15b1be9561e51a857b14755616024804b0aed554e2fd9552ab070e941df5581943e31c4abfc1df0ff115762fd857f0d0a1572a2cc69728b155f62d683beaaf716d411383c10056451aabcc57f0d0a1a9253aca6d272629d2a5ec06b297912fe1d684e7097d55de124814aaaeb4704319557388321992ab8c4a92adf16d418147ff8ffe186aa12d4250c2d54b62b8952d0aed0fde2ec858507ee541a98fc7550fa609cc30c81d5263d55b630586950ae155ae10e87e4aad340f474981891e95559e2df85d304c1559601b803304b1558e00f8023029505560118154a6d309240aa467d8cfa4da29c5c6892715558634c923a848b025c2f58244aabf3c2c70c815d20253a367a281891d1955767418f3b03124052aadce8f1e8e062481c5559aaae4a947b7555782e605bc7584eab9d56401c79c81891d013aae7558f6502ee393a6e9cdf71b7206246e95331845e4cc2aaac1771c9954d60ef9534aaa715fc30c5479a8f2473c18a435d86ba422a654ccbd195215f465955518b0a32daa10c5d92841553e1d284a8aa9b53bc04f554ba85e01f41305549819e028a2c9c5930629551e2ff8618aa8b3abc809816f1ed9550eaa18ff4a39b007c8e655439c0e05647d755418af206dc2a742b787160ada1b9c04b06e6009a8d0d1a1095154fe0688432aa7b1e743f952998b9217342e99298aa7715fc6525539a30e466424051938b3e153a107c209041e464aa9bd53100ea0e6c0e5854eaa6b1a142fd857f0aba4a5c352511d8a9e44742aa5533a8f2473c18b55318aaa520c0e545b7874a16dc3f2876f0f721f8294ed247080e136c94e882aaa5f01f405052b78b0a19ac2ec9417294209e441792b704b554b61ca85a08ecb089414f81df05b609cc3aa8764a85b192ca1652c7845a4b1aa95c5790c3154a6a31810d024e0b1aa93c5e10cde15028e9c663054a474c2615523875a48a2a90c3b3004d547e20f83b1097554768ca84e5a3ca1392383c4df0e0d546e2f89517845e096aa8ad5052811544e2c2942329411d4e0ef875329e9543e10d85a0a82f17f42ec94a10b0a505aa84c57d2499112e26f814523ee1b5c2d785ad0c7e112aa83c6730b0a53726cec5f1075a3672a82c01d00420532a1fc27b043e50fc1225443a8861862a81c01d045a50baa26c0a100fe5132a80c58529fd537e2ec857b29be53d2a7fc32929ba53e69d794a088034abc8d943ff87fe1002a7bd33d23ca201aa7ac57b249953b614e9110a86f0a74a1b54dd85d21a2435242f5824a0bd2238c53508e1000601f8000a69b1aec9a652298d7648a2897c531225d4436357910ca977176ca5d520f846a483aa4fc5bb29b94f0609193c0a65b1abc99652678d76499a934c04b24d143d635990f4a8931a3ca24456989c215a2a4ed49f293953962dd94e4a257138489554bf81c24cca9fdc3a127f5514e25694528ea317fc3a85477853e52fa3c6c5fd28ed000e08c8002892b0e3424a4565808e1e321b4c38706d1083e10785648a230ec428841d7899a075aa75c4d927194a2e342928a820f085408353d5842a4f522a5c3970a954f6610a93d8a77703ec9dd541f842653d23b5c2150ed54ede2ec941ea2f316ec8bc53ab84224eaa05bc0b7276d4ed606193b49403176c500536d8bb64db2407c68b101d201634588048fe31acc3f853fd8d2a4ff296fc67d25bd45fe01b917ea8930c7ca2485bca97f088418f82fea21b14c488691e09d5705bc0b98eaaa10f0a9484354bba55e51daa51c15d1dfd50163b788250d85500e0a184a6a7eb129c9f3d1410db5123e2d185a72799054610b8150891708440e540558916015424747278712030c381443f81a2028a215c67b0aa5041e1cd9528800f10ac21f86648007114c06f81068003001c00180010e4e041a9aac1cb26aa07320dec1fb0a7a) (q (ReplayFast.packedGroup 6 0xe1c1ac560389d258fa303c5ed0c0d572634595c8a71f17949c7541f8362507a94ac66b252957d603685a08d5715f4355928a8ebb17949c781b90eb9567e2fb9102aad715f4655515ba2b64442a8ec29f2c061f52a81c021046d15be34a856e8b671edc3de88030ede16cc18254dd84420c12a4cc5e92a3951de27792e8836706cc0f84b218afe15f4590541d8be656622a8c5950aa1506e3b68c1aa79f0c74afc53b1812e388292cd1e50fa944e636188192292444614f831d222144be2fd8616958b0c6c52a4abda4925184a844a8d8d6e1a5c3328481230e04b4a05810894a70d442bc927a8fab0a7c3ea49c5844a0bfa495c5bf22051aaea0e964a8a7f0d241b1451da1fe475489c440f8cf652621a9c60907b90d1e321922e82830504b22851d068e1a241a9960b28ee271455e965315190d4e18f9645068e050441590ff027a5942183c3e90bba186a175c5fd0c2d0506b22851d068e0c7c344829f1256591428e8347063e1a2435c8141294246cc44e960b0bf2496426a8acb075a14d454d85f1276105069e7828f0be20a7c344831f105a48cc9c4882b21fe1f044179239093e1aacb22851d068e1acc2098a530a5e19ac4018ac50d4a1a8c17682eb090e1214897866b2c96178c0db802f0a7e096c12c8353043a08c4183809f028202bc207512fac0e2a32562c51d0af20a7c9e785f1051e20ac87f831f075a18249d683fd158a1334261813b27a60c1c10e825e958b15e49d683e52835294eb038abc8d57591428e8347063e1a2414f86ab1257581cafa8aa68d5717d4a3b956b105a1f0441787d30f2a591428e83470d1219ecacc8a53265e072496f857906be0eb45628225070258f409d843b224619f416182e305f21aaca6e848512552b162bc85f5063e2a34b2c8acb0c1216544008ac5018a18ac89754dda5be4cbc1cd9087242a595a529d60714a551deb22851d068e0c7c34494a123662274b058acb24b213542ca93931535181e303959ea86b13649ad53cf8a3a13d41a391fea6cb04e41a149318c124d9228ec3470da224c4308851d0df54e26020803f05c14c069979435284d14769808931063e1472980c31f1262453c09e834707024534553514f8cd252ea498d645126144e69c484aa92630d1c4988c95068e453489c8c789863453c17d4931868e1be4b038ab291cf19ac14f82e9037250dcb10877091cb19b4a6e45af8386540a1a3c347063e595428ed4a1105643fc344829f0286137c2d74347863e5954a50882f2472147449888e7186250c49db83e9006223941a348e792620c7cb2a94a1105643fca3b882f0fa61e5433b851d0be61c7cacc93012cb227e457988e7279d59662fe85dd07d2185c2bc854d06a20eec2da9448986324c418f9655294220c4384882f0fa617f428e8c010bba0fa430b85790afe319cb2c84ff090a30c2b2cc4d518634e4c618556b905643fc18f94ec92630c7cb2a94a1105643fca3b882f247217f437b851d0d66285c5ff85f70bba24c462f852f286255ac9db49318bee440c28e86f7126224cc9808b09279f4b7cb2c835f08760cf49e7867cacb31c7ca0cc1c928324b7ab2ad65522730c7c344829f0286137c89c56578462509ab2ac51d027a1bd41c08aa2a7634ec4ad956538bc60884a3b80972ca651243b9876f0b5a1e5441983bf09ee2272a89c6b30442177c3f24347863e52844179239105a1a2414f86b30a5e19aca0b951328624edc40180c305da0bac1f78347253557d60a184d1227344e42d7451d8dee1a2437a86770826131c38f91030b7e17dc2cc95f509821334110889d105e20b441892390f821c2428e95a3144627f436cc19b0db1568e9db944f06a2120c220451d8276289c0cd851d09d6283aab5c3b52ad64adaa27c66b289d4c062f9831f0d120a7c174866d2b461d6c3e082af26025372b29c66b0d120884a3b809728921dcc3b885ad0f2a1d343e083c1183614f435153f5873211222d7c3070b5e16d49fa5651853e0c1c3f882211389593e1d783deac9b0d44224564b8cd6178c2a042b385d20acab24d1d5094d445e24284fe88971ed488b844aac8f138461b56458d1219a4247564389a248bab1fc4112c7d590626394faac7b104cb1e563f892e515ab1ec3ad2be958ee1f49430abe3190c25445bd8286553a247c29f063e123c8ca85bd2be158e67068fff02b23ed238ed2c10ee9094e036871c8497092c12985d4ac6f181c2b953cfa79e509a1c0c605070151461179450ac6b1a6423d51f98bf647e2b19c57f100958c610f827b04894cae174932aabe3123c20045bd903216bc8a485bc8ea315fc0ef8750a8b357c4a2c562f843e09ec121532d827e4cb2b16c82b2c574834924562982761834a0495b18d3256c2b13c0eb021d58968ad82feac4708b49ea56218eb60abab0fc6f116f5587632c95b4ac370c9cabf561989de4ff2b0bc2f7039958560358296ac270caca50561189be1292996c4df265a1292b07c36f069d58361548147062104d609a81a6ac170ca4ad35609851e546a1b9c69906e5024e049950cac0f08943029448abeb0c7c14f84bb0982133409d95f50dad58161109448ac07077c3b8923305b55806010814aa683528426f882b23aa4d02affc41909d657cc89155fd86362ad2afdd40b021d57e609e92a8a5574aac40554bb8bfa52eaafbc2d50d51) (ReplayFast.packedGroup 6 0x4c8c6318147195a28a435d8c0f2a5e025c5be96bd1c1a5afc9998dd92b8a041416a9303025e3104700836b03dd5afe7068df90586372c1568b18ad7b4a3419a95c59bde37640828173188213ac70d52c3a58644829d8cd4f195a28a4607952f012e384a991d323181d4bfe64681f125fd4c8e9918c9b0dde0cbc24f8d4f195a28a4a9784cb27614c8e26f9322ab77321ca438d4f195a28a458c81d12a4f06e48284d5d83723572991cd4f264620ac8ea813b2d794c8e3f78b7ca39f48143834d4fab8a2df2656ccad1932353c5be86ef0656326a6a7ccad1932473c64386f519261bbc64d8b7d0d1e46d441591d50bea512c63184df2d8932b65be95c52b76318c09f8b7d195a2c646a78c930de2326c34784df2645353e14d86710d5a176ca5d933d1936207c40c832f1a9e4814a9355bb995a2c645be86712b76324c2ed95c529765afc64d55c5864e2ac2addd1cf190e14cc6ce4d4f8d2e1a546208d4f1919549e09f95c5094a101ca888c40a39f5b1c63191cf260232628e7d6c718c62df4b608c9b065632b458c867312b6255c8e7814702924714a9351cfad8e318c5be96c119360cac3478c0f0bc632b458c8673045e256c4ab83152b76473ab63cb7d2d82326c34784df15624e1441591d52d8b04fcb5e56c1981e178cb5fc32f25b619643778c99181e32b458c933d10324814a8895b51882578c6315527a97636746494cad981e32b4a938c63260317dca254cad995a324c2ee92cf063208bc64c832f15622df464d8605297647b4337882f190e1f4c9805527995a324c9678319266204ec33f83a52a4e16ec2fb85f51932321c3379249103248142548405080e1dec620869716fa52ec64d5527995a324c998813b054208bc35d96c11932552c0db81c9190e4924410881924724814a93954f0af6101cb5f56c18cfe127c99892cf054208bc4ad89572212070c19b833925da44dc8e680fb2cb701f40134cada59e5b14304895b0be2255c6568c6309be0a8435d860912b617c44ab8cad18c6303c998813b2d820e94b2d92cea5af4b5c25356c5865e326ab61c2250ec15b06345868d2d7f3234a3a8c40ad7b129c1d28c0eaae71ae4ab956bb8c8e18fc191877722c15ae6b5c91948aef15dc9778570ad73479418256b7865e54429b8c14526e2191c25256b5a3ca4922656ccad26615ace0db9234a31f1a1c8c7416382f2058ab58c6030ab55abe10f813d2d115ab60d78236ad5704f4182546f8d0a51ba656ccad259d5aa619e82c2ad4f1bc45d456a58de206d2b51c5850bfe09ec9e156a183364af2b4fca8f064e2d62b4ec32b14b15a6e196832514f553e634194f8ad330d94402c57d10094a2e410881f0d7e1f0440782d1251553e6a7c944ead2f44148f65695978a05045b95693874a4a72b48cbe502822e525abc14116ad5a3e1b783d8a75f1a0caf593af289d435e86b81751d9d5a369c9818ead1713649c0568986420c0ab43c32323ed41be8448eaf04d641bab42c14f27a608bc12f568394ca0c7c53c423b8b6a08eab40c0cf27a559fe2698fa2a15742ac828567d827a100432092a8acef0cb4564566d865652eab35c5fd23ed599613d8722acbf041439955e389ba48daa96c57b225d51b61b89484a6e743fc906937306054f9e27793e6891f1a3c24750f5a40a452487a54618d06508e30295e2a7cf0eb426152ef872a08542d052d58c1a51b2948c1ad038e54b2656c30d2452552c0e191d097c31a142ed857f25212f7e2ed855d28c246525eec4db27ce1b525edc683284657aa5e5c57f0af632b211dc23b07812efe3ad82b4976b57ac1f49144974f183c1ec4b3f810649e223fc5fd08fd0db61c98376831f59945e5965f177e104c0cd8b3f17b60eb45d383e917ba206441187310e12140c28384cd09ae136424184c3176a2f84acb813b0d2e5444307836d08f60c6408080e9031e0294977949297bb2e9cb3b966b17bd2cfeb3b8bdf2cbe2efc5d385e72cca2f2c0cd84130c124b545da84eb22461bc45f084d92cda1404281848307ca524c041814b01d211ec3408bdd167e19a4195935aa5ab2e9cb328bcb2cee2f7c0cd84d717ba442c24292d4acf7020c0a5566dacca2f2cb3b8bdf09b21f1490692770c6a59b2b3bc6f5174e2f6cb3b965f177e131cb328bcb03360fa428187c3220a597c5df84132cca2f2c1d6912909762ed4277967117c159e6899917cacef597c5df9675899a4bf2b31c28f2b99597eb328bcb09a6597c5f08bdd0d06598c5ef92bf8cd24afab31d65f17c22f74341966517962e9c1d286f517b617f4b31526d8bce18fc31a926d245d597e5ee8ba7074a59945e584d3263a1eec411910b2cbd599637b8bdf0df22f6c2ed8bdd0cd21bcc5f09665255e57aab32c6f317c2137cb325673827e3e8ab35d66b24ed59c626a966f8d1a485ab36d2b92cd719a45ee56698826599e26284baaccb45345df56638bba13441f486d3105e20ac418879523aa1c24b30c3bf094e0564281565f8dde2f7ab2ec01d0042054ab2dc4a706324b5ab2cc665049212cc0a95657825e45c2b2ac0a12a5e08d418a5653803601ac07f46498d621c2c2038648aca30dc434d5645836e10aaabed57d0c2d58fe04080a0ac7b1a6c3bd5235aa4e48d4924560b870a0e243d44415888610541b15607874a1f92225c3250895572e2f295ca86b3))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac09d950a92ab255451e8991012e255a4c8c9550d822f8c2c78c7713262644a97947892af22741d981c503360cec6fb43b392aa28f43608be30b1e31dc4c98991076654cc44e952f012e386a1d9c3b30b1e31dc2778bce87671b045f189910b1e31dc4c9895721ee2554596952f01420ecc0eb84c0965b255451e80970d822f8c4ab81d71c41255e4aa8a3d0d822f8c2c78c7713262644a99889d2a5e475a4aac6c117c622744aa8b9312ae42c40eb90b28d9f17dc36749578d822f8c96d86590b1e31dc19595b5197d25564aa858f260231da4aacb93063222743608be3045e32f42f3832f197e4ce49ad866f0ce2329c59685f526620724aa5489d8d822f8c0e284d909ae32fcb5b8c528e3b025c38e92d08d831b0465f889d0b1e31dc891813b12a922764ab8cbd113a20ac87f858f18ee1b0465f944b0bee44c451e4957913a20ac9068956913b1b0465f81c518a6135444e495595920e045c946c18d8204ec4aa4c9989de324e1d68c8c8d83163c63b84ef0d81256e14f965e8e671a5c20c94588d832b2430786c12a220c645c9858f18ee0eb411287f10ee61d5435f95ff19624d0c30181df04ee157c05295ae8d83314c4aa81c50e661b045c94733838a314c26b8ac90642255411283391726480c14f9335020a256c399826b1eb525564aa858f18ee0eb42c78c77191b104c26149558b1e13bc63b46c1863a135c0828c8c8b1f25543778cbd0b1e1eec41189568b1f25540e28c9317c60cbc36084cf0b1d1b064aa8c9317c60cbc09f86c112a9324e0a181c517262b243ea84d322b1227644e8b9292ab2f3c0e28cbf09a2255441591d526d5303eab7915c838b07145c947ff8dee029a0e2cc0f0d1e029c0e28c7709be2b249c2882b23aa1ffc05381c518ee303c26f84a7074a308a607cc0f014d32369018f788fff029c0e287fe81b7180c06d4c8784420c8c631c60504e931062fb822f26fe1b3a0e2c4c50389303e3798cbe979f59dc65f41c589ce071225fc82b0c764dca0e2c6f3097e1bdc65f8bcf197a07145969677235625520e2cbcf2cee19fc09d951f132626444aa882b241a43e45f18149028e483c150802723120cdc16281c52492329a5e7c4e12252314a4abc9570d892df637980a6963305747094ab1815a4a4c9904a2982d23aea4adc327020a5b0a4acc60f07c5255e2f38c2292ab1fbc5c947ff827e31da360c4a5080e163ea888c5286d717742ff827b0ffe0912053c0a719260dac36040a78b1e326c2fe80a7179e2554a248b7c92ab029c5e782251561163e1b5858e8aaf0e441bb436b814e2f3c1b585570d891e7e09e82e707851c1635c958b09851b0637a8c988b2314bcae1458f8dde32622abc819229244445be43c3844a5a221dec3c30b4a0ef22a1c5350a661672204c5e72b050dae2f38c0e85eb5a5c40c42e78ede209436242758d8209d431d93ca84eb46cc31a86c083b31d3441086c481b70c6c3ea81df248209ca053c95b12ae32b46a7836b28122ac45be80a719360cbc18882a12b764ec497f40a7995a28a41b58ab1043e2df46a7895b12ae1b4430280a7191a077c06d867f05420c542e485cd0ba64c8c41787550d7e09dc3fc95c9014a324c1b283e30dea133464c8c0f236e318c89194532c79036e1b58b7d16320a6c55880a7191a077ca0481f10d1e18146568a29043e353c06d923305c24c8c417875504ee05ec7d540db9562181441693228153086c17d40a786d6502405480db014e2c6415083150b92076415b82750ae50ade33f81ad03d20834162427586d60a8433f8cad2812077419b82c483bb08540e641d986d62df40538b190542255c4ad867f269a310408284e12a522ac43029323105a1e8c919868f1a9e0d9422c845b0c8e101c3f682dd18c60764171947921fa0bd497683c9070a0e2421d8f7c814f0dac5588605264620ac906882f247220b46568a290152321c2f2852f16fa1a3c357829b0ce64e3c4018579014e53c432c8699062a31042e0840718c6512c99e8c98814f02a46438673195a28a42f2836b15621814991882f247206e42a1938f070e2df414d882d24661d542ab868f2812353c4ac895503aa07a48c687f905c20b6c0f980a70b22045ca5540db8152321c1b594091a9e32b451483110626196415085c92912549c58c40a98a76155c1b58b7d0d1e2ac43028cad1452087ca048d4f12b6255c4ac8955264620bc41687550fa61e8c15b8b190cfe0a849a68315188254a42e4823509c204141738c930bbe09ec3fc861b0c3209d40ea81dd03b20e2c2bc858f015215cc1b8879f06ca009c22d80db08121c12173c36b05420c5411a85c90b82255c4ad867f281216542a7854d035a48ec2b986570692009c07d80f2856f2ac43029323105648346568a29056e1bd48908c98856f0dac5be829b15621814991882d246620bc3e987550a76155c3478cad1452087ca048d4f12b2255464985df04f61fe413a81d9014e1834ad88c41020a0b74173861b056e18629d8d40906220c4c3288659055217042e482352a6252141a48026a31b2df43478ab10c0a32b4514821f1a9e07548c65333854e08cc18b532386d62df48a884e109be31048918c6286d732b4514836b012e303a1b5ccad2646318c0a393b106d606b45588b7d2a5e3804b5e81df1c1a323416a8dd92bfe480a1b5d3b10616) (ReplayFast.packedGroup 6 0x14ac28b8da707b12ca669a8d3b0d4234b2593c5351b422ca40fa8585164d33d674d8cf49a9314cc29a8d48a3af14dc299943aa38b086c8c14b298a6a2ca46d04d559aaa029a317c5e52441166e29985350c5e166a895c6f9034d344e689815b19ad34a6299853700e60d8a693c5330a6e369a692c33b0dd1149e293912a88ab34a4227c455089e114469244559b4a1154693518d8a6614dc8afc07d2576027a4c7c04701d2263a74dcd871a8e3a6a287c50f225703547fdc137034d3f962e6866106760c3a7bec5c30b960f7274dc0a51b0e170c2e585330a6e0f746d3c38f06c5367ea5f847c9b1b170c1ef4d778c624fda6b4c1331acf0e7424e4d5d8dde132a6aac5330a6a53026a7c0c507b9352631585969a4704bc92d4521808a1482678c5350a6e155a4e2c0e1006a011c8e285c30b9601ec1ef498f8a7214dc019965a858f198432682c727891f3e05980bf19e107d62be857b0389071e0e381f50f9e0c741938a7c8f9f071c18c85cd0cc20c3a0fac7cf131e026c0fa498f8f9e263c5cb828f03eb27ac8d581f4931f1f3c29a8b9114d2180c2998b8b173a178413c857b0c3258ac3fa41f58a662e2c0fa86610c9a0b144c747cf8a6a2e442998b8b173615f44e287cf1aee071c6b6826914d127168af89c48f9f14cc29a87cf29a62e723e7c5791a91071e29981c717161f3c5ce853517222e6c2be8d2304ba35266a489c58a662e2c0fa85cd0cc216ec32689c49a9314ccb598b8a9a4714d40e38b910a662e2c2be8d98938b096c16289eb131f48fc5714521806a14e429b808301c6009a0e3c1c703ea35e429082e915a114860fa8a550cc235e429a864d058a0b1c8af85208f9f14cc29a86f50b2e353c6cc4521a97e348a0e3c5350a7207c40e381df1acd071e4e287cf0a6a14e40f881f50b9a198429985bb0a6e263c652898b031e32ec6af8d491aba0cec18a9249103e1d6c6aa825b04be527c0db807d038e14840138b2b01d20a6c6d38d239a460b546b34d558a6a35c46a28d55033632d437c8c909abb14d42998ca50b9a198429c918925b62cac51d81d11ab9357e2e6866125ed35264e28535197614d42998ca503ea173433085bb0c9a48d492481b71042096c162923914764e3c59549c58a6a14e40f8853301361bd46a785971ada367c0ef83391476579c65a47cf83ea198429985350c9a35246af89c501361bd451d87cf196a165c162827b235635da6afc2fd0a6a14e40f881df1abd271614f85350a66329465d96b513891f3e2998535194a28ec3e78b2a9abf0cc46b44d498a6a14e40f88d4f0dea359c112829f0a6614d40ef8d49194a32ec33585e12c4907d619b8d5f1b1a07d418d8d8483eb07d42998535158e2afc2be8ad09b1b07d433085cd066e0c3c299853517b2063c2be8bea9abf07d4299853517162e442be8b9a83eb07d46cc4d5584f63df26a4ccb91736077c5684d3f9a7e35226a7ce9b0a6614d40e2956b1969351e2998537265134fe69f85591aa914862f0866f0a424922656c5350a725242577c5350a6e13ac1bb42918b761734a7085c300ee0a449d68ffb04b521fe466898f03be21fa562cd471aa929166558d4f165d0de65628aee83eb14d429c821b03da14cc2cb859d195a44ac039837907420bec19f81f50dea197c29985350c9a111c15e918d148907d629a85330b2e184429c823903ba3f940fa4a45948a290c51a8a3b138e2af44f541f59abe35146c88d8d1ab6359c09180c1008207d48ce47cfa71e1f3ca1b4d0782ba056468351ab8a6614e4710518d8b9a16ec147825aa25714cc29a821b2255457666b8d8707723632895c39b0b3934f66668d41047a34f20cac26b0329446e10581eaa1f301bc0368542a1ef0d442234ffb806e17342dd825f038e034403b44698a6a14dc23483769a8f351c69e4fe59ac635127d5c3e914553a6e29a8e9a9efb14cc29a95869ea3133c6364e9b9d3616142bd8cb89d3714cc29a953b195d388610881cc9a9f06e451f4cbf81d2535a65ec2ad20a932c610f9242995b0e7c2a14ca7a77a207a64dcfe51ff608f46fa4c77882247f2629c4d3094d308e203911a97c7179c334857f28be49da5f0c14f0296104c00e9520979f19a45f04959875a25625c9d1d5241a48bc31c9276965b0e4c1ce83d895932b2426a84db18c12b2661f84d11865058e0b18ac9165a59d46604b2da29a13341d6859909b23252240c04700961202564c163229a4b4a399c6592a71058e26681630de62f3426b8bb70832448caf9818f0e660d943778be5036a29dc0e293430cd2180c0ef855f0fba483493b8ba88e671ccc8914163865e058a51ed1c50d7219fc4c9c4130cc9058e4c9951102c61bcc2669349075a195c2619203036a13349fe84d7033628f45648189189a06d454b81df165a07bc036930325263a12596cfed28f63a6a564d3fd189a06d479e930303de3d4454b4a3d864e2a5a0b1c6f3099a253c4a98c3f2a664d248a1813b0cb206d490181c5020a131c64a8c0d0cd24b6c93b8a272a5e208c04b872d02c6376a4c9c9932a222eda4c9c4d70de62f324c8c6572691255e1d384aa92ab027c05185f129dd227606386c184a60d0a2c7c32b065a29921d9c4d309b231fa0e2cc230d822f8c2c78c77038a0ecc44e8955065e32fc5648b930c0a075c8a888310e6a066c1d684eb18a6)) (q (ReplayFast.packedGroup 6 0x32b444745518bda1542677c035006e33b633f91348aa300dc01c855099d3004449095b312f9339e33f8035006600dc6738141226a211440088d499cf00cc01b81c51002214a1dbc3b70fc9339641787d305d5338e2fe8618916b1a34369924709aa22c48a688b499bb19fcadb4cdb806600dc01c904b1c1e08f483c4cd9806a00e42088497088d33564ba85851329308e01a80390826131422444db89b649ca478c66b006a00e422184c50992238c4838c230bc2465446f882108221afc223960309d2192c478969908ed334e223841309953346174829b055d333e01f927e999718fc90b4cc98d0600d401c86692216207c40c87c1240a1a8c8c78483088e101420984112c862452663c4d12bd533162bf8968997f15e42c2857d12424e4ca0749359272161449a47e1a40a45243f04cad806e00e433d85558bda1552622c033006e025c6fe496b882600d401c867712d5263e29792308f9f019401a803900d2192c3e7496b898e11224a6c6f11329250e2bc842a8f9f195c34b849d088d1bb637685b526e11ec60c1817b1e911ebe748817f1c911eae33184488ef3192c32b84488e8b198c223473f9f2e4e7479e473d89ae519a39ccef12b123e82387d027207518b66e58eeb02b23b822cdc1211e0114fe34b93be8a33234c0de88d888d322f40de88c887f317842f4884c87c322c444582e912790da646488a105d2268a1acc4ef2741078e46f84db11c506fe01a8039092e110a0dec6752839001605d823d037a1cfc39c87790e320d64002809883470e3c29f415184d60a0a096c61507160a1a093c425086e1992070c2ad1e1d014602c83510cbe1934220404f825e1c3a026c0b90166013468d8cc5009e33241e7817319c5013e05c804d0c5a346c2cd8ce50166331488d8cd1079633642ac8051008a32fc027405180b214cc29a803712d214f4667404f817201340598cc51a36332c1e7816d19c5013602687ab1a55013602c80b30f56013467b83450c5a166c68185390a664eac676853d00660144057804f008e03841ce812d00ee0d6c105877d19de1e141b440e180661eac29c862d0a664eac0598ced009a013c0238cf700b2166c6818051015e0d4432f864d01c20544677820b00ee049c1f08ce682a301641a2853d06d21e1c3bf835a81c30fe41fd80b30f5618b42cd8d0303463552027c0b319ee0164316859b1a0614f432a865f0a6633a4027839d07f233ec23e8453034630ea027c0b319d20164316859b1a0614f42998535009e33eca5a8453188a156488d8cee809f02cc67480590a7a18b402780af0a6614d488d8cef06d215643c5896b0e8a05440f18cf2809b18b405987ab0caa197c6788391079233f4026847b0a3218c4a54404d816618b43d580590b36340c29c8533275633b429e8cf107220f24680844d009a014402783510cbe19342348cfb09f2111c246812701c203fc3d7843f05561cf411c81be8f5701ec05780ac8b370e7c2cd462d817e03043e78cd31aea01ec9e342c78b96170c3d540599b0e01642168d9280b3361c8eb82c700b218b41638d9903f61ec402c8cf5195a34340ae8cd08c5b18b42998539275632b44a647b1858e0164a5b862d995a18b2163cd871b2610ec1638d1919ea361c0ab8d350f62463466e47b1858e33d40ae8d18858f33d416384fd1b0e351c29985370f620d8c03781571a6605749e98cda8f6333d41638d871b26351c21d8d16858f01646c38d931a8e250c163898f19ea048c17185330a6e0d8c21d87b119aa331ca4d844d19f2518c6824cf9931e048c1718cc7293601cc0ab844d19f2057466c845326a2332267ccd07199533566c38d47058e170c2e58d4e998f00b4017802b241e331a4c7ccad1ad51ec66c38d4719ea02bc6958dad1a350b1e6938d8680b3361c6c98d47128633d429985371d36342468a80591b6636bc6729177018210ec68e8363005a0e3c6d48043293634a44c781571a7501666c38d931a12345467a8e9b1a8e250c2998537087601646bf8d7d19aa344427e80c1005a0d8c1c78d7b0086526c2298d2102ae263c69640599b0e364c6a3843b058e342468a8cf51d36250c02c803d1ab21ec427e8cdb018a33e202ccd931b0e10ec6a38cf51a1636ac68c8cdd0182463402c81571a65342e6c98d870876351c67a81991a1613f468b8cdb231a5322685cd931b0e10ec6a38cf500b2030469580c519b50b1e2e185330b7614d40168d0b1a320b1c3508633244135666848d150a6614d401e87b10d42029c4b989830df207d23d8ccdd018a33ea02cccf51b0e01643d884951a3233740ab918d1a6934262e685330b7614d429c81f31ada081c10081fb1ab2359468481cc9adb07cc29a85391b0607e40f68d6c9a2b364c68a8cf51b0e057421d8d1c9a2b364c67a8d871a2a057421d8d109a2b48d467a8e9b1b0e364c6a389432476345421d8d189a2b33d405c802b1b0e14cc29b86a11b4e10ec8d180431a2948d667a8d871a8e48d40ae8d16a477057467a52359b0e10ec6c9522192fe07d44b74d61840a07f41018d61296e360a907cccf296e33523d5c04b07b90fce1c483f30f561232669c0bf0172334a6b5c043008235aa74dc1231b4304846bf41eb83e607ac3164d2b818248f2685c02d005e342a694cdb31a5636a267acd871a8a33d469480c70b86172c2998537034e) (q (ReplayFast.packedGroup 6 0x36a13ac2751989136e339936e81c31bbc07043eb8b0a32c211fc225044220ea0dec6870c9103860de802912ee26a433586f5133616142ec887d0bfe019c03485a1006a08fc45183eb10ae559413c833d0c321fdc3c1854101c242821f5c063006e019c11c827b03720a5c823423f837a00a44bb89a90cd61bd44cd85850bb221f42ff8035006e08fc161885705c6232c13d8689288509d62c2857d12f9099e35885b6837f06e4a0d9436805306fc26d8275005217dca70822f11ae0c8c0de897104ce07142ec85c9043a559413c8835113618141f588070d021a2c3b9931f130109d60148853037e099c13a802904f60712234c89704f620f213ac8350052226c014885304ce136c014827500c6019c14b80370372410213ac1bd12e100a641a84db037a099c0df806500c6019c23482fb00520a5c13a896d109a223c13d82e920ed09d613381bf0cd609d428c827b2a0220f228cc06700ca0bec01b889710a206e4174904884eb018c1338067052e06fc8f6882d0f82019417d83290d06505c44b885105d209d2014c469028206fc194883509b600a42fb956529c209e41178849282e1462234c4db107211a42fb8cf888d3136c014806704ce01a40de85a110d2018c14b888308d21614846488384ce2312434c267118a09e4ab281bf04f6210241cc683106a06fc424883904f209ecab2884507d620f2424c68304ce06fc46a83eb112d20e626d81bd0d0620d40df8029107214641f5888e9073019c133806909b606f42d08683037e181401a866b0bb21614a0b861928860c8c3fb88830f0603842a0483584ce06fc3028029006a00dc11f8cef05860b8c41a86831072231423488410cd617642c2827b288520e613381bf00520ca40a088d5108a577c28c483599de08fc0df860510a6231cb0288d68c5f09e433344db8052099c4ca81bf00c600d401b806709b60a5c19e82c31142268c341862f12ea17d4a70822f07d62362317c66d0052540446444db8052099c4ca81bf0cce00a40df89a30c5e136c3f9462f8c5e00a41338995037e181430c883519a918be0148267132a177c31748358cf6201601b80392b32154c2eb952a8ff70ab4706466784f618beab2885489b75a5c4644355867a5592133c6f500520d54450826709b606e4656897489b700a437a835500ca00dc03382fb06d241221f5c29d27990d560df8267043e18140148cef1192512446c42758cd600dc66d903f0a7a1a92133c029006600dc37a880110a9078e25a8152837f078c0df423f806a00dcb54956483c719fc01a8037226a216c42f814110ed06fe0148879037e1bd443941bf90b200a443c81bd10da1abc2fe85d9037e06e441d85f712d6219c0de886d0a5e5384431821d045e16dc42f41bf805221e430881bd10da00dc033806910ee16842c2905881ef176c1918c62805300a407b86110d7a47fa014c1bf1846336401480f70bfa238c46f81e30d1a467a0dfc0290cf606fc21788ff11e223b20dfd14d005203dc01a8039088606fc24181e311fe19ec9d788ec805303dc014823f0cce465a11fc02901ee17f4611823f2d26465c334893c847f336493b8669124900a607b8819220a00a433386350ce2336461191b504ce0c8c13a88d119de2222014c819220a20843e980f70bb617f401b8039005210ac33d95990af2336461185f50c32099c13d8275109100a60148819220a08fc66c8c2304ce47b4456827581ee47b42fe88b484cf03dc2fe88652d26219a11fc819220a20843e9923901ee176c2fe86af0cfe2164447889b0b0a4edca5086190c2e0ed41338590805313d411f867b06aa453440f87c110421f4c07b85db0bfa18440148867127a20e413a89350d06113430c86170d461a9413e827f07ce0494a4d4355847e19ec1aa8819220a207c3e080f723da21b4a83887686ab03dc2fe9693047e19ec327864b10421afc45684972c0613a423b8365118e22f440288c2847f206488280f70bfa336411f42759032441407b85fd04e908fe611823f04eb219c48a91ed116908fe40c910501ee17f4b49886523da22b207bc0f7047e225c338862f24ee2064882887323da231211fc0f710e61814317867f047e336461189212d2624e211fc0f7038a19a4341867f10e6181431786d1006e00e44a79277199220642bc910508561b4c4b684d5197d03de65682750ff6233c31788f710b220ec43691210372208491c9127271e0d542bc80f710ce136c432939310ee572c43840f79076216489088210e9a1e5441a85e7006a00cc0148037012e306c6228dc9047e16d426280f7040a0efc43483eb050d23de46788f7109a492440c910523da210247bc27511ee33c48908819220a47b445e48f78c5e025c9248819220a47b4410874d0c5e087c2f382470372220213accad19de33d4467862f195a33bc2f3860511ee2134469821f04e923de6778ce70cde48649248819220a47b445248cf806600dc40047fb8cde19c4678462f806600dc3178cf311ee218c4428847119e0c8c3fd48cf995a23b42f08863006600dca7b87fb8ff6233a67cc22f29c133ce3178ce719e5318e1128c6299cf00cc01b880119ce2102679c62f19ce2312317ccf30c5e23da13ac32304e918be6568cef0c5e33d6436885f10b619bc247462f995a23b431788ce99e722148908819220a23fca30886299e3) (ReplayFast.packedGroup 6 0x199eaf5924f276d19264b286490336183402e805b0092069c43f8fee8c93011402583dd075a2594317c05d00b6011402381a724a2066c92945b78b7216fc1ee455182ea061c7a1415183ee4a1c0a84519808a011c7bf8ec502de140a272c17502e2397a26dc00d046635ca234c0e928ba4a4a1e8c3d707a21752164c67f059104ae0958109021a11d4a0543f9a26612721adc5d90bb62e221a2c34506f60d6a1fbc07d096205321dbc6bb054251d21b4c06f00da167a1aac6830d1631c2162c39d1aed09d61c1838b21b109c63438485289d09062bf855d2af21a8c30c82eb047f07dc1c481250186526a0aac3e90e16133c90287c3222d03862ef821f04f60902034c29b05d2136a033c01f02a9019633f82c480c702d405d8dc4806f046408b90a2806b19fc15282ca80671dd43b787bb104a12a42d286c480530cdc96d40119d023fa41358ff2801f003402391fa801b0034007829919b9003e00780330cde00a401a80111196216c01b88412d461bc4462403786aa00da01cc5b90b92098201ac035001e00cc33785e110ee231c112831b2c49004601a8033001e492440c91490072207c3e0803705c6019c00881e90cde1f5434485510d4900e643b87d5118d00d601a800f249200ca01ac00d01c2229446b868910be00a446d803705c6019c00881e9001e00cc337852f0d5a19fc01a80391042207c35f87c110065424202818f2ada15e43548483088d00de0068035006e0b0a019c0e10066235c070803310be00e400688d325be211401b94010bda235413d85ff0cfe154c2bc800f0cd24f0a019c00d0052019403180350066004401b803900ce01a411f827125be25e4ab281e9117a0b0c400827906360b8ca87896d2ada17fc324896884e308fc006803700720da41389401117a1f543b7882512e24f5c0074271847e003c1388841108e214c3ea91e5221509c61b4800f047e004403381e9076e1fd413a83f70faa1dbc41291950cd209c44b843f7917a17b44624275801a19fc014806500c6019c03486110bfe09ec30c88050af225e44b8956d04e90ede00790ff241a1f548ca8669118d08fe006803910da4b7c431823f10b61394007910b10ed0da6007800d006e00e42eb940107f109c601b8039001a50042f6800f0cd20712070ccef0019004e1388fe6801f0034677800f01c2241c43c88d9044a23243ea87730e9a559442a824501c2003cab2885501c221e401489b104f62532007c00d0026038401c92df001e0a3c4ca401384f203844838879001a215467788d91192087c122876d0fa9003e07088790c5e03844ba861100ce01a42d080e110f217fc01489b1001a00440338cef11b207a44648225063655b43a98986801b00a4006887d001e236c07089b108d214643b2899a801f00a428c800d1336003c014887d04f209ecab28856801f00a4006890f00521464006899b10fa17fc234806500c6019c03489a9001e00a428c899b01c226c42ed86ad10fa17fc2348063006600e4033829710ae087c8908d6f2102381c1db8820801f08bca7088cb0bea0fdc4bc400d801e003443b400f801a0da4009827904f65594429400d86d2004c006827901c2199c43c400d8ec611a4009827900ca003c006832f2aca544441d810b10ca448440f875b08d219b4032803300ce0bec42d829b05d20414157823d1bad00361b4800d00c602b43b1801304f209ec197956508d20194008806703d20bec42082e9064e16da3b2c5db2b811d8e1b4801304f2038401980370ec621e413d825910a91d8e1b485db08d219b4009876505361d8c9e7885e8ec7176c3b28279006600dc13d876304b221123b2c85b2b8222923b1c31b29ed0da61b48519038a21cc009846900ca018c006801100ce02b40f488c505f60a6c17486890b6e0cbc46a88072a3a1dc43b18ce88b6f3a9c135906686d3146443983271189004e234851900260c641b48873065e231446a930f100e036c3b88ce92466041434982dd07c30ba40e2436986d2176c009831908d219c41f085b7065e216c42f829b2bf116de2ed83190ce253dc2ff801100ce0cbc0f488a505d21a24a9a9443031e15e4ab643e1863221dca7b832f11ad004e37987cf0c1e003403180ad26921334ada951108d20da43388519006e00e40098921124a219445685ff07ee4f0c4a1891880270194007810b00ce00440f484690ce20f84203801308d214640e28873118a0ba43b24013802601a42ed9197104220643e9920509460e8c2d693c30c3615e41f2826307b90f8643383e10eca22c21b4c0e106d2038428c899501c221e4032800f0b6e13c4494810b0dce23243b2c327020a3d5c19e8f5e8b6f03840068063015a21e42ff860f00ca003c2db8319065e232408488d90c92261c34a856b066e3aaa324c6910ec916de37486f30f9d11a62db88590a320194007801100ce0ce419b956503d22204084846924c516de01488a30de6223407088a11136019400780692a22222424e810b090a135c2db86952b6a222c93a88848b6f003403180ad1136146444b806700d2224c2cf857f21aa3b340c38f868aa300a443e85790afa55b443845198052146437889a88a3300cc01b8801005214643788857005221f40328063002200dc033806903d2232c17d82e9209241940dc81df12f215444c5451980521bc445140db844a)))) (q (q (ReplayFast.packedGroup 6 0x290c5158a0513d6271c2c283e92a0e17fca3443eba44e30646138c2b07d62a3a1b5c21f06d5237e8ed81e891b708741178a4306d62b4246bc17305b9226e46b86ef08261bdc98086f5098e512c38f85bf098254bc46d8b1d13aa2cbc5928b33012e0fa42c2819b1c6a38b46fa80d51135236e38f86ef038e0a843bd86790d020cdc19d833910520194a5f81b722fe236646c8c89156a029c5158c97170209ec31780971bfe0b546ea48d9833640147a38df51fde0b5404b89ea91af1bbc0e388d708261bdc98086f5098e512c6088a05184e2bfc38f86790bae1dec60c917f066e0cec19c8a8f0d0230ac5ac8829033617fc13d866b0b0a510ca5f8fe705aa3cda46bc6ef098e2bfc33c82a111ab0cdc03248d3898e4faa468c07324c1233e10a821b0591232e2ee83e9225d232614e898e918f1654ae848c5a7ea1112461c6010bfa4cfa1bcc379063e0ca45244217842e084c12c48c186c619ec22248bd81a25532001c03f00060dfc93e48b982320dfc229848c916b1a0c26886d291630c54a048661055222222d4c5ad0b525762456c3a909a24ad2096c2050259168e1d684eb24e2532a1d4c4d110621b5c26888312cd60ea437a85a2914b0a7c40e45a389a220c49cb88230b451fbe32383008b471b5c8fb87ef0c6a168c8ca8b989147049417948a1874a464493b489d8cee111a44dc39f080507662f381d91835225e13d954691271ac4b03489186be03ec013488f81fe00840e5486f805600c47138e0f0d423892427ce291c0a156471a474f805600c43a742b38bce0aca3e6c601248d1e6603e814a8f1f47948cb42e789c204148f482e68e5f01ac9e942e789c24542159c02b00624e6a0afc15f128e0b9c37b898482bf0acc49b82e7130a25fc1d684c70b32057c89484cd0e5e24740cd87cd2579057e1598937075a0b9c4c2802b005a131ca85813b0336057a3a7c3e907790ace3c7818f05ce261401886ef0dee1bd44c4897f128e25ec26895eb105e20b491c874d0eb64edc4b382b3109e177c3a7886e856725fc017802d11820ccc448866d05360aca3c7c2e7130a1bbc4c4897f028223021e0c64706090cce2fa833285cf00ac01888ef0bce0b9c449893685cf23bc2f382e712f600c402c802b005e1e3c41088190f2a1d348a483c10b6a091c4278d9d111e063a3c7d37d11dd0b9e47782e7126e176c01580310d8a20843ca83bd07d245344a3474f805600bcb1742e78c220b9c0c785db005600bc01883a507821e3c3cc8795240a1d3c41092770c7219c4254889102760a849988315109e0874121827b10dd0b9e4bd85db05ce223e447886e91270e9436291c30781223e3ea88c0801b00349d8488d801a28f2445c00d17c122260068930910b0034a3c4883801a5482440c00d23a521fe006952287ff00341ff4565801a159243ec00d210d21e6006906081af003406b4877801a4b3243ac00d259521ce006945288e300342384871801a48a2436c00d24cd0236006808c90d7003490a4869801a4452433c00d22a9219600690fc90c700348f3485f801a474220bc00d082d216e0068b8c90b300348b44857801a4422013c00d004d01de006807690ab1aec35c814e90971814425485384be08c4117814a90135a0c194832316851e6e32f964d00b1182e472860b10111c6e2f0866b24924a2c8f147198d6e56f21fac00d0cba0aa4153822f126102ae39293e481333d949018fb680f301e405887190e361e6c04c80ab04f60fd2428c31d12b52136064889c900b17fc40243f9826e0fe20dfc221037d1cce33187328477169c11d484b8d1a2f723aec6730eb91db62e8876c89b7022426d48498252069a423c6052d75211626e930a908319a45ef483d86f6546241dc2a100c914fe276853e9073102c4ab441b8836583a41ac4ef12b120a633f92ec8ef719fc3bd42cb8cfe0b2a40ac67f27b120362d3957a900f19fc94a48058bbe50fa3e7d18122dd1db62e092988ecb19b4a7f47638cfe54a23a9c69925a91aa633894048c1719b430546498cda4e2a317c66b2841146612893a485eb0bd493b4019808a012c1ed84cd0b6e192400c84f3075a0f74304860d0a3221d4491940f065a2034416882b24664834317944b132d0f0e09e83c28c5f0cb4317863b26ce06d2317d27711f514663248019009601141ed84f3075a0f74306862f0a32245c435894b102a20ac90686a9232e257a354c917102a20bc35f86a90e3e2512354d4f511711466022804b0b6e19241ed862f0d5213348d2882b241a465c41887092206146448546a98c92012c02283db003213cc1d683dd0c1a247cb3888310e121334354462f8c920064025804507b613cc1d683dd0c1a133431a862f1296485c41887090d531464479462f8c76192400c862f122e21ac40a832d105a48cc9b388b88c5f18d43248019009601141ed84cd242e20c4384862f11c214661f485188c5f18d4025804507b61334324921710621c24266805d00b6069c0258047033640ac7a384530a01006600c91290c5d0dce0b48e5c803344a4324804500960f6c266893311d600644a9860906e6252c1d2886b065a203441591d526390066022804b07b6133400c43738d32561200cc00d225224cc00b8015003221ac354894b0c1a0dca354c32d0bba17f41d286af0a62203441788290fca257c10f959f1095) (ReplayFast.packedGroup 6 0x1e4e2ee82a1074a0ccc3af96550ce62ad451585ff064e087c09f80970ea232441db84f31886101c26e8ce10fb1182e41383a50dea01a4377871f0c162c745998b25165e0fa40aa84d30d1219ac2f185850cee50f4583835108221104241944f25d613fa305c71f104e1bd437782a10cf24fa49f58339066e0cec2e085d710520194a5f81b7035a182c99c965511b1182e150831502760e943c9860b11d51e4e15083a50d621a243398792904f1bd403483eb0dde31fc6038c65162631ec34482a10bba2aa4466871f27d631b44138a20919b0fac377806916262aa437a8c7b0bba0fa415086b50d9a23342e491a7062a0ce419b833b1052038c0a6819b00fa1584510827b012e37b2466c2a1038e23342e99189062a0cdc8c0882911c7038c0a648cd955217fc19381c70baa45cc1198a210ea209ec63a861b0ffa1c24ad98c3909ae445a413c585041e1fdc44b479399122ad451585850a5e17fc10f820f0e291d7e63f80a71856182c47146ab87d61bbc0348b13163a0e9446d83e90dea2cba339c3a507d2236a107c66b0f061f042a086a5036e0b8c032406980d2083c19d833706721bd437b83eb0dde19cc3af86ab16ea2d644718b808ebf1bbc1f580690dee1bd41078339066e0cec3398c7f014e30ac1d983a5104d1aae37783eb0dee1bd41078337067619b417486ab180e309c6088a8f09a654d461095152b662332355c2e90cda0a6c37783eb00d21bdc37a820f06720cdc19d86730d56319464b8ab5074a177409f875f145608bc8e59137036e023c1df96210f251aae174866d0be619d435a951511be1aac471c3a511b7134c413c13f0336209c25348cd89e64d62355c1c718f62aa40cd95350022400463a80cb0c1a021a339c71f0be619d435a889b0c1619b4174889b038e545446f86730132301c6088a8f09a604fc0cd8f930022401c18683d08ce731ec64b81d709a64d6204cc3e918ca2ad4a9a813f192256cc62184f3020a137404c460b814e07141f48c2a8ac308bc89b420f80d219d437a86f70be60aac1f586ef290e1aac107833d0682158489d92db051a179414c88df27a606dc385860b11360ba4706906521323ffc0ae82d90ce6525c7ae489b972e2d641f48b808c1719b4305470ba7ee018444d460b9b1e42b46c58e1520da1c2c8078b75172e2d6453483a50bba05742ff826f177e1c522b0c0690556083c19e85f3290e19d437a86f70dde54dc9fb856100922334478870a8ac3521c03485f30cea0aaca9b820f0dea122c2a791572a620d7c38f84270dde071c35a85610cca0aa4013823508e11586a4380690be619d41559537041e1bd4245854f22ae086437b93f70cb215842b3830f052e174c42683dc841f01a42f994870cea1bd437b82ab0dde083c117953711b619d4a4385f311be5134476944d0c15083e03485f3290e19d437a86f705561bbc0e386b5061e0c4c15488e3226e54c4a9b835f11b623bc47880272302083c305c60b147e3eac502460b91e6309c5ac860b151d23ce04b8e071c2638041348acd07d22ad2478c913133e0fa44b248efa90e17cc33a82ab11de009c024805d119a30c438548ef8556521c2f981c70d6a460410788eda10a42b48368e1504d2271c04b8a8e91b723442018c3101aa0d0a355c6f50dee0aac1f586ef18fe029c0e28c2b07d20e9446d831302761aac471913711d7290c3af8ad091c74f4caf286c08d571bbc0348c2b0dee029c33a86f5038a0fa42f988db061e0aa45cd89ad290e1ad419e86ab0e16226e46880d727ee0d8493d470ba13642b4168906c8d5711c489646739e063bfc1688ef88c3b0ba434486a68c170c9c13d907e837317741f4861c80d30aac1f586ef00d206e46368caf171619b41748c190dee179464486f5059a32ac55f81552a6a312c8ef8ca4837301a415586730372182c37a81c48c171bbc6158ad10bca06dc37b80a70bc62e6c1f58c7f045e0fa42ff94df1972182c3ca87d32b06186c317c08f04f244da305c2cd014e30ac3dc870b23be316a0dcc0690dde06e430586f5172d182e2f281b70dde19cc2ec85850a821e0c3fb86f717022d6453483e90bfe185a0dcc069037206dc2f2d1cb0bee08bc30541b98d120ba4317806903720ba414d86730bee08bc15585e52396182eaa5833922751796166852f0dde1bdc37a8c27192e06f43558c5723be32d20dcc68905d206e40db83eb0dde1bd42f241b987d61bbcb0491cb18f609e4ac98aa880d30fac377860b037231b463f80690dea31ea2f2c62f18f506e630581b90dde179437a8caa8bcb1bbc37b8c8918320fa41b58abe83731794358860b0dde14bc37b86f5037230ac0e283a5012e201456841b985360ba40dc889b192d06e634482e9037219cc297829b0c5e309c0de875d18ae15e42be93948bcb1bbc5c5860b0dde179437b8b9b17022d6437a83a5172e025c2c283e9271e1f5e3eb83be8c171bbc521860b0dee28aa305c6ef13d60fac3778a21146a182c09d86f5147e541c40591d5140a0e94629460b87d61bbc51094090c161bd451f460b938e0ba435886730a5e16143059535080e28ecad98a148fb31ac48d0475f8bbe1ac410f85ff04f6186c3fa91d52be21fa2034c585271e1f643af806916e9226e2c2875c87d7226c37784c70e3e1bd437b84132602512c2df85d7098254bc1f58a3f146a)) (q (ReplayFast.packedGroup 6 0x1572008c00d00d2040c38f84c72a2a1bdc0088adb169a297c0ed85fd074a4a745ae86af04e656cc5bc42738bba0e94336853104e604ec89d89df012e2012139c53109521f643db821d26224dea0edc3192681004600680690bfa040c34186f700222bd41d2929d1602293c19495a7105e20ac35f91d52bde553cb148b14802301a4081866d05364cb2006c06909a2040c2fe88b510621c24883801100d2040c2fe88b5105a1f043ad882f0d7e1c7c4b284c704e6521c00686390c8e101c0ed88e505d215e48d88093836e0aba006c0690e3e131c08189650022024c2d882730bfa22d441591d5105e1afc41684d10d5e1294324813b110e44ec525800d2bde2be2139c5fd116a20b43e0882f0d7e1a0c18c833b066e0ce4a8a8273027e22b2139c639080e076c47282e90c2a1a9c27e8ff283b72bc452595ef2b662be2049c069020617f445a882b23aa134498e401180d2040c2fe88b510564754268931d00d21c7c08189650be613442fe88b5105e1f4c41687c110621c2456b910707e20fbc45388a90e6a1afc2638675074e2964049831906760cdc19c9515027e066c46f884b115a06440c98501081a0464052927f05de0042049ca5907e20fbc45388a900d217f4341948704e614042428489169256cc5a8857f0aba156c0ed809284e7521c1d185a515ae19b40348683033213f48fc86a30d4e2d442bc82e30c1a46c41a191af0915040e37a86f700d2029c0e284d10bfa040c5aa83a507d20eec3dc882f199648ba081c0690dee029c26886750dea071438f84c70be64804417882b10621e548ea87090e6a115c57e88fd12022a2c194827306760cdc19c951511be04fc0cd884b0a0614040c9819107de0fc4052810300221244172871284e701a437b80a709a21bd40e2920110621c2441787951056475422b931d15160ca42da87550bfa521c481813b10962fe4ad98c1d03be255c0cd82730c2a140a481c06915160ca448186f5038a44ec0068a032afe30724b2c3a50bfa259445a497b9d063e540bd8f3a8c5b49143164979827a04fc5d849779e4a3e5c0b78e6c92eb25d40c0816b02fa39224bac73f02d2059c72947b18f5e1ec40b3816d1cbd1ebe4ba87b10f5d25d67318f1b03123e8a4b8ce7f1cf63a4c73e80051d0d23ee47d8e9c92db077c420455386be154a4b5c397080525a615c916c92cf15fca37496587d220bc1ddc5dd0fa61e541dd8a530c2d258e20384dd0949257e29985f50ba9256e20984c728ed25662f48c8692af47248f6494f81c64e8a1a3c6b107d20e9430d87f523aa0d1c3f4494d835e072a2e7c11f0246049477445c58b8a173c1ee494b8a92420ca464947a81651c21f0c3e103691ec60b487b0928b01c4b0a49439cce3e440b78f1e927b3b8c7cb815d1bc524e68108f1102ae3f3249bc10124a6059c0b78e76926b01d420149339266134426a8a06926728842678a149263008407f491d853a2472494cfc71f920ee46f1432386360c8c5ac40db84f6036a492c15b02b23bb2491c0c900ed244e09e813f177923ce47989131886137463249219c663f640ad8f188e3b04f40cd871c923b0a6c59d49198f2a47543848456922b4514b3541b183620742489c4df185d1c5638a9008921f386c786815d2029242e29e83ea920f01bc03a829691ff414c11e8e1491f73a5411e8dbe91ef06d4195831d00d22f9a479c4d909ae134c61c48f186560cb452348ef806200bc0158dfa91db23b45e995fd170123b64768a7106522cea476c323063e297a475c321065a2d1a46dca7d0656295a16dc68f05b52366812853d20312336798816f1cf1099e11085eb04cd209e573829b16710f0687f91d50286500c25285b507811f2e33f82a10b251e4e3049492891f19c4247475f89b259aa39bd05121320ab4781471596323c0a22bc3a50bba0fa4b3043eb8e2a28cc37b8a2313c2115c51a86f5145e13640cd83eb29d51c564f08457146a1c5451186f9146228bc334966c8e2b115c51a89e10d1e28c4334832b09b24d6c2f389fc8c170a8c0e6445788ae1bcc51144578dde1bc45198a310cd2115c4f8936d1032452488889e088af0cbc22b95111415115e22b8a19065e1bbc5198a310de228bc2428bcf2c3228b222bc32f0dde28cc51886690de24db440f881910461e8c902870909a6544450584070d0e121422b43eb90621c2428183e913f90756332844106a2016204cc1d523bd01a603486f501320fac37786b516ea2e5c53486f717022d6444d8b9b0bba0e942ff86b10542071c0aa8b6711f20edc3408b910a6215fc30b87f70fea083c3f48b8b043e0ccc4f54069813201a43778ae281331bdc377809900d22bfc54786f5184e209c6088c2b064e134c15081c7027e066c30584a7094a16942028639080e1dec5fe8699184254d4af7857f0ea20b8c3ee8a0500ca1f2c19981b70a823062305c3270f721ef435f87372bde06446108105076e2ff204cc8270dea1bbc1d2860b01324ce464b8acd03ae0c9c269813f0336236c25383e50f721ef435f873703260644052810507b6315c1b28375196a1aae30195a881331bbc1f586f5104e1aac3c9875f0ce61a24a8a85dd05420e943588c8912c6258455a852f0cd616142ff813f041e1edc3fb87152a9e225c30b8619044e088c205840d14560f9c1f6827d0dfa00a438182ed0131) (q (ReplayFast.packedGroup 6 0x3d7484c82d920c903e612b80f8946318445908585163d28be33b8448945b009c20b834e8f031e0433d81ce9207240c7754a238bb6517ca094a1997965544651497d8f024f744be49cd8a4a02aa4b8c9711b7102ce05989cc84eb160413a90e106f64372505c17102de3ad233ac0430ce927f610181fd1de9044e0898ed7022e3ba24f8c1f303de07ea4f0c377174d02ce05f80b2939b02cc06180bb1be526c6016802f005637224d6cff71ffa062c79b49a99352059c0b68f8c93533ccc0b98fda92eb18544ba49a387b60e4c4c34923958a34f41f5458b81060f7a2c3c393249509d61be82748b03161c2c585811941242e4858922933f19343cd499b82e205ac795473f97062f3c5c340bd817a1cfa3d5c6510f55229e4538e8a932f3f240b38f72932b05f47ca497592ea059c0b68f80929300fc4a4498f9cde05bc793498b82ee391a4c4c59f0b2e0854acd45519cb215447b949878c1e0f7c1ed83ab06ed25d67ea81731e55259601f8964816f02fc05b473f8e7e25d473181871e351e1e3c380b6930b3c7c0b68f5a9303059c0b881731f9d20ce08d883292ff07f41018fde8f0f030c3c341b1836207444bec5390cc925de0ff8207208d259602180411ea52526020803d1c95248e82682012151242e0ff820720b908469e282112b7e1e0247ec03f11f9236646c8fe2920324047ae49039ffe0ab47f04901855a3d32454c8a91f62061c78f48a9830205ec7ab478b91521e2a47ec03d1c9122de103848a8b37173c2cd48b59e5a05c47e5480d901a029a2c4cde51c3e06046e14113823a046c0898f388b0716342c48583194122b60228922915322a40b481671c6d22a676b817b1c7502f64ba897702ea05c472340b9863a29a2059c0b30172030470440b39bda02f47fc40b1816639fc0588dec910f221c74548a79e86062481848878aa24072422c16f02e63a8a419c121022a3b6205bc0b7276a3a82406c57f2b8d201673f8f3703123ff2059c0b9016636f23f9c3a109391e2e71c8edf02de3b523c3c0b51d150e3e025838f00ed1dfe0b78f2a8ed343ac27e90ee8eb316142bd8a388e2708f41f54675807a395a324c23d121516c605a80bb1b71156e0bb816f1f1914ee0b78ddc8923032c4b5448b871a1da2244c26904da38f21d3c33106850bbe018929a85db1adc35c84f2857719fc15d866485cf010401e8e7c85cb0b9483d81fd20990b960ff8203208907ee17281fb040a07dc83441fb85ca417c0fd907c85cb07e4103820320c5082e10581e885bb1a3417342db890a2112141c32d2d3909be5b881c52b022a920edc58f11e219b45ed41038d3211f2049d66b2bd6163a008d40d07b10036008800d0e3e131c37b80690206029c5848b69153e19b4049410380d200442fe800d0e3e131c0818b0f15b22bcc52691ed0bba0fa441786bf0fa60eecaf7861b07462c2c13d860d235e2732081c069002217f4006871f098e040c5b88c05154a47b42ee83e9105e1e543a687d32c6250e430d8a1f0af209e493d856106a2023c1de41038022003438f84c700d2040c0ed857f04de2a0452e88cb28822392137c57f0cda1a0c2fe89571696232c3fb87f50fe61f7c3e08749220a156c8c786a32c625284af5836516b6120c4ee8319099a461c96d41db8cda2a845b6809385d20a6c3b291ed0af220b48d8875b0125040e008800d0e3e131ca8a806903b649ec2bc8103150209bc8de943883b701a400885fd001a1c7c263951506a2076c54085dd07d209bc41787950fa60ef430d808f012e09e42b089be84df59c4ad98a9083b701a438f84c72a2a003400881038bfa066cb4584d9065a4cdc41883e90e121404ad9848517dd0046006871f098e1bd437b86ef00d22c3463081c516de19b414d868305d22a8c19491ed105a20cc3b387c103b60b7447286a7281e04042bc8483090a49ec61984270d32075c23d400d8dea1bdc377806902060034008940f027e18041378283074a0b6c5bd8329155d0b6e268936311690a0e5a98329151109be8f0882d105648cc8ea826f09a222b42538647074a2bec5a981db151109be58b8b7b155e0a6c0edc2e903be0b6a008c00d0e3e131ca8a86f50dee01a409f801116f62abcad98329109630fa008c71f098e545403486f5001a04fc37788f709a222b41d484070f76129c1d295b317ed0036081871f098e545437b800d002218e420381db04de2bd45f882e9050656cc6054283aa6a2a0a137c1db00d217f408183a504de0eec141426f80d2040c0ed826f050720bcb09426f87da0f9c034871f02061a0c2ee81db0022103420584070c8e190c31c800d0bfa131ca8a86f70a761e543e9889304de0a0c17295b315250b961f683e70bba1a0c19491ed105a48cc3e0938904e60b942c6827d19c50b961118227101a00c48a3427385da09ca141c683162a057c4a482e9155a0ca48f68765044e088c416858d0dfa48cc3e0870304e70b7408c86a684df1f4c35f879507da1774af7857f0aba156caa981f72a1a1e1c3c5877f0eb20d1414180972735076e00884070c8618e400680690bfa040c341871f098e545437b8adb116e22cc5a68b5d074a177452f95b316f2076c1f383ed04de204435f87d311261574132955284df15fcabc86a305de0bc4a4d41db8afe17742fe86af07760bac41787f70fea52843ef87e904de) (ReplayFast.packedGroup 6 0x580266dc32d14ed32fe5e0831f16dd32b65f3832115990afe24c849b057d2f762ed91bf28511b1e2ed86c69317556c6568f8902de3b3a466c1831d0922a64548cbe8f63050452f47af8f5e3a247a0817b1f351ebe3d78e7102de3ca23d7c16902ce395a166c7b10f5e23340b9898a8403080410381fb059a40fa4fac27b13e9266e07493a2932f266c4cb43f58cc20fd24bbd5592ab9252e9828bdc8b37046c2cd47b182761ec20f1c08b03c5168e2d19122912f177c44b4553840625da292c67b0aa5106e10a894a858b149416243ab8756106a66cc5ff263d33560e4929082a301040a84cc98bba55f2662c3252cf91bb626986ec825b030c0964be38bf62f8a65fce9f1c9a05f47334cb1865a0c9446d4cad82e605dc72e4ca3a1ae40e2650c16d02ee39da648c2a50e65321e2e58d8c98e337c411e8fe298c709ac7014c5389e60eb4a85497fa84a15020ffc97f1fba07fc7f9431b9012314c5f5831b1735314e4048ad0988b01b40e64943a3764ee47a88c88906720cc4a14c2fa36a46f46714c2393f209ec5404c0b9e16404c0ab8fc097c3422c868861521892f7e09081151ec52f760d681f1054601925e5c30b06612e369d2955e9633505430d4ac58bb2177c1f541d38c16074a4d4d13b25920c4a4d1c9a3171a05b40b98f2e93473e847a3817f2071263e06592929287368c60b415381c6054a445cac5111524de64684ca8ab7156cab447598eb20faa3cdc9a90f3520167ac909103123a823c3d0bb0772387205fc787100902c605f80b0908b5574aab92a5121d1e1e42295551eb50d2e0d1834b07b9103e2fa840e8eff0a9c01345b1a5260f7205fc0bf0b6102de05b878686e70dcc49b81690efd24de73981671cb1049e0938f2b1ce6061c7e44127926e049c72c4937830205ec7b947f39d263e940bd8f4a8ef315fc605473982ae3c3a2b7c06100ba127221bcf3f131e05a40b38e548727250c1c9816902ce39321c9ce7f02f63cda1b9cf431d1605ec7ce421184221ce21b6c393126e0dcc929412782fa3ad2055c6110de61c94055839d080502ae29480ab0ade10c41b681270ef210aa093c6f30ade04cc24e92a708621fcc1b684370a521adc37386df024e2c622b7c61113462f2c2b786f30e4a183c94994928adf1bcc39286ef029e132c197899f27fa15ba5e5c0ab0a52268c3bc862c971b3f640b38f88934714a437986ef01562e344d14bbf82e205d47284b8d8e4a10cc58fc9752abd268e37987250a5202ac051862c86db10c458f8425086e04cc30780e322e2268c9289505239a05341508863010645941b683dc965b17ec0c749a3963e053a2c5d50524a20534431858a8adf183c35b89a3010e02b42df801f165a0db42b74b51a05e3c540ae8e2c964b3d1c0c38e8e964340747a1817d1f392be67fa8af91df92c7e20994768ef34e7c307963f07bd156e2ad87791cc12c2ea8f91cc95f305747034af385425952215d0131c3205647e04127886a14cc093842a949f22b4a924a39829e18b2125c24b202d27367e28f0f02b638724c3d08b1fea05cc7aa49859472390a305c60b22f525f652790168c17182c16149758962132a440c87d22f51e6e7a5903d02fe3e9233ac03f0ce91de60b98ed285930a8c164442383f625943884393926e3cba131c9a912ea26140b981671f65084692a8ee502b2373a055c0ab0a36084439293d30156146c308842f0846084421686b7072614d4299865501364fec26584ef04c50e4e10880ab0a361c9404f808108460e4c2618d5c87270844055851b0e4a027c04082310d6e1b8c2ea85f70ef1098ea6784cb09861c142df85d301022204a17809f00da25f2108c0ab0a36184410883930d2a14d413146dd886218b21c9c0ab0422146c34a86ef0dce0e4a108c0ab0f36261c19c833d086208448bd865926910846055851b0dde132c30889cd0f361c9421182110072559c261929307bd092e70e815d1e1d08468bc80ab0a361bbc2658611085a4fec4c38423085e1adc10886dd075a092a4c3c6110156146c3cd8529130e1b8456b8262930f292c526834302722cb424e479b81561bbc3cd48ad80ea4fe23cdc51b0ef313bc2654399810e02f21c9d5b5099502ae37980aa8433086445640ab8c22183c1c98399018a1c94055964f013d0e4e1cc860f0d6e1de409987251ad212741c98b2d07b616fc2e580868ef31c944cf83990c2202ac131864b0cae1a543bc88c522a6261c5d383af0159098e05587250c1e1adc9a4833904b229340d68b2d0ade0f7c24e8087015a01c42fa801f0b42098a2b7c60f281a2e9a1ccc60f0c220e642b7864d0b9652943cd8d691a9d15be37385290c1e1adc06287250156027c1d794ef07ba09549b2858687331b7c37385290d6e2c2c21b81330fe60e642c3856f15e604cc2c387f30c2202ac392876d15f24b6458cd48f219e20340cd8f47204205f47d04af995f216dc0938260961714a4aaf4af9a94a3df2294c52907f12bce12c8ad7024d2b9e090918a881f00740e743998fe612741cc840e95af16ec2e6825e824f04cc07393db024d2b1600a814a94af3c1c0ab8fbc94a745ec3c04a4f9fea18548074a4d8b7e4c32525c5b92ba520ce2c2857f1825044e4198112947b066c4064a3b82664a0251cc15d1b8928d633d94069467410483b82ad1df90b6630a90ce84af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310e6218d0d1eea05ec75b4d0d82fa060472d4c3b987628a40be8e5e993b1ad4525809b010d1c4e85590510e26384a622d409061208d40798026988739d47e581871e5930ee0c08a2897bf05d40c08fa095b31b245ef4a299d763f3c0bd8f7891930e341c490ea917322e40b58a2891733f3c0ba8e788d931b244c08f3102f23c9245ac5db269d209e52593ac900717042e486328f1305fc0c28f3c8d9305ac0b38f788d5f05a40b38e50883f4c5c45a405180a20306060841f11e514ee1179662898337dc29d8dc689573aec7bc816f2045030606090cc883f0304978424781c6222a060c0c1048e130427986f5097212dcacf841f0cfe0a8433c8337188a1b2220fc149096e1bd438f91030cee4ac48fe81a322e201ac46880ad0b6d091e20f80c1014e1bd438f84cd0956171c8818677048e175c3578bd308a63192357c6830d5e57ac41591d50e96317c61d923718111d2e41687c1105e48e42c288070cc6568a357cbcd18c2114e0a18fc0848f567c05386f50e3e440c33b85d7048e2f4c632814308a5091e123808f0855091e3578683048e17f4af5882f105a20ac91c87d30f82475464e8b4d0a5e19ac2c293b72b46185c20283b51006128c56c8826848f2f3461f8c61162e289c6429399080e0884464874b048d16662c28806895703042cc84f288a7310c5e98c65163a30446448687080e0e9446487b7095503060608453018a10aa260c86509e5114e06084f309821084087836c8183480c20f8d0d1a8e0f4c9cf83cf2192404c7b690c31c3242f41c480c108a622e450487ad012e1e226a3d2032a8934366bb84f31a1a351a6bbd2031af635da67dc66f2cd92c9667d8b2526d135ee68684f29aef107c476833126d135d6337935a9ae72ef40a08b689adf09ec8444b4d974630440a08b4c9acb18a41a14d2d867a0192686c22f1a361bea10bc343042e0bea08cc1191a19349e9d783ea9a1b049479c4115824204547b0492b92563b225efcfa302fa3d2220fc41f1a590fee1fd83fd2305107e20f84f292d3184437d492b9d8a13f474744418cae1102427d0a721e61a84876441f883e35bc2e3c92b2a15107e20f8d6f0b8e0cdc427867922da54bcaaf484f97be54fcaaf80e312d2440c6b985c1066e007c187814a897b01cc17d441f897a35bc20f85c7109e0d0c6868679171a25148b84d0d9ade107c5efc5991a4d213e69384b709720cc418586c98e3e1ae4881867723fa4ac40ea884f0b72068c34d92931a1a01ac66d802522e20adc2b94599896e1c7c881867723fa2f7c958441f8b3235bc1a184bd075a1b240a48147290e009c20f8d6527ed1b26ab18d728b8f4c046b74599897a0eb46b783310b8e0eb42cc830b075a12dc1e688710d923116468871f23fa4ac46b9917112d6009462280648b8f1b3c2fb864f22e60ce41e685c69ae71c7c33b93292561351e06280831a8d3396672966a9adf12f437d4cdb80de57d2656c3e90505236e66d8cac909f440c33b92b1034616da3b4c769207502e605c88da86f323c41bc8ae282bf00ac427815e916f049445b4d6d822e3d126b5c8c323ed24d64688253126a0bea694d03b1da205bc7c544bd9a5612f42098d9d10ca051ca9792f10c120fec1fe83c92abe34a4a3e862710fd35961cb8391069d33862f48ce09ab31754a7796ac91d70c9c4754d4fa06a3e0c0b78ec8897b12f46954d47829634ee071955e9a1b0d8c0d1806f0b6112f631884bd1a8e34349784b57975a2d5c6144d0d8826353c33f92b1088a0e5c07e84b90d7218241fe8d0d1a75353e25c84130d7218241fd95631a7645b497d4d3b8686189c6828d3b2302540a690c66924dd171e35c84bb1a4e171c6904d47851e17c420986b90c1212f4ab195e101c6110c222867b28764ca43194d3da9ca01f48bc4d3b8c121f3a464c6b3119134d62fe95e89a6708f47f04bdf81c6068c288814b2652020c2db471d864a1c72260c3ad098100de5ef80371e8d34b6864901309f24332695d0c9202613f48614d279a56349c27c84fb21c534ae81a903909ee40ba694d285230647143bd820d2c6e1a6a116c22d004d349e87484fd21d912f62098c530979348645e8a4c9a3b038caf04d1b8d72484a5bdcb7b17a1346674881871e9134163108d049a2f17c48f54bed95a648b45f64d159f9e3c4c0ad8e229a234e7c050843f01020f7a686c2f700ed26164c28e8e99e32e840a08b4a993b32245e4814116ed2dee6788c9c923b304404b8a2a91cf325c5e6814116f506fe4738141169a277c56d81bf16ed1d7657489ef17922cec48e82e90eb934266848ef31bee056c7d14cdb864a336a685cd0b18c7318c134826d1b75318e6318dc09a1712240ad8d0b04d209b47324d0b9cda09ac7d6448989123bec1358e4086472a3c1918bae9a13342477381591ba134260ae81571bd1272e156823d1395341e5bf82e91635341631385d49a0706040c38f2e9a033c84734816f1f2533f61d0839d0c65239e5e98b1d14562e044738c8899f733ec0b8816f1d7133ee7bb81751cb9242e485820903f533e663e9695190133d602c838706f636a2354c3210d5133ce341866d29d60ba498c4cf182822dfa677c04500960f6a674cecf02d23f623eacbc115461f545b74ce799ce1402638cc711fed339e40d931a95b30a7c14e8ad899c317841f54cdd803a) (ReplayFast.packedGroup 6 0x3afc19c82bf029e3b063168ebba92e02f2751d4e3124539d619880bc857f3a9c0a782bf1cea302a15fcea70cee104406286f50d6a053c36694cf1d760afc19b8ea301460284037806d003e007400d807f164211c488e8363113a119405e4ea38cee031435a814f013604ac05e42bf829e3a9c37a86771d761b3420880c51d7e0ce40679549013e3a8c1458251003e006c30682bf223a111c1b18073021202f275fcea70dde0e9a75dceb5292e031437783a7195b0ce405e432391da32b41914ea79d4e053c75cc4cb08553ade1f081b5063a2baa753cea7029e132c6058eb5a50a006c754c253013d3a9e27886fb074e31c6067828f01452ab630493ad099637c460549718996302a38dce6b02de3c8a329c6090ca619544aa4489a99e1824051809f0be24eb400e801b00fe52d41e488890ca611f2136c26d04d2122225eca5f15662ab455a871b1555004e4b88c7104da004a168c21b097a168212bc2d104ae3d9c16a906a9d171044745931308f127d650f827b154924c64fa8a7c83df07bc0f880711261158e2b183689d4b01ac0404ea38d6a026c74f4ea18d42029a74fc0cf2a9938d62088e3485a3095c16982d11e9d3a76aaf916d0685326e19f955e8913122473e470f99361c3c1f54e9b8be255d274cceaf1f8206048584e59867610aa5c7c6830d1e2e3a5a2c41108f918f6476863d0a051f0e1348e588c7b1f0c5a2831b220a19a431e4e97824a04747844e93823a3a4a054c131015100168058005202d37ee0ff8def1fc208f48cd44f7a19613dc6fd4e019c023be40ae8fea97db00f474a40059fd63f840028dee968b1f143e1920d220a1b0c31ecb450c7a2fb48f68a7a9d2b09b41434e93822e3b6a1e2c3c508f103ce20e82a901e53a2e325864f08f5381670c8e051f813a26464838b21dd2e3e3458b8e9ceb567c6f84e738bee54ba4cfc99f2309117e233845e87970f2c23c43879cea39cc873838721b538a6021803d1c523b0474b8ebf292a3b0a743c2132a2a073ca2881ca80a7104402992089cf7068ca2a85969ceb0e2473a459b8b36173c73d4e7f807e3d3a734ce69202139c6016802f1ded046609181189a6740446998fbe9bb30e24738489b9bb23cea380d0af21321a8485a4323864623b444d83e90e0139ee801811d02423bba73ac3830716437a739c385071a4372738c385216d390e72190109cdf00fc01e8e509c2f3efc70b815b1e11046e08d8eeb023e404208dc12302363c2252bca57201d39a6adc8fbe9ccf029c58e8adb02822ba2730d3d30d8254ba72fd4e31a893976350831a9bb33b6c0ae8dd89a67056470b4a339bde34cc7fa42ad9466362c7d48e55055a363272cc26d1d31395e7de8f0702b6385272ac7fb047a3ea271ecf071c7a403a726ce151f7a05648074e4b842a072a721cf0902ba385a71ec15d1c2938de2cb824b156f15fc2c28ab69c6b525c719c43108f538a6021803d1d51389e1c4949a9c4b3ed477f81571ffd388e71f81571cd513de27c84f7201d0ab615683eb0a7a3c1270fd4872cb9054605a81509b1f3ed46c790989c1f104c2224e0d9f863c340ad8e1a9c13530c0e24e07887a327a702c15b1e15327e097928091b33bf4703815b1f5d156681288d920363fb42ac8c9e9bff0e448be4dfd845e22c21e0c3c110551876242861c9bf7431427e90149bf31bc40e240db97d229040e28acf1732036c65b4dcd8cda18725e0cdcd178137de48c95ea9beb181488c4919905e20ac48c88309bcb3794510421984320f7a6f9c1571c8525fe2ec897e9be30284b2980a29bdb3834a518ffe9b8b15fc6e24d118c1234426f2c097180d378e29886031125377662c82e916c928663468a189bab30e46ea8a909baf522c7094dd5a3da2d6a6e8c6690fc11b0614686c08fc32ccc3388cc28953088412287e10e8d099e1d284a904cd373e501814113b137360a08b6e8b7b190c2de4ca9a52e55e250cc6830d1e2d8a254c6370951054e8048e130e2a05640a98fb88c8b2864654463da4562fb22d9c6690d4512a6321863d0c8a16cc2544dcb90564834a144dc9aa7a554a6e3c1430fdf1fbcab84dc5abde54f444b4dc38afe239243bd18910ee1dea5d3c36507ca0eb45d34dbda32a20649028143094e12942da86472d7136eea9e86169b731eec411937c8d6716149c7467da5be10ec33e45b38d6616ca0eac65503a91d762bc8956837f06fc3ae4db3826633f424e45e5a5b61794967800d27b91ce67e28739202d36be2db85878266161a6d6d4d11a8936a63b7893d904a50a2492c93d124a37c40ab8dcc9b4f38bc78b815d2061318eac7862c891312240ae8c6281034f4c04f80811919368e411808f25811e1e3c390c69b1b363485a47138e2641fa6cecfb91e06056c70945c7898e171a6c6cd8d1f89363e0c08ea49b1b05f47b84d8b9c1a3bfc0ad8fb48403154c100904f03fa41f2076c0a7101a03b256ccf9502fe3cea364cad90d92408a6c3c7891f2e062c78d4d839d06060c7ca4d7f835e20526bec67f2bf535ee326865f21ee0162100c2050401105620a91fc9aef3ef4856817d1ed1351e016802b1b95075632686610cbe0752686c203040a4282590c21303951fee6e587fb1bf1265e4cb8b209a07340c75c8f7702f63f32681cd031cee05f472e441f883e3e7c80f817d1e89019e41480671101)) (q (ReplayFast.packedGroup 6 0x1c7c95040a9800a001c35c800f01c651fc93581d525ba188c31495e0801f00141a0800709de001c0028009001e31c4106400f800a001c00486b9097212c49d28251049a0a3c19e800f09da1b8c064895f0a6a531412e8b27219d003e14793010df5002631684b12abd0016004800501ca3ad4002800904a6028c00384ef0152001c007820d8b8e1bea007c0070152002419b82c104a600142f880c5041a086c74d8213001d086e06282c104a6086c007c00f0179083635c8621041a13ac52742c180e601d417d42ad9c463a0a10bc0d1079a5532106cd7b117902a60048337000a1e6407480070962031459240058012001c35c833f055a45b4098842b087a001436f82c0800b0024156916d067e10ac2188d330876001c257843d250a006c01084c702620cdc35c86fb042e0bec0548b21041a574438995431cbe23b41bd8e4d09fa5644002437b846e34120b5c17102d63c8a1bad0091ece059c7dc42c19cbe4a02156c33f193649ac3164009800e13bc00441ff8dce0d0a03fc37b070a3692004c0070012171c03f86fa8013001c03f83a7001212c437d871f2266558c35c836303fe12c4ab184b725f507fe89993f10f5607fa0dfcead1ece05ec7dc407f800e0b040df83a7019a0ab4257807f0d720314899860906a62bbc4aa407f819a069c02e93030d7210fc9e385f1003a006c03f888904b614cc0e742ad8d7245d43048954837f0b041d391332606002400381bf06ea107c06388491ff6385c19d8449015a0ab400e81ca8893344c69742ad815a007c3048d8b0d72021c31285ed139a0d8c35082ad03cd107e46c8e570186362c1018d470c22107c224803d1d2e385c1c48e9506763672224c41f1c0a236472b80c31b16080c6a3861122664fc4232842d1d2639bc19d8d9d1d2a06041c18fba883f38fc6df815b1cd506fe16083a7226600240038a4d0be2292c12c966306ea209c0df8d7f083e12b422384eb27e1107e00c886886eb0e9c160800924b604dc198862b1b16367470b8e5d13990b061d395e505810c6e861838921910b0666e8007096e12c4ab183a722664c0c00482c1213a072c1ba841f27e23fec23280c70635107e46090551e16422470c90b921860ee44e5431b800e12c418d83a686f32d5c6164375874e44cc9818565000e12c41e7831b86760bc68588eaf030e3db2160c007096e12c4ab180090582209c12c9663291a35fc22442c1874e001c2588199099a0f9437a833b0c7a42c20ffc677133e31da0fec1ff040627f40fe81571f4d002600480070d7251fc25881d522e20174b2b828789d6030208ac119022a35b48014009800e171c1ba8007074e0ceca6380c7001210ec74c4009a60604bc37d80ff24b6531c05780c70582223c89986fb1d32008400d8237292e39bc00486110d7210c4257843d28d61554143861f0c4a150c2ea428791de15643898d8f070e0c6c1bc87c305e20a1a160c0210d7209641608827039e165420f4559840607f482444738c560f24b1b445d9006159c1a9441f89d61a6a207c19b12f50dde071879886eb53641d3432390660fa407642d981a6531a0f6c59713125684a418073111d06fe12c962304bd03960668134811b45e412c80ad081e021a003c14f037e0cfc0f6808d05da13cc37786f10dbe1b9c1a08375226604bc0d3925b01fe031c01180070a6a0ddc7be4007825e03fc98182c10012223c07281a7018e496c899814f193e381c003867b0b421c4c6c78eb705b2430a160c0e5004245e412c800705821e020f6c1bf029e02340668849018a13cc3738d03011a357427941bf811a13cc377814f1d72023427986ef029e25c4062808d09e61b9c75d40c984aa033c176954c811b13c406481bf1ff6031c06a80cd00b61194230846308ba0cec1a09303029e3df42db84890b8a07b437d86772206327c046842d083e4ab4ad09391272615646c641ed829e1bd415f41bf89e203248999303037e07b4094884908ea11cc2b280c71efa0c8a2acc0ed10661d641f480970b1112265258a4d07b90c8e35a81090cee502a0f6c0c906820cec19f81bf0dea07b4899930322fa0c8c06381a7025e122420881028913053c2cf86b51af631dc3668c9d07a2107c4a691b11b1a03b441983e91cad0c8e06481bf0dea44cc1a0833b067e45f40f6814f09121bd420f812706463672244d13322fa4c0c0a78411025e040c33b80ff0b3e008c0728489111e46c41b181270ab20c8c389455991b61c4a244c6b50136292c526934a883f236c6ce41ed8d6a44cc981814f018a033442481a700ba04449ab88d1013e08e42fb801d003601fc23881ed0b3e25240fd8c43024e22a41c480c3083e0c8c30a90b4883f071446d81b5233642641748894837f032419d814f037e107ca4b8374883f107c0a7837589963812081c3750205107e0a7812f034e031c15fc4cb1a0506fe37d80c90682033442494d922664c0c3298411091211f41ba859d0cf6132c97c40c9829e3a9c37a86ef057e18b4a4b841101920cf419b9285026210ac33b843b00421b3436e89351c9a3afc1e981030152085c17d8c3129222c840f9896511de107c2ac8ec1014e23b407681be9d83066c4be455991b64f042ac4ebf866e3b0275dc14f1d75032675382bf029e10ac36e86cd0c5a1044a4b86b51d7e3b0c06483d307ae021c32a847c9d87) (q (ReplayFast.packedGroup 6 0x400281c7065e0ce40b241c7a27651320b2c00500060004a6788650d761bec304895501a203345568c0b0c4a37f46f84103865e02f2001c0012bca0004a978003000a1bbc00680010d7608bc2fb810309620fdc36591cd2a0a253c27982a901e2461496d833904b6073c03a83631139040eacf80038002001400186fb065e3982001c0012a5e25d40008e61000a1aec000822f0de217c409093d300d645c4001846327e5000e00080050d76582414792710c1217c49d687cf0042205412440018006198400080050b9a0c52069c43d2501000e0698001000a000c09780ff05520cec188400381a6525c0008005000602f44268ab080070004069842b086234cc001800503ae5024a4b86bb099a0cbc37d8339066e003403486cb0d9a1584b1c811903a22b14049882f10621f4c384810302ca0f941c481c701660f5c1e9808712ca01ac66d928103f615cc21d869b11de11349c38e270d42066c1f4902906ae40b20e3c005000250240e8842b086234cc0eb949701620e4c1018615292e252400084c7087613cc477844d23be389c0f6819b0fe5059617586a1220e029a081c1ef03d201c494084c70d3213ca069c16526060004002940903d22d0400186bb067644ec188831303960aa42e085c925c6565406988a90206071a069c0d3052d07565258259149a46bc0e74165800218b2001c6f1000a000435d86f500060cec1a083110626194432c82a90b82172464f959525c600140009409260607a40b29123057d071e12b8a471caa26da0b2cb4122664fc449d8c430206095c5328a5b090a297a001c6f5000210ac0018159a246132a001c0010c5a525c00284f30006583407f806b02232ac405e4003800218b421584311a66525c19b81192c720ce418c84f30dea001429d8159000218b421584311a66525c2669543040604440cd840f1f2a37bc79d8feb07a602ec16a802b00064032088c0a70d3e341c3618819220a4e5c0888b8082b318b421584311a66525c08c96392812184435d820903de4a7c0f4855300da01c407f843d0876006c1548993118e23bc056856d016210dc714838529ce1eb40588393023258e42078dfb092a1abc7e24121a42213ca08ecf3d1bb60564792411185d22c72081cd0b115101e668080791d0205ec79c407982d2059c72740639a1e3512009c08b09720532000c005000219842e6830f000200147f280050002193432a85330cbe1aec8bc81b10a6a01641a88013065e12c4039859703d613cc0e3853903e200c409d84cd00c6357c19b811d124635e4417882b009a343c09087d30e5603d4a4b947f0a422524a5a8d570e2201e2031c00500260cbc03986fa8027001400086bb067625440ea400180262d041a080630962001408886ef00264c0c899810300e600342d084f3272647341b19505039e01a426682010d96047441887090962541498181e92266168427993932cae0664266917d0822111c241921d1ff6118428080af01da000208ecd6b012623da000c4f32726113400281d704ea3c3c85090bf1ee2095c08e800082070cec009c0630962541400284cd00e6040c00981110dde13cc19e95b300d21bbc006816522e201c42f2894482cb165c38a8ded049623dc2c78283101a1a845da4013820600140318073096254148e684cd06863a1c171916d04b22be438a8111001a1bbc03484f311ee163c12982c105a256cc0ed87591c6e2ac41b181f1147a18541b58012822325d403141038672018c002832f061a01cc35d86fb02061b341e84103866e1334002806300e60cbc37d8069063212c4a8284f32b66230c208830b0d7619dc33286810db620ac395882f0fa607c42368475230a02c42b0800d03a2165c8e6813b020603d48b8843b022223444778387084601e62cb8387000a05840b281d7147a2b1467190c71d661e1c03c41038cee2be41259257265238f4064c61503ad01ce37a897480c701cc064834128f60014031800d2cae44cc20a91330a1e4fc423085b72205018ea3d9303000a0cec37d86e3049a0cfc0819303000a521c0e596572266481c187808922ce111433d85a1040244cc981808922ce111433d85a1213a3a5c4d8908921923c2c75790cf00c632f401e848a849b4b6c12c8a4d235e4f72081c6fb067644cca8893f0819301cc1a080c900e6040c002833f2cae4c0c29d9487039626c4308947b049a42c4172909d21123abc18d8e9700c62fb2126d47b243a0bc2081c07301924c0c8998565079e0bc2064c33b00e7557c8b8810300e63a74064959f12890326aaf810300e6038c37d83590192557a039c0052abe040c8b8806b00ba01cca3f92930dce1bec060800d220619dc46885b906964a8a081d55f292e00140818e9d04374b645924103aabe51fc8b8805d0de2030429d80e30d760ce40b581032185057e84490cf02be41bc096420d8c3e18943e7410381c605ac8b8806b252602c42088611022201c4039947f22da525c30484eb02061f3c8e6950503de17b431281cb12163a244a4836311de1c3c0cd919c82d7188431387ce8193525c59240a9878e3412007c0ad09d61c92003c37502d6265479d4005800e02a42e38007000a003c05480c925ba525c16c8df106721ae431186291cbe1cec05e40c9800a0a3c00380a90b8e4b72054c00f000e45c4a3f956324d612dc03980a90cee) (ReplayFast.packedGroup 6 0x19203fc04302d604c403f809b087e1bbc72f83c90862195432f84b11b3e13ca03fc16b026201fc21885bb0b8618cc0838d4480ff5354021c07f008605ac19f80b50b7601641a885cd0cc214e412f930326aa01ea05ac04302d65364098407f8262010c0b58533067e173433085bb0a72536412f81dd00f701940004043826210c42dd85c3008605ac0f581ef0c660f2403f8611019e04c403d843f03f501ee02c803104722b5c9e3807b1ae204846b0919b297202d20f5c043026205ac2e685bb296e096c6a281eb087e17342dd825b0a6601641a889751d4507ae0b585c30b7618cc083412382d625d2083cd991ac63552021c16b1a92041c09181eb019e14d429985970c22016401886610a72000403281dd042a08e42ce83951ae23624021919b040635e20f5c16b03d607ee4ba8e5e83d7173409894b70a6614d4a7983950b76096c6a4939f1ef904c6098816b01361bd429985350b2e07940f541319af604c40b586550b86197c2dd81fb19fa4fc40ff82090c6507fe981854283f735ec098816b0a6614d42cb81eb03ca2b5c0668ffa83cb1984299853903ca0742098cd7b02d619842998539026245ec0f581cf115a13ac265413182d635ec0fd85c30b7604e40ff8cfd03d604c4a538213052107fe37d86e70cc21734187926b1b5907ae33081ea83f735ec0b586610742150c467800083df07fc37d41eb859600020b5c51f02d50796098917a82d7148c0b541c7a35634b20b5c16b0a16071c0b28e5e838f05ac031415f80b20d44299853522ba057c6cc8833182905ae28594cc82cb1484643415f80b2356c29e8d9882b301642998cd71ab619246cc40bb9b2213e46cb404d809a350405d8ccc826301641a885bb0a72084c9aa4123809a352c0618d4080ff01fc02c40cf819e36846a64121808600f467b410780b20e0c1c28daa81f34c0c0e640b5816a33aa06cc9c50caa170c2e5865f0a6a14dc23d93ff07b1033e09281231a85027e020803f1a3d0186030805b0805004e07c8d58801f0004002809f001e004c1009202801f000404f8005001e004e33f86eb0d6e52fc0958c0b22f619646be84ed0995003e0078012813f0014000867f013e1aeca5f812b1051027e04f80c18d6a1ae42658d94813f001404f80010cfe52fc09582c322f60a94084806b0146094400280010cfe04ac1d340b781d21e6204fc01300e752fc3164013a4d652fcaaf40058de20012007c07d0d6e19fc0f5814a800b00140078001002600de15093312ca9004e00780c51cea0016007807d000a033c04f4005801e0364002801322c6546ca9740138002003c06c8005129e19fc00983b70dea038c1fb807d0d760a848c293c708da113425b877b018a18441a1942d041a252c0fd80b70cea0a84b2a8239039200dc84a876905121d5c3a1892b03363d1c7f7902b200a09ac16a81e4806f029c0fd80b7006e12f46948d4f1192526c34e88b311d2258417a895c80270014071801307ee0314a67927104ba0142002c00119da146441486bb018a0a8403e867f22ce030493884b109e6182400283b708da16dc03940d9801e01f4000926b0296558c0628377002e220419b8b2481831114462813903dd01ce083863280bf053c9e89188801f003c19e86f500e610ac0ac807300be003c3118d65052a0bb41cc40738dea25d4007821b00bf0ce4007c00f000e000437a824d001e10ac214805f0de20cdc03982a126621deca04831500ca200c0ee860702b21a6a02fc00f0856093421d800101f619fc21480730d760a84998832f0ef6502418a82b70b82174c11a83370c560484032846d26aa017c51640738de20cc2007c6f512ea000403980c1231219fc126834305720594378813127da038c9e892b102be0064401800f01b2488a0afc3cf16490486239869a8183093403980e3038d01ce12680e3000219fc039885500261bc419b816b041a430c00c8121054201940d6800f04ba0304236956102bd003e04193a1001e0a1a0afc949006e057a12ec58706a50486039824d01c621540b586f1029e13ac071814b010600640288daf0241093637a8b1f0c5908de030805f0a85085e0a780a712262ca2104c0d510920f247fd847c8243034c090420188ea11bc3bd41fd874a4b5a0f7d185093907b61938321167507ae36f824882430bb409041dba60e06d20e3c14b01062c920b2c5d1230a17242e08db281a717242e885c11a390326b5682c9046d00168c292568007197407793528003001400080030cc2595400185cd0cc2001469e8314800700040698df1000a0004001802d01a6076c0f586f5001a059421f81c714ae1ce4064805683d7033c19c89a8838f336c051416598160cec25040d3800a000c01686bb188244ec11783150cb2003419c81652396034c03893dc82cb0014001822f062a00b4620913b067617dc00086bb0dea003419c82172396015c52b93dd042a032439c402d80060004002802d065e071a016c003000a0594000802d0df637c421894970d7608bc2f8831502421964331847d00960fd20edc0cd067626a2016c003000a502400086bb018a076cb2a843f26ae028c0509549055202dc52b805700da01ac12981cb03d204240fe81130df618440f58739071625243c5802d081e46720f5c61f0c4a53ba0edc6fb000a08bc0b284cb095e1aec68b41658006)))) (q (q (ReplayFast.packedGroup 6 0x31449481791f323e741dc8dde842b19a422685db0de613d418c8337067207bc10a949714ae015c73485cf1c4a4aa46ec83ed04062374a4d42158cfe52fc92b41eb8cd2465c40f87c110421f4c22685db12222434a2b8c210bf615fc5e788412aa655e411f8616823b0494713411989ea1bcc09f827300aa19a48cb88230e5a2064902827524ba0e942538119023a048c062829712510476379925d09ea09d409f827300aa046414286f3027e19a4450840b081a191c3219197103248141d284a704e6085c0bc8e612b210466021813f0cd22284205840d0c8e190c8cb88210f2a09cc20886f309ea0c6419b8339042e0edc3bd8829285a0464a5f80fd08f2047410a81ea842f104422684f528ae19a48cb88210f2a0acc1d2881f0f8248cc3e988190bb6085c1488b9114d22104aa982650e410a4635f80b5052217fcaf788931656088c11388e51b9a002c1c682b98f5a1232148ca551b862b1a08cd1cd2a2a0acc22693bb076e20a40138217297e253c04180b304a23aac05f960b0232080ca4d427389be1b1a02ac13f04ea30ac02a814f17d609cca148819104648148a4872d05710156615813f08220e942ed951515a217fc02a86390c6e1f8433787d9195e087c96f8a4280ab2b442ff8b9b1356269c22685db232e2284410863f0c86103420586bf1126088c113800b0dfa515c3d6877d03e232e402a81df29ea157c1a2907084eb04fc13a8669232e2064411920522921cb4383896317fa46e4148814f17760ae63f7829782f23e649708f9c852319a4450840b081a191c321863f232e207c3e092330eb6208404a8285160e2d9c47282e92a0e15e4157964518950256497892d0fa61e5433485db06322a745b385ff016a224c111822700161bfc3d682910f52102430b80950b1a53f2148c3e707da1234386858d0d4509d609f827509be137462d42758d8e09d4615428998b234d4661428781c64e82142d3bb00be4c9a13ac3a5094e1eec411942884e7176ca148819240a129c25283a50c7236f45d7426380861aec3bd928084bb137cb23411d859a1e6c062811d066e34cc350963884ab17ecaf6425184a23a340bb81731cb509469729036849b0b34062811d0672098c4be42379032441423f41e583ca243a10dc1770559085e0208841131908363688cb084130ce4100caf90496185471e41f39432057c0f98319067213848da8b65160a3774416829b12fa48cc46b41ff820e34220fdc18b02f23d0a0f9c90f2d022f820f7cad902da05cc79140d18d9203446c389811e4904763648d87130205e408e41eb86d221620f2c179031a3a0a0e3c62d018a048a0b5d15706850596083862c82bf480c7308159921e1c540c581791e7504c60bc8d868247048c098818502f206347314131824622e47d181811d21048e0918131119a3e5a098c16d02ee39b2091c8b92045048612a9548820f0314166810d297a043a029c49700a503e609d8c3a81b3589c3b140d182da1e22067d1b724da485a05dc2a1111902d63448272813f17741a3409b8da223da03fc07f24bd020635d88b080ff16ac2d4404d971a302a021cd9302d60134021806380ba016c0d3404d808605ac02682370096012402386550cbe14cc29a84810ade115449389171236247c2be94db1a7d01360218015009a4f1c0218e5f00b312c4928404d808601141634043809a0d0402680431b2e351419c81791b090136031816b010204bc92d804d013602042dd807f02d601641a88539013e4c0c9aa409f810201342dd809b00fe4d5c2e1863302bd020602686f5009a026c05a843f010201fc021816b00b20d442dd8539013e02ec9aa807500da100a05dc05906a214cc05d8922816b020403f804302d6170c2dd86331aa6027e6aa8d98810310c4031407fa9aa0136031804d00fe010c0b585cb0cbe198429985390996130c981965715ae073419f8064809b01fc02680630086016401883510caa197c2e686610cb614cc2dd85350a721934040825f016a52dc9aa81d122fe01d40f982ab0862033ca5f847b013e49a40688cf5089e1c0c3c2883d1b11034602c80311b6a36042458db0816b01fc2e685bb04be0344040c063008605ac2e5865f1a92132c0b284c280ff05ac03194d902d6018c330864d0cbe010c32a8d370e0a10c403f85c30b76354c04086330df61ba41978337042d020602180d900c7018c1a080630102026c05a85bb0136170c33085330a7210fc19f917b03a25314a6a80f8810317342dd808104be02d605a81e501a305646b840b5a1f2018c0b58ffb1af50206031804302d619542e185bb00fe02043198d250df5020603180430b9a198429985bb0a6a165c19f917b29660202031c063016a03449d28dac81a305ac02180b501360a3c32a85c325ce1bea05ac063016a03440f2809b008601fca6640d1816a0344330917b298a17342dd825b0b8610fc07cc633164e3662068c0b5008605ac32a85c30b7603440f2809b00fe18cc37d83370dd1034633082cb1b5a01f4754407f81a201fa05ac0631a92010c2998535016a08542ce8395050902d629a85330b2e010c2e685bb0103096c688407f808605ac04084ca8087010c1a0804302d61984000807f0136071a03fc16b0002010c33085330a72048c72f93ab1a59010e0b580010086026c0b5807f067e1984299853901f2) (ReplayFast.packedGroup 6 0x1804659400b8de6002a048c14304cd014e1af81cc80171be4005401f803e00941d8885a807b079438a403791d602e2005c0530016131421d8037029e0b1c285821502ca00f4341837919f25a6c0fe403d889a053c27a803d198100de2858091084e10ec262815f02ca085405a803709be088a01bc0430d7634240628123067254545f0803727aa39ec2a295172caa028cac68563230d02d605a8165823607fa048c50b098a13d4048815f98f2309466083a504e9024610a813b084e02440af82270445057e10a80b5a4ba2e7405a8c808237097415f409188760244a82815f059e046c41492cf023f585c6764091842a04ec19b8829012207cc11f857916e62c443b28aa681232e7459a82bf05d2427a02bcc7b09ba315a005c0530122142c21d84c50016015c0e282c1049a300a005c14f06a213d402b81c518f62674613899917ce19a409f88a10bce0b248ca8647080e1034205882110464aa4b5c87950e5a05e4114822b0f5205847cf800b023e0e2415c4057829e13d40b2844d007b071c19b833914ae389402b859b0406030c30a87390ed60ab47348e71007a389a0d4ccc50c6a18ec66f409180a61314048410b8b820c3a048c4f50876109c28580910216300c6038c050cd259b45a5410b884e10ec085824d18f5042e9be8819220a042c23f812d16e222bc5ad8055052104b6195878c82174df440f87c10eb620843a6879524720d4463f8669276e31b408582cf16262dd449f894105360ba46e688e505620abc2bc811f036e28d45108de52c6208ec09683bc821719a408d8b1316ea24fc4a0829b05d2373447282b1055e55e42bc811f036e31d451a9457144237940859631047638bc096c12d0489046e15083332caa243a048c4f50122046c0e282c1184d046e09f8273185619a48cb81eb10322ff49028962812304fc1a885e70592137404884df038a315c334945724ee06d465a88210f2a4e6c0479515159a02560f881df1c0102461a8813f059213742f38273059e37448cb88210f2a1ea49cd83e707da13d409f8273232e20843ca82b305a2025c40f87c124662284205840d0c8e190c31f809528ae02440479197103e1d6ca8a811b1c8607c42468e010f4e1eb402086fd243e06a40fc82ae812b316c50a809502be44ea168cb33160e0154a2b8b2a859f0a8467688290ed60cf419b802905f24c9ca26871523ba092c57c8179031618547a142c9874a36e425342c7827e04f45e242ad8c5a0314156410baa5e042a0fec4df03f9085663e813f04290b0626f8683257d042e06280a101460b3400d806b0215014e37c8052810317c41178080857f317426e8c8085130cac52e411d978231ea02ac669232e207c3e088210fa6176c5e7884117c6554cabc804103ee0fb408e4053898a01540298c79184a0e9413a86f3198109d609f84df11e9014e02a84c500a6300c12686f318f509362f381c50cd249dc40c9105049a0b3c2708c330822515c63793a923c5093626681d7197e3482029c6f300aa0714334850b00a6309c26f92f280a704fc0e28669074a49dc450881f1032208c202863f0c8e101c3ad9233240a45243968707094e315ca2b8cb5036a0714334911117ce09d40298101297e093492b83190ca219fc33d92db165e29141f082ae80a7014c07a816084eb05e40b9824d85c2077c5664241820a480c7a4410f8d0a15fc6e496b0820f32a4342825480ab131427a850b0de601540838c8118fa043c208822396e60caca50882f0d7e088ca2b8c72844715fc9268aa6821f31f412e95eb105a48cc61b868316e60414195932b16224eec0878f6e820f041c208813f042a088c113c44d0bfa137c34195eb105e20b441586bf0fa61f048ea9611094e18e42d283a512122414a2b8241183d088e92e8411173a02d656989b3185a26bc09f8327016a515c65d40b58bfe0e942ee85310afe57bc3ee87e30fbe1afc8ea87e90ece1fdc408954f0446089caa986170c72191c206840b0dfe09f413f83e7016a1c3210accc31852137c1d284a70f7620c49c68b98820f04fc144823f18ba30b410a84dd029e3f4c7ea83b9020e37a211fc4df1a6a57ac5fd821790560e94b244215827e31744b187b724661ee435f8b9d042a32ec5698c5d173a041434383272656085c59a4215abde2b4a02ac055042a176c379850b098a08fc33491971032452412682750bfa3314b368b38852f259c0c742758de609d2126c669232e208c3968819220a207c3e0875b10421afc20884c5049a59b4a5095eb02f206140b080f524ae192c23b83652c660a46a2b8b6c849b2dd4334824d076e2aa4af78c74847f176c63f85fd047e2f0c6628325285218d431d9444847f2dc4347966d065619c433791b5161e31ac41783b725be1d5413742158de6131410a8669232e2064882823f08fe0a16b368b5a847f19a48cb881922921bcc28584c5047e09d65e3911116e908fe3349197103e48cc41086bf047e2aa2126cb130536239417495070af20abcb228c6c847f30e45ba81050d0e0c9caf78c7526562c4c10bc0430c1a1aec9dd82a1050a043ca8a833710c620a403283d907be10a415d83710ace009c041824c842b30d463f811989c2372cb374055898a142c27a86f304ea104409f827300aa19a48cb882110321e5490281eb074a0acc4508119094e191c0a782150246)) (q (ReplayFast.packedGroup 6 0x3ed40bf8f5c841b221c5058550840f52fc13a847a83e7080c1038618824f1bdc04cc0990dde1bd403d84cd2246244c47680a711ce2d342048b8117a6319414f91ad0f7a1dbc9bb8ab48133448c377807b099a10dc09383310336054c0f985fd0ebe4cdc417882b07d21d5487f82e522622eac5358b371b8a1fe404c818e83e70d5c7dc41278dde01ec0938153841a00da093c6b5000217dc21e91230dde1bd403d84110cee054c0938341067a318ca5f80bc824f4b1cad9812726064fb20a9c6b504ce03140a983d7059d049e0f982a5024e0d0c09580bc824f44cc8be92e30b3e049c99783231fa23dec0bd8ebc83e7071c0f98475017a44cc19f917d22f65364244443d8dde01ec1984437a2461bbc37a807b023a04fc46d83311f71109e1af822c884744048e34267810a099a20ac0c7298d07ae06a896a80f701ec150800080f7105420886770d6a071c0f581f30d320c54a0483110b82174c11782350dea0cdc03d876d00c225ac2238a2d01f6000203dc6f500da0da420f81cd00f5107e33b854d001a10ec41444158f960002207cf6f02ce4052205c6b50bde08aa0b6c2cd297e05b2204d4a1105647546b984df2359100e5ff8097142d07f6971893b0d2e07f2163c2c708d64c221fbd30125fa0fdc377944b0bde175c2dc8001098e029c47380a7192e1a0c4a9871f190a133433c82a1155e0cdc19d8065270220a40d688070af203b41db85730b0e01421fbc6ef2896175c2e3952f098e133405383f72bd6247470c43f78cee04ec38f8001014e20ac87f83f714563224034874b17a61904a6e43f7905643fc38f80010cee029c341874b07d644c45e4867915560ce46b742478cee131c123964087eb04a41f6d4bf02120a948bd43e78c9611020fcc1f905aa333a1f0c0e925c50f4e041914d02990a1e258828687a3087c13d8cd8879b17fc2bf8dbb2bdd0c7e18f868f07521eeca0185b50b5a1ddc45243c989be06421e3cc95090a07121dcc51d0f410ec608282ec8743499479142c783fa4662090c121058d0e661f1849107b10e56199800c871b1c7c36783ea86b30d645fd86f700590e261ac8bfb099200b21acc35917fa1bcc01643838542201a1acc02d06b21be45fb4359969200b4096882b23aa1c1c8a68bee85e3002c296402d85ea0bc45f784cb005a0d645cf402d87062fc41788bef09a60bd4265819b065e2fe401686f127fa40e4899930307f20cfc2cf884e805b0bd41c1832f11c200b436f82be87070bc45f782f517f62ff41608bf885e32fc417a8bfb07062bc41c489f705e2208440c86bf220a45241c68b9f072a2ff4a758b48872b0bd45fd8af1065e2fe401686f127fa2fdc5fa857f0d0a17ec12a8ba714450e3614e82212d550e26578838917fa0e345cf8af105ea2fec98d8819229244445a4438d865e587496d438985ea2fec1c6931b103244149c68b4887072fc417a8bfb070627dc1c48bfd071a447c5cf92cf06660c645a48bf30d1e17846ba438985ea2fec1c48b49258a44e45cf438985ea0e245fd438385ea2fec1c18b9f169252641c4c66917f10e0e2098a7f05ea2fec113868107062fdc3788bfd071a37d21c1ca7f05420bd45fd867f17e250a42ff827b10322f74882968b17fa45941c142f597f21bbc5fe86830dea2fdc1c489f7071a485c41787d314fe225c17a8585289617cc5f942f58dea2fdc1c489f717f21bbc5fe86830bfa0e348a58b9f17e2485c4179239072a29fc13d819b10621c243aa84f30a060f9417a833b06723ff21cacbf915e200343598bf285eb462453f828304f60bd21c6c4d917e10e262fb838d0dde2ff437a8bf717f21a0c5f884d9242e512c4158bef23aa43fc0b2864714fe4ddc1968b9f045e0ccc1c4438d8bee1bd45fb8bf90dde2ff43418bf109b2485c41590ff28962fbc3da8b9f001a08bc1418389a56e2fca1c1cbf90afe2fd21bdc52f0b0a1f9a1a3c7bb0e121e94a56850102ce486a123c2471c1d0bee291834685470a8c17d43798cc610a48bd436ba91e02f20fac36b03ea2b042c28ac286eb372c096436b95762adc55c4359829e114a116c231045905b60b68ef31c76060c76f416d82da39140b48ee682db05dc0b68e3886af04f409f8bc686a71424005434b8c120f7a02bc05709be138461943478a36002a098c5e70bc23052068c6c9026203421a2d0ab0e6e44f457b431b90c65a3c0134289865a0a2217dc1c300c90bd610e85c90ba647bc39142f193ee448457842ed8d124caa174c5790afe5a32172cdcf13d90b6626f967280171bdc00542d18822565a00fd563003d002e28f800a81531fc43b9877511261eec2de4043808602a2016c0430059000e0218002859f010caca40d38086034a002c0430009003e021800e8593010c22f42c780863a7a15fc04310ed0aee02182ba8573010c68242b38086346a009c04300250ac602195e0855f010caa642ad808655da148c0432b1909d60218a3a84e7010c4a3412b808604aa133c04307a109760218718849b010cab9424980861eca11fc0432cb108ee0218a8c8457010c444422980864602113c0430ef5088e02194ee842b010c12441ff808623e20fec0432815021e021808681cf010c07341f3808611b20f5c0432309079602185d4838f010c332411d823a07120b2c13f2c21057e16081c5017304fc13940b58bfa) (q (ReplayFast.packedGroup 6 0x12461ca89dc891b2a7c13d8a16876b528441792390d0614bc2ec866b0b0a505ca1893b70a8209e40db91cb0dee308c1f483b5153e443c50b42e5abd64e345b84077861201da156d12322521b2c36682ac852f125414b8a6d14f21234538848505ca29ec37a8a77092229f45da8a6a892312541728490892b1234538829709ae29b2172c48d14e229e417282972d4229b2172c48d14e229e43348441052e29b43e387c50f8248348c79249268a15e41728a7288830a5c5368a79091a29c42428a4909ae066c2208ce714f51106220848d14e20a5c53684d514f2292433684850d0e066c9598a7b0dea29dc28283e914d5123624686f914ed123614b86f714f629b408c849488831bbc53e4297888229f414b84908883110414b86f514f5110622082970dee29ea220ca77091a29c453c8441105e50ca220ca790afe1104538448d94e229e453b844d031e29d4aff857914de331c41784418fa650e453542c189e2110214bc49d14e20b0453b85db14f219a4208848d14de4654410881f10321afc3e09105198e29f427882970ea62cb214bc69709e21d4c14b448d94d612745388a79058229dc1f48be30919127627a8a79058229dc226885d14d60154b01818e892b1bcc53e42c185821be453842e5a65e26e2160c2c10de229f2160ca7905ca0b0453742e594f20b94415920d221629aa172d5ff05ca063a248c6ef14f51236aff818e82930524132448b842a1e62244c14f0903134c9b0422d88fe08b4081447f8c1a51b223eca31013d11ee2ee85d918010dee2ff822506f511e627a8ac918f6133c62b43bb874a0fa41dd4475865650d2238c5c90b82032c043446f8c0a5a1a236c50b0a3e148c28d82f0889319fc3a54005800a1122213c005084d10f6002843c81cf0014073415f800a057a205c00508150bc600282f0845b0014116431b800a0c6a00fc005003d002e002800a8103001404042bf800a0afa232c0051889019e002806687f700141fd4051800a0142229c0051101105e0028a2c87ff001444843a3800a136a1d0c00527c502ee00280ba845700141154393800a22121bec00511050dce002887e85ff00141ff4265800a21e20fbc00529d1035e00280d683c3001443a41ab800a21ca081c00508e101e6002887080ef00144364061800a21aa02ec00510cd016e002886480b30014431404b800a217a024c005082d011e002885a804f00140134045800a01da01dc6b70d2e07fa00cc4f5295a129c1d2802c802f19a42ed9195103e1f0441087d30d7e14c42fd857f10822f3c34295532af2005c0f98617024a0e8c39387e50e8209940d581e0802f17ec2bf825528ca185a00ac29f05fd001602e805b0096005c00a8045008e11b40d38005003220d40a681028033017402d846d034e0114023803b00c2006402c8cac8077533c02e805b08da069c00b8045008e02c4030801900b2114c05e839306e60df419b80490c5a01e40fb80ff08620aac699803b05aa0e8202cc05908c901862368060800b11bc02e805b08da069c0228047002e00540a580bd08ca001437386fb098e05ee04c84f28093017402d846d034e0114023817b0d5e0122237c05d00b611b40d38045008e005c00a814b06d911b6232850b08da005c00a8045008e11bc0a6836c88df139c232446d8a2e11962328cef00c300140304465a29a00546778017008a011c0a6852b0599018e0c38f30800b1be4031800524a2119402580450c120eb41f1446b8d36089a232c6f90d72001425884b9000a1bc400b8015008a011c592814b00320c3415c416f82e63a12002c045008e0b3437c800480930124022804702f63c740b78e6482f70124022804702f5117e2fe8b1883f30264629417b9e6a39f40bd8f8e822f045c0fc403b807620dc451445586760b32229c04b008a011c3d7444fa7e64be422184770cf6068a225c6910d551126077877f02951106208875284af252c12b4399a2a60e62064c8290191109e21392de887b19fc43e81c6886f496436242ff844236a417f40e78cfe08c411680e7110110261f48be286a705dc71f42e589b24692114c4d321e9079e6dc95e282bf14341a9409f84522c3c04f84df027e226441591d5235a2bf204fcb330de60b94576832f15c2294419382e515da027c4e892db055244ec1148b0f014e134c11781e7029a00040cd807d20460d0412f409f813e07140af86f11665057e04f81c5244a2bf41148b0f09be46dc44c409f94a209ec2ff821f02be029c1148b0f09a6027c57e42fb827e258a0afc6110dee08a45878b3102be482a172c2e516621ffc1148b0f15fa0e941728b310dde1bd459981c507d217f41eb83bb05f62c8a1ebc4d10f7220bc66584a285f714bc1728b310dde2ccc37a81c50bfa0fa42ee8229161e0e9435887950fa61644a8995830c36087431789d085cb08a458782e5089605145998df904522c3c05386bd0c2250a437d8819240a4524a5687ef16060c64a8842e584522c3c379844b166508a60f3841304522ccc172881905f6512c5984229845220641eb42298452208c1ebc2fb12b62cc2114c7090d72079c44f83d7014e00040cd8afd0de207141f491070a0e135c2418b030a7e0eb4649860f2a2203a4114887102950f5e209920b05cb0b948d442fba6fa2bf2172c89f09b2029c17d912484eb06140bf8f6684cf) (ReplayFast.packedGroup 6 0x18040da809b0db620bc41586bf23aa542415e402d80d21bdc37a807f001a31a460a8c8506560ea41d287bb2639004600c8069171e1bd400685970cee1bdc37786b509060b1c0168463118600440e2940f036a026c03f86db105e20b441588310d7e48cc3e091d50e1203240818ab9182a32140ef83a52c86191c253850102ce0b82081c57d0cd6203cafb8f8c819331a4a848aa280ff137c26c8c6080231bd403480191186120c5c7800d0dee004426f82cd051246cc417875504de53e403bc4d918bd004603486f5003200b432c88c3171e1b4c008882b06320a2414191d506220e9409d84a680231ad433b82c7005a118c32c84670936126420886f50dee01dc21891030b7216fc00840778cee42cc03b8593062a10b42e9834f08c901de8598077001a1bd42fb885700520184a8a849d0ac101dea97833b121d00b635a867708221bdc0e38227055200b40008732805b1ad433b8411044e1184103800d005a068c2088a2f0cee01dc35a81c706160aa4153805900fe1b340f2407f88c21ad433b82c707aa1152016c36f00321ad433b8411038e0a9c0f88227001a0a2c0d8846103460aa424186f50b2e1bdc0348027046a0c4c03e947f010600b4064930300fe137c1448dff2a4a0d1203fd05700fe42ca064c59715f2092c38a826d03e900b61a0803c8033006435a867708221a6401681c680ff026c693858e805b0a9cad9401980321bbc37b84f311e6433200cd515005a047c01681e10032545436686770d6a01fc0e383090552040a016c6ef0dee006447986cd00d219dc50c86b501920c6419c807f06161b5c0e3821510561f6c42991d50059032637786f711e6032208fc31106261964154823508fe009a064c6f50dee01a4377813b09e642cc1448283013646b48a0809280ff1a0432c95150d9a003437a86f700d21bbc18c8339066e23cc36b882b23aa00b411788570ac2127418a402d8dde1bdc27988f32a2a003403481d12caa415c03f8494803319dc35a802d003207fa016c2a1001a19dc37b86ef0cf21b3c19d833700a2019445695150399006634086f50dee01a4377801911e600b403f87bb10621b5c049809a80ff04fc36a91ad071100b637b80a70542003437a806918c2317c172847b0b31006634082a1001a1bd437b80690dde0064016847909aa250c23d8c350b323752016c02d001a5454166811f01c62bcc366807f2312174c11a80c8823f0a8408f917a8193009c21d8371082d01fea8a86f70dde1ad419d830d09e6243c0718102805b00341668af32a2a0a8437b86ef264e0c5447984f30676243c2e98235087603ec03f841680330a84a8a82b70d021344016801902764cc49938315066e172411a80650192077407d857300ff0dc4013402d89a21edc3dd87a310620ea436992170c0a071455c8a63152e19ac242840700fe0b5c90d400d8cee1bd403486b50e3e0034a8a8243005a13440b281ff0d02085c12a813b00321eec41883a9242e026a12ac6b50cee1c7c00681ff09460a841ca85f3264e0c5419b85d3046a107c064841b0ace03ec20b42178dde1a6a0ffc2a1038e0afc19b837882cb090c034802d09a2545400682a10e3e0e542f986770dea1ad422681ff076e237c34088c30da620bc41588310eaa1afc3e991d50e121cd410b83bb0506059412a89ff04f6225c0cd85790fd6107a12ac255140655fc5aa42558afe57bc44b89d882cb13444dd8a87151621842ef819b027e05942bf82550aba554c1e485010c7210345ed837f0502045a10bc06909a21bd446186d31056475437781b5146e026c10b82bda3722a2210bc71f001a128c1ca8af30be601a40ef89570af2107c19f8337057a3fb4701815d1df500b6121800d072a1bd437b8069042e30345138aaf074a17ac10f8605005a0edc645809b2219085e37b80a7048600341ca80690bfa00b41db84df027e0ca4af5821715050ca626f95db0d060cb419492d7074a27ea194c27b0d06137c19691130ef230ba016c0690dee029c3418243072a137c09f95e9152600b4504832d2225090e38f800d094606dc1ca86f50dee01a42488329153e31842468403043e177c1218747220a47b45b443298dea01a422f81c5094220c438484d906525a846194329894220bc35f86f508be300c2488097001a2a8ca8a839515e61c7c2f9867700d21bbc1db88df16de28dc19481df249a380c2bc8337083d128603486f508be07143418aa30c0a12848d944a3ab3a10ec676445f89220e542f9867700d217f42ef845f154a27d4602821f060e0fa404b87f50f221d241de92f50485117e248800d00d21a0c256845f09462a02256c4d900d1128e2488395001a2bcc38f85f30cee09ec2518579083e153c19f833d057a2be2251c49104f6177c0348c2f09430a24034445f87d2177caf58bb508be20bc242827b0fa62a44a1c83b70afe2a82248c39500d212544df83290921125637a86f70da212840068395143e285c4fc8a1d2942125441789330fa60edca1c857f1435128637a86f7059a287c50b83eb13f258ec50e42cd8dea1bdc2fb822f0516545419c833b066e545c2b080c5093a4cc418a8001039e0aa403881090599127618591cd2d0a253c8af806d19b6294a145c5f70bca44ec036828b2d09125637a800d072a287c4fc8a1d176a17741f4848519ca281c2bf83b71435))))) (q (q (q (ReplayFast.packedGroup 6 0x54520e7d409062a07840e7865100e2098a0a4c14903e208bcae68a4d1496514412c86bb259e4cc40e1822704ca52fc66a85970cfe08540a680830676156a0a4c22f2b9a292ca288259029206b42bb4149a8a208bcae6829302924cc411386bb0cfe08540f880850ac21bec526933104b2070c1328295259d099689f82650966547a14ac14d010652fc236833b13150a4e11795cd28a2158432281f101ea021412f85d704b206dc52682ab0ce21becb3491952a2a207c0e7875b00e20ad48b8938283e3292c11795cd052602142b0833b22764b6c37d828f161603bc29581f10b150a4e11795cd010a1584aaf828f88da1bea145c22f28a20964a0f8337061d052623e8e0880df4a4c4c7806f13c10216525832f2b5a4b6a02ed0c10d42431a026c085051e0d0419c86f90c461bc4318804d001e0524144805d292e0344071858a80bb0d0414a828f010a0ce437c86f1001e052414480510822013419e82930cfe03f4951805d2a920e3c1b0842b08ee387c710942c851344a402841498df20d04007828f010a013419c81330512523c06880e322e22c2c445805f290e0522144c49b09320172042c341050a021414484b525b2188c31883de85130214236814f001a132a042c341050a021419c812282af3f0c0b68157202902162368341050a0a54056801d00360ebc042840b126d0a160af800e835f06bcb56802708a6038c993411b85120a1408d42898dee23ca142cc390512015c61a866905090a2637c88f285030a0426f84e1140d0a0651084dd142909d634184492bd509be3438485068d09b60a284d326ba456440c92050dd901ee476807a810f1824043425589b24542126c8550561090e0b28eae842f19b4668414980960522107c4d1063d07f635b81fc840f057c4ba42058ba211c2098c5db026107fe2e9845c83eb0c94196844083770f840dd41f3864e0c7414b41f1a5b644eca40800483bb0cb41938b9a83a319443a241bb86220aa497141b1827e04f45e1419f833a3dbc7e1817d2165067613a8fb903163c8a0bfc18b031a3942075c109021a1074075825c82d3059469c8cff02fe05a46a8417f99fe0cec0c08d9a82cb0314215833b02ca381421580c7298e3f3407f86f302a50596215833b1c0a52fc7b6817d216103fe063812f264e06ec07f40538c222342012c02500a5056e208844e809f031c0274125a1663d9c0c48eac81bb52fca6c80bc80f70374000807b264e03647dc813d1766511c59d40dd824a059406e8123260644cc09481f71a2a3ee40c18e4102b6370206ec125018a24949819133025203749714165823e3ee40b280c51a2905960bf8edd02b603146ed4125a97e0344a6380c7023f28a404cc099030605fc72940999cda0624792407b81be026403d811f001e1bea08fd4bf298e045e06381be80f7037c03d800f01321bea03dc001013201ec32c833f22f501ee99380df11da19fc208807b049a071c4898d3080f7037c99388ed054a4b8c6ce867f22664c0c07283a1058601ec5a293570392068a06fd511065e1b9c06f814f0dde1a5c2b584cb0207302ca5f89a281db031431640df81be544419d84ed0c1e168c89183ad2bfe1a5c073849f0da2113448784e30f7e1bc419b832f067237b466e8af903e2080c700804101da0f7c4bb88d123b903b66a39293131e11a405783691c7a044c388838b0495039e20894bf1c65037e208947681930cbc15f40c39ece0ce47aa40bb88de211caee408f8f821e0c33f95a30cc6083a03dccd3088501de8f980ba805b1744073401992622f9a008c1771d5d003601680690dee17f40088019001a01dc03d80a7011e176406183e917f204fc69a40c38bfa030c5fc8833183a50443e640c38bfa0e9494e83d7189e1f4ca96408f98925a4c60b407b80ee01a437b85fd00221bbc4798019001a57ac417882b10621e543e991d50e1203240478ac50c2e01ec406408f80221bbc37b88f300d257ac41787d30f2a006400686f505160c6419c94310ac2030c04780ed19923022064c6f700221bbc27988f30dea003400c85970646434203bc0690dee17f400886ef09e623cc37a800d0032165c1aa86d3105e20c43e98709019201dc2c290d08193029c36c8c04802300640348b8f089a003437a86f70dde00b42fe8011014e0ecc369882f10621e543e9870901be0324053943916aa30744ab8a8a8193029c2c18833064616042bd874f0a0613fc4c180c881bf2e3c2fe86d310621c2441787d3170e25bc4b98c1706560c1c1f49439122a08142818581019306740cf9386802301a437b802d0bfa00645c7800d002200c4369882f0d7e1f4c03b80c319062ddcaf78aaa818701a45c785fd0da620c4384882b23aa20bc3e9879500f650e45a78c1312ae2a1203dc457106501de6008c5f18ce15fca1c403189be01da008c02d00d2004426f80c8802300b42ec85850cd601a437b85fd002200645c7844d0dea00342cb8677275e1b4c3338bdb024a20bc415835100620e143e991d524ae185c67181f3297e030ca8a81f1019201ec1c1810280f7113403d8fdb1f1a41d406f811682070e1409d80e32cae20e48d6814d07e60bbc04184fd05cd03260348289076900b600c80690dea1bdc37781c5281e06d4016857d0192255c55140c9803201a45c786f5036a00b437b807f0dde503c37a81c500d2) (ReplayFast.packedGroup 6 0x17fc054429387d217741498b4716ea0a5453442938b5e0fa42ee95b305260f3463a818f052b1ac41d2837a852719cc554408f80d21bbc13280e1037a02fc33f85dd0d6a19cc51084c725fa512c1c684cd0b72161436c87c70f82023c1388681055a2852132c0e1037a13d4377800104ca19cc97e8a2084cb17dc37780e100d2512c1ab814f07d213d40cd8f952cf23ef20dec4f50dde01a45f38a3f0bee512c63d81bd000212220dec0e10dde02fc03485f72b3e088465585e30cd614bc2d78be7289631ec0a18b97053e06f462b8b97159a08943f887731bc656cc65a42218cfa5064152833d084e509a099d4930aae20d2070c6ef0dee03840998c19067e0a52070c265026630642f982932896301c0a186f5184e4fa4a0c8a05054e08840cc82b105862d640db87d10ee61d340708a8e856308840a180f502c21ca48a487d116b10a9e0998c19052b17cc132944b180e050c6088069029e066c7ca42939822000414992fd180d0a4e1328069093e1222145c4d31f8509960348bae826701a409986ef175d04ce37786f500d202fc613826515fe04f40998a052602301c0a786f7182200042404265984e176405f858504ca301c98085c7098e281409d822116b21a243e8808f0ee1099637b8143093e309c03480bf182209941ac8b59029e0c740cd84d3024e3f3c19d8fa284cb52bc944827083f3066cb3f4133853a1acc11095d68027134448c40038d6a0b0c8bd8013000618b205fc6ef05160cc41458339066e0cec18c81f9027604cc04f82650dee029c0cd86f5038a01a4150882909b259ac03294bf106206b438487350322064c05f84b127d6422436c8a8b04f6280a05fc0a5200e02fc7f882d504d62992145c1f90266027c13286f7014e066c37a81c50dde1ad41458069054219e42fe84d90b1e469c36684b1266e408c1f282cf29250a2eb3a813b038a029c1458c2b07d2441c3e2872b21f6234c521428b838a029c0cd828b17562a2c1c08b54851717f41f48809266d07e637786f703f2099637786f7014e0ecc006814f036205ec7e141338dee029c37782ab000204cc00681b1029e0ecc7e141338dee0aac09941c1898e44a20d7c597131210ec38f4107820e28aa0b3ccf11809041e05389df028227ba07dc2970f622ad2065c031035e2e22018c0cb170a03ec5b581c117161be40188b77027e1f24b458a6081f7041c5bb80cb170a2d3c9be8819220a03ec3788b8a81f7059c5af84d9234a03ea0b3c1af1712059c0e08b8b09aa1a345c3866925725a820e0c0cb0de22e120d7c0cb0dea2e120b3cb77020f032c37c8b848197032c5c5810701560b0408380cb17161bbc5c484830e7d041e530810701962e2c37384cd170e1bbc5c4866906b606bc5bb951109de2d7c5b58687090a4654087c3471045041e0658b8b0dde2e243568b87035e2ddc45d88bf020e134c26b8b6b16be57fc30780171705041e0658b8b170e1bbc5c4866906b606bc5bb8611117622fc0b381c1090e0b441b2951105820cbc19c83371706165c59e8107021e27c4ae0827f114507060b380cb17160b045c386110381059e0658b8b170e06bc5bb861116be12140b38b3d065e4ff40e0cb830b2e15fc878416781962e2c5c381af16ee2d7c24286ef06b62e2445d88bf064257048698add06720cdc19d80d9212e0454852903704a23e1413f827d02ce0bcc7eb83ef131e43920d7c0cb0de62e2a065c1af1712032c3348b86835f2e1c37b8b7709b257ac41887090db22d3a0d5c00d0267000497e40fbabfe2e0a065d197103244145309461170d021e26a8485176901e630f862503c9012e35d80cb010d010e378804305421884315804b06760cfc967918900ca08d40d782bf035a1a6c1b8857280971be437a86f10086012c02884cb01f651f4378804b0df2010c02886270c4204cc1c984b500f104ce15080fb00ca06b43788043035611cc23540fb8de2012c37c804300a2189c31586f5054200a419b82f723124c9ca4384cb074600941fd82ca80eb0094013404585f20bdc0224043854201d418a813300961aec8ee804280eb18c4132833b0df208bc15081330b8208cc1328075038201b407d828a838308bc15085c10466070403ac075073e0e5c9aa88d481f704cc02282f701f620a2145c20504ca1bd418681330212448c265836c84cb04cc13282ff264e4774102925b0dea2c94103897684cb04cc036912b27d90096012935484270f3c1e5413385f204ca09cc235004d04ce07e882880870ae402183c480970e74150804b22f604e416582130381012e1ce8133009607061fe804480970a84099867f0d76012c2e982350466070407d8435082d07061ce82c927c1012e150831501c61aec17b806505720704045804b0299097ea6080a684bb104412e41f9898e07e4a7d41f1844e007c21e40998132062c0c681851c8d0756a4381d483c308bc0f095e500e1078619d8312839f01b40ea407184b2073c1458829010a08bc0388659061e0c545258a4d0386038c0f095cd0ac20cec0f841e18106263c0f080272ca20f620f8c6fb08da52fc4c541e18106263cb478026839f08bc038808504b2573412f856103e21bec1478659062a595ca3f8b0b07ce152c17841499bfe0f8a02bc16300ad01c60a481f1010a08bcae68561149a514412c81cf22e201c437d81d52cd2)) (q (ReplayFast.packedGroup 6 0x27a433491971046134ca88826f13b502a6828907f047a384a001c6f70005028e9998139062d02863ba810509ae04f40cd942a8137051426982291032465c31c863b26ea1292048c29d064a0c02047c00103364052043c39b23b101a627084df0235011e3e0875b11ca550410b40218042006c10a804680c70d040f04061ad223302024c46d225100ce36186c50c7218ec2d38033060900e64908517042100be84f86e7213100b63c783c2803303e408f80631cf1004e03591dc801b52fc8ee872f2abd002637d8003801a000c3688013017e2d340cd84d900120004016801925fa053a00cc0032c8200640b3402d8006007497e934702cd00761958325166d006619d82d88027003400480030da20064009801d1cce0c94a7683f70eea2da43dd84df237100760018325017e13649cb882b106243fc38494ed0db21bd456f4013801a006459d8009000202fc00186f525fa06d40098b388033003400186d1017e050400e83f7122600645de814f09be3f0a00ec00309b253ac41887090db2003405f8003028253ac41591d50dea00245758cf3090612145db800309b2003400480012372091c017400d8356002600186f50012007404d800d07ee1bd417e8163000602fc9cb88310e12066c2808483098e003400186d10cf20cec144401d801200341fb80bf000619fc0068683098e512c97e86790e3e175c2668339242e09d48448831071a09ec38486d91509002600186f5017e00240a0802d00722d4c02489d90bbe00740308166809302fc001814126022d2c26881430176296201cc0bf0006050437a81b5017e000c0a085dd002600e40248061898e4bf438f84cd04ea032a024c71d13b900e605f800302824fac980822116d60c94b1d40138026331a016c00907ee000c36880bf169a0504341803916d1002600180bf0d0600240168ba3177a00e61d286d1122623b426f92d6801319fc00186d1098e512c2e392fd0b7216fc73981c10a2200e402880090e4a35a42c385b08073131c38f913307f20d8c958402d80061bd405f802d007200bc09f8ba9074a134434193a925ad00e600186f5005a00bc05f8cc700262cdc2088003017e00e40c78753029e049a01cccc7105e1afcaf78296805f000c368811d17422ce42fe83e9005e20bc12a402f8bba000c05f87d305d20baa016c0030dea1b4405f802f007200b408e4039817e1bd40178485080e1c5a017c003293a02fc5d88bb71bee0bd2016c0871741007626883c1198d000e37b806900060fdc0a786ef066201ea00cc3f7029e05ea001c6f501c21bbc0348003012e006400e86cd005a0124263801c805b01a43778be701c208e435a82910bf202442638c7a803b000c03486ef00322f9c11c84f5003a4d5c051952f087e3f0469581430e4a44a463d401d8006489c070401981c2000c04b823909ea1bbc05f83e9005a0a5400c801d11a210fc0178d671c62121438f8c4a805f000c11c80e1012e0fa40168019003a10fc0349129029e44a4377806906ae379a00ece2d20b6028c050806d003a1c7c0e640198d9a01a4a25814f00721044366944b005e03843778019017e000c03481270ea601842bf861318ea02440c740618822038437781270ea61b34a258003047210fc27a88d10d96025c034835724b637ac316839f035d00e6366944b000608e400c843f09ea038446880bf012e1bbc0348d670072018470e916b01aa34cc2428bbb1872050c6f040618d9a512c034814e807302fc07086ef0d9a512c1f48003012e00b414a81550472006421f84f500d215e493d8397087645f451c402f800608e400c843f01c21bbc36680bf07d2025c016829509ea01a4017944b007215e42bf806127260554385927b03d62be2030cc750952063a017c00301c21bbc36680bf07d2025c0168295289610ec01c857924f60a4a00cc6cd01c20fa4001802d04721bbc03486b5005e131c0309357014654bc050829100da295c00e843b0032410c01c857926a900662fc823904f600640488aa880c303841f48003012e3852017c0e107d2000c04b8239017e09e41a0833d2a9238f470884311c561a8401c402d81c20fa40018097047213d4377802d005e131c0308e2d1c160b141a0828880c310fcaa4908e805f06dc07083e901c2000c04b823909ea066c0179357087e403a017c8ff2cf237ba016c1b701c20fa400180970bd608e43778069017e1ad4016802f0be656741a883bd0f2e1ff430b85f9052201261ab814f1bc100be07086ef000602fc0db802d00720fa404b8239005e028c21f8cdb218d00e61f480970bd606e43fa87910e920efc2da8244805f06dc47f8e191c3a336c8b5402d8af216142bf91b1194a4e4c0aa400381c213d43778069017e1ad40de83e904ca023c2fb93eb0b5e4c0411080a902aa161413881b7005e000c062802d2382096c11182af2792151c036872519b640cc8738ec7212607a40d0848702a241ca016c0c506820ce419e968106d60b0a001c5f726024fac33f86b50072559c130825904620d0419e8049000650b401680fd087609241a7806107223932138c5850cd60fa44bf964b0bfe48e4408827115390556636815518950a562ee829481534fac11093010bee03843778069015202fa14ac66b0b0a25fcb2585ad0fad0a4e3398c6c815317741498c6d17b2032c55f8143044a) (q (ReplayFast.packedGroup 6 0x77c3b0818904ed009603a81c5004a029c0858a990bfe09c42ed80b9035230d40378bb880eb009437c80a6804b2a64012881922920f0c5dc91052d16316c00b80c9002e13d400091f080df09c48a68413014e066c05d813b00de0d6403a8a112a5e025c961809f044e055470d407580de0d648a680a703362a6411782b3038a0fa42ff8b63064e06cc26c933680df09c48a680a7000213bc03a806e81774534053841327ce01bc05d882a8367316c0b3c01723e105562668657002e316c03484d9075a599c053410b8de6316a05dd20d004901be0378c5a80eb20ac9069249274e31241998a1080df53ac5b1402584e24df41ac40178de61b7c19786f1004a4c0c34a91330b3e059c32c81eb0176005c085864b061e521c188947b0b820cfc15e845100de464c12f8f7080df196418782350b820c44a43805f285a583403a4025865e059c0688977065e196418785d30b82521c37881eb002e029c0aa86690d2a1a5c3408ab125b201bc03683690686009429282e304be3384653919482cf1a5c98a4155802e1a5c34a810b0cb20cbc0aa40bb802e042c34a86970cb20cbc05d815584b60944187931502ce088205dc65903d602ec04d8695002e2de405386690d024d1440f87c10b6615fcb0f40bb802e029c334865903d61a5405d881110161afc90686f1268a289451395ef138102ee00b80a70cd20cbc34a86970d02373435385b305c606cc2bf80bb0de22c5a05dc017014e1a042d98dcd0d2e1a54197865903d619a435382e3036602ec2bf86f101b2252cb2a8155144d06ce58a80d904ad02ee00b80a70afe1bc46064017802e085c14840178366090400b810b090a08dc05d881910464814396829516e2195c9f3813b21f62d5214ac13f29590a4608584d70cb21a5c36f86e121a60c4498a8f8502e2061c81b947b1d95090632c81ea842f1a5c05596a503671b7c197865902161a5c1889315036651ec26b82bc8367135c0cd824082cf06cc8fa410b8d2e196408581670de628240f5c32f25b5059e08586950d2e1bcc5ae80a7187a2a4c19387510de230fa0aac0971bad042e0aa86950d2e196419792db0de2042c04d8a11141a283c4b689bc8217055437886950d2e4e9c410874d021631340b38a94821707ac0aa93a710421f4c34b810b0afe232c1ac410b82aa07ac37893a710421afc3a6832f0d2e19643258b61152e087ca84924d188e15e408581b718360d62085c10b0a9d07ae0aa86f1274e20843a68697038a2a640b3d63106b1055634b8659065e4b6c0aa869503d60a5413882910de237140f44047966e00760708baf02ce011c00e8cfb1749011e5d58ba9059203845d7832b02ce00745d285e109b2348200ecbab008e2ea40708baf02ce00748a740478df22e8c0b3804713da17a40708baf0cd21a3c23a4047808e4cbc10b80e1175e059c33482cb031e1654a5d8ba8808f03845d781670cd21a3c0238ba90bb617f4200821781c200745d7404785922b940b3804713da448440f875b0f82085c4728dcd036e15e4242836706b20ba45d440478bea2b9433d8047105a0384a758bae85974cbc3ae829685931be45d140e18592059c5d582cb06b20b345d086f101c22ea2166cbab05960d6424284d709ea13bc1d68b37020a3234901819b1f0a0fe439e42cb97565a9c0b385db0cd2465441086bf052e0b040c795ef166d0b263798ba2858b134c64b416f831205ba15ed0b3056f3dbc0c38eb080bf053c02f80e3105101de150807680c307bc2078fc28007000c030428f80060a3a15ac003126d0ac600183c6855f000cb4840b5800602d206dc00301b50ab60018b7a840f000c10342a78006268214ec00313490a560018b648527000c553429180062a6a144c003148109d60018c2884e3000c62c426f80062fa2132c003192909860018c7c84b7000c5bf425580062c6a128c003191d09260018a66848f000c5ce424580062f4211ec003196d08de0018b988453000c56742238006330a110c003156508560018ad283d7000c62841e9800631520e0c003172906f60018aca8373000c66041af80062f920d5c00318f106860018cb282f7000c4e94169800630920b3c003175905560018a1282a3000c26541439816122caaf41239a5612c427b40738246031403980d0828304bca6c93792b9904e609187990079049e001896882373aac45b82508197043caa294bf0195043e747836d1cee52fc6f940f990aa05a2067c16506d9032e4cd8984817f03d4236815a8137279c00180bf13d6026c4ed80cb13ca27a43348237232d026e00b89df01962794024809a8197005c37c89de817f005c37989de802f005c4f286f1017d005e00189e9017e032c356883f1086183c278809b2bfe278c00b89e68137026c4ee40bf93d6136405f882b241a276400189e92216279a05fc0bf13b6033c4ee89eb234a57fc4f140cf800627a44f580f9103249241f584d1017e276c4ec80cf236e27948d295ab13c503e600191cf13d102fe22680be81c3135c3348687090a043c8cb40cb8006276c37889e513d2135c4f386692d42206c8cb40bf800627a405f866913cd02fe00189e913d6276c26a868d25725a844f340bba74e4d744f3409b800627a44f386690bb64abc04d89eb13ce1a0ca1189b68137000c4db89e90de6277c4f3809b01760cbc4eb40bb8006) (ReplayFast.packedGroup 6 0x7e204ac6f30372025419581c0812b1bcc0dc8095017620ac8ea805b035646e40b4409580b606ac26f84d303721bcc132405b8006016c052800309b202540dc40a5800613ac0de8003224604ec06181b908321d4c0d0868b270a20c439a882f0d7e0cb405a81b50092112c13283650336064c05283db07ca4cda061c003012b0254a88405b80920992001c1c103d2016c0dc86f304ca135c06181af00060712061c05b03721bcc13281e9018613bc0d5840705621c5a061c05b02ce06e202dc1e9038a06f4157805b037a0cac0d581e9027e212a02dc0c30276016c0eb8392818718142b4819b229a0992001c1b5053e0bf40f484850186000c0d5813d053e041434980e708b20d940de822510a2029441a40e7863a1e8487f91610379030e18e84d7080e0b6c0a283b8812b0c6437286f30dce1b8419d8265065e07040de81af0826064409e87f10eea324ca3b873519ba030c0f482c10b46039c04a81a083231bcc0cd826482eb06540c88eb102ea42ca0cad0091d06063480a41338c1e04ca02ec05d213506460bc95d482bb240c3fd815d06a5035e06b82188313059468141718676067a089c46d02a20eb415a40af818a020caaf8ded08da0a3c0c48611009a243c1a18af90406351c0aa80ad131e1824036806b015e38f40a881710a760c341b9807923ba17b4125889b0226074c1c5803f2336467427d8a3282e301341d34155896a0542043c08302d605540c48171010d05ae04180e3050e059c0a540878106029c8b380c50de237b40aa8e430d42092c043816b088e19ec66d80ac82d71bc41cd8439038e4594370816a810f0744002834906be021a033c0670a2607c20c4c0010962019a0b8c98f09ed0556392929281ef01cc23480f682330cac19389c681f7009c18d8371069a11aa07bcf6f216605c480a40db810603a4a43831b2405036605e926b164902eeb359397038901fe03f82c518f502e626c95ce810b25ec357871a806b029c07d82ad020e2cec4ac8b80806300c47d08e8f030640e2018cca119d1005627781668023108c40e400d802a09e4042803500620c9c05c800d024e00443c6882d105620c4919920d0e6a504c04f80bb01ee18ecb364011802a021401a803101720034093861104f2036404f829b2826207c40c828f24661cc407b81e100e2433480980c50021036600a8035017200c4006812704f20ccc9678caf017613a401280d9020a036c30a83372d6620ea06dc15f0a2a3dfa05dd3310c2201c405d883b1052070c07187db129e0a3c1be40bb854200a2006c0b9010a00c419382230f1a20c4384800d014e136405d400d806a00540aa933102760aac0188085064e02e4111878d10621cd441687a324661a3c14e82a704fe09f42ff827901b6046400684e901ee009432381050ad2116c16e819706fe09ac57382de801b184403880c5051e00320aac031010a0c9c05c82230f1a20c439a882d2466005401a8279013e0a6c09380db01ee01c4062811908da00360ab800d1315046626f84e104c2012401240f7864e1334274815f004a04143f6826b032e04ec12140db8a2e078205cc03501720052018c035010a005401880b98de64b14197806f802e0552018c23701262e6c05c8b7100de027c9988333028e00c403b86812c5a569a037c6110ce20024ad28049143100d6042803500de036c11b80f71735036e09e82250bfe1f4440b876f127a088a037c26f17d602e45e1806f229a029a037c61109ea002201ac085002a09e403780db0232062440c92490069062603786f3014e066c04280db16860c9c3988189004a030c09d8c990361062608c808500de036c3ce8b43058213c40c7844b00760d946484119810a01bc06d8b430de6029c0cd809f00020a6ca09881f103248cc3988119004a1a5ca8882c10ad60cdc0c7901303be38d47f581ad12050466193810509ae06543f640db8bb61e7a061c10509ae0642037c26f0de604f411b8085044a1f443ba87090ee61d54053806f01771b6413a406f8642135c269802504c257fc11e869100dd0216114801504f2030c05d86f3258a0cbc0538001013e44ec042819b263604ec6d140c394ca08a414b8da9222100d65eb85f5284e4b7c0e485af0462109c1ff8034802b18440618009018600541978188802b005414485db138627cc21b809a81871bcc00a8a43002a0a2405c914d13e9024e2c781dd15a1005600a8093018609ec06d810b06760ce47fa8987001a0d72085c611051d036e00a86110186077414790b08187005405dcad104520dd45324093802a184404984e90011024e3088015004a02ec13d809317360c9c0828009018611b428b9203297e302a049c0150c22009405d821f099a08e4049858f105e1d54b3280db0682251408680a5001211b419c8b2481b709ec308800908da422205dcad1023208a200ac0bb05fa00542ef82390c22042c34a879f01b5042e05d80150c1e0c842ef96af0f3e1dcc08582368177005410f827b01761bcc2ef860f031209bc5a181f30d8a20843aa961b031e1a5466c4189802e062200ac015052e005c05d81a98de6062615f815580024d2200aca65063a0bf400a40bb86320cbc19c86f3067602ec053410b8bbe1d541e8957f047902ee00a827b03363fd204bc67f058d00561148a65002a0a5a03ac4ef13224f9a037c2250c06)))) (q (q (ReplayFast.packedGroup 6 0x8466e814f12ee525c07480b701da00541be851f00a647720b8c08d066104f642a89772cf60cdc04680e3015d03b60a788550c9e195c2598142811f139468c4085808e05e40c68e48804305c40768061292e02140478021018a086a087cbdf021d03b62668084811f05c43168171292e07bc042c171011e525c0308085018a0604215408f82e2302c236808f01da04f40c9418188da00020b8c33b027e05c47e190b3033e0604a4b818f1d6105c60b88183031a0cec7dc4171827e06140948170830b061473580c7018a0cec0d3819d08da525c7024185830a0cec0ce8ead292e03146ce418f818a383209fc517000103b600f8244812311b4605402183de360ca4b80ec803f007c01080df01222ba45848b1d027a0c94aff8b150d1618048f084bf19bd024601080df003e02445de8c65091e2da2048c02101be4c6c048881917a64414aff818f11da4782048c13d01be4c6c40c9149222202445c0402180422ba456d91110ede20949be8af480434c6c40f923300422ecc14b8b3b03da0ec40534021a63620648a486a92222297a00fc01f0042037c09f84dd16022ecc98d8819229244445ae413f8042007c06f813f011a176ca148819240a0bec2528bb30c7236f2010c4d3093e053c09f8192803f04fc00f84df00421c1c3e487bb271a208c98d8ad4803f127c0a7813f003e2f4c269819380023f0a00fc193163a134c00f831d15c5064e09f8001032609b447692830ede209498d4193893e053c09f828b014d0506021804d05c60cdc352814123110646021804d0186104c235416f87c6263c1ec41418af204b2004c611001100ce30880328007050400140438086000a03cc07900050526308814882d30a14001404b8096000a0b3c61107310136026800282c70d2c00140818102000a0adc1ff0005003e0078002828b1e4c0014131904e000a096c8030005047629d800282330ae400141058566000a080d6630005039e308894481c3184448340cb8c220da2064c61125dd030e3038002817f08ac00140bba7be000a05cd3ad000502d64008002814b18ac00140a18c4e000a04fc6090005026e2f88002812b17b4001408d8de2000a03fc6f9000501be319800280d319a4338809e80ab046404d4009802e0022019c00300aa00cc03484d9044101a6a148819220a13640968a5e8067000c019805509be01241499429103244140968a5c80ab00cc22680170006085443d8ad100d213d4b018a8f00aa2b1a034cab509a62aa4aff80688067005c019806f042900ce019914d017101be001801700de01fc0468669012a2a7426b914d15690256270966d14b5023656884e1004901fe0198aa880df137c26e8a9c80d308545688ab5158e1024547405b8de6000200bc32f002e06a200fc145003d015e96781d4808f062c0b740338da201a200fd1590606169c607401d9496023200ac33b0411000e00f8015093e000c00e8819240a0bec62b803309d2125c0238057033205dc00582f10196056ca5f821280af007c001801d1032481400a82fb18ae00cc24b84e9027e208c39680bf02c1011e001801f003a20649028575002900ce00a801f0006007440c9205027e127c03f91ad184d000e0018033038a4d7440c920505fa015c19786f3002e005409f84a5080a089c0374033812a00cc02d8046812b005400f801d17ce2064902914911b6371a02dc095014220649028057002a000c0f3922f176e1014278875300b502863628002806700540a2800300662064902914912c61fbc37683190de6544461f40958006179c070405b852e063c02d81c5002a000c93a804680b706d400a8003176e10440e28abd17aa011c33d8b930fba112c27883650475015e00a84dd09a61bcc5e696b7187d008609f84df2675007e0da868f0656005426f932500050076001937d184d005600a801f000600740e286690042465441187091032452404a81b52222058cb508bb68043015c00a801d0006071433481b522b62f3200ac09505fa058c0108015000600740e28669232a208c3848819220a007c0da94eb2d42315a00ac0150129008604a80570042005464b4021812a0bf40b1801d038a06d40528002803b000c2f3801f06b2015c02d81b50142008400e40a18006179c02b805b003e0d6426b81311402071433481b506662bec30e80a11025025602b8009038a000c02b8c610cd2007c61981b5012a207c3e088192292187458687d5002e032202bd14d00ae1bcc08e40578006453460185e70de631ec17e801f036a071402b80a586563482010c31d0041028638496a080430284888401f80425adc0da81c50d12000c00f80b5161a19c42088c7b0656029440f881924661f0488282ed1b9a1b5c8f0810109061334b1a8c6e816b007c01084110006089c3408697154631ec0e294230cd220ac90680a48043007c04a881922921f5400fc01f0092002200fd129009213b41d691230c1e007c29f91dd08d223441ef401fa8b601240e291230276183c1d6800301be13b400f86690d2e076c35c8483085e09740108299000a093404185d707be46541f288230e1213fc9548162814b000c8ca85e7180502569af800280b722d4001c05b012a06e4a888002812b1b4404a800880b7025402d81af065e002202dc09504ca016c0d5813f0382000c17e820f029e06e434b84f10ad6) (q (ReplayFast.packedGroup 6 0x84003811f0a2e02f2010d327007900760008028800f008c18c801d264e0c441548007009a0d0c129928d0221001e18c8023003a44ec18882a90632001c084928d0135007618c80230042005c00e80c525264b64017806d0686015c02a85e9024e005c0178253012619a4955831902821a0415f401d80460c6400e91dd251e0d0c00f80e70099007600e8023802e008419f8341260600cc011803d80020062011c02f00464c6c411872d063206eca438199027651ec00f816100aa072c2498901030e23ea019c017005e0c6419f9189259e20ec10e8055036e076404b40218066026400c947b229a0c6401040338132453418c801900660bc44c7802901d200f2019c31901320064040807706860c6404c8029003201dc03f8073290e03dca488179031600cc79a82691359020604c93ef003100f601e814c80e701fc18c80810132005c19f833d003e01cc050928f0051028618c8073229a03dc4c78179031600cc306960301b63cdc13d8280810302648a683190142069455880190043020418793d101d20082040c319055206ec04040a18632007c03f80990686039c07080a30172196405a8313014201da05cc07f003e0384073831901320c4418780b50d324d4403b40b58ba6172406b857081470c641a194870415028694791dd0137039c1a1409980fe11b428b801709d2026c90180a1018a026469d93a081430c64592409b82ca043a04bc2832d3d00f603e8083005252fc01e402f805e025a04cd14d024d025e10a8327048d023e2748018810b0c34069408187a6008203bd2d9005101c67b98173203900be196832b049100967ae8fb504ce05f4017400b829e002a008c011002e053c2788018802300442ed802500e20bec3dd88230d8901c600b8bc30022176c3cf8aa480c3057c00c401184ea098411b801704de0a7c18e8229044a00445be40479ba613040b981771b6d00a60238028803300640cf800b003201840dd801480c3002c018c33f07e9006619d800b803200c400581028063018400c851b0061018603894bf00c101c608980c5042100666498151003201c4a5f8211018a00c2025c0a1009501c600c8071067606ea038cc93003201c4094930322660054040807703ee52fc04281531a29021619a83f4810301dc33f94bf11e6025c0a892f880ef19fc07540719926054407c40458cfe496c29380fd02a2111200cc061008a0054649833b067e006406384151ff645ec0a89206808b0184022833b01a2006406384151ff603cc74593b3014501160308017067601cc00c80451561018e26692e911e501262e485d3040a0f62023c085008e394c0bb8f3c8033026400c4045808a054c035810d022d011603580c70a52035499983110626194432c8663055217242e9823504c6009c1ee834903a100a604784aa803f00a42668017008a007c19c8071018a018c024807f00ee266c0a8898a80ef007c01484cd002e011419c807100c608bc0828049818a049c236898b240601244cd4063803e00a4266833900e20314022801702da03d40408091024d007e00f804580521334031401fa27600a4266801f0d824a4c0ba4029803e011400084e902be00a419c828d06822ac498a8b24808b00a400b804d06720d0407b810b194500a600f80290002078403880c50002055c4bb91dd1d4a266a014c02908da4332014c4e9008a480c014815f0a2e5512022c4e902be08bc18a96270a2e033a014c15f018a00a472c913a8053020c01484e72a2900a600f80c5039e02b200fd331008a051c11782a10d7600a4151801f013602fa00fc0452662051c03b8657002e007a022c22f23120ce400b82a106664cc401488291076038c4a7814d023a29340388a4b0106081c09385152112430c1ee86150192433a011c8f115c60c9c52a4003802a013404d92c70006008c07282c322f6093c32e82a5017d008e0018015009a026c98191330202292c2e88231059e008c06a8565008a114cab1808d010f0cc4034c153037d008e04d8015009a292c08085d1016a07241188003260644cc96380b9067e1674229917b004619641164003802a01349819133082a04bc00194d924b6174405a8131011a072419d81530b3a42c4214815b057500765df8068802b005419d8015027e007202dd3fd2a2204ca01bd14d029d0086092817f056d007600a802107c200840a780152ac600749fe951128f604ca00ec015067e00841a0803708da4c0c66e885502a6595c8598125018a031c00e81cb01521cdc4e784d913a900de0a783ad0976450c210967b02a6049200fc1270216449200ac021002a007c00a805b0042053c25890b103ea00da034d4731e75007e0ba967b167e03140718158802b007c00a402d80fe000200fc021029e12dc2589125000100560108015016e03144bb4015802a0ce4010956319ba053c42a808702e2048caaf890f014a12d4236801f1c9620540c08089000a08fc3708126803f557c2368337067209640ae801f033628cc4e4817b00d200b44da4087802a008442a967b0106038caaf833708da02bc04680ad01960b040434123802a0ce40108cdd029e21540b8955f121e0cdc25a846d12ee03a493c80890302392c0ae801f2332048a00fc01f04a90606525825912be52c20b8d49712ed00560b8833900420054b3d80c501c6263c100401582e2) (ReplayFast.packedGroup 5 0x2e01b800980160cec004400b824e005c00a867f001207f40058009024e004400b83410046005419f80210cb21b7c8bd84151a46003440240218016049cada8010801700241a0833f024e005c00a867f05560084a88800b03fa0fe400c8075004a00c4242848703120de4022804307e225e47d78f23040600fc01982d31f7100ce45588a280633efc7b5817d215d002e00b9563029e0014277805a800b007400a8083018e1054002813522f500260938009000219fc01886b7002e49ac37186e7001618b40628121006a04ac1a1400ba4d652fc01a83cf132e008c0a84009801200640238033007a0054005833700a60fb44bb4047824e008c0a7403d806600f4010400b824e00cc005956300b500f60cd88a7297e02dc71e4033824e00c44c78b3f01061adc00a800b02d612cc0118033009100c601e80312abe038ca5f8127002e053cb3d84ef131500c601e8855018a049c00b8377016e00c436f898a807b0064093842b18161b9c06280dc806b03640144031802a19fc0a1402b806e0062013c0150556049c010804d001e066c1a18019010a2154ab18cdd06ee038cb3d94bf004e011c47e80b11316022c015843100f200f2010c015006a00c406080350042049c007804d0032002c66e80e924f22cfc209837d03c6022403c8119017500d6010803500aa006419d81270279015601a8021024e0cec00740358042029c02a8341024e000c02f9357006a015a02fc33f0a4e0294476870080af23b40548106806b0cfc1a09303006a015c053854911da44f45a64035824e005409880570186095c01a4057839a337403d40558042015400c80292cf6031407188ed0e290156093800e8093265c1068055029e0314b3d80e316a212c46d340218092008202ac1fb00e1008600c80df029e480c046860f00420eb4a49814912ed012606f86b7002a19fc27781511226053c0b28e770dce1b7c7e68d0304e62f7a021c6e71aed00f608d855a8077019c03e8083108900ce19b806680470f9430784ef292600861d684ef0c1e023400b841319260054b3d867f01de00ec8b280ab02ce4eea00ec33b000f008c00b8007024e0132003c023004200bc019801d06864a3c0038039801e00a2003c007018a00e407187148073462411a80430466172400b800f01f6012200ec021003a2134949401d8066008c0108343251e0072019d487067e008400f802f0046005c98180332312010c02f883b025a0e8c0e6854907560642019c02107c2001c016947b024900be004802388da001c858402180420184010802f0032008c01980ff019d00ce26680c5007100be010808f297e001c49d89388047))) (q (ReplayFast.packedGroup 4 0x34348bf83870032467402e4019808239fa009c00b0012003c00383370002215405789768023007ca978000801b000400f952f0016002400780012abe262c0718083029a43348948051084a018a001c0012abe262c03e801301390006004807f0022002400080212662000a000c019001200340af8023012a00042578150801b00940068e0480470034012862d00464c0c19f860a80030024000800b0182027c0f24025a6ae0092011c019001200b2010c01d00290006010801900020034012833f1052002404683f50046069c06380868047009419f800d00420064000802300124c0c30583f522f60b0c414808d009a17242e0813703a2152403783cf010d00860108025801201fc00840238012174c006801f004601fc605800f0569008e004807f0012000a006c00d001200640b4800d0676002404694bf0032013c00e80688043145c00c40118012003c00c400da97e033c19d8188801701fc004c009001a0044005800908da52fc067401180120044010846d001a480c00580e327425512010d14d0011004600594bf00120034274849705e211b4109898a80170024005800d8a2e0cec017802a801700340048037001a002c004846d003e10ccaaf400d81220022005c009034a0024236955f001211b40668c0b0016001c00f830b2ca9) (q (ReplayFast.packedGroup 3 0x162006c00124d60024046833b02a642c2005c001002a052c07880e3067e019a003c0170007002c0018007001a0cdc013400d8006000400380e32cf652fc00580090071001e0058009001e000c0068007002a000442a80ed066e00ea006c0070052031438a800302a5001e0008003167e03a419881388007000442a800b0012007c0038337001e0c3400694bf27de4774234806b000610cc6f6815500f204641258009001e13dc7508e42801b0004003830d1796002c004800f066e013400f8855001a00440098431022a25dc041804b015a238c4c384f7016601ac04f83ad06e6029c8b8807902de02540d1886f00ca) (ReplayFast.packedGroup 1 0x4003801d00030024000808d0005000619d80010012558c42a814f001a4534005801b0112022c0028119001200040b181451c3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35162 : (runProg 6 (evenMask 217) (s35162,get4 s35162 0) p35162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h46 h64 h78 h79 h87 h91 h94 h96 h102 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35162 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,Z7438,(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R Z5134 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2076,(R Z5681 u102 102),Z2076,Z2076⟩,⟨(R u53 Z2817 53),(R (R Z6808 u30 30) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4254 u91 91),(R (R Z7644 u30 30) u94 94),(R u65 Z208 65)⟩,⟨Z1198,(R (R Z5250 u87 87) u102 102),Z1198,Z1198⟩,⟨Z2241,Z5837,Z2241,Z2241⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩,⟨⟨Z493,(R (R Z4503 u102 102) u124 124),Z493,Z493⟩,⟨(R Z1470 u30 30),Z5383,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6090,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3321,Z7123,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z719 15),(R Z4698 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1828 4),(R Z5493 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z6522,Z2672,Z2672⟩,⟨Z3637,Z7280,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R Z7457 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5171,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2128 121),(R Z5701 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2893 128),(R Z6852 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4306,(R (R Z7695 u30 30) u94 94),(R (R Z279 u78 78) u102 102)⟩,⟨(R u121 Z1268 121),(R Z5287 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,(R Z5854 u124 124),Z2313,Z2313⟩,⟨Z3072,Z6976,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),Z4606,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1567 15),Z5404,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2495,Z6190,Z2495,Z2495⟩,⟨Z3417,Z7177,Z3417,Z3417⟩⟩,⟨⟨(R u14 Z771 14),(R Z4721 u124 124),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1864 68),(R Z5524 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2718 u124 124),Z6606,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3718,(R Z7303 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4130 u91 91),(R (R Z7502 u30 30) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5190 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2183 106),(R Z5799 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2922 57),Z6892,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4349 u91 91),(R (R Z7754 u30 30) u94 94),(R u4 Z352 4)⟩,⟨Z1334,(R Z5303 u87 87),Z1334,Z1334⟩,⟨Z2346,Z5871,Z2346,Z2346⟩,⟨(R (R Z3180 u30 30) u64 64),Z7017,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4647,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5427 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2582,Z6302,Z2582,Z2582⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨Z892,(R Z5066 u87 87),Z892,Z892⟩,⟨(R Z1949 u46 46),Z5562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2741 117),Z6722,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R (R (R Z7358 u30 30) u46 46) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4205 u87 87) u102 102),(R (R Z7568 u30 30) u94 94),(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),(R (R Z5216 u87 87) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z5819,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z6915,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4480 u102 102),Z7821,(R u65 Z415 65)⟩,⟨Z1367,(R (R Z5324 u91 91) u124 124),Z1367,Z1367⟩,⟨(R u15 Z2420 15),Z6017,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 Z3244 128),(R (R Z7058 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4669,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u106 Z1752 106),(R Z5477 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2644,Z6394,Z2644,Z2644⟩,⟨Z3574,Z7243,Z3574,Z3574⟩⟩,⟨⟨Z938,(R Z5096 u91 91),Z938,Z938⟩,⟨(R u103 Z2028 103),Z5580,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2758 53),(R (R Z6769 u30 30) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,(R (R Z7401 u30 30) u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R (R Z7444 u30 30) u94 94),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),Z5158,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2097 57),(R Z5687 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6823,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4278,(R (R (R Z7648 u30 30) u46 46) u94 94),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R Z5254 u87 87) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2261,Z5842,Z2261,Z2261⟩,⟨(R u57 Z3003 57),Z6939,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4507 u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1484,Z5390,Z1484,Z1484⟩,⟨Z2481,Z6110,Z2481,Z2481⟩,⟨Z3337,(R (R Z7132 u30 30) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z723 15),Z4705,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1836 4),(R Z5497 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,(R (R Z6542 u30 30) u94 94),Z2679,Z2679⟩,⟨Z3647,(R Z7287 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7466,Z35⟩,⟨(R u53 Z1041 53),(R Z5175 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2169 106),(R (R Z5705 u102 102) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u128 Z2900 128),(R Z6865 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4323 u91 91) u102 102),(R Z7728 u46 46),(R u15 Z295 15)⟩,⟨(R u121 Z1280 121),(R Z5291 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2320 u46 46),Z5858,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3076,Z6985,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z577 68),Z4614,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,(R Z5409 u124 124),Z1571,Z1571⟩,⟨(R u128 Z2499 128),Z6222,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3451,Z7181,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R Z4726 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),(R Z5528 u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),Z6646,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3726,(R (R Z7310 u30 30) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4154,(R (R Z7512 u30 30) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5194 u87 87),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u106 Z2187 106),(R Z5804 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2929 57),Z6902,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R (R (R Z7759 u30 30) u46 46) u94 94),(R u68 Z366 68)⟩,⟨Z1338,(R (R Z5307 u87 87) u124 124),Z1338,Z1338⟩,⟨(R u106 Z2386 106),Z5962,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u128 Z3195 128),(R Z7027 u46 46),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z645,Z4655,Z645,Z645⟩,⟨(R u65 Z1689 65),(R (R Z5445 u91 91) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6322,Z2602,Z2602⟩,⟨Z3528,Z7199,Z3528,Z3528⟩⟩,⟨⟨Z908,Z5074,Z908,Z908⟩,⟨(R u103 Z2008 103),Z5566,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2745 117),Z6734,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3762,Z7364,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4226 u87 87),Z7586,(R u68 Z167 68)⟩,⟨Z1134,(R (R Z5221 u87 87) u91 91),Z1134,Z1134⟩,⟨Z2224,Z5824,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z6921,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4485 u102 102),(R Z7837 u46 46),(R u65 Z424 65)⟩,⟨Z1398,Z5333,Z1398,Z1398⟩,⟨(R u103 Z2432 103),Z6034,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3263,Z7071,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z707 15),Z4674,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1788 u39 39),(R Z5481 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2648,Z6414,Z2648,Z2648⟩,⟨Z3585,(R (R Z7251 u30 30) u94 94),Z3585,Z3585⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5100 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2044,(R Z5584 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2762 53),Z6776,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3803,Z7412,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R (R Z7448 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5162 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5692 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2859,Z6833,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z237 14),Z4293,Z7675,(R u14 Z237 14)⟩,⟨Z1224,(R Z5277 u87 87),Z1224,Z1224⟩,⟨(R Z2266 u42 42),Z5846,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3014 57),Z6943,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4511 u102 102),Z546,Z546⟩,⟨(R Z1496 u94 94),Z5395,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u128 Z2486 128),Z6126,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3353,(R Z7141 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R Z4710 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1851 68),(R Z5502 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2691,(R (R Z6550 u30 30) u94 94),Z2691,Z2691⟩,⟨Z3672,Z7295,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,Z7476,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5180 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2175 106),Z5790,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2905 128),(R Z6874 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4338 u91 91),(R (R (R Z7737 u30 30) u46 46) u94 94),(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),(R (R Z5295 u87 87) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2325,(R Z5863 u124 124),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6998 u30 30) u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4622,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5415 u124 124),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6260,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3460,Z7185,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z5551,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6678,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3732,Z7334,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4174,(R (R Z7522 u30 30) u94 94),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z5205 u87 87) u124 124),Z1114,Z1114⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R (R Z6907 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R (R Z7766 u30 30) u94 94),(R u68 Z373 68)⟩,⟨Z1346,(R (R Z5311 u87 87) u124 124),Z1346,Z1346⟩,⟨Z2404,Z5978,Z2404,Z2404⟩,⟨Z3211,(R Z7032 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4659,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1712,(R (R Z5449 u91 91) u102 102),Z1712,Z1712⟩,⟨Z2609,(R Z6336 u46 46),Z2609,Z2609⟩,⟨Z3536,Z7218,Z3536,Z3536⟩⟩,⟨⟨Z915,(R Z5085 u124 124),Z915,Z915⟩,⟨(R u103 Z2018 103),Z5570,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2750 117),Z6745,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3776,Z7368,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4234 u87 87),Z7607,(R u68 Z171 68)⟩,⟨Z1146,(R Z5228 u87 87),Z1146,Z1146⟩,⟨Z2232,(R Z5829 u124 124),Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z6925,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u102 102),Z7846,(R u65 Z431 65)⟩,⟨Z1410,(R Z5354 u102 102),Z1410,Z1410⟩,⟨(R u103 Z2444 103),Z6054,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7078 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4682 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z1803 103),(R (R Z5485 u91 91) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2661,(R (R Z6454 u30 30) u94 94),Z2661,Z2661⟩,⟨Z3593,(R (R Z7255 u30 30) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5109,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2050,(R Z5673 u102 102),Z2050,Z2050⟩,⟨(R u117 Z2783 117),Z6784,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3823,Z7420,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7453,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5166,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2121 121),(R Z5697 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),(R (R (R Z6844 u30 30) u46 46) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,(R Z4301 u124 124),(R (R Z7688 u30 30) u94 94),Z251⟩,⟨Z1235,(R (R Z5282 u87 87) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2270 106),(R Z5850 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),(R (R Z6961 u30 30) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4598,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R Z5400 u124 124),Z1553,Z1553⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3375,(R Z7167 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4717,Z758,Z758⟩,⟨(R u68 Z1859 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2714 u124 124),(R (R Z6562 u30 30) u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3679,Z7299,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3943,(R Z7483 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z5184 u124 124),Z1076,Z1076⟩,⟨(R u106 Z2179 106),Z5795,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2917 57),Z6885,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4344 u91 91),(R (R (R Z7744 u30 30) u46 46) u94 94),(R u4 Z345 4)⟩,⟨Z1317,(R Z5299 u87 87),Z1317,Z1317⟩,⟨Z2336,(R Z5867 u124 124),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4634,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5423 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6280 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z5059 u87 87),Z882,Z882⟩,⟨Z1937,(R Z5556 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3738,(R (R Z7353 u30 30) u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4190 u87 87),(R (R Z7529 u30 30) u94 94),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z5210 u87 87) u91 91) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2214,(R Z5814 u124 124),Z2214,Z2214⟩,⟨(R u121 Z2938 121),Z6911,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,Z4414,Z7801,Z384⟩,⟨Z1358,(R Z5319 u91 91),Z1358,Z1358⟩,⟨(R u15 Z2411 15),Z6002,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3235 u64 64),Z7042,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4663 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1735,(R (R Z5453 u91 91) u102 102),Z1735,Z1735⟩,⟨Z2623,Z6358,Z2623,Z2623⟩,⟨Z3550,Z7232,Z3550,Z3550⟩⟩,⟨⟨Z922,(R (R Z5090 u91 91) u102 102),Z922,Z922⟩,⟨(R u103 Z2024 103),Z5576,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2754 53),(R (R Z6754 u30 30) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3783,(R Z7392 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4246 u87 87),Z7635,(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5232 u87 87) u124 124),Z1182,Z1182⟩,⟨Z2237,Z5833,Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z6929,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4499 u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1432 96),(R Z5358 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2461,Z6078,Z2461,Z2461⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7097 u30 30) u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4692,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1818,(R Z5489 u91 91),Z1818,Z1818⟩,⟨Z2666,(R (R Z6494 u30 30) u94 94),Z2666,Z2666⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z978 4),(R Z5130 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2061 103),(R (R Z5677 u102 102) u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2806,(R (R Z6796 u30 30) u94 94),Z2806,Z2806⟩,⟨Z3829,Z7428,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,Z7439,(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R (R Z5135 u102 102) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2082 u102 102),(R Z5683 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2819 53),Z6809,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4258,(R (R Z7645 u30 30) u94 94),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z5251 u87 87) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R (R Z6936 u30 30) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4504 u102 102) u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1471 u30 30),(R Z5387 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6094,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3323,(R (R Z7128 u30 30) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z720 15),(R Z4699 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1831 4),(R Z5494 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z6526,Z2673,Z2673⟩,⟨Z3641,(R Z7283 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z7458,(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),Z5172,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u106 Z2163 106),(R (R Z5702 u102 102) u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z2894 128),Z6853,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4310,(R Z7723 u46 46),(R (R Z280 u78 78) u102 102)⟩,⟨(R u121 Z1270 121),(R Z5288 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2316 u46 46),Z5855,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3073 u64 64),Z6979,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4608,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z5405 u124 124),Z1568,Z1568⟩,⟨(R u128 Z2496 128),(R (R Z6194 u30 30) u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3422,(R (R Z7178 u30 30) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z773 14),(R Z4722 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1871,(R Z5525 u102 102),Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6622,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,Z7304,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4131 u91 91),Z7506,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R Z5191 u124 124),Z1099,Z1099⟩,⟨(R u106 Z2184 106),Z5801,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2926 57),(R Z6897 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4350 u91 91),(R (R (R Z7755 u30 30) u46 46) u94 94),(R u4 Z353 4)⟩,⟨(R Z1335 u94 94),(R (R Z5304 u87 87) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2347,(R Z5872 u124 124),Z2347,Z2347⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7020,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4651,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5428 u91 91) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2585,Z6306,Z2585,Z2585⟩,⟨Z3501,Z7196,Z3501,Z3501⟩⟩,⟨⟨Z895,(R (R Z5070 u87 87) u124 124),Z895,Z895⟩,⟨(R Z1950 u46 46),(R Z5563 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2742 117),Z6725,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,(R (R Z7359 u30 30) u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4206 u87 87) u102 102),Z7576,(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),(R (R Z5218 u87 87) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,(R Z5820 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z6917,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4482 u102 102),(R Z7833 u46 46),(R u65 Z418 65)⟩,⟨Z1394,(R Z5326 u91 91),Z1394,Z1394⟩,⟨(R Z2422 u39 39),Z6018,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨(R u128 Z3245 128),Z7059,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4671,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1761 u102 102),(R (R Z5478 u91 91) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3575,(R Z7244 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z5097 u91 91),Z941,Z941⟩,⟨(R u103 Z2029 103),(R Z5581 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2759 53),Z6770,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3792,Z7402,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R Z7445 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5159,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2100 57),(R Z5688 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2843 117),(R Z6825 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4282,(R (R Z7649 u30 30) u94 94),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5255 u87 87) u102 102) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2263 u42 42),Z5843,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3010 57),Z6940,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4508 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1485,Z5392,Z1485,Z1485⟩,⟨(R u128 Z2483 128),Z6114,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3341,(R (R (R Z7133 u30 30) u46 46) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z724 15),Z4706,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1837 4),(R Z5498 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,(R (R Z6545 u30 30) u94 94),Z2683,Z2683⟩,⟨Z3649,(R Z7288 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R Z7470 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),Z5177,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2171 106),(R (R Z5706 u102 102) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2902 128),Z6869,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4333 u91 91),(R (R Z7733 u30 30) u94 94),(R Z304 u39 39)⟩,⟨Z1288,(R Z5292 u87 87),Z1288,Z1288⟩,⟨Z2321,Z5859,Z2321,Z2321⟩,⟨(R Z3077 u64 64),Z6989,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4616,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1572 15),Z5411,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u128 Z2500 128),Z6226,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3452,Z7182,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),(R Z4727 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5529 u102 102) u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2727 53),Z6654,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3727,(R (R Z7322 u30 30) u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4164,Z7514,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z5196 u87 87) u102 102),Z1103,Z1103⟩,⟨(R u106 Z2188 106),Z5806,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2930 121),Z6904,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R (R Z7760 u30 30) u94 94),(R u68 Z367 68)⟩,⟨(R Z1339 u94 94),(R Z5308 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5966,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u128 Z3196 128),Z7028,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4656,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5446 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6326,Z2605,Z2605⟩,⟨Z3530,Z7200,Z3530,Z3530⟩⟩,⟨⟨Z911,(R Z5076 u102 102),Z911,Z911⟩,⟨(R u103 Z2010 103),Z5567,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2747 117),(R (R Z6738 u30 30) u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,Z7365,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4228 u87 87),(R (R Z7588 u30 30) u94 94),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5223 u87 87) u102 102),Z1135,Z1135⟩,⟨Z2225,(R Z5825 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2948 57),(R (R Z6922 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4488 u102 102),(R Z7838 u46 46),(R u65 Z427 65)⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨(R u103 Z2438 103),Z6042,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 Z3292 128),(R (R Z7072 u30 30) u94 94),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4676,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1790 u39 39),(R Z5482 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3586,(R (R Z7252 u30 30) u94 94),Z3586,Z3586⟩⟩,⟨⟨(R Z966 u87 87),(R Z5101 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2045,(R Z5585 u124 124),Z2045,Z2045⟩,⟨(R u53 Z2763 53),Z6777,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3805,(R (R Z7413 u30 30) u94 94),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R (R Z7449 u30 30) u46 46) u94 94),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),Z5163,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5693 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2866,(R (R Z6839 u30 30) u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u14 Z242 14),Z4294,Z7676,(R u14 Z242 14)⟩,⟨(R u96 Z1226 96),(R Z5278 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,(R Z5847 u124 124),Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z6944,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4512 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u94 94),Z5396,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2487,(R (R Z6130 u30 30) u94 94),Z2487,Z2487⟩,⟨Z3355,Z7142,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),(R Z4712 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1853 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,(R (R (R Z6554 u30 30) u46 46) u94 94),Z2692,Z2692⟩,⟨Z3674,Z7296,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,Z7477,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5181,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2176 106),Z5792,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2908,(R Z6878 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z339 4),(R Z4341 u91 91),(R (R Z7738 u30 30) u94 94),(R u4 Z339 4)⟩,⟨Z1312,(R Z5296 u87 87),Z1312,Z1312⟩,⟨Z2328,Z5864,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6999 u30 30) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4624,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),(R Z5416 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6270,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z7186,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z849 65),Z4731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1917 117),Z5552,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3733,Z7340,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4178 u124 124),(R (R Z7525 u30 30) u94 94),(R u4 Z155 4)⟩,⟨Z1115,(R Z5206 u87 87),Z1115,Z1115⟩,⟨Z2198,(R Z5811 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z6908,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,Z7788,(R u68 Z377 68)⟩,⟨Z1347,(R Z5312 u87 87),Z1347,Z1347⟩,⟨(R u15 Z2405 15),Z5982,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3232 u64 64),Z7034,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4660,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1718,(R (R Z5450 u91 91) u102 102),Z1718,Z1718⟩,⟨Z2610,Z6338,Z2610,Z2610⟩,⟨Z3539,Z7220,Z3539,Z3539⟩⟩,⟨⟨Z916,Z5086,Z916,Z916⟩,⟨(R u103 Z2021 103),Z5571,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2751 117),Z6749,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,Z7374,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4238 u87 87),Z7621,(R u68 Z172 68)⟩,⟨Z1151,(R Z5229 u87 87),Z1151,Z1151⟩,⟨Z2233,Z5830,Z2233,Z2233⟩,⟨(R u57 Z2955 57),Z6926,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4496 u102 102),(R Z7849 u46 46),Z436⟩,⟨(R Z1415 u32 32),(R Z5355 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2450 u79 79),Z6058,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7079,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4683 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1805,(R Z5486 u91 91),Z1805,Z1805⟩,⟨Z2662,(R (R Z6456 u30 30) u94 94),Z2662,Z2662⟩,⟨Z3594,Z7259,Z3594,Z3594⟩⟩,⟨⟨Z970,(R Z5112 u124 124),Z970,Z970⟩,⟨(R Z2052 u39 39),(R Z5674 u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2784 117),Z6787,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3826,Z7423,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,Z7454,(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5167,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2123 121),(R Z5698 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),(R (R Z6845 u30 30) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z257,(R Z4302 u124 124),(R (R Z7691 u30 30) u94 94),Z257⟩,⟨(R u57 Z1239 57),(R Z5283 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2272 106),(R Z5851 u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6962,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4600,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1564,Z5401,Z1564,Z1564⟩,⟨(R u128 Z2492 128),(R Z6154 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4718,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1860 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,(R Z6588 u46 46),Z2715,Z2715⟩,⟨Z3691,Z7300,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u87 87),(R Z7484 u46 46),Z88⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨(R u106 Z2180 106),Z5796,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2918 57),Z6886,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4345 u91 91),(R (R Z7746 u30 30) u94 94),(R u4 Z346 4)⟩,⟨Z1322,(R (R Z5300 u87 87) u124 124),Z1322,Z1322⟩,⟨Z2342,Z5868,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7006,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5424 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2560,Z6286,Z2560,Z2560⟩,⟨Z3493,(R (R Z7192 u30 30) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z885,(R (R Z5061 u87 87) u102 102),Z885,Z885⟩,⟨(R Z1945 u46 46),Z5558,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2738 117),Z6718,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3739,(R (R Z7354 u30 30) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4194 u87 87) u91 91),(R Z7553 u46 46),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),(R (R Z5213 u87 87) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2215,(R Z5815 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2939 121),Z6912,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,Z4418,Z7803,Z387⟩,⟨Z1363,(R Z5320 u91 91),Z1363,Z1363⟩,⟨Z2413,Z6006,Z2413,Z2413⟩,⟨Z3237,(R (R Z7043 u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z657 14),(R Z4664 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1736 u42 42),(R Z5473 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,(R (R Z6362 u30 30) u94 94),Z2634,Z2634⟩,⟨Z3566,Z7235,Z3566,Z3566⟩⟩,⟨⟨Z924,(R Z5093 u91 91),Z924,Z924⟩,⟨(R u103 Z2025 103),Z5577,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2755 53),Z6755,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3784,Z7395,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4249 u87 87),(R Z7639 u46 46),(R u65 Z202 65)⟩,⟨Z1186,(R Z5233 u87 87),Z1186,Z1186⟩,⟨Z2238,Z5834,Z2238,Z2238⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6932,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4500 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5359 u102 102),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2463,Z6082,Z2463,Z2463⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7098,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4693,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),(R Z5490 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6506,Z2667,Z2667⟩,⟨Z3620,Z7263,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z980 4),(R Z5131 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2062 103),(R Z5678 u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3830,(R Z7430 u46 46),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7440 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5137 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,(R (R Z5684 u102 102) u124 124),Z2083,Z2083⟩,⟨(R u53 Z2821 53),(R Z6814 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4266 u102 102),(R (R Z7646 u30 30) u94 94),(R u65 Z213 65)⟩,⟨Z1205,(R (R Z5252 u87 87) u102 102),Z1205,Z1205⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u57 Z3001 57),Z6937,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4505 u102 102),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1472 u30 30),Z5388,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2479 u64 64),Z6102,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3325,(R (R Z7129 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z721 15),Z4701,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1833 4),(R Z5495 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R (R Z6534 u30 30) u94 94),Z2677,Z2677⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,Z7459,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z5173,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2166 106),(R Z5703 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2896 128),Z6858,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z281,(R Z4314 u91 91),Z7724,Z281⟩,⟨(R u121 Z1271 121),(R (R Z5289 u87 87) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2318 u46 46),Z5856,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3074 u64 64),(R (R Z6982 u30 30) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4610 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),Z5407,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2497 128),Z6206,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3424,Z7179,Z3424,Z3424⟩⟩,⟨⟨(R u96 Z804 96),(R Z4723 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1879 53),(R Z5526 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6634,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3722,Z7305,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4134,(R Z7508 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1100 u30 30),Z5192,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2185 106),Z5802,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2927 57),Z6898,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4354 u91 91),(R (R Z7756 u30 30) u94 94),(R u68 Z361 68)⟩,⟨(R Z1336 u94 94),(R Z5305 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2375 106),Z5954,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7023 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4652,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u1 Z1663 1),(R Z5429 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R (R Z6310 u30 30) u94 94),Z2598,Z2598⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩,⟨⟨Z899,(R Z5071 u87 87),Z899,Z899⟩,⟨(R u103 Z2004 103),Z5564,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2743 117),(R Z6727 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3759,(R (R Z7360 u30 30) u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4218 u87 87),(R (R Z7578 u30 30) u94 94),(R u68 Z165 68)⟩,⟨Z1130,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1130,Z1130⟩,⟨Z2222,Z5822,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6919,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4483 u102 102),Z7834,(R u65 Z421 65)⟩,⟨Z1396,(R Z5328 u102 102),Z1396,Z1396⟩,⟨Z2428,Z6022,Z2428,Z2428⟩,⟨(R u128 Z3246 128),(R Z7064 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4672,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1765,(R Z5479 u91 91),Z1765,Z1765⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3577,Z7245,Z3577,Z3577⟩⟩,⟨⟨Z942,(R Z5098 u91 91),Z942,Z942⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u53 Z2760 53),Z6773,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3799,(R Z7407 u46 46),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R (R Z7446 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z5160,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2102 57),(R Z5689 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6829 u30 30) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z225,Z4286,(R (R Z7650 u30 30) u94 94),Z225⟩,⟨(R u96 Z1222 96),(R (R Z5256 u87 87) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2264 u42 42),(R Z5844 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3011 57),Z6941,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4509 u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1487,Z5393,Z1487,Z1487⟩,⟨Z2484,Z6118,Z2484,Z2484⟩,⟨Z3351,(R (R Z7134 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z725 15),Z4707,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1838 4),(R Z5499 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,(R (R Z6546 u30 30) u94 94),Z2684,Z2684⟩,⟨Z3651,Z7290,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,Z7472,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5178,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2173 106),(R Z5707 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2903 128),(R Z6870 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4334 u91 91),(R (R Z7735 u30 30) u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R Z5293 u87 87),Z1302,Z1302⟩,⟨Z2322,(R Z5860 u124 124),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6992 u30 30) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4617,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1573 15),(R Z5412 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2502,Z6250,Z2502,Z2502⟩,⟨Z3456,Z7183,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4728 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5530 u102 102),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2728 53),Z6662,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,Z7323,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4166,(R Z7518 u46 46),(R u4 Z152 4)⟩,⟨Z1105,(R Z5200 u87 87),Z1105,Z1105⟩,⟨Z2189,Z5807,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z6905,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4368 u91 91),(R (R (R Z7763 u30 30) u46 46) u94 94),(R u68 Z371 68)⟩,⟨(R Z1340 u94 94),(R Z5309 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨(R u128 Z3198 128),Z7029,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4657,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5447 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6330,Z2607,Z2607⟩,⟨Z3531,(R (R Z7205 u30 30) u94 94),Z3531,Z3531⟩⟩,⟨⟨Z913,Z5080,Z913,Z913⟩,⟨(R u103 Z2011 103),Z5568,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2748 117),Z6739,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3764,(R Z7366 u46 46),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4230 u87 87),(R (R Z7591 u30 30) u94 94),(R u68 Z169 68)⟩,⟨Z1137,(R Z5226 u87 87),Z1137,Z1137⟩,⟨Z2226,Z5827,Z2226,Z2226⟩,⟨(R u57 Z2950 57),Z6923,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u102 102),(R Z7843 u46 46),(R u65 Z428 65)⟩,⟨Z1404,(R Z5337 u124 124),Z1404,Z1404⟩,⟨Z2439,Z6046,Z2439,Z2439⟩,⟨(R u128 Z3293 128),Z7073,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4678,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z1796 103),(R Z5483 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2659,Z6442,Z2659,Z2659⟩,⟨Z3589,(R (R (R Z7253 u30 30) u46 46) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z967 u91 91),(R Z5103 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2046,Z5586,Z2046,Z2046⟩,⟨(R u117 Z2780 117),Z6781,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3806,Z7414,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R (R Z7450 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z5164,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5694 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2878,(R (R Z6842 u30 30) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z243 14),Z4297,(R Z7678 u46 46),(R u14 Z243 14)⟩,⟨(R u96 Z1228 96),(R Z5280 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2268 u42 42),Z5848,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),(R (R Z6949 u30 30) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4590,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u94 94),Z5398,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u128 Z2488 128),Z6142,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3357,(R Z7159 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),Z4714,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1854 68),(R Z5504 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R (R (R Z6556 u30 30) u46 46) u94 94),Z2693,Z2693⟩,⟨Z3675,(R (R Z7297 u30 30) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3907 u87 87),(R Z7479 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5182,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2177 106),(R Z5793 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),(R Z6879 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4342 u91 91),(R (R Z7739 u30 30) u94 94),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),(R Z5297 u87 87),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7003,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4626,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),Z5417,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6274,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z7189,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z851 65),(R Z5057 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5554,Z1925,Z1925⟩,⟨(R u53 Z2735 53),Z6702,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3735,(R (R Z7343 u30 30) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4182,(R (R (R Z7527 u30 30) u46 46) u94 94),(R u4 Z156 4)⟩,⟨Z1118,(R Z5207 u87 87),Z1118,Z1118⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z6909,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4406,Z7789,(R u68 Z378 68)⟩,⟨Z1349,(R Z5313 u91 91),Z1349,Z1349⟩,⟨Z2407,Z5986,Z2407,Z2407⟩,⟨(R Z3233 u64 64),Z7037,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4661 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1724,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1724,Z1724⟩,⟨Z2611,Z6342,Z2611,Z2611⟩,⟨Z3540,(R (R Z7228 u30 30) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z917,Z5087,Z917,Z917⟩,⟨(R u103 Z2022 103),Z5573,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2752 117),Z6752,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,Z7385,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4240 u87 87),Z7630,(R u68 Z173 68)⟩,⟨Z1153,(R Z5230 u87 87),Z1153,Z1153⟩,⟨Z2234,Z5831,Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z6927,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,(R Z4497 u102 102),Z440,Z440⟩,⟨(R Z1420 u32 32),(R Z5356 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R (R Z6062 u30 30) u94 94),Z2454,Z2454⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7084,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4686,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z1808 103),(R Z5487 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2663,Z6470,Z2663,Z2663⟩,⟨Z3595,Z7260,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z973 4),Z5114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2053 u39 39),(R Z5675 u102 102),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2786 117),(R Z6789 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3827,(R (R Z7424 u30 30) u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,Z7455,(R u65 Z29 65)⟩,⟨Z1023,Z5168,Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R (R Z5699 u102 102) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R (R Z6846 u30 30) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4303 u124 124),(R (R (R Z7693 u30 30) u46 46) u94 94),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5284 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u124 124),Z5852,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3066,(R (R Z6972 u30 30) u94 94),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z560 4),Z4601,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),Z5402,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2493,Z6162,Z2493,Z2493⟩,⟨Z3412,Z7175,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z765 15),Z4719,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1862 68),(R Z5508 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2716 u124 124),Z6589,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3692,Z7301,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4126,Z7486,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z5187 u124 124),Z1088,Z1088⟩,⟨(R u106 Z2181 106),Z5797,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2920 57),Z6888,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4346 u91 91),(R (R (R Z7750 u30 30) u46 46) u94 94),(R u4 Z347 4)⟩,⟨Z1328,(R Z5301 u87 87),Z1328,Z1328⟩,⟨Z2344,(R Z5869 u124 124),Z2344,Z2344⟩,⟨Z3158,Z7007,Z3158,Z3158⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4638 u124 124),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5425 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2576,Z6294,Z2576,Z2576⟩,⟨Z3495,Z7193,Z3495,Z3495⟩⟩,⟨⟨Z887,(R Z5064 u87 87),Z887,Z887⟩,⟨(R Z1946 u46 46),Z5559,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2739 117),Z6719,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3741,(R (R Z7356 u30 30) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4197 u87 87),(R Z7562 u46 46),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z5214 u87 87) u91 91),Z1125,Z1125⟩,⟨Z2216,Z5816,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z6913 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4419,Z7806,(R u1 Z389 1)⟩,⟨Z1364,(R Z5321 u91 91),Z1364,Z1364⟩,⟨(R u15 Z2414 15),Z6010,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3242 128),Z7044,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4665,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1738 u42 42),(R Z5474 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,Z6366,Z2635,Z2635⟩,⟨Z3568,(R (R Z7238 u30 30) u94 94),Z3568,Z3568⟩⟩,⟨⟨Z928,(R Z5094 u91 91),Z928,Z928⟩,⟨(R u103 Z2026 103),(R Z5578 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2756 53),Z6761,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3786,Z7399,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4250 u87 87),Z7641,(R u65 Z206 65)⟩,⟨Z1189,(R Z5234 u87 87),Z1189,Z1189⟩,⟨Z2239,(R Z5835 u124 124),Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4501 u102 102) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1447,(R (R Z5360 u102 102) u124 124),Z1447,Z1447⟩,⟨Z2472,(R Z6086 u46 46),Z2472,Z2472⟩,⟨Z3317,(R (R Z7108 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z717 15),Z4694,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1825 4),(R (R Z5491 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6510,Z2668,Z2668⟩,⟨Z3632,Z7266,Z3632,Z3632⟩⟩,⟨⟨(R u4 Z982 4),(R Z5132 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2066 103),(R Z5679 u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2808 53),(R Z6802 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3831,Z7431,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z7441,(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5157,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),(R Z5686 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),(R (R Z6819 u30 30) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4268 u102 102),(R (R Z7647 u30 30) u94 94),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R (R Z5253 u87 87) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2259,(R Z5840 u124 124),Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z6938,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R Z4506 u102 102),Z517,Z517⟩,⟨Z1473,Z5389,Z1473,Z1473⟩,⟨(R (R Z2480 u46 46) u64 64),Z6106,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3331,(R (R Z7131 u30 30) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z722 15),Z4702,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1834 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R (R Z6538 u30 30) u94 94),Z2678,Z2678⟩,⟨Z3644,Z7285,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7464 u46 46),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),Z5174,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u106 Z2167 106),(R Z5704 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u128 Z2899 128),Z6861,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4321 u91 91) u102 102),(R Z7727 u46 46),(R u15 Z289 15)⟩,⟨(R u121 Z1279 121),(R Z5290 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2319 u46 46),(R Z5857 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3075 u64 64),Z6983,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4612 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1570 15),Z5408,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2498,Z6214,Z2498,Z2498⟩,⟨Z3427,Z7180,Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4725 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 Z1888 53),(R Z5527 u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),Z6642,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3725,Z7309,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4142 u102 102),Z7510,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5193 u87 87) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2186 106),Z5803,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4358 u91 91) u124 124),(R (R Z7757 u30 30) u94 94),(R u68 Z365 68)⟩,⟨(R Z1337 u94 94),(R Z5306 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2380 106),Z5958,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7025,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z644,Z4653,Z644,Z644⟩,⟨(R u1 Z1668 1),(R Z5430 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,Z6318,Z2601,Z2601⟩,⟨Z3527,(R Z7198 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z901,(R Z5072 u87 87),Z901,Z901⟩,⟨(R u103 Z2005 103),Z5565,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2744 117),Z6728,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3760,Z7362,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4222 u87 87),Z7579,(R u68 Z166 68)⟩,⟨Z1131,(R (R Z5220 u87 87) u91 91),Z1131,Z1131⟩,⟨Z2223,Z5823,Z2223,Z2223⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R Z4484 u102 102),Z7835,(R u65 Z422 65)⟩,⟨Z1397,Z5332,Z1397,Z1397⟩,⟨(R u103 Z2429 103),Z6030,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3247 128),Z7065,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4673,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1787 u39 39),(R Z5480 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,(R (R Z6410 u30 30) u94 94),Z2647,Z2647⟩,⟨Z3579,(R (R Z7248 u30 30) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z947,(R (R Z5099 u91 91) u124 124),Z947,Z947⟩,⟨Z2042,Z5583,Z2042,Z2042⟩,⟨(R u53 Z2761 53),(R Z6775 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3801,Z7411,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z7447 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z5161,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2105 u42 42),(R (R Z5690 u102 102) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6831,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z228,Z4290,(R Z7674 u46 46),Z228⟩,⟨(R u96 Z1223 96),(R (R Z5257 u87 87) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2265 u42 42),Z5845,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3012 57),(R Z6942 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4510 u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),(R Z5394 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,Z6122,Z2485,Z2485⟩,⟨Z3352,(R (R Z7135 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u68 Z1848 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R (R Z6547 u30 30) u94 94),Z2690,Z2690⟩,⟨Z3671,Z7294,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R Z7475 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5179,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2174 106),Z5789,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2904,Z6871,Z2904,Z2904⟩⟩,⟨⟨Z334,(R Z4337 u91 91),(R (R Z7736 u30 30) u94 94),Z334⟩,⟨(R Z1310 u30 30),(R Z5294 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2323,(R Z5861 u124 124),Z2323,Z2323⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6997 u30 30) u46 46) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4619,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5414,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6254 u30 30) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,(R Z7184 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),Z4729,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5531 u102 102),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),Z6666,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3730,(R (R Z7333 u30 30) u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4169,Z7520,(R u4 Z153 4)⟩,⟨Z1108,(R Z5201 u87 87),Z1108,Z1108⟩,⟨Z2194,(R Z5808 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4374 u102 102),(R (R (R Z7764 u30 30) u46 46) u94 94),(R u68 Z372 68)⟩,⟨Z1344,(R (R Z5310 u87 87) u124 124),Z1344,Z1344⟩,⟨Z2402,Z5974,Z2402,Z2402⟩,⟨(R Z3209 u94 94),(R Z7031 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4658,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1706,(R (R Z5448 u91 91) u102 102),Z1706,Z1706⟩,⟨Z2608,(R Z6334 u46 46),Z2608,Z2608⟩,⟨Z3534,(R (R Z7217 u30 30) u94 94),Z3534,Z3534⟩⟩,⟨⟨Z914,Z5081,Z914,Z914⟩,⟨(R u103 Z2012 103),(R Z5569 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2749 117),(R Z6744 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3775,Z7367,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4233 u87 87),(R (R (R Z7593 u30 30) u46 46) u94 94),(R u68 Z170 68)⟩,⟨Z1140,(R Z5227 u87 87),Z1140,Z1140⟩,⟨Z2228,Z5828,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z6924,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4493 u102 102),(R Z7844 u46 46),(R u65 Z430 65)⟩,⟨Z1409,Z5339,Z1409,Z1409⟩,⟨(R u103 Z2441 103),Z6050,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7077,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4681 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1802 103),(R Z5484 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2660,(R (R Z6453 u30 30) u94 94),Z2660,Z2660⟩,⟨Z3591,(R (R Z7254 u30 30) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5108,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2047,(R Z5672 u102 102),Z2047,Z2047⟩,⟨(R u117 Z2781 117),(R (R Z6783 u30 30) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3809,(R Z7419 u46 46),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R Z7451 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5165,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5695 u102 102) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2880 u64 64),(R (R Z6843 u30 30) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z248 14),Z4298,Z7679,(R u14 Z248 14)⟩,⟨(R Z1231 u87 87),(R Z5281 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u106 Z2269 106),Z5849,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3037 121),Z6952,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4596,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,Z5399,Z1499,Z1499⟩,⟨(R u128 Z2490 128),Z6146,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1857 68),(R Z5505 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2713 u124 124),(R (R Z6558 u30 30) u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3914 u91 91),Z7480,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u87 87),Z5183,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2178 106),Z5794,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2916 57),Z6884,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4343 u91 91),(R (R Z7742 u30 30) u94 94),(R u4 Z341 4)⟩,⟨Z1316,(R Z5298 u87 87),Z1316,Z1316⟩,⟨Z2334,(R Z5866 u124 124),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7004,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4629,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5419 u91 91) u102 102),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩,⟨⟨Z864,(R (R Z5058 u87 87) u91 91),Z864,Z864⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6714,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3737,Z7350,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4186,(R (R Z7528 u30 30) u94 94),(R u4 Z157 4)⟩,⟨Z1121,(R (R Z5208 u87 87) u91 91),Z1121,Z1121⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z6910,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4410 u124 124),(R Z7791 u46 46),(R u68 Z379 68)⟩,⟨Z1353,(R (R Z5315 u91 91) u102 102),Z1353,Z1353⟩,⟨(R u15 Z2408 15),(R (R Z5990 u30 30) u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3234 u64 64),Z7038,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4662 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1734 u42 42),(R (R Z5452 u91 91) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z6350,Z2613,Z2613⟩,⟨Z3547,Z7229,Z3547,Z3547⟩⟩,⟨⟨Z919,(R Z5088 u91 91),Z919,Z919⟩,⟨(R u103 Z2023 103),(R Z5574 u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2753,Z6753,Z2753,Z2753⟩,⟨Z3782,Z7389,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4242 u87 87) u124 124),(R (R Z7633 u30 30) u94 94),(R u68 Z174 68)⟩,⟨Z1155,(R Z5231 u87 87),Z1155,Z1155⟩,⟨Z2236,(R Z5832 u124 124),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6928 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4498 u102 102),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 Z1431 96),(R Z5357 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2459,Z6074,Z2459,Z2459⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7085 u30 30) u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4690,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1815,(R Z5488 u91 91),Z1815,Z1815⟩,⟨Z2665,Z6486,Z2665,Z2665⟩,⟨Z3596,(R Z7261 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z976 4),(R Z5129 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2055 u39 39),(R Z5676 u102 102),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2788 117),Z6790,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3828,Z7425,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,Z7456,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5169 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2126 121),(R Z5700 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2890 128),Z6850,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4304 u124 124),(R (R Z7694 u30 30) u94 94),(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5285 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3068,Z6973,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z561 4),Z4604,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,Z5403,Z1566,Z1566⟩,⟨(R u128 Z2494 128),Z6182,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),Z4720,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1863 68),(R Z5523 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2717 u124 124),Z6594,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3697,Z7302,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4129 u91 91),Z7501,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1097 u30 30),Z5189,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u106 Z2182 106),Z5798,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2921 57),(R (R Z6891 u30 30) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4347 u91 91),(R (R Z7752 u30 30) u94 94),(R u4 Z351 4)⟩,⟨Z1329,(R Z5302 u87 87),Z1329,Z1329⟩,⟨Z2345,(R Z5870 u124 124),Z2345,Z2345⟩,⟨(R (R Z3179 u46 46) u64 64),Z7009,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4645,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2581,Z6298,Z2581,Z2581⟩,⟨Z3496,Z7194,Z3496,Z3496⟩⟩,⟨⟨Z890,(R Z5065 u87 87),Z890,Z890⟩,⟨(R Z1948 u46 46),Z5561,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z6721 u30 30) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3753,(R (R Z7357 u30 30) u94 94),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4198 u87 87),Z7567,(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),(R (R Z5215 u87 87) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z6914,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4478 u102 102),Z7810,(R u1 Z398 1)⟩,⟨Z1366,(R Z5323 u91 91),Z1366,Z1366⟩,⟨(R u15 Z2417 15),(R Z6014 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 Z3243 128),Z7053,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4668,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u106 Z1746 106),(R Z5475 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,Z6370,Z2639,Z2639⟩,⟨Z3570,Z7239,Z3570,Z3570⟩⟩,⟨⟨Z935,(R Z5095 u91 91),Z935,Z935⟩,⟨(R u103 Z2027 103),Z5579,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2757 53),Z6764,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3787,Z7400,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4252 u87 87),(R (R Z7643 u30 30) u94 94),(R u65 Z207 65)⟩,⟨Z1192,(R (R Z5249 u87 87) u102 102),Z1192,Z1192⟩,⟨Z2240,(R Z5836 u124 124),Z2240,Z2240⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6934,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4502 u102 102) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5362 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6088 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3319,(R (R Z7118 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z718 15),(R Z4697 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1827 4),(R Z5492 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,Z6514,Z2671,Z2671⟩,⟨Z3633,(R Z7279 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z984 4),(R Z5133 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2073,(R Z5680 u102 102),Z2073,Z2073⟩,⟨(R u53 Z2810 53),Z6806,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3832,(R (R Z7434 u30 30) u94 94),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35162 ok35162)
