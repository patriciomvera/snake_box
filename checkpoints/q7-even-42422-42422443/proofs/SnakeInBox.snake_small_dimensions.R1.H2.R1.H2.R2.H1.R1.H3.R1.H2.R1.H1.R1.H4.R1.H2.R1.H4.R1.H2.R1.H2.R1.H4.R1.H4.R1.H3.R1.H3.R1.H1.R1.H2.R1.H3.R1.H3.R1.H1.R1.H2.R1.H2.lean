import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s22950 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963882479369502796) (lf 90117) (lf 90117)) (node (lf 3959873587) (lf 9372062994310682837068) (lf 3959873587) (lf 3959873587)) (node (lf 16980386013) (lf 936826793187737614) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 10403029131) (lf 1144037459110920220) (lf 10403029131) (lf 10403029131)) (node (lf 918844288368394372) (lf 1022425977399590938) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579047833768) (lf 120959567183892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440973)) (node (node (lf 117657878806662) (lf 139650460008506) (lf 117657878806662) (lf 117657878806662)) (node (lf 14966989003) (lf 1022439174357893188) (lf 14966989003) (lf 14966989003)) (node (lf 16175194345) (lf 990910675612794906) (lf 16175194345) (lf 16175194345)) (lf 3539325)) (node (node (lf 3288670245) (lf 963865983540707374) (lf 3288670245) (lf 3288670245)) (node (lf 52232775721043) (lf 76969974956044) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712114393) (lf 936839987327385638) (lf 16712114393) (lf 16712114393)) (lf 17046683653))) (node (node (node (lf 1138823) (lf 1008926172224684122) (lf 1138823) (lf 1138823)) (node (lf 31339772698647) (lf 1022407284762116108) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 82467130359828) (lf 17114587351) (lf 17114587351)) (lf 3178785)) (node (node (lf 112711552868493) (lf 136350985551916) (lf 112711552868493) (lf 112711552868493)) (node (lf 14027399367) (lf 138001997414432) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 82467533094934) (lf 1941675) (lf 1941675)) (lf 3473755)) (node (node (lf 120409073868939) (lf 123159932829786) (lf 120409073868939) (lf 120409073868939)) (node (lf 1071978770662473870) (lf 127558584303704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023669) (lf 120957419438112) (lf 2023669) (lf 2023669)) (lf 9060515868)) (node (node (lf 11611234467) (lf 8486484154289517969454) (lf 11611234467) (lf 11611234467)) (node (lf 122609976631495) (lf 972854491231944716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 999917870841004080) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 810743599364210734))) (node (node (node (lf 1613957) (lf 1135033558861054054) (lf 1613957) (lf 1613957)) (node (lf 12550824107) (lf 124809334865934) (lf 12550824107) (lf 12550824107)) (node (lf 15101272273) (lf 3758358548) (lf 15101272273) (lf 15101272273)) (lf 3260721)) (node (node (lf 5435957263) (lf 12080037940) (lf 5435957263) (lf 5435957263)) (node (lf 1663171) (lf 1022439172210409508) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 990899680227917846) (lf 8389501029) (lf 8389501029)) (lf 3408231)) (node (node (lf 2617548835) (lf 16912449636) (lf 2617548835) (lf 2617548835)) (node (lf 16174948553) (lf 76969035333644) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 122052099375136) (lf 8389599349) (lf 8389599349)) (lf 1089590)) (node (node (lf 11611185293) (lf 1116991671687888948) (lf 11611185293) (lf 11611185293)) (node (lf 12691792317210438467608) (lf 1044953870201716748) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114833121) (lf 7969885260326791331908) (lf 17114833121) (lf 17114833121)) (lf 918833288956182580))) (node (node (node (lf 1253509) (lf 16107044892) (lf 1253509) (lf 1253509)) (node (lf 1432213954964701238) (lf 138003608223764) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 128108608413863) (lf 4161142804) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 10403111059) (lf 15033172022) (lf 10403111059) (lf 10403111059)) (node (lf 121510062301381) (lf 124807723647032) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 936833390257373210) (lf 7449927727) (lf 7449927727)) (lf 3424627)) (node (node (lf 56628540153895) (lf 8043591158634331406380) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134419) (lf 990874390789013516) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 127558247759904) (lf 8523800663) (lf 8523800663)) (lf 15033491552)) (node (node (lf 96218677297294) (lf 1144031961552699446) (lf 96218677297294) (lf 96218677297294)) (node (lf 12765696389844702937114) (lf 6125012664882062114830) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195139) (lf 123154228576310)))) (node (node (node (node (lf 155655) (lf 1035940073407561804) (lf 155655) (lf 155655)) (node (lf 12550824099) (lf 9298276023513268551766) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 891790796243009550) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 11476787339) (lf 1135039055815114780) (lf 11476787339) (lf 11476787339)) (node (lf 14430036163) (lf 138003474497562) (lf 14430036163) (lf 14430036163)) (node (lf 893003) (lf 120960775290900) (lf 893003) (lf 893003)) (lf 3260753)) (node (node (lf 3825410071) (lf 131955086458956) (lf 3825410071) (lf 3825410071)) (node (lf 16040845521) (lf 1022435875957178438) (lf 16040845521) (lf 16040845521)) (node (lf 16175145169) (lf 127558114033690) (lf 16175145169) (lf 16175145169)) (lf 3441023)) (node (node (lf 15637749927) (lf 7896044228741662457902) (lf 15637749927) (lf 15637749927)) (node (lf 52232775720983) (lf 972854491231813644) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 990906278371524646) (lf 1040507) (lf 1040507)) (lf 783720902088310828))) (node (node (node (lf 1597579) (lf 123152013983749) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855654) (lf 124803965501452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690018337) (lf 747682203089190932) (lf 53332690018337) (lf 53332690018337)) (lf 3178789)) (node (node (lf 918828891648401540) (lf 11677384750) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 14564270277) (lf 138003205521440) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 127553415413782) (lf 1958059) (lf 1958059)) (lf 3318163)) (node (node (lf 119859250946186) (lf 136354072559706) (lf 119859250946186) (lf 119859250946186)) (node (lf 62127843418129) (lf 5534662810227242549260) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 107756703318048) (lf 2007219) (lf 2007219)) (lf 136348502523932)) (node (node (lf 12550791339) (lf 9371927869829187059758) (lf 12550791339) (lf 12550791339)) (node (lf 135804653068439) (lf 972854491232010252) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 120959432949816) (lf 2089087) (lf 2089087)) (lf 963865986695086126))) (node (node (node (lf 581639) (lf 1144052852743716988) (lf 581639) (lf 581639)) (node (lf 1532085) (lf 16844587028) (lf 1532085) (lf 1532085)) (node (lf 1892579) (lf 118753161642004) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 3288604689) (lf 119858847760436) (lf 3288604689) (lf 3288604689)) (node (lf 14698504331) (lf 1022424878693253158) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 990906277297782806) (lf 8389500973) (lf 8389500973)) (lf 3359083)) (node (node (lf 12013838499) (lf 138553901154406) (lf 12013838499) (lf 12013838499)) (node (lf 8855446076609772716176) (lf 891789696731086860) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566517) (lf 118753161887776) (lf 8389566517) (lf 8389566517)) (lf 12483354682)) (node (node (lf 1433647) (lf 9371909858729212428340) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 738668406630416398) (lf 16711885015) (lf 16711885015)) (node (lf 2089209) (lf 127558114377796) (lf 2089209) (lf 2089209)) (lf 1008905279020367879))) (node (node (node (lf 1384593) (lf 810742494416699420) (lf 1384593) (lf 1384593)) (node (lf 4765294659) (lf 124804636475414) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 14764343316) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3350935)) (node (node (lf 14161240211) (lf 16643981366) (lf 14161240211) (lf 14161240211)) (node (lf 121510062301325) (lf 124809468690488) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 127553683849242) (lf 16175194287) (lf 16175194287)) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 1144008871808253996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564352197) (lf 693631311650439180) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 936838887815708708) (lf 7986667575) (lf 7986667575)) (lf 15435874311)) (node (node (lf 130853629116558) (lf 1135030259721961526) (lf 130853629116558) (lf 130853629116558)) (node (lf 122610379350171) (lf 78068547059726) (lf 122610379350171) (lf 122610379350171)) (lf 3416479) (lf 136348368306230)))) (node (node (node (node (lf 286731) (lf 1144026464464650316) (lf 286731) (lf 286731)) (node (lf 31339638464533) (lf 9298239996915272777818) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364451415) (lf 990900779202691086) (lf 69825364451415) (lf 69825364451415)) (lf 3326229)) (node (node (lf 7453250302387237781643) (lf 102266124582956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1646665) (lf 124805710135328) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 127558247759892) (lf 909355) (lf 909355)) (lf 3359063)) (node (node (lf 5972893717) (lf 119861129461846) (lf 5972893717) (lf 5972893717)) (node (lf 14966939791) (lf 1022435876628267088) (lf 14966939791) (lf 14966939791)) (node (lf 958515) (lf 90164114522144) (lf 958515) (lf 958515)) (lf 119855693643783)) (node (node (lf 3154485291) (lf 9297996778346138517550) (lf 3154485291) (lf 3154485291)) (node (lf 52232641372183) (lf 738667307924226060) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 15569715248) (lf 2089211) (lf 2089211)) (lf 981879285692973100))) (node (node (node (lf 7158066364012550996100) (lf 1135030260326170720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511308765289750265880) (lf 124809334849548) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585320401457250336) (lf 891797393312530452) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227943)) (node (node (lf 1215997189231337478) (lf 119858445107246) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 15638143177) (lf 138003608223776) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 972859988790083606) (lf 2056363) (lf 2056363)) (lf 3490145)) (node (node (lf 15944730714125) (lf 126458870415456) (lf 15944730714125) (lf 15944730714125)) (node (lf 12396716465226405969936) (lf 639588116121894924) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 122052099309600) (lf 2056419) (lf 2056419)) (lf 11543085061)) (node (node (lf 6862972516324592599178) (lf 1135002771931299886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076770979996205891734) (lf 972854491232059404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902398014) (lf 999913472794427448) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1035923580733145134))) (node (node (node (lf 1630343) (lf 442396) (lf 1630343) (lf 1630343)) (node (lf 1482925) (lf 124807723646996) (lf 1482925) (lf 1482925)) (node (lf 13134604257418382426148) (lf 90163174998036) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227961)) (node (node (lf 14026940559) (lf 131953475846196) (lf 14026940559) (lf 14026940559)) (node (lf 44535388872717) (lf 15234170928) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 999920073622405142) (lf 16980484301) (lf 16980484301)) (lf 3285391)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (node (lf 6107586579) (lf 999876089398591500) (lf 6107586579) (lf 6107586579)) (node (lf 2072821) (lf 120959567183904) (lf 2072821) (lf 2072821)) (lf 14362001413)) (node (node (lf 26941189316623) (lf 9298167918430513791028) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885001) (lf 891790796242714638) (lf 16711885001) (lf 16711885001)) (node (lf 2072825) (lf 127558114394182) (lf 2072825) (lf 2072825)) (lf 1116991672560844852))) (node (node (node (lf 1646761) (lf 1035945568885194780) (lf 1646761) (lf 1646761)) (node (lf 14161584323) (lf 1130517865746268182) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 14764408852) (lf 136904835915977) (lf 136904835915977)) (lf 3260741)) (node (node (lf 10182836931263069331460) (lf 117660227125306) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 130305886822541) (lf 124808529051710) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089199) (lf 120956614213658) (lf 2089199) (lf 2089199)) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 8855401020266358947884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443449541) (lf 7674539165976971395084) (lf 16443449541) (lf 16443449541)) (node (lf 17114783975) (lf 990899681167441956) (lf 17114783975) (lf 17114783975)) (lf 16643981317)) (node (node (lf 62125695672361) (lf 1144040757645852726) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224371956933029675210) (lf 127552878542862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529) (lf 139646432886791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670470230) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 9298240003512342544486) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114603743) (lf 127558113935374) (lf 17114603743) (lf 17114603743)) (lf 3277079)) (node (node (lf 42334217805837) (lf 123156845821996) (lf 42334217805837) (lf 42334217805837)) (node (lf 5436416069) (lf 15234220064) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 990876590483390486) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145)) (node (node (lf 14563877015) (lf 131955757547606) (lf 14563877015) (lf 14563877015)) (node (lf 999913480043151502) (lf 1022439175163199568) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 811091) (lf 127554354970656) (lf 811091) (lf 811091)) (lf 98964972404764)) (node (node (lf 3959808043) (lf 9150548926545760272430) (lf 3959808043) (lf 3959808043)) (node (lf 122610110881991) (lf 7969741114352389636108) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065756268) (lf 120960238354480) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1080958477495304236))) (node (node (node (lf 303109) (lf 136348368306276) (lf 303109) (lf 303109)) (node (lf 11585104751532957909018) (lf 1022401787338113038) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321425) (lf 999883785980035092) (lf 15101321425) (lf 15101321425)) (lf 3522861)) (node (node (lf 783705509597364358) (lf 131953073193006) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1679563) (lf 124805576065060) (lf 1679563) (lf 1679563)) (node (lf 7584194661) (lf 936831191234363414) (lf 7584194661) (lf 7584194661)) (lf 3424613)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027432137) (lf 990869992742436876) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 108856349229088) (lf 1859763) (lf 1859763)) (lf 11678031918)) (node (node (lf 11068532859376786292748) (lf 9298276001523035996206) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526963769431) (lf 990900779068473356) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783967) (lf 15571058744) (lf 17114783967) (lf 17114783967)) (lf 1135002772535476270))) (node (node (node (lf 1253511) (lf 14630469660) (lf 1253511) (lf 1253511)) (node (lf 34638576148527) (lf 124809065988116) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012121219110) (lf 127554354970644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391803)) (node (node (lf 1543675923) (lf 12482723894) (lf 1543675923) (lf 1543675923)) (node (lf 121510062301387) (lf 124809065988144) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211047) (lf 84665616826394) (lf 7584211047) (lf 7584211047)) (lf 3482023)) (node (node (lf 774711505958748292) (lf 783720896786710572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1728707) (lf 6051207673089068548108) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 127557308121120) (lf 8121147495) (lf 8121147495)) (lf 14630821978)) (node (node (lf 91277957943850287122169894) (lf 1035945568885194806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232909905947) (lf 675618013189423118) (lf 52232909905947) (lf 52232909905947)) (node (lf 2040049) (lf 999920078051590232) (lf 2040049) (lf 2040049)) (lf 112159112134710))) (node (node (node (lf 1812045835) (lf 123152013983772) (lf 1812045835) (lf 1812045835)) (node (lf 11953940559313576148996) (lf 127558583762966) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465800) (lf 14764458004) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743)) (node (node (lf 84023517546404981246148614) (lf 126456320278586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8707800064226900869260) (lf 1022431477776384068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 120956614328346) (lf 62129856716849) (lf 62129856716849)) (lf 3416479)) (node (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 134154915823812) (lf 1044919785340747788) (lf 134154915823812) (lf 134154915823812)) (node (lf 2039929) (lf 127554489286694) (lf 2039929) (lf 2039929)) (lf 16912449541)) (node (node (lf 11216124826914660876304) (lf 1144052852273938486) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101305051) (lf 7969741115451901263886) (lf 15101305051) (lf 15101305051)) (lf 3326217) (lf 102263507681338))))) (node (node (node (node (node (lf 155653) (lf 981896877879017548) (lf 155653) (lf 155653)) (node (lf 12550840499) (lf 1080981565830103126) (lf 12550840499) (lf 12550840499)) (node (lf 139103322218701) (lf 120955808907278) (lf 139103322218701) (lf 139103322218701)) (lf 3211535)) (node (node (lf 11476770955) (lf 126450683117596) (lf 11476770955) (lf 11476770955)) (node (lf 1630279) (lf 1022431474957811738) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 127556636950548) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457357)) (node (node (lf 1253401) (lf 117661435084876) (lf 1253401) (lf 1253401)) (node (lf 14027415695) (lf 127558584139844) (lf 14027415695) (lf 14027415695)) (node (lf 16175194321) (lf 8191327230915257237530) (lf 16175194321) (lf 16175194321)) (lf 3359103)) (node (node (lf 3825541157) (lf 1008901980485500974) (lf 3825541157) (lf 3825541157)) (node (lf 48934106587207) (lf 882782497342226444) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712016089) (lf 120957419634726) (lf 16712016089) (lf 16712016089)) (lf 17046741118))) (node (node (node (lf 1204359) (lf 119855693725786) (lf 1204359) (lf 1204359)) (node (lf 34638307680295) (lf 124803965386764) (lf 34638307680295) (lf 34638307680295)) (node (lf 1144037465621479638) (lf 82467533013012) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211553)) (node (node (lf 774698310208405636) (lf 138550008840236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 14564270279) (lf 124808529051680) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 891795194289324054) (lf 1958115) (lf 1958115)) (lf 3490139)) (node (node (lf 102264984453258) (lf 14630551642) (lf 102264984453258) (lf 102264984453258)) (node (lf 1712209) (lf 124809469722718) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 127554489204768) (lf 2056437) (lf 2056437)) (lf 126452897726492)) (node (node (lf 12550774955) (lf 8855419035764380090414) (lf 12550774955) (lf 12550774955)) (node (lf 122609976631447) (lf 120955674689548) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072821) (lf 114354578505784) (lf 2072821) (lf 2072821)) (lf 95666437537838))) (node (node (node (lf 122887) (lf 1135039056419192944) (lf 122887) (lf 122887)) (node (lf 12550824091) (lf 127558583697422) (lf 12550824091) (lf 12550824091)) (node (lf 1013431976714764496) (lf 4161011732) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309873)) (node (node (lf 2214731789) (lf 102266661453876) (lf 2214731789) (lf 2214731789)) (node (lf 1794251) (lf 127558583877668) (lf 1794251) (lf 1794251)) (node (lf 7315693645) (lf 7674737329858134196246) (lf 7315693645) (lf 7315693645)) (lf 3424615)) (node (node (lf 2886000675) (lf 17046683748) (lf 2886000675) (lf 2886000675)) (node (lf 16174948497) (lf 76969572204556) (lf 16174948497) (lf 16174948497)) (node (lf 8121131109) (lf 15569715232) (lf 8121131109) (lf 8121131109)) (lf 442375)) (node (node (lf 15906218149) (lf 1135006070465806388) (lf 15906218149) (lf 15906218149)) (node (lf 12691900407449987383320) (lf 127558113918988) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089213) (lf 990900782826569796) (lf 2089213) (lf 2089213)) (lf 963869285229969460))) (node (node (node (lf 1384581) (lf 16643981340) (lf 1384581) (lf 1384581)) (node (lf 1432213954964701230) (lf 15571116052) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 135805189808295) (lf 107756703318036) (lf 135805189808295) (lf 135805189808295)) (lf 3162431)) (node (node (lf 12013723795) (lf 819254) (lf 12013723795) (lf 12013723795)) (node (lf 130306155323589) (lf 124807857881144) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 972862187813208090) (lf 8523735087) (lf 8523735087)) (lf 3539315)) (node (node (lf 56628540137507) (lf 810742497637990444) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569923) (lf 8191029985643268849676) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 747687702258040868) (lf 8523800631) (lf 8523800631)) (lf 1089636)) (node (node (lf 130853629149350) (lf 1008926169741606966) (lf 130853629149350) (lf 130853629149350)) (node (lf 12765696388194831515674) (lf 693632412101591054) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260675) (lf 8926298166)))) (node (node (node (node (lf 286727) (lf 1080976069681348684) (lf 286727) (lf 286727)) (node (lf 12550824083) (lf 1008926170010091610) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 120955809021966) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 13624270987) (lf 95669054717996) (lf 13624270987) (lf 13624270987)) (node (lf 15503777987) (lf 1130525562596212762) (lf 15503777987) (lf 15503777987)) (node (lf 892971) (lf 999917870841004052) (lf 892971) (lf 892971)) (lf 3293521)) (node (node (lf 5972893719) (lf 136353133035596) (lf 5972893719) (lf 5972893719)) (node (lf 14966988943) (lf 124809335324742) (lf 14966988943) (lf 14966988943)) (node (lf 1085498367919587536) (lf 1044957169676173338) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3473791)) (node (node (lf 15637749925) (lf 8043618181331607306286) (lf 15637749925) (lf 15637749925)) (node (lf 48934106488855) (lf 120955674558476) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 990910676418101286) (lf 1007707) (lf 1007707)) (lf 94566925910060))) (node (node (node (lf 1335443) (lf 123154228609120) (lf 1335443) (lf 1335443)) (node (lf 93696104730988573316399126) (lf 1022424876948422668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332689952801) (lf 84665616777236) (lf 53332689952801) (lf 53332689952801)) (lf 3195173)) (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (node (lf 15638012101) (lf 15235514400) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 738672806421889046) (lf 1859787) (lf 1859787)) (lf 3375457)) (node (node (lf 981886983751221386) (lf 138553095848026) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 62128917192721) (lf 639588115048153100) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 114354578391072) (lf 2023651) (lf 2023651)) (lf 138547391594524)) (node (node (lf 11745452171) (lf 9371954891426951331886) (lf 11745452171) (lf 11745452171)) (node (lf 9076798002144061571270) (lf 120955674755084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826438225983) (lf 127556636950584) (lf 69826438225983) (lf 69826438225983)) (lf 981880385204600878))) (node (node (node (lf 1171591) (lf 11543085084) (lf 1171591) (lf 1171591)) (node (lf 1532077) (lf 15234105364) (lf 1532077) (lf 1532077)) (node (lf 1859779) (lf 14764212244) (lf 1859779) (lf 1859779)) (lf 3424567)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (node (lf 1679437) (lf 1022435873809694758) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 990910675344359446) (lf 7315497005) (lf 7315497005)) (lf 3391851)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 936825693675880460) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 14764458016) (lf 7852564533) (lf 7852564533)) (lf 13690830853)) (node (node (lf 26941189349415) (lf 8855419039062914973748) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564384921) (lf 747675606019375118) (lf 14564384921) (lf 14564384921)) (node (lf 2089201) (lf 990906280519008326) (lf 2089201) (lf 2089201)) (lf 98964972798004))) (node (node (node (lf 1646737) (lf 1080962874132037660) (lf 1646737) (lf 1646737)) (node (lf 5033746499) (lf 124804636540950) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 15569649684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 945853788618670227) (lf 16912449590) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130306155323533) (lf 15571116088) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1044925283838492698) (lf 17114718439) (lf 17114718439)) (lf 3424633)) (node (node (lf 127005338443943) (lf 8855355984270085161004) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832787653) (lf 693631312187310092) (lf 14832787653) (lf 14832787653)) (node (lf 17114800375) (lf 120957285367844) (lf 17114800375) (lf 17114800375)) (lf 15436144742)) (node (node (lf 62125695688749) (lf 1144037459110920246) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733373595) (lf 78069083930638) (lf 121510733373595) (lf 121510733373595)) (lf 3514795) (lf 138547391594550)))) (node (node (node (node (lf 548875) (lf 981902375437156438) (lf 548875) (lf 548875)) (node (lf 11363716797751741530148) (lf 9372081016405773746266) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1576329145255452758) (lf 990906276760911886) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3162391)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 4899528773) (lf 15234105376) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 693636808134836246) (lf 811083) (lf 811083)) (lf 3408215)) (node (node (lf 3825475609) (lf 123159664394326) (lf 3825475609) (lf 3825475609)) (node (lf 14966907023) (lf 1130522267685158992) (lf 14966907023) (lf 14966907023)) (node (lf 974947) (lf 882795691481792544) (lf 974947) (lf 974947)) (lf 1105948)) (node (node (lf 3020251171) (lf 9371783754641110941742) (lf 3020251171) (lf 3020251171)) (node (lf 103367511432038939215151174) (lf 738667308461096972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 14764458032) (lf 2056411) (lf 2056411)) (lf 1008900880973791239))) (node (node (node (lf 1089541) (lf 1135030259721961479) (lf 1089541) (lf 1089541)) (node (lf 11511308765289616048152) (lf 1022439170599796748) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212113) (lf 936833390257324052) (lf 123710025212113) (lf 123710025212113)) (lf 3309863)) (node (node (lf 96216999387275) (lf 123156980039726) (lf 96216999387275) (lf 96216999387275)) (node (lf 1663051) (lf 15571116064) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 936831191234314262) (lf 1663147) (lf 1663147)) (lf 3514795)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (node (lf 12396716473473078755344) (lf 639588116658765836) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056403) (lf 15569649696) (lf 2056403) (lf 2056403)) (lf 11543814188)) (node (node (lf 1417261) (lf 1144009971320258606) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061472918) (lf 120955674804236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544365527102) (lf 120960775290936) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1080959577006932014))) (node (node (node (lf 598033) (lf 12482723868) (lf 598033) (lf 598033)) (node (lf 2072757) (lf 124807857881108) (lf 2072757) (lf 2072757)) (node (lf 107598678076771388835266596) (lf 90163711868948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 14026940557) (lf 136351522422836) (lf 14026940557) (lf 14026940557)) (node (lf 12249124497688531386436) (lf 124807723647024) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 127558114000918) (lf 15906480301) (lf 15906480301)) (lf 3375473)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470404365078690807826) (lf 127552744226828) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007221) (lf 127556636950560) (lf 2007221) (lf 2007221)) (lf 14362386518)) (node (node (lf 34637904994319) (lf 9371954894725486215220) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711884953) (lf 120955808677902) (lf 16711884953) (lf 16711884953)) (node (lf 2072817) (lf 990910679236673616) (lf 2072817) (lf 2072817)) (lf 1135006071070359604))) (node (node (node (lf 7379454317793767374980) (lf 1144031961552699420) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8338874188302428700867) (lf 1022435872735952918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915945) (lf 15569715220) (lf 136904835915945) (lf 136904835915945)) (lf 3342661)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (node (lf 130306960629901) (lf 124809065988158) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 84666556547098) (lf 17114718383) (lf 17114718383)) (lf 3219847)) (node (node (lf 1035920284480454790) (lf 9150548925446248644652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16443482309) (lf 7969687071156861091852) (lf 16443482309) (lf 16443482309)) (node (lf 17114783959) (lf 972868784883105830) (lf 17114783959) (lf 17114783959)) (lf 16644087928)) (node (node (lf 62125695672337) (lf 1144046255204073526) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029675162) (lf 738668408375377934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913) (lf 918836587491065914)))) (node (node (node (node (lf 1138821) (lf 1080981567239487574) (lf 1138821) (lf 1138821)) (node (lf 31339772796951) (lf 124803965157388) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967070935) (lf 693636807732150292) (lf 14967070935) (lf 14967070935)) (lf 3293463)) (node (node (lf 81000833945388945089052676) (lf 11543543852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 5973286981) (lf 124807723647008) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1044919786011836438) (lf 1958125) (lf 1958125)) (lf 3359067)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 1071971074081079438) (lf 1130525566220091472) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811059) (lf 91263223513120) (lf 811059) (lf 811059)) (lf 98965106622492)) (node (node (lf 3959775267) (lf 9298122879135705120814) (lf 3959775267) (lf 3959775267)) (node (lf 135804653084887) (lf 76969975087116) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756268) (lf 999913472794427440) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1116987274514333740))) (node (node (node (lf 565253) (lf 138547391594596) (lf 565253) (lf 565253)) (node (lf 11585104751532957843482) (lf 124804099473422) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890961617) (lf 127553683800084) (lf 123709890961617) (lf 123709890961617)) (lf 3457327)) (node (node (lf 1140973581) (lf 136351119769646) (lf 1140973581) (lf 1140973581)) (node (lf 13758980291) (lf 1022424878559035428) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 972859988790198294) (lf 8389533805) (lf 8389533805)) (lf 3457381)) (node (node (lf 1297054836503805968) (lf 15435874404) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15101206733) (lf 1044913188270882828) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 114354578456608) (lf 1728691) (lf 1728691)) (lf 11678048302)) (node (node (lf 11068532857727317475340) (lf 9372080992216517935150) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426882121) (lf 990906276626694156) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114718431) (lf 120959432949822) (lf 17114718431) (lf 17114718431)) (lf 1135002771930857479))) (node (node (node (lf 1384583) (lf 15033171996) (lf 1384583) (lf 1384583)) (node (lf 69823216705591) (lf 15235514388) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400238163494748198) (lf 91263223513108) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440955)) (node (node (lf 1812111379) (lf 13690830902) (lf 1812111379) (lf 1812111379)) (node (lf 114912724082829) (lf 15235514416) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 84666153697306) (lf 8523751535) (lf 8523751535)) (lf 3539313)) (node (node (lf 810740302977712260) (lf 9297942734051098345516) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728659) (lf 6124994649384040972300) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 120960775290912) (lf 8121147479) (lf 8121147479)) (lf 14630838362)) (node (node (lf 91277957880799342247591950) (lf 1080981565829988406) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 50033349713947) (lf 7305586271203111387150) (lf 50033349713947) (lf 50033349713947)) (node (lf 2040033) (lf 127558114541656) (lf 2040033) (lf 2040033)) (lf 117656670355510))) (node (node (node (lf 1812062219) (lf 1035951066443415580) (lf 1812062219) (lf 1812062219)) (node (lf 13490495683) (lf 124804904779802) (lf 13490495683) (lf 13490495683)) (node (lf 1117024664621465768) (lf 15569764372) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342663)) (node (node (lf 83573018345606) (lf 131953878499386) (lf 83573018345606) (lf 83573018345606)) (node (lf 8707854109071898132620) (lf 1130517868833275972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662171728) (lf 990900780007997466) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3441021)) (node (node (lf 2751782949) (lf 9298167914032467279916) (lf 2751782949) (lf 2751782949)) (node (lf 134155184259268) (lf 747674506507845644) (lf 134155184259268) (lf 134155184259268)) (node (lf 1693419988264583256) (lf 936839987327336486) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16912523388)) (node (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 990883187016384526) (lf 14832853197) (lf 14832853197)) (lf 3195149) (lf 1080966174076698682))))) (node (node (node (node (node (lf 548869) (lf 1008918475643289676) (lf 548869) (lf 548869)) (node (lf 12148170915) (lf 9298194958719975735382) (lf 12148170915) (lf 12148170915)) (node (lf 16980353229) (lf 999877188910448654) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 13624254603) (lf 131948912345116) (lf 13624254603) (lf 13624254603)) (node (lf 12027664485213765386246) (lf 1130517866014703642) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909421) (lf 120960238354452) (lf 909421) (lf 909421)) (lf 3490125)) (node (node (lf 1677910037) (lf 119860458373196) (lf 1677910037) (lf 1677910037)) (node (lf 14966988999) (lf 1022431477910601798) (lf 14966988999) (lf 14966988999)) (node (lf 16175177961) (lf 1044953871141240858) (lf 16175177961) (lf 16175177961)) (lf 3383707)) (node (node (lf 3825606697) (lf 1135002771930923054) (lf 3825606697) (lf 3825606697)) (node (lf 52232775721031) (lf 891789696731185164) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933528) (lf 999890383050096678) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 17046683655))) (node (node (node (lf 1204363) (lf 1117012563281772634) (lf 1204363) (lf 1204363)) (node (lf 34638307680279) (lf 76972458180620) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843297) (lf 120956345565204) (lf 1843297) (lf 1843297)) (lf 3244321)) (node (node (lf 918813498284261508) (lf 139649520484396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15638012103) (lf 138002668584992) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 972859988789952534) (lf 2056431) (lf 2056431)) (lf 3539291)) (node (node (lf 119857170497674) (lf 126458467762266) (lf 119857170497674) (lf 119857170497674)) (node (lf 62127843418185) (lf 15571116252) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 3758489632) (lf 2007267) (lf 2007267)) (lf 131948911755271)) (node (node (lf 11611234443) (lf 9150566940944269787182) (lf 11611234443) (lf 11611234443)) (node (lf 135804653068487) (lf 127552744456204) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072813) (lf 14764458040) (lf 2072813) (lf 2072813)) (lf 837765197128482862))) (node (node (node (lf 188423) (lf 1135043454465704056) (lf 188423) (lf 188423)) (node (lf 12550758555) (lf 124804904730644) (lf 12550758555) (lf 12550758555)) (node (lf 827491) (lf 108856349032468) (lf 827491) (lf 827491)) (lf 3326257)) (node (node (lf 3288473613) (lf 112162266251316) (lf 3288473613) (lf 3288473613)) (node (lf 1663115) (lf 124805710282790) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 990900779739562006) (lf 7315693613) (lf 7315693613)) (lf 3457383)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353741) (lf 76969974857740) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131061) (lf 108856349278240) (lf 8121131061) (lf 8121131061)) (lf 1105974)) (node (node (lf 15906218125) (lf 1144013269854765108) (lf 15906218125) (lf 15906218125)) (node (lf 15101272279) (lf 675618010907705358) (lf 15101272279) (lf 15101272279)) (node (lf 17114800369) (lf 1044949475913236548) (lf 17114800369) (lf 17114800369)) (lf 981883683739484212))) (node (node (node (lf 1646725) (lf 16912449564) (lf 1646725) (lf 1646725)) (node (lf 1432213954964668462) (lf 124804636344342) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9076870068535266394310) (lf 114354578391060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244351)) (node (node (lf 14161207443) (lf 15435874358) (lf 14161207443) (lf 14161207443)) (node (lf 114912724033677) (lf 124809065988152) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 120956614082586) (lf 16175194343) (lf 16175194343)) (lf 3252619)) (node (node (lf 56628540203047) (lf 8855247897879028072492) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 1044917586317459468) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 120957285302308) (lf 7986798679) (lf 7986798679)) (lf 1106020)) (node (node (lf 1071952929991475342) (lf 1035947767908483126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 104576584825607806998102042) (lf 990876589946519566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293443) (lf 126452763508790)))) (node (node (node (node (lf 548871) (lf 1117004866700378188) (lf 548871) (lf 548871)) (node (lf 837768498751226002) (lf 8855446081551400173658) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701915) (lf 999877188910563342) (lf 69825498701915) (lf 69825498701915)) (lf 3277077)) (node (node (lf 11476885643) (lf 98967589650476) (lf 11476885643) (lf 11476885643)) (node (lf 15503909063) (lf 127558583795738) (lf 15503909063) (lf 15503909063)) (node (lf 909411) (lf 127557845057556) (lf 909411) (lf 909411)) (lf 3342673)) (node (node (lf 2214797333) (lf 138552156323916) (lf 2214797333) (lf 2214797333)) (node (lf 16040730767) (lf 1022439174492110918) (lf 16040730767) (lf 16040730767)) (node (lf 974965) (lf 90163174998048) (lf 974965) (lf 974965)) (lf 3506559)) (node (node (lf 127554691580068) (lf 8264979110216524578862) (lf 127554691580068) (lf 127554691580068)) (node (lf 52232641470535) (lf 999876089398689804) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 8191327237512327004198) (lf 1007675) (lf 1007675)) (lf 837764097616855084))) (node (node (node (lf 1597587) (lf 123152013983751) (lf 1597587) (lf 1597587)) (node (lf 66524279136309) (lf 1022431474018287628) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 84666153648148) (lf 53332287299617) (lf 53332287299617)) (lf 3227941)) (node (node (lf 1215980696489771014) (lf 112161863598126) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 14564335817) (lf 16846127136) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 7674593214670058078230) (lf 1859755) (lf 1859755)) (lf 3408225)) (node (node (lf 18143888236565) (lf 139652607492186) (lf 18143888236565) (lf 18143888236565)) (node (lf 12396716473473078755400) (lf 6051171644292049518604) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023635) (lf 118753161773088) (lf 2023635) (lf 2023635)) (lf 138547525812252)) (node (node (lf 12550758563) (lf 1080959575597547566) (lf 12550758563) (lf 12550758563)) (node (lf 8191327264458147414166) (lf 127552744521740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544902529118) (lf 972891874627551288) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1008901982968873006))) (node (node (node (lf 1237127) (lf 11677319196) (lf 1237127) (lf 1237127)) (node (lf 2072763) (lf 15234170900) (lf 2072763) (lf 2072763)) (node (lf 1859747) (lf 122052099178516) (lf 1859747) (lf 1859747)) (lf 3522871)) (node (node (lf 5436219409) (lf 12080414772) (lf 5436219409) (lf 5436219409)) (node (lf 44535388921925) (lf 124809335062566) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 8191327228716233981974) (lf 16175177933) (lf 16175177933)) (lf 3457387)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 972854491231715340) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 15569764384) (lf 2040053) (lf 2040053)) (lf 13691297868)) (node (node (lf 34637904994347) (lf 9371927873127721943092) (lf 34637904994347) (lf 34637904994347)) (node (lf 136904298930391) (lf 78069083832334) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089185) (lf 990910678565584966) (lf 2089185) (lf 2089185)) (lf 1035926879268028468))) (node (node (node (lf 1384601) (lf 981902372551442460) (lf 1384601) (lf 1384601)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 4161208340) (lf 136905372803303) (lf 136905372803303)) (lf 3195205)) (node (node (lf 10182728842672787832836) (lf 17046683702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130306960629957) (lf 124807723647038) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958119) (lf 747682204699901978) (lf 1958119) (lf 1958119)) (lf 3449251)) (node (node (lf 127005338427555) (lf 9150503889449974857772) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832836805) (lf 693631312589963276) (lf 14832836805) (lf 14832836805)) (node (lf 16712130791) (lf 127554355134500) (lf 16712130791) (lf 16712130791)) (lf 16107217008)) (node (node (lf 62125695688745) (lf 139646433263670) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610245066907) (lf 936826793187606542) (lf 122610245066907) (lf 122610245066907)) (lf 3383707) (lf 139646432886789)))) (node (node (node (node (lf 286739) (lf 1008923973201428566) (lf 286739) (lf 286739)) (node (lf 12148170917) (lf 1135030259721994336) (lf 12148170917) (lf 12148170917)) (node (lf 15101321435) (lf 990910674807488526) (lf 15101321435) (lf 15101321435)) (lf 3211543)) (node (node (lf 24740957888523) (lf 117659287601196) (lf 24740957888523) (lf 24740957888523)) (node (lf 5436416071) (lf 16844718112) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 6125012669280108625942) (lf 811051) (lf 811051)) (lf 3424599)) (node (node (lf 5972959257) (lf 14362116182) (lf 5972959257) (lf 5972959257)) (node (lf 16040845455) (lf 124809335406672) (lf 16040845455) (lf 16040845455)) (node (lf 974931) (lf 891802890870751264) (lf 974931) (lf 974931)) (lf 95666437472284)) (node (node (lf 3959791659) (lf 963865984480493614) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 738667308863750156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 122052099424304) (lf 2056379) (lf 2056379)) (lf 94566926286892))) (node (node (node (lf 106501) (lf 1144037459715145824) (lf 106501) (lf 106501)) (node (lf 1531963) (lf 127558583681036) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 972862187813158932) (lf 15101321437) (lf 15101321437)) (lf 3375405)) (node (node (lf 11745239183) (lf 11677761582) (lf 11745239183) (lf 11745239183)) (node (lf 6107537483) (lf 1022408385884373028) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 120956345843734) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461)) (node (node (lf 1279039888305635340) (lf 136354475212896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12396716473473078722576) (lf 639588117061419020) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056371) (lf 4161208352) (lf 2056371) (lf 2056371)) (lf 11543830572)) (node (node (lf 26941055082509) (lf 9298239972726016966702) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 127552744570892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 999917870841004088) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1116988374025961518))) (node (node (node (lf 79791760605869320014184452) (lf 13690830876) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 2072749) (lf 124808529051668) (lf 2072749) (lf 2072749)) (node (lf 1892455) (lf 90164114522132) (lf 1892455) (lf 1892455)) (lf 3309881)) (node (node (lf 114358941237388) (lf 138550545711156) (lf 114358941237388) (lf 114358941237388)) (node (lf 12249124497688531386380) (lf 124807857881136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1135039063399170220) (lf 1044957169407737878) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3408241)) (node (node (lf 88253503491431971867082756) (lf 139654620758136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1761491) (lf 5682272791614206427148) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 120960238354464) (lf 2023543) (lf 2023543)) (lf 14362001415)) (node (node (lf 34637770711055) (lf 1008908577555300406) (lf 34637770711055) (lf 34637770711055)) (node (lf 9150593986187843141784) (lf 6051207674188580175886) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072801) (lf 1044953874765119568) (lf 2072801) (lf 2072801)) (lf 1144013270325116980))) (node (node (node (lf 1138699) (lf 1008926169741606940) (lf 1138699) (lf 1138699)) (node (lf 1613893) (lf 124809334931478) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 114354578505748) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 10256632912558071889926) (lf 123157785346106) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8707854109071898132676) (lf 15571116094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958063) (lf 120956614279194) (lf 1958063) (lf 1958063)) (lf 3375485)) (node (node (lf 1035923583082487942) (lf 9371909854331165917228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120960776290500) (lf 990876589812301836) (lf 120960776290500) (lf 120960776290500)) (node (lf 16577781975) (lf 120957419520038) (lf 16577781975) (lf 16577781975)) (lf 16643981319)) (node (node (lf 11215841098488869093392) (lf 1135043453861691446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224362949183415074970) (lf 7305649321597894688782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681) (lf 963872583764852794)))) (node (node (node (node (lf 1204357) (lf 1117010364258517078) (lf 1204357) (lf 1204357)) (node (lf 34638441930791) (lf 1022401787203895308) (lf 34638441930791) (lf 34638441930791)) (node (lf 140202699612375) (lf 82465519747092) (lf 140202699612375) (lf 140202699612375)) (lf 3391773)) (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5973352521) (lf 138001863180320) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 747680004065984534) (lf 1941731) (lf 1941731)) (lf 3391835)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (node (lf 1071978771065159822) (lf 127558584238160) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 679987) (lf 91263626166304) (lf 679987) (lf 679987)) (lf 102263507337244)) (node (node (lf 3959775243) (lf 8265123225404600696878) (lf 3959775243) (lf 3959775243)) (node (lf 122610110881943) (lf 882782497342357516) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915598884980) (lf 127557308121136) (lf 208915598884980) (lf 208915598884980)) (lf 1135001673023848492))) (node (node (node (lf 1155205) (lf 139646903238756) (lf 1155205) (lf 1155205)) (node (lf 11585104749883086422042) (lf 124804099604494) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305049) (lf 91262015504404) (lf 15101305049) (lf 15101305049)) (lf 3178801)) (node (node (lf 2214731791) (lf 138550143057966) (lf 2214731791) (lf 2214731791)) (node (lf 14698520779) (lf 1022425978070679588) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 120956345892886) (lf 7584194637) (lf 7584194637)) (lf 3506533)) (node (node (lf 1297089471455625232) (lf 16107044964) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16174948557) (lf 738667307118788620) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056518695862450) (lf 118753161838624) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12080685108)) (node (node (lf 11611234469) (lf 963869282075590708) (lf 11611234469) (lf 11611234469)) (node (lf 66526426882073) (lf 1044949472155140108) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555360443678942) (lf 999907975236206654) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1144009971790233646))) (node (node (node (lf 1646727) (lf 819228) (lf 1646727) (lf 1646727)) (node (lf 69823216705583) (lf 16846127124) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 91263626166292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)) (node (node (lf 1812127763) (lf 14362001462) (lf 1812127763) (lf 1812127763)) (node (lf 112713566560397) (lf 124809468690480) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 84666556350490) (lf 7584210991) (lf 7584210991)) (lf 3359091)) (node (node (lf 810742502000967812) (lf 9371729710346070769708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698602707) (lf 675616914080448524) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 127557845057568) (lf 8121147447) (lf 8121147447)) (lf 15033475168)) (node (node (lf 91277957943850287122137102) (lf 1117010363385823286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12765696389844703002698) (lf 7969669057857863204878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1974497) (lf 119852807667717))) (node (node (node (lf 5033385995) (lf 1080987063388209180) (lf 5033385995) (lf 5033385995)) (node (lf 13758931139) (lf 124804904910874) (lf 13758931139) (lf 13758931139)) (node (lf 1080992019110232232) (lf 120959432949780) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342667)) (node (node (lf 963853893275631750) (lf 136351925076026) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8707854107422429315212) (lf 1022435875822960708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171696) (lf 990906277566218266) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3473789)) (node (node (lf 3288670247) (lf 9371954890327439704108) (lf 3288670247) (lf 3288670247)) (node (lf 134155184308420) (lf 76969035431948) (lf 134155184308420) (lf 134155184308420)) (node (lf 1693419988264583224) (lf 120957419585574) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 16912449543)) (node (node (lf 3691421747) (lf 9371954898024021098554) (lf 3691421747) (lf 3691421747)) (node (lf 16980353243) (lf 8191102044336818536462) (lf 16980353243) (lf 16980353243)) (lf 3244301) (lf 1135009369605242938))))) (node (node (node (node (node (lf 90119) (lf 112159112331340) (lf 90119) (lf 90119)) (node (lf 12148170899) (lf 9298239994716249522262) (lf 12148170899) (lf 12148170899)) (node (lf 1135030266232520908) (lf 127552878673934) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3293455)) (node (node (lf 10403045515) (lf 1135033558256893980) (lf 10403045515) (lf 10403045515)) (node (lf 15503794375) (lf 124809334964250) (lf 15503794375) (lf 15503794375)) (node (lf 893027) (lf 127557308121108) (lf 893027) (lf 893027)) (lf 3244369)) (node (node (lf 2214797335) (lf 126457528238156) (lf 2214797335) (lf 2214797335)) (node (lf 14027382927) (lf 1130517868967493702) (lf 14027382927) (lf 14027382927)) (node (lf 16175177937) (lf 999920073890840602) (lf 16175177937) (lf 16175177937)) (lf 3408255)) (node (node (lf 11342766245) (lf 1144009971319881774) (lf 11342766245) (lf 11342766245)) (node (lf 65427317923927) (lf 936825693675978764) (lf 65427317923927) (lf 65427317923927)) (node (lf 1024123) (lf 7969930279830390702118) (lf 1024123) (lf 1024123)) (lf 17046757502))) (node (node (node (lf 1335435) (lf 1135026961791287386) (lf 1335435) (lf 1335435)) (node (lf 34638307581975) (lf 124803965452300) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018385) (lf 127553415331860) (lf 53332690018385) (lf 53332690018385)) (lf 3277089)) (node (node (lf 918828891447050372) (lf 98967723868206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 14027399365) (lf 124809065988128) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 120956345647126) (lf 1958091) (lf 1958091)) (lf 3277151)) (node (node (lf 119859250946194) (lf 131956025983066) (lf 119859250946194) (lf 119859250946194)) (node (lf 62128917192781) (lf 127558584352862) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 4161142816) (lf 2007251) (lf 2007251)) (lf 136348368306204)) (node (node (lf 11745452195) (lf 9298140893534214635566) (lf 11745452195) (lf 11745452195)) (node (lf 122609976533143) (lf 76969975152652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072797) (lf 15569764408) (lf 2072797) (lf 2072797)) (lf 918829990421299246))) (node (node (node (lf 319495) (lf 1144050653720461432) (lf 319495) (lf 319495)) (node (lf 1126002723126591642) (lf 15233974292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 114354578259988) (lf 843875) (lf 843875)) (lf 3424565)) (node (node (lf 5435957261) (lf 117659824472116) (lf 5435957261) (lf 5435957261)) (node (lf 14698504387) (lf 124805710331942) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 7969930271034297679894) (lf 8389501005) (lf 8389501005)) (lf 3539303)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 132505178579089) (lf 882782497342128140) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 114354578505760) (lf 8389566565) (lf 8389566565)) (lf 12483338298)) (node (node (lf 1062944631225090188) (lf 9298122882434240004148) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384969) (lf 78067473219598) (lf 14564384969) (lf 14564384969)) (node (lf 17114800353) (lf 1044953873959813188) (lf 17114800353) (lf 17114800353)) (lf 1008905281503756340))) (node (node (node (lf 1253521) (lf 17046683676) (lf 1253521) (lf 1253521)) (node (lf 1597507) (lf 137998775877654) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 118753161773076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277119)) (node (node (lf 12013756563) (lf 16107044918) (lf 12013756563) (lf 12013756563)) (node (lf 130306960662733) (lf 15235514424) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974511) (lf 999883785980084250) (lf 1974511) (lf 1974511)) (lf 3375481)) (node (node (lf 88858040197222780681601030) (lf 9297969755648862617644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832836819) (lf 6125012663782550487052) (lf 14832836819) (lf 14832836819)) (node (lf 7986798647) (lf 127554355068964) (lf 7986798647) (lf 7986798647)) (lf 15436128358)) (node (node (lf 130853629149326) (lf 1117012562409111606) (lf 130853629149326) (lf 130853629149326)) (node (lf 122610379350227) (lf 747675606019473422) (lf 122610379350227) (lf 122610379350227)) (lf 3326211) (lf 131950321729590)))) (node (node (node (node (lf 155659) (lf 1135019265209892940) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 9371954915616207143002) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 1044942875219492878) (lf 69825498701911) (lf 69825498701911)) (lf 3293461)) (node (node (lf 13624369291) (lf 11543167020) (lf 13624369291) (lf 13624369291)) (node (lf 8486466154191170060422) (lf 124805575901216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 15571058708) (lf 909387) (lf 909387)) (lf 3195219)) (node (node (lf 3825410069) (lf 139651667968076) (lf 3825410069) (lf 3825410069)) (node (lf 14966939847) (lf 127558584156230) (lf 14966939847) (lf 14966939847)) (node (lf 958547) (lf 90163711868960) (lf 958547) (lf 958547)) (lf 3539327)) (node (node (lf 1400875) (lf 837765194913890350) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 127552744325132) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072827) (lf 14764408880) (lf 2072827) (lf 2072827)) (lf 918828890909671468))) (node (node (node (lf 1597603) (lf 1135030259721961477) (lf 1597603) (lf 1597603)) (node (lf 11511025036863824265240) (lf 1022435872064864268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401457315920) (lf 84666556301332) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407)) (node (node (lf 9961448974183116652550) (lf 117659421818926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15638077641) (lf 124809468690464) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 990883187553255446) (lf 2056395) (lf 2056395)) (lf 3473761)) (node (node (lf 18143888236557) (lf 15033204832) (lf 18143888236557) (lf 18143888236557)) (node (lf 12396644407632368042000) (lf 6124958620587021942796) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023603) (lf 14764343328) (lf 2023603) (lf 2023603)) (lf 139646903238684)) (node (node (lf 12550758539) (lf 1116988373153382446) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571222) (lf 936825693676224524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529086) (lf 120960238354488) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 95666437914670))) (node (node (node (lf 1368199) (lf 12080021532) (lf 1368199) (lf 1368199)) (node (lf 16980074669) (lf 15234220052) (lf 16980074669) (lf 16980074669)) (node (lf 13134604257418382426180) (lf 15569518612) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178809)) (node (node (lf 9731956877) (lf 126455917625396) (lf 9731956877) (lf 9731956877)) (node (lf 42336231399437) (lf 127558583894054) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 1044953870872805398) (lf 16175177901) (lf 16175177901)) (lf 3539307)) (node (node (lf 8338730055520019054755) (lf 138554572243056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107586627) (lf 120955674460172) (lf 6107586627) (lf 6107586627)) (node (lf 16712114357) (lf 127556502716448) (lf 16712114357) (lf 16712114357)) (lf 13691314252)) (node (node (lf 34637904994343) (lf 8855446060660679245876) (lf 34637904994343) (lf 34637904994343)) (node (lf 16711950553) (lf 78069486485518) (lf 16711950553) (lf 16711950553)) (node (lf 16980582641) (lf 999920076843630662) (lf 16980582641) (lf 16980582641)) (lf 1080962875541815348))) (node (node (node (lf 1646745) (lf 1008923970718318620) (lf 1646745) (lf 1646745)) (node (lf 13624713411) (lf 1022425977131155478) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 118753161838612) (lf 132506789404841) (lf 132506789404841)) (lf 3227973)) (node (node (lf 10182836929063844724740) (lf 112162668904506) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 121509793800333) (lf 124807857881150) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 990883187821690906) (lf 16040911023) (lf 16040911023)) (lf 3473785)) (node (node (lf 783718705347707014) (lf 9298077842039919706156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16443482329) (lf 7305604284502109274124) (lf 16443482329) (lf 16443482329)) (node (lf 16712130775) (lf 127554355183652) (lf 16712130775) (lf 16712130775)) (lf 16107233392)) (node (node (lf 62125695688721) (lf 1135033558256894006) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610245001371) (lf 120955808776206) (lf 122610245001371) (lf 122610245001371)) (lf 3178761) (lf 139646903238710)))) (node (node (node (node (lf 548883) (lf 1008923973335646294) (lf 548883) (lf 548883)) (node (lf 134152566751396) (lf 9372081019704308629600) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101321431) (lf 8191327224318187470862) (lf 15101321431) (lf 15101321431)) (lf 3227927)) (node (node (lf 42333143965709) (lf 119858310889516) (lf 42333143965709) (lf 42333143965709)) (node (lf 5973286983) (lf 15234170912) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 693636810148102166) (lf 614443) (lf 614443)) (lf 3227993)) (node (node (lf 5973155865) (lf 126458199326806) (lf 5973155865) (lf 5973155865)) (node (lf 1071978771065159878) (lf 138003474939984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 974899) (lf 120957285204000) (lf 974899) (lf 974899)) (lf 95666571690012)) (node (node (lf 3020251147) (lf 8855401021365870575662) (lf 3020251147) (lf 3020251147)) (node (lf 122610110882003) (lf 747674508118507532) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 972885277557686320) (lf 2072701) (lf 2072701)) (lf 1035922481221517356))) (node (node (node (lf 172037) (lf 131950321729636) (lf 172037) (lf 172037)) (node (lf 11585104751532957909034) (lf 124804099375118) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321433) (lf 120956614033428) (lf 15101321433) (lf 15101321433)) (lf 3457325)) (node (node (lf 11745222795) (lf 126455514972206) (lf 11745222795) (lf 11745222795)) (node (lf 12175256454401242972170) (lf 124805575999524) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1941613) (lf 882787994900611094) (lf 1941613) (lf 1941613)) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 138553498501216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101553901350691461164236816) (lf 7305550241306580729868) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 107756703383584) (lf 1859795) (lf 1859795)) (lf 11677319173)) (node (node (lf 11068532859376786292772) (lf 9372026949020989390894) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 7969885229540465754124) (lf 1777753) (lf 1777753)) (node (lf 17114783983) (lf 122060555403320) (lf 17114783983) (lf 17114783983)) (lf 1135002771930857477))) (node (node (node (lf 1187975) (lf 14362001436) (lf 1187975) (lf 1187975)) (node (lf 138550948823212) (lf 138002668584980) (lf 138550948823212) (lf 138550948823212)) (node (lf 13208400242012121219142) (lf 882795691481792532) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359035)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (node (lf 12249124496039062568972) (lf 124808529051696) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 747682203089240090) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 6641602578041397330052) (lf 139654889193596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794259) (lf 675616912067182604) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 999913472794427424) (lf 8523817079) (lf 8523817079)) (lf 14362402902)) (node (node (lf 91276186993368266130636814) (lf 981902372551442486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794139) (lf 6124994650483552600078) (lf 1794139) (lf 1794139)) (node (lf 16712081633) (lf 127558114476112) (lf 16712081633) (lf 16712081633)) (lf 102263507337270))) (node (node (node (lf 1006739467) (lf 1144034160575987740) (lf 1006739467) (lf 1006739467)) (node (lf 11953832472922519257092) (lf 1022439171270885398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803241) (lf 118753161887764) (lf 136905372803241) (lf 136905372803241)) (lf 3211591)) (node (node (lf 10256777027746147745798) (lf 12483067962) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8117504253868195217548) (lf 1022425980218163268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 127553684045850) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 1035923583015338118) (lf 9298140892434703007788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134155184308434) (lf 8191048000041778364428) (lf 134155184308434) (lf 134155184308434)) (node (lf 1144050661371723990) (lf 999890383049981990) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 16644104312)) (node (node (lf 11216124826914795094032) (lf 1144050653250650166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 1044925283033186318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449) (lf 981886982274367546)))) (node (node (node (node (lf 1335429) (lf 1135024762768031830) (lf 1335429) (lf 1335429)) (node (lf 34638441930775) (lf 124803965255692) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114587355) (lf 747680004065902612) (lf 17114587355) (lf 17114587355)) (lf 3490077)) (node (node (lf 112711552835723) (lf 131952938975276) (lf 112711552835723) (lf 112711552835723)) (node (lf 13490512069) (lf 124807857881120) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 82467130441750) (lf 1941707) (lf 1941707)) (lf 3440987)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (node (lf 1071978771065127054) (lf 1022439175700070488) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 111830139851395718072385586) (lf 972868784883023904) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 117656804573212)) (node (node (lf 11745468587) (lf 981880382990008366) (lf 11745468587) (lf 11745468587)) (node (lf 119311441649815) (lf 936825693676109836) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598884972) (lf 120960775290928) (lf 208915598884972) (lf 208915598884972)) (lf 1144008872278605868))) (node (node (node (lf 1351813) (lf 139647037456484) (lf 1351813) (lf 1351813)) (node (lf 94905178124557991190806554) (lf 1022435872199081998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305041) (lf 3221487636) (lf 15101305041) (lf 15101305041)) (lf 3244337)) (node (node (lf 3288473615) (lf 139649654702126) (lf 3288473615) (lf 3288473615)) (node (lf 13758980235) (lf 124809335046180) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 999881586957074454) (lf 7584194605) (lf 7584194605)) (lf 3359079)) (node (node (lf 10625756950164750401552) (lf 16643981412) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027432081) (lf 747674506507747340) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 14764408864) (lf 2007157) (lf 2007157)) (lf 442373)) (node (node (lf 11611234445) (lf 1008905279020384308) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769417) (lf 990910674673270796) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114833145) (lf 999917870841004094) (lf 17114833145) (lf 17114833145)) (lf 98964972421172))) (node (node (node (lf 1187973) (lf 15435874332) (lf 1187973) (lf 1187973)) (node (lf 69823216672815) (lf 124809468690452) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805324288167) (lf 120957419438100) (lf 135805324288167) (lf 135805324288167)) (lf 3506491)) (node (node (lf 5570224147) (lf 14630469686) (lf 5570224147) (lf 5570224147)) (node (lf 121509793849485) (lf 15571116080) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 891797393312579610) (lf 8523735143) (lf 8523735143)) (lf 3391859)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 7969669056758351577100) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 15571058720) (lf 8523800679) (lf 8523800679)) (lf 15033171975)) (node (node (lf 96218744414351) (lf 1135024762163740726) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696389844703002650) (lf 693632410088325134) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1144052860462170336) (lf 119855693643830))) (node (node (node (lf 9597722763) (lf 1135030259721961500) (lf 9597722763) (lf 9597722763)) (node (lf 13758963909) (lf 1022424877887946778) (lf 13758963909) (lf 13758963909)) (node (lf 1117020816129196200) (lf 127556502716436) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375437)) (node (node (lf 117657945956486) (lf 138550948364346) (lf 117657945956486) (lf 117657945956486)) (node (lf 8707854109071898083468) (lf 124809335308356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 1044949473094664218) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506557)) (node (node (lf 3825541159) (lf 810743597149618222) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 76969572302860) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 127554489352230) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 16912539772)) (node (node (lf 3959857203) (lf 9298167931624653324364) (lf 3959857203) (lf 3959857203)) (node (lf 15101305037) (lf 891790796242944014) (lf 15101305037) (lf 15101305037)) (lf 3260685) (lf 1144016568860000314))))))
set_option maxRecDepth 524288 in
private def p22950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324a76cc53d01d63b6276dc4ad035e06b429e836186be0d840184ed9895a12ac0488e5a9daf137c22c4ed58096013c0f241b7898a054c0db4ed3926e10344954a138b16162450945af8ade139c224846d0b5d0eb602883ac907f1134256815b038d0b1601482c5107d3b461aa83789d6b153475a4bb3976631e40998d4a96eb04b40998b749d9f0ae418e4bdf8a9a0d5c29e4bc797be2cac0988bc69d9b008401181248b43161c2d04ecb9d3e3b266ef86b49d8f097412c87ee9d8b1e2c3c482590f193aee22384e10ace3aea750c5470332195e12e86568def3a8437b4ebb82ca116232bc4e30a2f161c28b43cf80820f3a2f6c5ed0cad38de2a384c11c7937962248e3699b3068c0e346378db218da1e7c3cf06e9335e01e8041068a0bfa53dc13114f530fe66c8c3f02622df22cec5870b3930f60cc8de496f7335c5bd8131187938de236856d1d751aee01e803f0d75166e1a6841107bd145e2cd8e370a2d3b0e20885ac976b31ec5da81331a9916862d08656949f00fc10b4a29949e28a40998a989d8316340cc8259046d1aee62a8d1102662e52324c2130d761b643244ebf807a00fc75ec19f038d3aee27284669d730f241d54eb78db21aea75ac3cf06f102b602180ac9d67137c22b45f38dca17cc02a483d866a20f402a462b80aa18ac0aa4eb18a8e1304222821702a211442cd86b98d721bb437d46138de2184a36fc6f90dbe147a305c6f30c15181e32186a90c0d3abe06c80f69d5b07dc11889858ca218fa41fc28f0641192e376864a8dc31bb4370851e8c031bc430045fb8de617ea34cc25b04ba2612315c62b0be10f0e1e185f580aa17d434c483d907a17ca19bc29d022a10b41e183370d2f1a5c41ec6e50d0d18b6372862c825320f441f8072824f04a4012812686fb13a40f3437586ea149c1be4eab8b2613c416185bd0a5a0fc2754c20b04120aea753c58d04b6380a34ac6ed0d2911ee1ab847a9c03163408e8e009c8719ac33046c58db21b12381c58d04b6390a2d7c28d08c9145e38186570b1216bc28b82369d4b37fc37a4ea3869a102c1ee4ea18df21ab2730c59509e612d41f782c9058e39841234e9f8abe137c2d64e618412398274ec4ab0a6e0fd272ec2c309691ac63588e5c9d3713d425a4e99867a0c6a74bc2b905e93a5615e835707f60fd2749c6271d2317d402a4ddd8b2a12cc0d681af1bb9194637286508cab1aa432a4e83869a0e5231ac3c51d0517b62f686349d1f1a742d64e8d89b616b2366c6cd09313a2e2678e89858639d2732c4e903c539162ca853b0412082c73283f68bd317a437b469d8b161c0c38385ed0bd21bd434e8e450912167a727c58b056a131c7274e87835212d2742c595035213cc2de852f048d3a0e1aa83ae9d030edc1bb469b8e0a1a6a72ec58b07c20f7c2478e5c8b6716242d94e1f89ce387a701c5630b611ac62c387030e0e17b42f486f50d3a380a2f5c5eb0d6139fe07081009cfb136c2b185ac9cf716a42ef4e798aa20dda736c4c91cda16b21acc35906b600c21d9c5950b790eb61d9852d075939de27185890ac6097c2d74e7589ce12d2739c2c5058200c22ccc5890b32391c738c5890abe137c2d7445d888e1172737c44909da0a342ba846a9ca30ae47284e6d9c8e167a364c5ed0d921262735c4990dea1c1436446a38bd61a8a734c6f90d39399e047811f1ccb0b1c01842bb857e0aec0184dfd9bfa1a72731c02d0249398610580309cbf1b0c3844e5d8a2a16b272dc44b089a00c272cc6fd0d071b643414e5789fa395637b86f90da9394e6ef86d29ca3134c70f4e4f8e0e17a434e87030bda1bd42cc850f07b9393626d8e4b8b1216ba724c1a903cd391e71b87028d871bb436141d9832207ac0ec4e458b160f74287859c9c87080411b4e41823203ea71fc4bb1c7b161c2cc45ad8b1216b271dc32309f538e634d8e378e0a1bd231dc6d90c7538d60b784ef02e538ce11880550ca617d636885f49c6300fc0c3814502b538be30586f30c45028e27480a90146133404281ab096938b6297853b07550e5e1cb839b0a7938ae0a281589c53013c0cf81a102e1389e6a782991ab1389654f82951545388e0a581b09c430a7c15082f49c3f16540d184b49c3b13b470dc2b909690e9602783a49c3306141174e178b2638240528e15833e134c709c2bd09693846035806900ae0e960b9802f051d0e861d283a10a79383e02882a500e5383622485910ae214f2705c1c11c1300f4051462b8de618aa703c187009e05140b946758026001c0008055050a17bc37886748b4317b437a85a09c0b161c32b865f0bda17ac37a86a31c070f7c1f0850f09121682700c23d0a3a0f8a6f8c35707f2164c20a8df09bff1c1432b4df59bea10ba6fec5e90e0d0d961b283f69bf70a240184de78996379a229c4450a9613142294df98c2e1b943024df78b260af41fa4df59bbe1aaa6f9c59306ba106c6f8c2c307e137be2c9835d08360b0c1fb4ded8a9213242cd4de98b1237a42f686f50b3a143428885b1047237ae38386598df219626f4c5890cae1c0c11c85170b61379e04c81ba9bcb07fc11b445382a6114a6f1c5890d361a742f685e90dea1c1c2cc84850b591b2e2c484e3032216bc24c87070df21b2a6f0c2010479377e38287029bbb0fd41b2c36306ca00c223dc3fd07e111e623c807108f5) (ReplayFast.packedGroup 6 0x3eee32a860e8c230a4c13480ed0c2209da7dcc687065d0b8e17182809f6f128425982fa9f6b04cc076431f81b604b4076431986320c7a7d9c4eb0b793ec62408faf80da0f527d6c06707a93eae17483489f530b6c1a4401581ea00540b34e17857a385a767c4f11d9d3e9e290852d06ed3e9624d84a705f53d262698f488c2319cc3084fa381c23902175c4bb1cad0b6e16d82eb09693e861b483710a793e7e22083489f3b039c040824302553e6e22083d49f3309b41404f9781ce14f27cac0d901d905260a4815a9f27061c0b74f918316120a314c081014905a60b485f90c513e3e03b80ae8a27144c28d8f8d9c963e2e6f582369caf395c71e4f899ce63db27c3c6050c2e03da336ce9100aa186433680f9002e0a127c2c35d075d3e0e334857c9f0310447884f7f8ab60ee420583929efb154c1ac83789ef712147254f798bee1b9a7bbc0bf017a34aa7bac07b0159365e06580c117d1315e14e82991b2d0cce01b803b0072315a196c32d00a60cca6cfcd2f1b3e10b46cc4e5f8abe39c472f86cc8de30a7c3784f738cd21c227b8c14102a93dbe264859e9c8f391c2cf4f6d89da12d27b5c08702493da606780a89ecf15042ce45ff8bfe18327b2c1a9048d3d8e15a82d69ec3155c2d84f5f898e167a7aec0e101f93d6e28a848f07b93d662d985b1090a143471e4f578aa614f27aac56311cd3d4e2768575051a11927a8c2b109053d3e0a9854b08a13d362ac86e09e6b3cd411e4f4b833e079a7a4c19f09693d1e0a9821292d7131c4b54f45848614f2345ce730969190e321868a9e87124c1ee4f4189e216f279fc07f00613cf627985bc9e77152471e4f3983fa152479b496b899225aa79bc4470ace1b8279ac49707c13cce2a4859c9e6317dc37a4f2f843615fa749ce9302753cb62a08e029e57080411c4f29823203fa793c48d0b593c9614f82809e470a041ba4f2186aa0dda78fce3907c1373e1c58dce9e3b019c1a44f1b89ea078a78cc2c307e13c5e0e184b49e2b080c29e4f138d461c342d84f118aae15046f14f0f810638226f1cde307ba12242478f069e1b1ab435585e91bbe3c2e71e84850b593c266ef83dd091e16b2783c5ad1e0b391c71e4cd999b21bfa781ce3d1d4a08e2780c4eb0ae20a8c15884649dff13ac2b8846b08ca062424140b3835602cc0f34efd81f60ec277dc18902dd3be60a6816e9def39a41ee4ef585060c5a779c2770ce60152778c543089d3bbe045831a9ddb15ec775c68f0dcd1a4e2f486929dd3021c05c4ee78bd21ba2772c0fb075d3b8e2a1857c9dc3079c0f481a702e517c632185f09daf38041f04eb383fe08e2758c5f10c8607da757c4c91c793a8e07081229cdb0cec15c83169cc30ad435b4e1787f60d5c1f84e03898e38f261ec4c7187a380671c8e3c9bc30e641ea4cd98bd610ba61ec34d17bf0ad41ee470581c203ea37cc5f10c8607e2379c3b90af50c6625383188de309b414746ed8b0e3ac2375c1a91cc11b962c38e6c8117012c04542c580420b12371c2b51c01028e01e80a286cb164c1b246dd807a385a19bc0cb066d1b662238ed68daf164c5ef46d18b1a30f2367c0451d5d1b362238eb28d7f133c66c459b8b12166a35bc58b1d45076626e81d88d671624701445b888e116a11dc58d0475113e222844e88af111c22b41558072055213bc03b04ed09e601d8278813b00d404e409b806a026a07cc04501f103de02280f681eb011407a40ef806e03ba057c043015d02c602180b082d3011c0b44167808e059a078c03701e103b601b80ec8d5316346f0428580920a122d8c5890b61187637c861c8d231be435b45f78e0a17da347c7050d7d1a2638286908bc71b442f146718da219c22ffc6d10bfd190636886408cf31b44344466f8da219e2335c6e50cdd18c637286308c2f1b9430b464d8cd6193231cc66b0c711a1635986848c3f1acc30f468d8db21b3233ec6d90dad19a637686ea8c8f1bb432342b78cd20ada339c6690ce519ee334868c8cdb19a433d46438d52190a319c6a90c650d4e37983528bc31bcc2f046638de619b2317c6f10cc517e6378862e8a3f1b8c28f45f78dba147a24cc6cf09310d4e3478352856f19f415b40558bf201522f8c5f700a917be2f880548bcf17bc02a40198bce00622f1c5e3003117962f280188bc3178400c46618cc219ac38785b488b3111c22c42378b1a08da11fc58d047d08e62c68238847b163411e459f8b0e167a2dac5890b690f862c583e087cb162c1f243dd8b160f721efc58b07bd0f8e2c583e288a311142284e41809a39022a7c54f149d335e2668cd69dbf067c1be4eab883e3aaa71ac04f1c6939fe0268e7e9c57061c7154edd8102382a0b7c04f02dd05c6027817082e7013c0b94177809e05da147c051051d16f62c885bc82eb013c0ba4159807e05621f9c59307e5091e2ca824687ef164c1fb43f18b260fc21fac59307e911ee2c9847a814f00f405340a5807a02920a7c44d029d09ce225827288d7112423540fd809a03f2080c04d020103fe02680fe8173012c05c40a9807a02a207dc04d01f511a6224846888cf11242334465889211920abc03f02ad056e01f815a82bb00fc0ae428180820a026f6c5871bd9284e2c38a129d2b164c74a4ebf899e3afa74ec5931d39022e05c8089011612d2649c3e9024d2d5e5ab8c1d0262)) (q (ReplayFast.packedGroup 6 0x39041da50c5841242ec12350018ab2136422c8eeb0af939168008e45048d126615a84990d1a390c35086e29def3b0c1a684111dee1c1a861c081014d4306260854708a10d8e1b182c707e13c7e15a8f1f1c6d42fe0cf84cf096942f62a590b89c3f133c1618e1ea177009c01581249daf0ad476b4639898a152c85c8fc71e9d06de0c881eb1bda06dc31c87009e0b3c1472546d19e763a943684fcb83fe3f2a85cc22d0aba15f2002c2970009002608680089f53034c7d44f8988923e22001c045000542d625d90b49e4b0d54792505d8306417283bc29320ed3b6e2ca8eda9fb3158c7ec505b820e416a839c55720e53ec61588fb08a271234289483f893a20fa85bc201216d3ffe26d8ffea15f15cc85750a3821e428a7bac0c11ee9419e0629066a0df03048374fb5821a3ed20aac18302a93b8e2ac8ee28cdb062c33642e3855e0b8a830c18b20c13dc60bd8f709de312e47784f8f81763e3a7bbc0c11eed365e0668d9692d712ec4b546d98abe1b62367c1050d9d1b362af86cca05702fc0fb902b0c7941160679044a0d701fc8354fb38ae23eca715c03f1c553f6612d8fd90e0542de0ca825b046d4276103909ca16b3c147ff50b3823a0f82858c48509163e32857c4eb1f660e9c2355069853a03342f3505981a602a2336c2ab08fd001601d8049021642bc82c86050c3202bc0079068800719b400280030c3203e2857c045021617ca856c49f063942ae27a831aa153045c2f950a7899e142a335c03b0cd617cc0068276a14b12a42598320a147084407850a181a60ba4314509f9dfe11e2047c08f011a12d284ec2050061426e01781589f2705147c9509989ce0ae426684b49e4b3e9c1ba8f250761425e1b2811f00610b4e26382b505a53c562ca8f14a12b395427f4fad9e7607f47984df99eea03746fc41e980d63eb20f0c1e909520782364c44709b21b22795c7070cb23caa849c4b9089d42460408e08a0e715047834f95820a3e527cbd073051d03a60748f96a11f05040b3508d80760a64748508b854601ca81dc0d32075422617282809efb0094011801d00563df26fccdf901e9421e22f8172a10b0a9414746218c4204ea841c60b0c4604ea03cc079013542062b984211e8119561ab83f48c37195430d413f8c4604fa83fc07f019e02921f9c35707e541f63c3878300e53eee7dd80f0a0f7019c0358fc8a0f3038c82f426f84de0a0283bc04904d23bca83ac6f120e713b4233431f821a0c7a041c083010a12d2076c39d20d9002601b813f0c46189430585f3001203b2803c187200d41c603680fea09300dc824506f80ee0b4404e506d82323d72835c0cf1c110c36181830d09693e7e1568f9e8cc70a4c134828504ee198c33b504589ea4112834c38b01ed419e0da809ca0cb00bc1458170a0c701b403784610901413e0bf904ea0c30aac241505f82320e7407e505d8caa08ba82dc183043e08ba337c355079215341bc40058cde3a440028284a0130324804505980760a6c748505790ce214c12e884ca0ab0e2c53c4af395e610b45784b27964210a45935053852240f48265051820a036407a504f843a08ba826cb0305322c72825c115021a2962824ce910c1a03b2823c0cf208b01fc05c4fb98be63ee2821c40505014106224903f88f22aca81ec43f1f5540ee17480a48c57050431550398186032c51650378be6181405650358042015c0525033963a10b45905031963a0a745904b1f95be05f4567471985461c6258ccb1f162210a458c4b1f885a10ac58f502f94b210b452a4a7f953604b453f4a83954604b4541502d83a2290a815c601015d1886310861301e940a608380f6a04f01240228a6ea04b032437c5023889a062c0ad5021823a1c6e205834d07bd1c66224844b07320a3a38bc7190e3601ca38ac7150e2e01ca80fc2e1054e0a0280ecac314c60844575501b854e034c1728348a0331c1c32c8238a02f2aac80aca310266296a7d5c0d31f5540262f990088be317c40fa50139c62078a808c4a30956012c0288320961b2a5c5478211148d29de5868b1f071629da807c4db0aae392a2fac5f50781403624d84a103cd402e161831ca013189409e5007828a055a7bfc34d1efd40162358efb08c9400e1fd853b0a5209f41bd4e458a763912800c4b3035a06bc1b24fff8ac6392a7fec4490aea3d5a7fdc37905de0dda7abc3551ead19ce2b0834d1bc5006633980189ff3019c07f4ff78a760f9c1f68ddd048d3fd671c83e29fe7156c1dc8ff19c7a3fbe773857a9fdb0a347a98fdf076a11ac72081891fd700ac0b74fe985060c8c18b4fe78d1e1bd27f2c6fd0cfa13ea7f1c06701f50ece2b9841d09e20eca722c3f7059239127f0c35d07553f7e146857507553b0e2b08ec29c3b112470e4fdd8e123f6e334857a9fb3390c3878e4a9faf3f1c2bd4fd58af63bac22b46bd9c96124411b46858d0a1af27e9c1fd0bed3f4615582809f9f136c7e6c4bd064e13ea7e5c195046d1b5619d8e968d231a4436a4f839f061c227e4c35507a93f1e34886e88db718e436d4fc586ae0dda4bfc5470a9225fa729c4bb0b3d1b1e72984fa8c9b1b1c326822a9f870d24068832082ab08440aa40e59c3a0a3a071c0e501c614f27e0c07f019e382405280b91f7f0ae427a8f4885ff069c0b684ef03c50bde17f849f05ed3ef617982df0969) (q (ReplayFast.packedGroup 6 0x463e264889aa31b1b1422b518b89d2142a7f8c55909763fc27f3c4bb21ea3f9c71e5189917a07ac4514f838aae3e0c89c5187a2720c9c6fa518589e20c5a751c0871d45460e18b918185460a3a8bfceb1030a15f2700c4c70a2a14347008bdea2fb103c8bdc5611d19378e2b08de2987b104461e464983fa19221d7c35507920eba8bcc56b0b7918ae0bd862a802b185c3188014a2ef03fc07d856f01c545d615a84cb01320b5414c8f62a2e70ae419e82f4a2e30a2c2bb515d9bda054c8ae86fa9d3706a474d50f3a1e613ea8b7d0c10d731ae471b42d385360a74169516d856a1a322f0c34f0bc1444e2ca91129c2b164c70a50c5835a4312709c5931c2519ce20686728a3f105c28f512b8abe44aa63bc4cd18ed3d3e2628f4e9f5b15247d64fc780d2120a324c4c51e9e054c32446e1898a3d3c7e38ee288cb15c423246a584b222fa24ac69f0d4a1b84721849504791ade73486b6a2d7096445c51698d5a10ba89fcea51d8144f626c84faa23738dc7f38ebaa22b038c07d4ec184023b02883c417220d3de62228f7913a142e62ba911aa03306840b74ea789ce0c6a4b7c4bd12dd39762c98e5c9d030edc1bc468b89ce1a2a6f3d07f0639286608d8e9487b714641ed89ff8b1a065425f868c93a3150c2bd496585520dea4b0c27506f517b62a184c308a1144e2f6896112ca144c50c497b8cd225de2a290b8905f13d47a5470f877210ba2f6c5ed12ca109428990b71c861c3c7538ed30a2617b44b281951fb2137c85b8e430e1e3a9c207840905860d5c1fb891d227a25222f6c5130aba25844b2897713a216a4128897b10fe42dc721870f1d4e445485b8e430e1e3a9c20481951fb2197c30f865d0c6e1a0c26d848f106620bc100825b21623e341ab82c31c2e0fdc4ff811b0bda02646f38137026a0b5416b8181021a032414c8eb092ef25944b0851312ee2866451825111a925de85b8e430e1e3a9c20481951fb2137c26d8df112ca144c4bb84111d020d541e28fdf0bba2862740c5dd140d25de0d989650a2617744bb49cf833e39924e5c48f07c925962ae85410e0525862a2916890d310345ef451f86aa0f147ef451384aa094c28985450a3e0d5c89f451384a6095428991690a3f096c10085d50ba6147c0ca90b71fb2390c26d870f139e272c2068ea68a3f25844348965023a406480745138aba096c10085130696147c33483fd0aa244fc1168e810afd44fe1fe825304aa157489f8195111944fe161913ea2d3157412d82010a3e19a485c5161823a4342874c11d21d1446e14683b49423139c266911a92ef25dc508819522d117b60ca85ed216d1c0e100825b216238f43819160a2d3136c7ec45ed8bda06e28b3d121116d45967a988f8a20b15ec27d83b72209458e0c881eb037145868588f048e071bd42488dff0e05457e08e89208dbf1c1c2d0c5e91c6d12362d08236890f1b7c243848d1e0945763238212a2b713cc0f351599e8638fa8abc22d2001455620f8fb2a2a7170c49b42eb83d60baa8a8c28904e544fe12d820107e20fd4204811b227e16c28a7c1951fb145360158122a2971574361866921ea08742be514986ba106c89e8dee9e871bec37a86e10d363d0a8a2c6fd0df61b143349144a28f038c0805145a1ca087487a51438ab63fba85ac4db2169450670381e29faf3f5c778513f9bd608fa89ec575051a3f7c7d1cfa3076944ee0c481749ef7059487a46df8b0e1b7c37087070df63dea89cc5571d19166e2cd8dfd9bfa3b0a89bc4db1d85146e0ca84bf0a3544d60ff85571f1b097427181991f1944ce0478122a26319e4197512f8966079a35ac23d1bfe1ad2896c4cf038d3dee7bd8e3ca257137c22e4657832a132432b51298822244a798c1ff1e623cea893c4b90d1944962b9853c842b085429e5123883e3d02890c28d0aea13b4802511f848e14bc2de511d82ca117288dc33d0a15144e2c48512a233138c7255117817e37e232dc87f1c6e21e228fc65b222d144e289851f0dc2390c88bc7090d79144e24a8512a22b3b4c50b511389d23a1a85fc4e9217d44462668041007a31da887c59109e63a1a878c08f21e1436e1f8852d0b793f4e12284b49a93133419e90da98ef0cf415c82f889d715747e9446589d61192357c67d0d5d2ec65d88d49026631da15ec2bd05f53d362238f4ca21b41ac18d510b8106029a884c50b00d211fa883c33b0885146e28d823ca20b0c8c2214387870e1b82881c1311715440627a831ca1ff15b423250fd809e014423550fb8966071a87cc4d909f943de15a82d4a1eb13642ac8458a1e7123c16a50e58ab215f2319c44721c9179631985e4a1e303a4091423b87c6125c11d4e5d89ea397236dc4f5062d13fe36d84fea1df01bc0368482a1db3bc4348c69109f543ae0968cf4a1d30f8c24986e0a1cf047449650e58aca1b82871c4eb0ae2119a86ac4f102db0ae486a414f834e05b40a750e19f6611e286fc029005a048a86ec33b21b70ae417d451b8a361a3286cc49f0a15384e2668e128373026426581b8a1af059480050d586760c72869c94911d6059445e42dd85ba0bc425a50d1856a0f8a867c60120d1433625c8ef10d2213f2865c49b094e0bd2864c4dd09f9431e2b684669cc700a47314eef9a5e31a40968cf08da7034c848468f8d1e1b4a720c4a9095a12cc7774e2d9c5a) (ReplayFast.packedGroup 6 0x1a9605880150c0916168118b028acb02f40648a3c88b704b474941d79532075c22d90ad0aca128c256890103c61a9222dca9908b6075c2b289010d4a161480e88d68b43128c25690ad03c51596226845b1532092c0ae81d711ae250c45281530ac9161625184ad0892450222dc58508b609242d089b3137614e429286ec8b43075c54c82591201161625184ad0a72112429281e31c0e085a2b2cab9158608748568ab488b711242e985d108f2169c59241d783ae11244f887ed0fe227b422689c513f2151c2b289f30bb227dc2ac8aeb15be1b040af8177039238dc55986fd0df6044c06486c50cd245fc22d82970af515964e289f903ae11244f8852b0a4a1b042d085590aca27dc4f083c90b091b060eb8adf1532128c25681e3159e073c4c345a1889227c426c89ed02be11642d086c0938b075c25184ad089209542e9896913e62b7c0f5898703c6381c4e28ac283af11240eb89f90ba6174423c41d793da151c26084a3153212b485681e3130e11244f884e11c6e1bf437d8eb70c761b1433e86692182113c0eb85dd0bb214244f589f70ab215ec22c81cf15ae10b454941d7889227c427090ad0fda1fc454c89f308f213f427d85790302073c14c8ac503ae2a4254ccaf508922b1c4f88af10bb227cc26c89ed0bb627ac81689f90b06130471b8a9915e638ec37e4af1958e27b481689f90a8e11244f889f70ab22bd423c85dd0a1227ac71b8a9915e21bec2168fda938b27b412a825312d2054c4e24ac7a21e2b1a873d0e710cd443e25184ad221e078a563cac7117d443e57a90ad889211340c48172958f112422681c902ee2b1c224894aa05b11242e985d108f22bd2563c165158d407e225901e9fe31124225841b051d3ed629b852506f129ee53d8a45826604bc5224f819ff60a02797ca1f152606d45474171831205c253dca7b148d2ade0c18185156d3bb6224844b073e0a3a755c3ff050138ee33e8e3a9d3309440ac4e33819e01ca118c2a906ed076e0078fb483af044c7198231017a032432781d703b618bc0cc82609c5b15642a18eed08b138468168ace855f0abc8e14dfb893642b26c3c3551cf135ce1a68f8088ef131c2a08fe51c0511d623a847700e5347e2a08ff0999f0b0c8e44cc789e20ae41904bdfa2d239a42f48bdf0a1e380a65bc4e700a2012c15c8e98996315642bd4ca585460ab418b447b88da43fa150c2a108120b0c23d894e876b013402883b485430a8447d876f1bde04843b6811f1cb60d7420488e7196232dc6528cbb849223425dbc7070bd22eda652cf330df619a46524cb78ade1b5a658c2091bf62fe2150c2a112a237c448c840f126532964bb894c97f314bc7164bdd86760bda36ac4d30da90a8647d908105412ede71b893c8543476c2e684091f6613c47a08eab058645e429685550a560fdc473894d123225141dc8447196e2f741138391071e2fe4150900b1dd2443c2d384b7129e09242c38fad11a10a8665d8f410a5a0b0c1fb886109e214ac75590a105420c845db8cc71dd10a861508e1706912fe64a6891907720b0c204806b00d207a4652833f01a23f0c7708e1111722fe40e98d72994b0b0c20483171c22347c2158d8697bb10242789179129a476c2e68f410a5a0b0c1fb891907723ecc73f8bdd00d601a40f48481199d2f7665b840909e245e44a691db1d563d0429682c307ee24641dc88611cfe14ac65d8ca521422d7c66388b91dd22f740e98cb0998f443c17389090496026444f4ca5998e10ac6524cbb9e8214b416183f70a5613c475583fd1c2e3e7c125900b1dd213548874cb7881213c48bc894d23b617347558f410a5a0b0c1fb8919077239fc7978cbb06da07a470b8cb70c523e7c4848b5d05a232e2797c40909e245e44a691db1e8224641dc8fb3128a239c2aa838f0b86092c4a7889f0b0e150475786fb0cd23cbc31951db8b9a24ca8ecc52d1e81475e1f48422a3ab029405484cf0105422e028908aa3a715742b4891a85cb0ae4172826d0635454615c827d22a14746474825f1175473e494840d12a93ab60c28eaca39b0b0c1fb852d1e79077615c833b0635075e0ee849103ad1936326845ca397138c28b51c989e20c8227fc6f50d3643420dcc4bd09ba07ac27f81b8a38f0a8414745b58abe16d2893c445224d39ae22284c11cd638da8e2c6f50b3d470e224847ea3833adc7a74f8b9c861c042cf45178a2e47042888f8aa383392c2868516a37f096c7ff51bd8ac61af28ddc4c9032a197c37f811d1c7a144411e4f91833e3e428dcc18b02b106b610481ad048d46de5d3812f1a69272e6ef869b069a10444e58ec29bc70d342088de29e77131c79d4f9189e6078a789c08100613a9678983e0949f3a9471e446b8aa6293a233ce2b08d63e442334ea59d4a08f27b8c55b0af505a60a081691ee146d628e83dea3673a9471b46f38ab61bca8d8c14703611ae626086b9089d46be6468133178146b625982f4a357172c47342eb89ba0baa8d4c2830d99469e8a488ae9dc71bf437d86c50cd21b6410e8ee2a34b144c46f4f098d363c228d1c2b51ded468612f8850a33f144c4754f738aae44e47b989d0a33b092447f519b823a1034358519989b616ca8cbc41f23251c0e2b187029c2713a470951958236464e16183f69f230a947c84fed89da3fb2895c049008e44aa8c8c4bb0b31)))) (q (q (ReplayFast.packedGroup 6 0x1f543e3840d0f890c1e7488666853f0104142c3c506e908c683e81e58eb210443a941db853e3e6209fc0c1211903e60838620812f107c70b405380a6003c29b853903b603e455180c1147603ac04b40f9801e014c07c800f027e014a0edc00f00a607940ed8aa283cb003c0668a9283b74284555413f812e28ec05f8a9281f3009481d8aaa812f00f4226844b130d01de00482751f69014e03b8053018e003c5514053801201dc06280bb147a0c1c56a826914d2014c1858add07220a143318677012e182c7ca8a4a80ef287c007c0c9019615943078ad700fe40ec56d400981f201dc00483370c1d002603b81e5021a03e4004836d0462003c80a813a81e311241e1400f81f200240f2807714da03c436081db063e1834007813f0c060db41548eed1616012408c804d021a00dc0208b15052a3dd47488a4102f238ca078c0f914da03c403b81e5021a00dc004836d065a183458a8adb14ea10ac0228b230e322c2c14a8e91030a2b9a196c0f100ee0794086803701f200241b68b1515b629d4215804501b22c8c0778719041e2c2c14a832d1d2218648288ae70422088455f8e3115990cb622681790302056c55f423181e201dc0f2810d006e03e4004836d089a188c313860b027e40540078a6d0d822c5453a842b008a036459180ef0e32083c58582951d2205e40ad8abf03022b6a09fc0f90012079403b860b063e0db411882cb01363e5409f81db0d8229d20edc0f900120db4543413f81f200241b68a3081e301dc07c800906da0cb453690150c1e079408681db01e204fa1e1c50913f103c603b80f900120db480a860f03ca043411882cb0c16026c0788a27041e08448118a2083b701dc07c800906da0cb453690150c1e07940868231059628d409f809b8bf6182c0ed809a865b0cb407c800906da2c92196c009089227e407c80090552112427b858308fe016c034818901f200241b6823105960f0c343832d16290f0e24e80f900120db411884ab05f6128c25683c3063601fc78d80b88787127407c800906da08c425582fb0552010425184490de21c64776837f063a01fc72d80d714ea185c814807680f3030c18f85ff00f10f0614a8e90866f29b4004836d08fa01da0f2c0f900120db452d400f81f200241b683c100ed002638f807701f229cc80f844b00120aac14082ef20720b2c8218a9b094612b419b8b1114b228bc5728acb15b200dc0998185008e0f0c58c800f052a2c241898a3f03ca074442643c390f21ae443f433781f229cc80f8009055601dc225828105de40e482583fb0596410c54d87ed12c6259c14e833702f20f0c35c8936878711244148a0b105a28541e185f50af235cc4f0847892cf28b40998a5492c710b4817813314591fb63f686b910b91fb607c8a7308960024155904310c91c7e8568008801f03e4539901f00ee412c81785ef026617ec04d800f209101e60978078813b04b43f6400981f229cc80f903100ee112c825871f00122c8458e8a352066032c1778a63050200dc14f8b0f009217d42f7809d0c161b0418f8a8c8fdb036c824471f82f211242268aeb02fe05cc56740098e3e01dc06180f914e6407c81887ed0012298a3f6c0770266298a38fc07701f229cc80f90328d2f11243f6462b813a1c7a23ec0cb16290f06543812d14b50cbe14e832f0d2e0f0219bc449238611f42bc84f7066d183e06480c3144502765909055161d01de07c8a5101f201dc51d8a47152e043c551803708962acc15582810596112454980cd030a183c8e1847d0b06173c55389f7053a287c55a862b151e408c10790ad1522011c2f785fb0c16027400780ee8c5712b429c849d0a4a05441088217038e259c35c89628c1f2a5c549818515460334523810f006e112c155828100960104255849d089a06240c58a91151e2c34023862b154e0db417d807f0062035c077860d0c1e3a4482e8e2504423bb4532462b808e2a4c0668a47006e0edc14e89f70c562ad622681b323723cba54dc44b05563aaa54cc4b921d929fe2628ea094ef0a5c85442318a6e112c2928231050129ce29b852506ed29b622582a721111ae62a386b8815729dc0558385071229ba055cb09072229ca03bc077015603e425184ab14a20c72360c04d01c21b0203bc0f900ee294680f8aaa9457128c255831a80ef03e403b836d155527e62c1847880ef2a8c0608a47015603e425184ab0a6e11242258525154e044418d829f0de20a041bf83a71ff6299450f80d900ee3e1c05649f78a6e112c29282ab1f0127ce21a89f18b4e101a4f6c4a3063927862e581d6938b14ac29b804d00a20ec24c3c04b1e7d1fc60e9902a8fdb142423c462585d241622c2c4490896471a07cca5115c2043c3f8858515a6261c515803d0fda2a6c53f80c901022bfc8508af901f22c042158aed027a40443128e5b0ca20384117821f14d903e63f8858514fe261c5158a9b15fe428456980c915c21fb408789c515fa03b453680d901f203ba4e2c5370a4a3a024c3c58502662a6a3f8cae1030a2b4a3f6cae1089a083c1088abb0382057207cc0d9008a2be4570810f006e112422586090c1a184c7488291209a0a5457b828f06fe03e411090ad15911b06226844b007a3c4a2c2ca9b0b0a0324569458595c2043c09d8ae10d822aec2c2820f15c2188c305810f01e11b06311860b2145) (q (ReplayFast.packedGroup 6 0x1bd40f28f090eb107960f2878280371e0c3a08563098606cc11280410cde1bd46ef801d0036173c22483930eda136c2d684090c060d5c4f08e17058613541fb8e5d0352048a2e7c7830b9e1a2635e87528c071a2440a840d1025173e3c18e9f0ecd0e4e3a084c3008208942a6803d18ee0e4c1db837506f2173c3cb43938f06158c37a8ddf0c060e4c2d686bd881e1d72301c225008219bc3a94393844a13a423d82831bca057c2b684490f06158c37d86950c061a241c9834d0eb11a2620784111041180e3c18563044a1bec34a864b13c21b5c0fd822904b616ac1c9850f0ef61d1c8ae82490e7917fe2b085ad1d86103c3ef8df10fc1130e112854d008219bc37a8ddf0f06130c3c587db1d7e1f9c26d917d1d861f843c887de89871bd46ff8ddf0f06158c261825b04021af2261c74704961cca19bd1c10df908c626d84bb1e0d08961128553098606cc3448257035208942948337048e37c400e801b024908963448773044a08c43e985450d1208943b98231066e1e4441387c5103e1e0c20885ff1f061774421423190821e0a112c3370ee608942a082311ece0cdc3c887830ee6155c02086fb0cd215ec2be83b706f214ec235860284631e0c2a087c50f22155c2d4806100be010403180651c061bec334857b076e0de41a582311e211f160208355078a0de2261c4c30bba0cda3c8c04106ae0fe41bd44c3866e130c3e28df10f211f1601e803f033e092c0e3849f003a006c09187590dbf0d5c1fc83f48987018c03284830eda1d8c11282b507ae1a243c187730b52018402f806300ca136c77b84c3103e1b7c118913889870cdc0208783044a1dcc34484c3076e150c1aa83790aa61f1489c8f831c9e17fa3e2c0410f060cdc11287730d12130c1db835506f21484030801d081203ec31a44c389b6130c2a18557007a3dcc4e88fd708221bbc374867d0bd213ec70182d1103e0f145e046898baa0cda324c4db2345089619b803d00820894516880c844b0cdc1128a2f100d089619b803d008228b42a184450f06155c20083b7078a089437389d0844b20043c185891bbe1a246f8880307860d3474185b10bee08943ec44018a8601041ba83f90802200c4078d73098238f440086fd06aa1b141bc851f082e148440491a907550cde51186490ee61d8c3c187d90a261fcc12487c1066e203c26085431c7a1bec33490bc866f1dcc3248a230fb21e0c28987f304921f0411687630a86278419b85d31f06202a3ccc3790f2f0d5c20346498c921e0c2d48ebf0d8f09542ef46498d8e1dcc3b187830c921e443ef85130fee092431c87c48c930184020806506ae27843cb86490aa60de48a483d48c932784505879706ae1f1c3b187730a861e643ce87d30fd617fc32447998f06155c7968a3f0df614841b786690f321bcc2be87db045a1f0a3cbc7630ee61e0c2ab86c70f8e1fb443487970f9a39c2434c7830aa628fc420c7eb0a2609243fe47cd8f2e1f34796879d0bfe1b843e947cd8dfa3b8c75b878b1e9e1efa3cbc8410f2e1f34418c15322dd1fb62a187090dbe19a437987ed0f22204c1aa8a6c8fdb1b7c1ab89e114da1e723e3c6c70ec61dcc2a187830aae0104410835713c220c470186fb0cd215ec1db83790aa61f1c4bb87e08d8f1b1c3ae479980c2007451a46c794a2018c03287ed0d8e120c2e9877a8d8f1e643c187630ee610343638a510a86155c53988691e121a8c373870d1d3e296c3798a6894e71e0c3b985570ec60d2c1a68a6914da3a7c52dca5b128929b638587091d6e19a42a180411e9e15ec1db83790aa615443e94a698f063d4c3fa85130fb51fb652887830ec61dcc20686c70fda093442147ed8f3229443c187630ee6150c2ab80410fda14a429d820306f20edc2bd86ef1d6e3d3c2e987d28fdb06a41eb87ec94b7174c420479994a21e0c3b18773081a1b1c3cc8ebf0e651e6652d87988d8f130c26d83270d8e44e252dc255108529463b18783081a3c7c08d877307ae294452cc7470a261d02528c597144606a41238529080e2882523c5151d1928fe2ab80410a823cb437d86f50cd21a6c2bd86f3076e0de41a5835706aa21a44094a3d864e3f9251ac28d1df928c6206913894471e0c2d4803d0082288c63b85de865b102470b832c945f00f40208a2d87fe2f72513c44105ed2886030804100ca2882511c061007a01040328551080a0dd41bd82f706aa3e6a510c3751f920dea4f0c357008215444f04a0b80c2010403283751be60f5243fc03d0082101426882b905f91e0e3c185c90ee6173443f83550ea61d741dc85c30b961dec3b68541228638fa43fc04110fe17342e488790eba0de429f85510ec61dec2608e3d0df619a45058753142b0ee42ad89d09417018400e84211dc921fe2e485cd00c2019443f49f98a8613647ea487980c20104032852110f127de1dc855b0afd27861fe837a930f14841bc496798922e240988ce292c73bfc770487fa1020f5243cc52d0ae60f541bc4829898e3b5a411c53b06f52066290852d06f5201629d83788fdb007400d8125048d1c7e625910319c91b0626981c68d0f018402f806300ca41f233bc11318dd189e2b98f848c43130426487948c1f15047f946038fbe1f1411688248bff1fac3e9822d1089159604c8b9288fb20642088822878720042088802866f20142068802865b) (ReplayFast.packedGroup 6 0xcb42a3803300ca0f3c3de87a30f6a172c3d9848321c638dc8a287b0879f00f412881ef00363b1402f832d0a8e3b1c12c85cb05d61f9a11bd1b3046d0e4e1c9803d00be0cb42a384c10066006c2a781fb04a206642e487bd1d8e12321c9c1ef006617243ff432d83de1fe401e8251065a017c1c987e307873e2c760439380361ce2196c62100bd07be124803c825312cc17c403d806600f4343406185720b3201ec5cd007a15ac43c403d9e821024891908100be172439e85490b0e00f43b687410ea61d648e981fd069a456202fc1ef0ef500fe7738976807b176419683930496172c019806100be00f401f806300ca211c3f7879f0e5e04a4888822d02a61594408439387260cb401983c303de006c41d87af0ff2444476088071c861c0479d43c38b961fba1c9c03300360e4c2e587bc87270cb40f780330b9621243ff84c11d8e1b42196c0330b961f52192c133025a2da214fc54b1e8d066600d8199032a1e220f7c5d50ba2169c2d18a2083db31845cd81331a4d00ce0198255065a00cc1c981ed03de0a7c019832d03d617444a6429f80660c94196829f0ba21f4214fc32d00660a7c1c9c5d10f350a7e019832d0726054c019803f0ba200f45c88c51049a0a7c0998d0c8727174441c432d8066093452c432584a600ca166c4d305f100ce019877a842708445d341ef806607bc2e982130fa60b342e9803303da1cac35d825f0fd50b360a9883a853f07b438e91350e4d084e0f681ef0322138c01982490fd63f643fe41ef8066174c3ce81ef0bb221120f7c033007a00fc0f786bf0ff907be2ab81ed00663e340ff82510fa507b600d80330f7207b42e987b283db006c01987b909b616240f682550f1107b600d89e10f561ebc25c844500c2017c0318065049a1e9438a8195093221fc3d3404184ba0cb2019c033042613dc2cb85a90bbe07b410981ef22fa006c020866f072507be25d8e4683db00cc02081ed126a19bc0f787070bd238dc41541ef806620542b082130d7a3a320f6c03300361eb410985411c7e1bd46ef8e770fc10736723917c806700f402081ef06ea289c02081ef06ea0edc01981cd0f221f140f683cf042620347b9880683df07343c887c50066084c26d83ff100620041e185611d1d0736019854d039a0ffc1b7880d0802201a0e6cdf10a9a14fc109804106ea0a7c1db81cd1c7d07b601e804117ba0f0a0e6c2130df61bd43348ddf039a155c4e8847d2271073610984db103a3b0c41240338066394c109403384261bd46ef80330a7e14342a487c50f2239340f6825d03de1fd412487c2806700cc37a8ddf039a1f143c881ed1cee1f6c0f7c2131cee136c2ff41ed8426136c00d87a923461eaa0e6c6f51bbe1bf433e8eb7042612ec26d85890036154c2a687a10f961f44778900f09fa13ec16681cd224d00ce2128517098637c437d86690dfa19f410984bb09b6006c01987ab104a1c44272855706fe13f427d857b0afa07b40f78325022e17d2261c51709861bd46ef86fb0cd2006c73b87af217a1ed2261c21309b6468c26185270a421bf436287db078a147c20b83ab05061b343f244c38dea377c10984db00361f1426144e58dea377c10984db0036139228bc6f51bbe084c26d801b0082153433784c38f22130c272c7ab102639dc2ff44c38dea377c10984db0036468c1c9c7a91cee1f6a167c5610725084e00d82cf0f66084c26387e71c8e39da167c4c309ca006c16787a10f1220c43d742cf89ca0b3c3ca8e370dea377c73b878a859f130c16787cb1bda1bd46ef8e770fc50b3e0c884e304261624030805f00c6019471b8e6b0dfa3adc28b8099059e114c38b45179c6e1bd46ef8e770dfa18dc1098191098e06ec0a987be8987006c12484c309ca084c12484c709c6173c3ca87f90322145a2e7c2490b9e151c32b8e370dea377c73b87d689cb06cc2e786890c06138c2728213098e3c142ab85610ac61f6c3f480410cdd1a262a385490f95180e272821300361e842a484cf098e00f401f86bf0f4a071c0ff818f0919139600d84e504ba1ce2272c01b007a00fc27286bf0f49139612f84e50fad084e00d803d007e084c301868922221e9c3e0878f0e8e09743994747900e130400d87a7007a00fc36887338d7e1fca272c03d007e1afa23dc4e508f51a2630180410f9e20dc26087330d12155c2b0894d0cde206a399c01b0f66097c3f346898a92006c3d984e31e09180e10985cf8036092412882250c421e24762832d8332472a109c01b04260cb43d988370a8e195c12487fa8a2f097428b432d8036092419684c38f5e1e943d185470e050cb601e804118ee201c53f87f28427132400d85cf0ac6084c3d987cf04be138c2a48f048427176400d84c30c060cb46f681fd045a1bec37a86471bbe084c73b81530f5d180e01e804118ee20322e7c7e722221d32196c4c90b52006c3d087d10f82138c2e7832d20e5173e1ff8cd6898715042a487d08727103c2d6422584a209243c6401d843e2d6200dc763003638dc00e877a83cb151c701401d8ba2089200dc01b03ca089437a8ddf0e821e0c2b1801d081216b426d85d90ed9007611286f51bbe010433787410b9e1e0c030801d01fa1a243c18563044a1bd46ef86b30b5a087c26d876d08da33520f2c5db0449006e11280410cde15343a0801b1d6a1e441a587830ac6))) (q (ReplayFast.packedGroup 6 0x16442c784250ffe043404e842908561fec589840706da0b2c57d8717150a04b406d831f0c221824583861304ee1f54538839f10da10344394277881e102c43b409d90021ffa006c10d063e0274306800d0ce209da400cb1b0196164c2ca8801024e2a2a400c10d025a420c18f47ff94c210ac52b47fd82320f523fdc42b162d1fe62c8859308451fde24e84ab05f11fd6558842715511fce3f98d8f030235aa3f9c183030a35920bfc17f0fe605f46bf47f39b2205fe0bf81851af10e8e1d18526886710cc17387948c37041410f801f0c3608ba35ec20b0d791fbe431809911411f463e888d0876315d41d847ed81323d8a352c1d10d491fae5fa8bff036a2cda3f4c2730eb11f9e206886c8fcb09f401847e382ca1a22153c2a706911f86426825910a107be29c81ee8fbf37fc6ef820104b646f210ac55304291f6e0888115022e3102257c4a5095e0c6a3eccb83036a344a046c087011a079a3ebd09b1fa101e614082cb00f11f5606c90288fa7161c79847d191ce08b44a647cf985e33740998b6c8f9b352c63c812d19f11e763ce88908f9705340b947c7821e044c60e47c5a1ce24023e1c86f082221d23e0c131025e310a3dfc21f1bf11ef62e484228f63216c8af88f48f3f1e7c3d889388f730ae43dac4ed06351ece027818900e5139608984e488631a0c73485eb08611ec68948920875f15bc1d7479f8f3e24b4205891e8f3f103c20689108f3b1e743cf47af8f5e27f44f5825913551ebe3d7898d04be27523d7c25d04b6260a3d4c7a911b11eb645587ab84b622fa3d4c25d04b223b23d3c1cf1151166e08e859a8f4b401c0f142298ac608a2109c21317291e8e69a8d110422310a106c02d005e08323d0cc7b0422369a3cfc96904b225723cec25d04b6256223ac6591cd2047485983df092e11d23cdc4890a1e0f723cbc5490e0510c615a84bd064e10c41f046c384ea0022342cf2b237d0e0e2ad86c30cd23d3422b83830af515fe270911c85ab08b42ae857e826b10a409a42798d0a0b520dcc1910371006600c82788f2b01bc78e47918316085a3c7c4bd064e44f23c6cf090de90dde4b283768f17067c80c47878aae10342d64431886204bc87b46b3881a14342d885b30d463d6a352c17d0d4916d61618df3083642846f3450d881a1c342d8840d0e1a46642da850d1ea916d638686ff081a3d62286c5b50a1a174c386840d0b621acc2b087868b6b174c206870d0b6a1acc4f7450d8ba6143211fc201023a08fa286c40d0e1a3d8437f850c8f13147411c450d8b6216cc359850d090a38f44fa47878b5e277a2dac4df0b691e0e15a8ff51c05179602385e50cdd1abe21786af09f51dee0f590c88ee7162c8b641cd897607323b1c4c70ec51db604081228ecf152461e4763806a00ec7b144758a3a08f200dc01b08e91d8600d908a8ebb006c722468b80361a2a3acc01b21391d4e00d90968e9b006c7fb474780363e221b0c01b06c11d0600d8eda8e7b006c41f473980363b62399c01b1bb91bae00d86ea8e5f006c739472b8036399a15dc01b05750d6600d83588e4f006c72d436580360d9238ec01b1c1d00c600d803080e7006c03947178b2a164c093471582fa06146bd47118212153a387c53712c20022373c97709d61b9a376c4c10a8638dc77185988da31644892453383d23e7a293c5370a5a14cc293914681eb042407a43c180920f0200ac2270029026e061809a81f3037407c46bf809229da35ec53b17f10bae2a082ea8d7715248ae45ff896217fa355c5951d3504fe021813e82f7152471f416982f605a2344c5411fcd1a1e0c490868cdf05ec8474627883a189a1afc35f22a1197e20f8cce8caf154c78a44c386aa130a28dc58d0a3518862c38fac8c07162c7a145ff894239022f3c5751fd9173e2a986ec8acb150c7eb44eb8a8a13aa2a7c03b20ed145e0cf915a89cb061480443c181960f02227c04b00a20c643c384e50846014402582c30636139c26b90ab0a7e015c01087610eae1cec3b7856122fa1c2c75b867d1f9a1d3c17a82fb04ea113c3bf85170a223e343a4824f1c11145e161804b00a214fc18d84d709ce1dbc8be870b0cfa3f343a782f504ea3adc8498764889f12ec3b28547089d13963c3804b00a20c642048df30a9e1d3c3ad851709ca1dfc70085648a2f1d6c3a785570aca145c3bf45659c9e3a7c2d6876b09ae159228bc517049a1d222b2c57521f9153e1aa84c305720144025831b09da14fc17a8275196e1e1c18c84090eca1dbc3b587771d963bc22a5d1391d923bc229fc49b093e0c6a28bc5130e8913962e887768987014402683c90ade0ec224cc33b1cda0c648228fa4891b03847f18ee8862b0c5418884b4802b073c0be8014842f154c10b4481873a3ca222dc0370192116a168c2d120cd11f601a80bb0bcd11ae1aa856f1d7110062ca82031ff90f3e035806909010e4e04382c4865b074c0e88d82846f300c5fd81cf181508961938e6108161a6c355870e83df006c29a8ea91d0d06660fe822d053d019626981a5013e071a031c93911c2096c47a405f8cbe390c351870107c612242cf403d8352078a019c0c10161007e10f9050803700f400d81fb08d5006e01e805f065a151c0f780330036007c3ff87a5044a0bac2e587fa803f00f4128805f065a066411b80630036007c0b7839300be) (q (ReplayFast.packedGroup 6 0x7141998f5104a2092c00680810c520b2c16f83fb1f3a04ac70680e1108a041400784a30a56414c42085bd0e3202f2007c59101d216dc25a400d80f210f427b85c904a20bf41b680611ea207140df82c905960b7c3058449094614ac0049053108221142de800f0e32026c086800d0a9e2a02305c59109e212d2164c079087a17242d3806103d20d9c20380a50592107c1fb40bd80a6409c0048e910a9e026c3298aef157a2b8c537821120b5018603c843d00c2172427b85a712ba02f2241c32518550dde5b5813318590b36096812f168e2d245a18b41030a153a05ecfb306da1194182830f059a15c405e42fd80e23eba06cc41f080d01861288060813700245298a4d0226153a030c09b09e216f4295807909ee026c06c85c906da10f47d885a71c2e092c0f484d306ce16441db8061055a0b641ea8fbf037a12d403680590206046403281a11c52049c2de85550a5e17242c880eb011621d4141882701ba0bf446789f911a50bf63d082fd01de33dc675821118750bf63f0885281df04b40978b5281bb2fc46998ca913aa445c674406180f203641b6806081b301e427b843d06ce169c04d84070b92182c12584f1058632941fb918521be0a3a00fcc4f1c4e04146a18ca9008a0364748860d0c3203bc00f87a2813701e42d3836d06ce0dbc21e85910b72026c03882ad04a2052443b82cd017b448c203409b84a201e421e85a7083e101c15c836d09a60be418585bb1e960c1419182cb0b7210241b3836f0b2213dc1db85c904963ec41ea8c9300da040c08c873d029212d43c588270972209406e842f0d5e02f404d85e50d5a123c26e84d9025a39a41f089a0858329ec50f8a45143604b450e40798b9a0bf403c84f714461484296857110320ddc80d86f10582461415c907e85fb01e4278859109ee1c3c2e481e9144e0ae42698fbf194a0bf425a83d504fa06940d0806d00b2120c0188feb21c61bc40458cc6945b2d840998c24944f13dc2e4853300f2288c290852d0ae220641bb86f104de4612511c0791e81282e2788fc3230901e62e480790e1e13c42c88a0b0572288626981bf0969282e0f489ef814a07140414369810606fc70d80a480f3172420f85b909e2164427b89ef0572134c4c182fd055a0da41b8827d07aa1c3c42380591ca214f425a8127034a1d644b78d5f10c6213c428822d00f127be20f824b024e0edc20485c313d617244f7432d865a08da4f7c4f712ba25ba4f5c9ef13d527d638c8a2a93df2154193885a93d7216442d885517be21924f0c133177126366aa898d19f9201e6af8d09025a323a082c807020901e65d68cf700f231ca4eacd4d105632a24e1c59121e125be4b789c1989e2e3c0988ce8837b06f478b49bf9f420bda4dec131170d26ae7d984f3228126360968c849307134c17d496f96ea323a4b4c133167125960a3815c92bb211c870487f90fe11924acc9c1138626f430789be90ff0e647d947a18f4235ba43cc20b006121de24f90fa90eb00c41ac82728d9f0434367486f8b061ffa367c11318e50c7e3678e2f063d21b60879048901f12ec25f896e8ce312ec7f2817a806b00dc01d8035168d05260ad8149101d182e2208532818f031c305413b809219c204dc13b01361792434c1850302314a082c105183a0424620484980920114661409b8136188a423c2b10906427c0368268908b13dc23c880a908705e40ba817e901720346c8880d1015210627b9040903b011c0228c9c818f0324063460b818e03340628b868137182c04d8f9516c919e601b8039006a2cf207cc4f708f2207440f8c7b187631cc07c8c2685470c6415182c08bcb19e46354269854637820a0c2b9063503766748d2317e2353468c8ca91a9e354c06e807b03aa0504113803904d2179205ec0c9017a301a387c5250e1d20fe45988cb126e06dc44c483b9072368c65c82211b0120e641c8cb3043a32b241cc21f044e35ea41bc21f044e35f2415c21f044e346a413c941127e347c49d40f9843e03e2412c8b3126e238488d8930904714a44114821894246b2393c0eb0e4d207e36786230c163e5418f8c9a9013011440442c189e20c7418c82c1051d207606480cb1b39200e064880290373ecc2798ee0902b087464e48138faa200a403c10d100d20460c081851a1d1f5606687d4901b06040c2880d1ad9202e406880a901f113429e480d9c6205fa405c1831acd1fd60c182110fe911f623e86011f1d03960ed826d01c92026023804317ad19de3ed8676820b043c0868105193d20061878464818f031c06180cb173d031e5be80c71a5502ee4008be901762df2403c113020e3082401cf771b2e3002400c0c3017a2cc23ffc2b107a91fee25d85411cad1fa6025831106261fa23e3c1090f8d1fd60878fbb04651f5605f8bec8d9f043409d46798192309c62c8c7f1906041c0c0854e8ce3010c5ed4613817e03145954611889a14e40ac8216854f03441534609839e074c5e5439f874e040206dc4cd22e502761cf809d15622a9455687f50b2610942c78a4901b6299c1b68a9d0532101c16585910d9e186433c879f0b22163c1e485df09ee0cc40668a94873f02742128593156216441cf40db813a2ac42c984250b22036c1cfc37f0f3d036e04e8ab1154a2ab43fa8593084a163c1b68a9d080e0b2c2c8866315420e7c3cf409d8b26) (ReplayFast.packedGroup 6 0x323c065881e8ef7218c43388530a26214218fc80710260c7a33bc77b0792420427b84790aea0d5419183b708ca200c33b87ab10c51dee1e484f70ef620fe84085de8ef70c8c3bd83b710c61eac2e1887f10ca347c42f47ab90b6219c40985571bea3a323bdc35509ee168c12681270cef0dec80d800e8b6b043433b425984b21eaa25fc5b51bdd077e25f877a811302240ef408181ce0202413c9f50fcd209620c90d48fab03243ea47d783161f5a40dc4bd21e520662a18f7888ef136423b460d94ba1834556481390b2219c206885a9023343c0da8b7e90071f2c093476181061d82400c04900863042065c0c901963662303c273074902c60e980bf0162181c0fa47e7895627b23e5c5951e891f0e5c081b51a211e8e10f821d195d1e2e0e88b96829b053482290470962078a3b0ca211c111c7e27a912f21551a4634884508e23204468681831a49077e0ef8e228c272784640431f8c263584648831f1a151ab612a906a88ab112c22484ab0946460a0b4c275001213dc007880720d6033c7e0906108f206cc3d9845502d11a4e83f86d520d5186e24d84a103c5184e30980cb0192366a309cd31019a355a0b4c16914ba18360968a8882d329243e68d3f1a42345c108821d02d109de306888104ee21ca306c7c304ee1f9a2f2c24b1e1e091a2c0c10d18e111962d185810bbd10ce45587ab11510e963ac8257035a21e2068c0d11dd10e4e203837786ae0fda1b3c5e51abd05fe0998b92817705fc05d432d86ee04bc0968b42864b0c9461987a319c10c9619287a3025e2d2a192c9bd188d026e04d8d2a859b082401840818102090c09142a99032351a151c325187d08de3498f7e82ff0324309414d80963f0403f860c8273200c40941298422186a07ccd9901f202fc60940f98f16366206ec05d00b20f52030d023038d003e007871e803f2a0c52a4015865a08dc3568d92801b13dc27885c90b9a07a417e8015055a0d2415c801f1c2e003409390bb1cc63ecc122918102e60e4c78d80b90641003600f85c90b9a07a417e85c309e200342de852f00c221d412b821702b2009c0a389ab0171018627b85cd002a0ab42e481e9003e3ecc7d884f107aa046408182fd0b8600341db881b058a05d44138e09097203e407780dc803f17242e68015055a13dc0f483490572170c278800d0b22107c2dc83050616007c85d812703d20ab41ea8119020613dc1a482cb05fa090c12282491c9240140ba8fb102fe018421984b50012014c048c54f161d018627b8fb107aa05fc08c83b70e1e12d47d084b7104e03e441f8d5f02721c4200fc4f70b9a172442385c90b9a005415683d502320c2c18285b9020613dc0f4834905960bf42e184f1001a16441db8465104e12e407c801f207a0dbc1b3836d05823b84030817501ba209409c82cc803f1c3c422896e802b13c427b8015003e0244731812905723ecc8c140918b9a172417e81e909e2402c1618ee9062e329479e857123020e9404890de825317342e482fd03d2170c09390bb080e1c3c7d9887702e602460d48f1a803f003400a84f7003d01e61ab9192803f17342e482fd03d2170c2788fb30b7a0a8c297852d12ba464c12b8217003e0ae418b8159005e460200fc4f10b7a14ac29685211f66101c43b837b13561bc42598316802b107c00f81270b9a17240f4800d212216e42c884f7048600d44238014806b00d41b7836706da1fdc29e40358e1e26fa00ac00d083e007c85d85cd0b92049c0f4909120da091411a84090b8613c42c885a9076e13dc352870f09aa12d418a880103ce05dc08289eb002a2eca00fc5cd0b9213dc42382a90232016403785b9083e17342e482fd03d2170c278800d0b2200d4189871900f20dbc1b3836d080e14f4030801f1e1e3ef200fc5cd0b920bf42788129003e3be4871401fa302419400f4079861e1c6418983b70ec202447878e0903ce01e2048c2f705f63edc7d0826d20ea4034048814d1fd600c201ac2a90232107c2e685c905fa170c278800d076e11943e5836d00691f2e3b082b9063641ac17d84b7100e03e23b0c40912d10aa679485c90b9a0f541548f0103d20bf43b0886f001a00d207cc86310b6215c3078864806b16e420f84090b9a17242e184f10b220edc4d0836f06ce101c15c831b20d61fdc29e80610f96007e0bf80c7006a007c07780f8934313c44b482b9221a0bda4b4c80713d52576278887480f300a4013807890ef13c42c882a3011602e424f8029194a460450548758b7a14ac2c88e85223e128404548459e1e3ea2420cd55190a04cc5dd4819975e04cc63a40158906357c516883704c2199430b801520a2317a1b1c3631cc51f967c982168f1733246d78d8918260b2608482c88253079c8068128857f0afc04847119b92334c6dc87111ba1179664781331785120e3c58d2e81df03bc3f28c3a864b120c192812f16810b3616685e50fcb04cc5bc47e1911e07ac45447a3825a04cc5b847a192d22f4a3c5cba3026631a239ec49d09560bd2393c2bb0fca21d2357c1af00611ab60ea8d748d4b0fa4203460d8a7214dc393460b83420d92199c55b0aba15644ec42c984421a9209dc045027504ae02480451945026e5cf813318c901e60b78f9680c308540a4400f96ea30dc0978b4e801b01e421e85c905fa07a427b836f06ce01841b681c1037e))))) (q (q (q (ReplayFast.packedGroup 6 0x313a4b3ca851a5921fe5d28c6b026634ca268c407147d100e20184d121b91fc60d18f0e8f5f2dbc618813319bd06d6541896681df03bc4e040958c6a02540da87f117a918d6594807b16a9084631a821117e632ac1648d628c6b308c5e782c918b908ee3d7893510fe1bd46ef823b1ec227f20b8c46102e103e607c8a1d0c6920de6978bef0162352a3d1c8370f4632d22c0ca950226160254acd3f021e312a304c60917cd04a663e8da91b7635c40948cc0943b367c50e842d1996362c1648db29003200467a4a918c1a4262281c50305b52a3e6108c5b044e31b243fc9351ece21fa545c1e1139e41aa01cc07706f2148c04140379422101a000c037007200046288c550fe22f22544c5951fa52a1e0e98eb0950b319c0998ba0950334140968c8c94ff2a045bd4693837e071425a416d85ee432c349816c900332645f28cf1059233ba019c98d100228740e98033085a261e644812d1a0100ce6258d5b006600dc8674003843e000a434cc81025a33ea31acbef1a42329c69f82c91a5d188e6518d45188a34e40948d14853729fc14d8dd48bf70d544c3863485a32d940998c26854b0a9423083ce82ff2fc40e98bb4827b0604434818502fd001e09e86230bf629fc8048043000e303c5fb82d116752a0e5418b4d025e30d2541c133025a2dca540ca81167e04bc6144a81826604b45b34a7f853a29fa3edcb33179a04cc5f545b58b6a1f6c540410b822a042a540cd3d021e044c6244a7f8532371a53dc15517e90a6e14d8dc4902b205464f4a7784ae0e9435741578316055a539c04900863022538cd3d18de04cc5d445f5853a17d21c3c2dd06e90e061c08386898b054c26281ba88eb11d438346e99b960e2c66442d587720b5235bcc891ab604cc5df460f8de6183c37484890d6d1ee62e5894c83d707ac3dc4a6f869a102c3014a6d8a8a0b52522ca451d811e362ab854104611c6e38d834d0f1912561a681ff023a1252524c4e30dc91c6e5248e8e88631c2c38384310e19125624a871a8d2312e434843e5869a0f92534cd3f21d631c2533cc711a7e04cc5d54a619cd243424eeca09045a277a238c56108e113fe27f8f3a868b150471f42fb868a133417d496d9ede3d9c7af896c88e71a6c6ff86e288e3155c2b189dc850f13b4143847121fd05ae0b58473218d29762a0857a8f1315042ad81ff0f123cca52dc1c704ad278e38385e91ecd0e2612d856304020e223c4c6f50d361bec2c3834d21d10e263ef90b123890e161c48385198908ee6ff869b13c604743c4823a8d1f04741ef848907c114767bd868f03bd0e0e872821907050f7e71e86f50d3604741f083df092e14745274a598d1e13ea4f1c99d1d82278a2c6c5690c4112562c6849494af0d348b047d39c6e463c71e478b8a921f4a01ec4f300790cb6196878a8c27184c6a84a558a823fbc7b34a518b4e003a524c4850b3d291672187011ca528ce5578a5f026628ca3e7ccb720691f063e787c1170204b45a2478b98822dfc0988cda8c131824099878a947f41fc0074a359c2e18a4052808506ed28be021847c859302fc16441d583a607546bb40b39c6a02ca507c5471bc527be507811d13f90bce17989ef01510bce1798760945b091c12b47f78aa6451a152c2a520c61eca3a6c00904ea1fda1fac74d07e91b0e2698f490d860be2513c19f20251c560c081850e2a401c6b4407b80f61fc2253c49f094e142a511c1cf02fa17c204ec2e9013a3ef2510c4a10952142a305c5930586182c4f040f5843e03d2085c10b14410b6e06982db20b1288608b8c9e943b287460a42db9e1e0b6a50fc4f70bbd2876609842d17dd286e2e8877a857b134415e4a17909a468443349f993f22542505c0d30c5127ee0358fc693f3239c12d88fa93eb2ea45af8221173127b60d4837c908b132442249eb896a020c8d846998d3223fa4ecc9d912a50f9626d8dfd07c927a62c98e8a90ff21fc4fd495d8a0625724f0c4cf1ce927668cf88fe93ab19b410b406580ca1c9a1a3c34701a926fe203836d18ed26f65168ca6813f027c39347a18f422fba43fc87f142d25864b08c4d171a04c467349a18a2623824b7c96f0f171e2c0e781d3165d1e2e3c58b3492df1824098896f039e074c5f0496f97c6074467646098c1231740e88bce92c3258461c812f16a12586099812d16ed1abe07581ad0d5e091a229c70b1d6e258422949699f9637ac7b0495d8a0e12d2064c4c9019122ae15882ad0a1503260ca8a4e818b0a5414c8dc28187030c69780c51715030e06480c31745226e0048293161d2206251849d089a46e4285446f88de3d4a43fc51313d121e60118021024a0b0438948778096014418c487584160904345486f91f6097445c47c38f86349a3cdc59f0f361672423c4e721b20c5a422c4c11135207e013914c9007103449347b98976425472947ab89b613644a547879a86348c10e8d4c8ed3096412f88aa8cef0a343dc458f82662e72065c3c9019613dc2d3883e88cb35640968cfe863f0ae48c241698f0a44ac3b440cb81960f2422484f708f22c92065cdf32102032c1588677079213dc1db85df08ca163c2d2825504a60934093835507960dec18f800f02d211e4276828d0f72442a18fc86310b2216c433884f09b6155c3c385451fb9032e8408677079213dc2ef824d024e201c18f839d1abe) (ReplayFast.packedGroup 6 0x1c21691ae81ab35646438133177902b65f8817f145e2e3a009c0d50b6a031c85d815d0cf243bc38e82a51eba05e440480130fb629c40b8829d1f7217cc21685fd1a6e34945bf881120dd004e40485b5018e19e40b8810b0342315c4b3858f1f7217cc779842d0c0a004c0568be8834346242cf86fb0cd2182445d88b3115e25fc379410b8cf22ec40f6821102161f0c44641718552026c41c91891152256444781b711c5056e4a68927129e3d9c4998237123104c617382d9151103e6061800300020914126824b0b2a177c2dc85bb01f204c40ad8375062a0c4c26a827f213e0d9a0adc243048a165401a84d5062904c6420848314ce06140008bb30bbe09143d081e703a603142da80430d6e0a7423e8b8b085a22ca07cc48300022ecc2ef824506161e840f381d3018a0dd40008e6306022a241718366818b0cc445c40c38006000412680ae800700041218245049a16540988e6309ce172c21190990d4a2ecc2418a67018616040c2815b1082000c1ba8f2501f2076c07084a71ed60c6a001c37f01da0e5c1cc89bd06e2184c062800282b70c044ae413180020fa41f783670a02141454441299a6a088468e40db804e008401281a50d1502be20f85de802309d4004839b03d10006000841f002101860b78014802300042c982c300220fa406d80610bbe02bc15e85a5025213b423c836682532ecc4208a67090604a42249015207d04a625a818f00c61f4427c8327052902be000801107d2036c03085df04aa0c2c18480af202a1a5c55940af8bbe168c2d282c30b2644cc04784b501d200ac0d881e106ce117c23c4061815e036c000801107d20184284836680c3000400880db099e139c853823b025212b4030412983660fa42418a67030a031c2738841099e352486f82c30836164c899808f13d206f40708679025201ac0f48f228253041427b81f90c7e18b405c85ff06d2076c37c8299025103e679182ab06e9036e000801107da0fa420d80db212207a473c825681b7000400886c7015e00e427382c30b261a4a01cc3e9001209d406d8629141641fc0358ff11455004601c801114a2177a008c03900020044057c5d304ad0046273832d05820b0c20d8593037a42fc4f481a503420044052c50901dd004633c81b309ce13dc1518185018e0c9485381f90c7e18f432286310c0219ec0088313017207a40da829d0d7e0cd43d7842d02622e12008c7c1030a3a9c0b88a7f12de08740b3866f002202bc5e38b2d02662f2201cc00100720b0c12b85a70ca900e636380010836164c27b84e701f20cf41a0830b06860c1482c80a523aa06cc2678027004a14dc0048e9d0162407c01c803b05fa0f5482f82af02b6040c029880b11360e1a07cc5d304ae139c00082c30836164c26790a7037e1a4c07c844b210a3a9c2d090468477133c27489cf04763af21cdc39b1f410e1e0fc86f90c7e18b40248043001629cc53d8bd086d30114021800b178a2f540aa8bd881f311242c982c31ed9005600a80f91165027e04f8406838b071447e433181960032188c7ef121504c60988c44861f2244452888f0a2622820e2c11d125106363878386827301dc7de4005959a29d452082c915cd000600084230b96170c002800d014302844a640b194962a4c0968a7c81432464198894e800b000421185bb0b96170c3fc812704ae0014050831106160b0426884d30d86022c4fd80ee8143000421185c304ae00140d985bb0b961fe409380a108920cb400782a30f8206d42038185057202c40de8bc70cf2042c192830506723bfa085c29d085a1d7c27240a1824e00ce23c80ee800b00043fc800500ee3f02002c0010846170c12b85bb000a01dc7fc80a0800b000421185c30b76095c2da81c5038206fc0d987f9024e00142248e1d0d2627cc18783011dde1f343f980b100661ec45f240058846172c23c84230b86095c28b81c10b760014034818d014211340bb40a1838a1fe41b440059086095c0ba81bf0ff2028418283010d2600240298b0f164229e456f8a431c220012050c127027202842038fbd164229e45218a8d15d62bd408587be86f70d640188ffb0a5203aa198c8d111f61e24493423b944e401a000c127000208ec5284295921e23bc7ec88da84df23bc28988da8477000411d82550aa20d5435685c30ba610246c3837b0732032c80d894d113e23444a888fb0e3e21bc4b4423b8b4e00020a6c94d11ce254428988fa80030004093800f024e000412b81b3107e101c16584f7137e0cf4063832d036a0a8c1928185053a07e432183308003420400040a1824e03e43d888008003095c0e081b3024e177c27b823b07320e741e583c70142053406780d302761fcc0828eef131a000441b9025052a21a20a6c3c707961f3c273807308de053428487b31516411c4138ea7095e0ae48ea414d838228440c6907f014a3b7c01381768143139c4f982df05d22844050831b0f66053211dc5df09ce095c0df83551382148c0358069019e034c0508edf214e08ec1d3837504de3a9a11dc40907620a340ba823a87630ec489d823a8a47177c27380771e42148c84c91d4847703e411d49c18bbe139c12b81c506aa27cc16f80a100ee3fec29187608e831d04123458f98c6163c69442d185a232a2304c1d3039e182230dc61b22250446088810d022a3232088cd5d0222)) (q (ReplayFast.packedGroup 6 0x35c2dc84b10aa60114071839f01f601bc04a40bb929a0ee448c404581760004124800304a6001c0488c9301ae0cb42dc82a30f8212c42a9820f01ea07240d381ab03c2013c022833106b20de429e83a504da09ec04aceff006501161968185012a011207ac7c101de1f84095814b018503be473916b11f5035e2e58006812312a425080010aa6003c2dc89c2811f06140fb8985045d01b605280138ed209644804007800209240098c93095212841298003041e177c27b87c1065a0a8c0c28007011229fc0e7806d03ee18fc328904f0f8e16d403dc39d012101b618580c6800f000412480131926094c151832d030a1f042ef84f7096202ec00381c9034e06ac0f081f7009e18fc03d806d07ce0d84211407b8d0e03ba036c20f0546194402280bb065a06141248553042a1fdc83c867900c60e9c0da85b50d7e08cc3d783bf00f61fac1c34045865a06140828e19043e2d5c31a812f0266306a003c0010492004c649825305460cb43e085df09ee12cc2588003081201b42118407068e0cf400383550bfe14bc1d3804480db00041248013192612c4001806d011e14bc1d482172362009408040958ca619040fb408f9bde1fda036c01307ce00041248c9304a60a8c19687c10bbe13dc25880030812011429782171bde0f9c000855300da3a541bc87d701dd01b60a382fd02b101160c2824904a60854056879d014a087c04a4013801e12a425884a1000209241298003011e207c09181b101ae081c07081c90bbe13dc533821700260c2c8dc8a208027120c0c28bb3017607dc31f861701ea26f2001c251000300041268045001209d425184ad0a72000c000859500da042c2e5824721861b4c39e81390662004a085c06d008a128c2568539093a112400185df145a4244369806b221101b61258000808b01141268000808b01b40008157035a000c085824b0c4a16a42ca8fc1046a16ec2e58e4901b20bbc16f82f300d205bc4fd880b00260114198815b022205c43c381711a9e35345f8813f0cce09820b8c42d1501056e2328c8682af00042ca85df02ae426400080030216055c16f82e90bbe16547e087f100ce056c085800302ae0ba40368001035a0b7c2ef85951f821fc40338057035e3a9c1348e9506f60a24211415b81fe0e9c753415780da000c000824b014e06bc5168529000601b405480a70216101c09ec02900d60f9c14083791bde07a2085c06d000600042ca8fc1021606b42e585bb1c9204f40ad815700d2019c0b780ff215e0f3c40341578002000c036810b0b76055c09e415b8b2a3f04724824b05b606b40ab806902de29a43e883310029055e2ca824b1e1e179416e8822827b000400185951f82042c2dd8e4904960b6c2e5806d035a02a40538a6900d2019c012816f01f600543e880cb03d1042e000824b00da000c2ca8fc10bbe140c227810b099a3a5c2738a1121320ae43b082ab0e6601a4211867708fd042e22781ad13da02a4053806900ce009404283f502de03ec211801502070e64753406d8002093400180010b2a3f0403685df0b76092c8488e4900d2019c38281032102165486182451f7a42447e08e490da607a400a410382de107c862406d8002000c2ca8245049642648614045808a24ca001c06d0a72000c00084ad048d030e061821f043a2d6c64a812f1939030e0618221172e34740978cec80db01b4000824d0bbe16ec00181ad0496003c19682a30f821f44198812b03523d9476a81030a5214ec0858378825704ac53f821d0f4d04ae77d80ee8217003c17684d482071bac0f7840680db172c03640f991d20ee446e40d59d12108a061cca116ba04bc64b40ad815a15742b18954815b23a42ab88ec814b22a447688eb1492223a04dd1b719e501b6001800f000206b4126859500da37bc2038c77196e13341aa835f06e621d435783a90a7901b6001806d01171414077406d88460b0c2738003065a0a8c3e08001035a092c27b85952226029407f848100da019c08181b502de022c04d8a7f0176182410e898107723ab2052c00108460b0c2738595096a09040d791130006003c1f382a3065a06143e081ad049a092c27b8105015a06d404d80a5018e142c19281571df610b414e867914fe20740e78eb0815b037453b836f06da14f48b8827281370a8c0c284f701de14240ab83250cf20a74063875f1079024645587fc806b153c54f40038006000412690170d4a1d3418583e9001209d463b85df089211e44058ecd01760b2c00482750a6e14942108305067e0ce401a82fd06f100d6004807302060242003c423067a31dc75383730741000e06180030002090c126824b0b2a03e435285df0b7216ec0988035000d011649a88b3126e0bac44c40078b6a00043528131018e42ec0ae86790596091411a82b915120bb40038f6b0626035c070809b10160a6c5da82d1008a3a4430c80f501ee29c41c58daa813716d406385a90cf227ec84f8ee90522072404d80ad0e2204f40f6896704c610b48988666815b16d433c80ad01aa04ac311854f1a521f642f840d5885a2ec413186650cce19ac1e08dc08137031c154809b1092098c38a8306815b3ee4419882d0f9220c43c9401391a224f444f894f11ce1f440fe86ba800f1a9417684b7084216d406390bb02ba0b2c29f81e70506056c009880b0536035443f80ad0cf2) (q (ReplayFast.packedGroup 6 0x2214444842f0dee38da03dc07b08923a7c441887b10e2221c21785610a8e3c3203dc7070e1a17a42f5842f0cb501b60e0862480c30184004803b00ce03b416580bc80c30434030406b8b9201b4251806b095a01d40c381e30016285c57a40758a5614dc298844d0a4a3a640a4406d8b9201b403b843d0792475c22a406d8b9214e425682170b4e28b403b843d0792002c2bc84ab0a6e01b41fb827715d22b043fa8a5e80db01dc256849d038e0f24036907f1d2a108a036c82700ed01860898a4c809312b429c8a2c8087018455b81811571006e2c18b2480171c3c2e8801b008628cc03b85db0792128c00591790f3d002e00d80430582002c29c8049042e112422580770792460425184ab095a0c8406882511c56078a024c449089601dc1e49181094612ac24e8321009603440228257144e3af2021c01b058201dc2ed83c907d21ef200dc449089601dc2ed83c92302002c15680090076128c850903b1f56034c010802500ea01fc1e982c5003601cc0588049113605e402180bf20be001481b400b80ee0f24005845500ed002e2ed800b001209d4255849d202e0b0417c806680171c3c03b800b01da001438c800904ea01ac826803b1926209c067907f1dba0924165880b003f02f4559400b803e01dc38c800904ea01ac8268539104e411c067906b00fe072470581b30162085c066880d00161b3c559406b8b0601da033c5a70d49012651c8a3b025a28da005c009007607d42f8863f0092002c3168ae3157a05545294061956e2b42022c4ab089a112c09087528073017402b83488067128c24e807a8023017402d91c2800b001454b810914c90016083811314d5000e002800104a2094c00185df084201dc17e8610800b00440018005073a01da002c0030002004420d82510a72011425184ad08921134185833d03ce27cc0bb800515b5004600180010022094429c844d042e41c40ac40118006172c0eb800108e2108c124825104a6128c25685390892113401c8e9d008a1024185862503ce004404d8177006500e6001800104a214e401c80459102085a01cc0030b96108c01c80010492324c02984f7001200ec25184ad08921a5c2c2830b113604ec0f388430f422ecc2418105150d00ce06180a4802b0ad4752401186fa01b2003c9d912ad000e00180330022164400380150b763ef200ac0010006004412980d88007001c001803320d600440008045002a172c2dd824903ce16443e680ef06620632022c0110b2200cc00082490aa61db42dc80e8802b0044001803320d6001c05480a720b2009c01285bb03ce4204033806903d203f40304011800600cc83580010492094c2a985df0022189400a82df008a108c1aa81031ff501166498e94802b324c0008553080e02a409e80a68023000412985df000e0114548800104a6177c02284cd000e000c019906b06fa092484886d30eda020438b8e9700d203847f5801100290116001803320d6000412985df0aa6430c0539059010a19542118ea707323c82019c007000209241298003008a01ac2ef85bb0b72020c01981e30112012c29d8217028a02dc1ac40898002094c124804500d600cc04484070006001c2ef85bb0b72020c02585910aa614f41028207057612d417680b70fd100ce0008003000e09240228c9304a601ac2ef85bb0b72020c04484070b221f042a9831505da03bc1988379006614ec233821681130004129806b015d020e64982a3065a16442a981e70106101c15f8089009a0e8c071839f0a7a08143934089865a1f04077812b0fc208143f280c28107164464987c10aa60f9c29e8205025501ae000804504a6000c03585350b261fe42038c771422085c3368e2b1cdd01ae2e5800104920114649800704a601ac6f7808b01a901ae84c8406808b001c000824904a6000c2a9800f024e1c5c5d98483008a177c2dd85b901d2048c043808d0f42074c0628fc4808b003c5338045024e0fbc38b90df0002154c10785cb12ba031c227806b010e048c3ac80e9042e106c06a8577093614141898e2b08d101ae27b848317660df43d081d30f5a023a022c7c701da16d2003c00104a6001c0228003095212c4250910b01120bbc048806b1e1e015c04180d70b72025206bc0010aa614ec7fd40958962154c10b853d028e0d62035c0031e1e019c02b806b095212842588083096600042a983d520f609a43038396812302240228003000e000425484b10942442c1778f0f00ae01a403582db20d6020c259824904a6177c5108091042e14ec10283a508fe06c4139846103c1024625984a9096212844f58e2b03c102260228003000e3c3c03384b10002154c04480910b724452048c0030002094c25884a90942001c0418f0f2216011416d84b305ea092404480910b96015c034806b20d616e404a8205074a06c41368962812b12a425882db094212cc88582f51e1e015c04185530a7a085c138814706f5024602b801104fa0e92044c4a1095212c416d84b322160bd4787805720d6020c000855306360b943ac83a10caa108a022c003000e3c3c03484a90962128416d906b010600041248553103e048c0d880e9096612a40f08ee108c61ed2003c0010492000c003809119261f042d4820f0546035c1968045011229fc0e7821d11ce0cc42da904f0c9e18bc13240458002092400380911926) (ReplayFast.packedGroup 6 0x1ee44987311142011c44e406d9212227c3f68926808b02b40478a1300da25ac4b686fd0df61bd434186691bbe025403d811b008a00ec4b0841100eb237c49489771191011602291d11ae601d2022c045223222e204ac91112061fb444a407b92d625b437e86fb0dea1a0c33489cb124e01ec46f8905112e24a446481fd14da02642a0838109260b5a047c90f12ae24b404788a5098e0252036c06d129d025604c8e591ec500a6014802f058e0d92048c2c30db5022e4f387dd13ae011c045408f9ece3d7c50040198bba006203fc91f12ae2554496890f069a15043e2878280eb237c12f88b0808f150471f86fb0cd21bf433e84bb1a3e1a2423b90f921ca011c0be832900fd006600c894f00320fe449385cd0bb600644a68541121225442638e031ae624641aa84171fbe2514473894d0a8225442cc8ee3127900662ed801910ca0fe442c83f910c61734033c5411c7e1bd46ef86fb10aa219c03a8011201e0d542048fdf00cd02361a885e08113150471f86fb0cd2161c26c83830d11007e2ac806a8033176c1fc84350b9a007c4958a1300da0d544ab890d1fbe27644758235097a136c3bc877d12a62524223919d11aa25dc373824b0dde0d441a788a31d6e1a0c00c8772803f176c00f808881173f7c4f240898b9a0fe4494892d0a8238fc37d86690086020e8d288f28087092446488df217a248a00fc3f90b9a10d42ed842500860d5404185411c7e1bec37a8ddf0112155c726801f1fbe241c8a588da803f0d542e68435003e01867ef85411c7e1bf43418763056a155c37a8ddf1c9a136c6ff86fb0cd219f436284bb02d2019447288d91a3e1a2423b90f921ca047428d82d30652045c511401f886a0fe4045824b00c206a4123801f011a0492030c35500c1023627a808c803f038400f40618aae150471f86f51bbe393437e867d0c6e1bec25d8fdf00c1022e2948ed080c3018487c914b0fc10226021890f011602243e2408b856a1e043c285411c7e1bd46ff869b06fe1e0c1f08351069e022448086e3033606742f186a7082502262a08e3f0df619a412488d711da42f44a140859fbe252a041c3550b9a242c4aa8fdf128e021447e811d006e020a042c35512163f7c4a3855f088e004425d808507b20924469862111d1021622384db0ee21dd448584bb0492234c0bd84ff0dfa0d441a78eb70d061dcc00c824b1141020e2af91911c9a143c530870680ff045c2fa4019856a02648ba8f4f032e064c00c82d68087284c03f85411c7e1bf437a86371bbe010c2388e4d1ae6150471f86fb0cd2020c478825b11b9020e1248081918e237485e891480871a6c03f891f121e0d3452b89010492092c46b88a50132458c45f803b11da010c51284ea80ff242c4aa8649123501b64ab84db00d901ee494878d125901de0b0845880eb216442a886510ae219c208801080db24ac48e91a3121901ae26c845680cf21448a5885e80cb46fc8a588f8807702a4034803a80c322744839163116d014e1619100808b136c7ff80451c9501267b3890a808b158446e404391ae255411688ec807741fc05380a903c2009c059403791fa096c4744035a27245ec4cc4033867605b200fc3c50bf5006e20883e4802f13bc0b540119c9e3804746400b8a223dc2004c9650f490016387800500ae0084004825507fa382443c4009800a01fc00b800b00220144026852b0a6e0ed406e80ab0012205a00bc01b000a002c224872d0e521c8439180170a8238dc2ac83b71fdd006e03f800b0005005e4e2800b00220144026862a80132c9c559400580fe00142d3801f089a00cc2e5803502ba0924004844d006600d40ae8249003601d40c384ad0946078c002807f0b4e007c2e5849d0a16005c51481d70a721da434c85cf11c500d600d803300ea061c25684a303c6001403f85a7003e172c0a8849d0a16005c005824b0ef6075c51487690d3245bc47140338b4e1274251801b00fe001400f850b002e12b429c81c7042e01ac5168045006d007e005852b094616f42ef401781a6005a00dc5a700161a5c002807f095614dc00d874d080e0fdc03b80450562470c0c5806a803700140058697094612b403b82b1238606240f190470fcd005e002807f05d228d4203400980161dea002c5a700ee1c6400d889b00fe002c001800900761124019806701da0b2c0298005204e007c7038b1f1de6153c00b8ae310da294a00fc0051136002401d8043003d00ce03f807700361c6444d800b000614ac25185370a7214c424e8525006a0124285803300da0c2c39c40498016177c03a833114c62b7c5598aeb151a05e4392810f08b500d603f800b000601dc38c83b70812128c29b84ad0a72127410b8a2d038e00d4285803306460ba407584070102107c03d81d6806b14e410b800b0bbe0cc480e886a803701fc00580770562470c224847900660014029818b0a721e4417e81790e320024078801b0092019c03082cb0069012629c807f094614dc256849d089a03ac0328048810301fc25184ad093a1134032c1c7013e019425f406b895a14e424e806a80ff10f403b401b80120a4c14c8b048017002c00d807680d7085c52d400b8b4e01dc224844b00d610ec1e49181055a0c8c00584a3095601fc204808104ee17641fd8fc28103002c00685c510c101fe1db800b00f6075c00685c510fa)))) (q (q (ReplayFast.packedGroup 6 0x1b9439a41578b96016402b805b00ba41f20aac5cb02ae05542ee883482af1d140ae804b02ae1cd47b786f51bbe1f7c73b874913da1cea0abc15d02ae1cec73b87070bd238dc3b241558bb2012c3a2805900b6015c02e85cb20fa1094389805100061ddc289874902aa1af4852824682ab1ddc2128059009e013402e875707aa103c1dc8155199a089c6c6415d8ba61dfa0adc4b922790566220843901d1055e0cf84e91da90556028804d1b7a32fc1c58dbe8297105c43b4149882a21da0a3c41910ed0506028804b0281051666c859e827f1764430413d9f4e0dd40ed83aa8277159c2bf413981ce0b340914131a312253a08ccf53056239bc0c4857509da43f41aa90b9023201cc0988319016a179a098c355217204647a981310aea13b487e82b11cde062403983431ea104c62c18f5281c71bc4071412fa27e167208ac4e1022904b6025805110ee331c01c412b8ad229ba08ac56702ca1932068c6f105c20c7a067c4cf0b2603440674113881a1a843858a4707b9044627a8e48821f061427e410d8e16041e33e8fce820b170c12685d100061dea031c8e100c6216c08389350002041449c85130219041642d8063020e0004082810d849223d2082c10722a6216c03189350812041425d854107be107c49041078b92174449b88e100c61024082893909b6158c2d687070bd238dc4974063820a041c49b810d11ea018c4598a4511c1018e08688f5020a018c44c810f1272136c8a788e0821f041c49b81050b923cf47d9893511c215cc49880891225018e12888cb020e24dc2a4810d020a238403185c91f223ecc49a815f22ae24c2086c24b020a041c49b88990492232c0bd86fd1d6e3d3c4974107849a174449a85c3020e24e2085c55107fa3f12082c1051272172c49941059266176408289350496041e4d088f4820b24cc44c810511ea041c49a85d3126e150475786fb0c8e24bc47081990492232a083c5d91265041644c8105126e238485b8e430e023dba082c5d1134224d2031c8e100c642d449c401b856a006a081c42d1b6903f621584291b5903ee26e8a591ef503d612d85630a1a1a8c8598497091e198411f40f191f2047442f40ed8dbe000c1bb40eb849a2402074c04d0759039674f86cd08123bd2071c321054e0c5a06ec4d90ff500f60af803c81b7001c22140c19c0a06548dd823d0d4646d205ec56f0a9a0d5403340359be20ffc19d85dd017a437417b8275018217342ed80e101b6102401a899f134626a42a589a4806b00d435c89b281b7176c6fd884d001e3ba44fd8366806b1a7401a88b881830cec1ff80bd05ee09d420185dd059626c44da80dd0f761edc21285db0b9a26e44dd85430aae159477884db1d6e2a6486686ef053a07c40f9857d022e3ee205ec5dd1be20cec21282cb0bb617342ea80e1208e02f420480c113621edc4d387bb136a26ec4cd89b901c612e426d91370a863e0c1dd83bd0e163adc33e845109f613f40c187d51f71030607080db0baa173482380bd081237c42ee80e90bb60ffc19d80c1104209d40d186b901c903060709047017a10dc1ff837501c2036c21285d50b9a411c05e84371be2177407485950bb60ffc19d82cb04ea0bc470e847901821ae44cf40c19abe30646eb8ddb0d720454060832f136635cc4d740e187fe038205ec3ff06760ae424c831d1bf6388425284a9017a432a074c98b131e26444c98a0f1311039642289b3135a26bc26d907281c726c44da89b91ee626ea06dc0db0baa22f206ec33b0572260c201895a81b7036c2ee88b881b7037445f84db01ba036c11a83ff01d2039482b859b01c503a608e884c81cb036c1ff8de90822038e45780e1878a441a06ec3ff06760ae42e38825208e260c17b82fb04ea22e445d85410fa61bf475b8ef11169036e6f888b081b3460404840d781460c0c76f40d589ba07aa003c5d5000d00a686f8028800b001409840d3800a186a068c00501b5033e002860a813b001404e40cd800a384a063c00512b9031600289e08187001489940bf800a1f2a05ec00501c902ce00286aa8163001436840af800a45da055c0051c2902a60028fbe814b001472e40a3800a42fa050c0051c3d027e00290988137001432b4095800a0c32047c00501d1022e0028f56810700147e0407f800a1b5a03dc005014501d600286dc80db001425a4067800a14f2030c0471295012645c8e7711cd01162a982030e81001e1ff8006803319a44e88922800f17341fc80070bb61774430885910ca019c43140078b9a176c21a801907f20dac02280070bba01b421280490dea377c03d8075029a02b4726803704de0184041407b80921bd46ef807f04a2028403d8085226e020a042c8f10a262372036c27500da24ac48688a311fe026426581951ec611cc33f406d884a177413a80490dfa1a0c37a8ddf011e02141bf80490dfa1a0c4b5806d0dea377c18780ad1c9a00dc13787ed0116144c479408592d601b426d8095226e23cc44b914f11bd0116125804480f7242c46989290ece246a024cf5f009101d61bf8951121e1e044aa80470109011600c836b07f2176c21a8275049210942ee804500ea253c495890d114623544a988eb101e1fb44bd868080eb25ac4b686fd0df61a0c334806d00ea25b437d86690dfa1a0c1bf8fdf00f61fb446d890b118a241c116854121c9) (q (ReplayFast.packedGroup 6 0x1646f88928827b17344aa88fd0e0623a2085c1231be5017e2ce859f0a1e1444245805f047903ae0c0816c805b04f401640cb8bbe01be065824d04a6041403785a90ba209bc03180cf000205fc082806f025203ac46c822d00de385c20288f3081a36da075c0cf00de04142898e1701d6237a065c0cf020a0934037810b0a26018c2d485d10ba605340a18185019623ca085c18900c6033c082806f049a050c0c288df01970214065810a8313174c473417f8ba605320a1c16b146103ae2068475146101be067806f0ba6170c4a8817f01d6170c08283270132050c0c489428287170c0bf81b304a6050c4a14189897a150c34885ed091e09e20bfc5c304aa2292075c5c3128605fc2e180ea82ff170c2e9890f12a2093408285d1080a175412a825303120f5c0bf818b06aa032c73c417f90b625f44f7817f13a5062606780011c2e06244bc418b83160ee44398975139204740bf418b87ae1e7c87381270846340c68590ef0ffd06264e690e702ff07fc7a781950d69041608280ce82d7103421841058ba2041412988d2820b17442ea89350b86083c0008105049a071409391cf02fd041612685d10ba6170c082811b129a23f44aa816b11d104162ea8104830f1bb447c4185881e0ee48c3418389961b2a0c0c1d517fa073c602405983021754469818100b2060c12b4059849a254c79986f51bbe1bf41eb88e91cee22ec86285491bc6246c20b84f503521b1448d811103c602dc0af805902061b644a341838496254c47e838911d1060646985a901fe00040c089530a923ccc6f1869d1d3e1bd448d894702060d2c0568f0883030f5c1268127038a05fe2d38d0681630d54058410587fa04141f9417d8df61c247854179921e240c208890482e3158438d40e981d201fa0b7c5cd00c505b66c28d9503a230320b5c25b0d09030e38b80c280bb150c658405180a2017207ac40d01e901de2b3807680cf1654033410382063f7a003c43b000d01361e883d30099059e547816718ba08846114167843e087460f41598f4605620b2c529100905862ab825d13c64462007c00f0c1a020a0aed18b0bbd05666c187a3197a08846d241579b1a305c6668da1059236d209ec3550279052e3cc83748293046c1bb4147833e44b20a1c8d702a622920a0c8d710622292033c35b0416019a09fc2b90165044e0838112827303fc4018a0c81ff10340314031851600c2037c5d500c500b6794810101fe0dd4016806f050104b61fd8df280bb048402e41299186144c4604119833e0292087c51507b900e601c8d3d1a76109c6a040db879a036a081c28d0231033e0678867021e2194094884b02061bd46ff86fd1d6e214485b88530492213c7a7885c81fb103c07e4129821e219408186f51bbe033c4338851025239dc4264129821e219442880cf10ce040c37a8ddf0496214c12d8fff10c2133c3bd812d033e175c094412d825a218c0878865019e219c08186f51bbe214473e813e825b033c2bc824b0ef504a60678128821f043c0678a1a821f043c127884a821f043c42785d110c6217431c8850825302944094123886a10fc21e80da821f033c2e882490ef5040e71b885c81fb176c03140e99d2a04848018002819f170c43285cb0b92218443184bb0a8238f442e86fb0cd2173403185c910c628548408856814315043074003800604e2039c003019d00a60018028808b000c022406b80061d7202ec0030ea5016e001874680b3000c1b0405780061cba028c0030e55013e00183648063000c018404d800601ca025c04b105604a2025c815194100e607e81031b61008e01185c311d5008e2cb803911ba108401140398b2e008c2e488e90a8212ec71e86fb0cd210643798062804723ac2c3873f0e8613c47d988e50042172447440218a8212ec71e86fb0cd21bf433e86c5088e13643448d1f0ab243e48728021021e13ec08b82b320d21a342fc81cb0286059a010c4d900d63fa427d40038096014401083190072170c01c80230006008422783fd084500e63bf80390006008c031875701421dbc02c805700b601740e6907c8073014402585bb0cbe00e401180210282101a01cc0030046018c050876f0eae0084227800d009a16ec19381410e9d008e010805900ae016c02e8023028e41f2011c40900060084050805100961dbc3ab84db0ac205243ad85ad23461c2c3a78eb703ba0ffc86582750eca424c2a385d50efd000e00180210295000e26180a10e26000c01c4021809e008c08280a10046008401cc0e901961dba010c021004717540274021809e09343ab80a10ede016402d805700ba04b483e871300c645f43838e69009e00e4011802102461d2420290210eb60d5c6fb412d809e055c2e080a10259055e389804f083216fc001404f82c2055c02c805b00ae01740ae907d09b6013c3ad833b0e9e468c0ac875682c337c4027415d8b9a013a0abc0a10edd013e050876f00ae01740ab815d00b2013c025805b0efe41f43a484bb0082078439d415d81421c4c028804b025a197c210876f00c61dfc3a4875b0eae12ec8108e390b3d055e19180a10096092c3b7877f0e6a0354088873a8183047406041558b920002026c051009a1ba46e940a182aa3b3405080510096139c1618320814317740aa815702ba0144389800308f61024011802102461dac050855f09be) (ReplayFast.packedGroup 6 0x3cf40778593076e0dbc058802503f6000c0618087096e0c7471e83230dfe17ac2178f030541004e00987a9086503a64a28951176e3a7a071c19311da073446e40db82722542050c063000a24640508926805b00140c24027816a0442002c0270d8a172c0bd8005032e064c0168fb30326173403180270cfa172c0bd8005032e13742e4841f0842062c0c4819d0aba0ee42c5834d027612e440c84fd040204c41258180805b05fc7bd802c804f05bc013865d000a065c0c08ec10325009e06784f1084a009c2de85c90492000206cc355020501f60af8e6f00f900361ab809b1c2e03a40004005a10200140a484f30b9605ec0ce800d0b9a018c2e4818b044a062420f82c322463ecc29080e3029500162e6800521020672002c005012e0622002c0db000a3cf406c8155019d036e0c080d902d2018c2e4818b0ab6151424a80ce81b3018c06782490302408434f86690b92062c50a813a805b17240c54007878a105c1d780db0676001c01640d18ada03a205cc5db0085025671b894281133a7c38385e91e65017e08e919b1c72017a038c41102e101a651e8e028097009c0008f40807f107c8ec9196807b39a42f4879a80730f7c067402fa17a04ea013c5cd000b018c01380050ae215ac474819311ca347c8d54027800a15ac2b980f8800b00f42b8856b0ae614b400285b9004e39fc1b18f19218a05640b9807105fa0a3c0db40278b960014297803d0ae215ac2b98f65035a05dc067815902c23ca44c38d5a800b16e4297824b007e00f42b8856b0ae6172c0028f6500d627c44228027064605840a2840b1162249c49280fb1251009e29782471eca3b3c25984a10ae215cc82380d105f1001612485cb049600fc01e85710ad615cc2c88245004e13cc0f381e3000a00e417e8173005e0364862403980721f440538089045a233a002c245000a04f404a40278ae639fc2e5824b007a15c42b585b7004e012c05c842b10761b4c002853300d2059a05cc161017203ac0ab800d117102e60b090471dd207a46458069819e058409989f4804f05d40bb807100d200bc01390c501720a3c1f5832082c30ee405380ba807f172c12585710ad600fc27981a90492078c0af817b031605fc0b490f51dd625da01fc5710ad605ec0c5817f028614740cb403d82de00f42b585730496172c0b0888f12e625c42a084bb0492257c01f8e3c82c315c42b98917007a3dbc37e867d0ae615540b0816b09b2077c3c781c1132905ae0b0803d0b963dbc37e86c50ae6276c75d899682c3058401e85cb0ae613cc0d481e302be1a2448c41618ad615cc48d403d8ad615cc0c6824902c215140d8803d0b9605aa01ec5710ae605b40d0856b031a435c800803d033507163c78e5503c9070671b86b90dfa198c8c64187a292061a0dfc40d046106f62a08e3f228a42d20dbc1b719960e1466841b7836e37641c88dcc836f0e146e741b59c6e38fc501415d8b0e3ce2037c06f02b9052e037814a826301bc09841b380de0e4a0d8c06f13b906be03789d8834b01bc8ce41a380de3b4a0d0c06f13bd0676037891c833701bc4cd419780de22f20c9c06f11d506360378a08831701bc4a9418980de24aa0c2c06f12ad060603788fe82ff01bc4a4417b80de253a0b6c06f140905ae0378a0682d301bc46a416180de271a0a4c06f1219050e03788a2827b01bc26a413b80de2502078c0f1124903760378a1e81ab029c3dc40c19cfe149c8c9407d80de434a02ac6690cfa1b142648195149e161c26c855901ba1b247a6801f21ca15ec3c781f103e609ac03e83db052e045c15b8054811f01bc495892d11e602161c488de80df1754037408182d639f2032c103128d00ae2c48ddf1e4e17da012c02b004a023c02740438b2e13dc021892d1be2177a021c0a70a8212ec71e86fb0cd2019402180a70a8212ec71e86f51bbe44e437d8669010a092406a8080810b042c2cb8a1e80cb029c2a084bb1c7a1bd46ef91390812403c37d86fd0d8a161c0608085229205a4032873f11b223940b08021020b13d44544085814e021406ac40f1be2018a060c8f3237e237a053c10512a6016406780a70002030472986f50d3616e4204824911fa24fc2a3868f224624a2060c059020a287a053c10512a6029c0608955015a04f411840c1820a254c067814311423dbc37e86c50c6e23a406088bb01aa458c191890b063e0a0c7d9813b128d0306474810512a6033c0a188a11ede1bd46ff86fd014e3cf42b88947088e13640b688d3049223f40ca80c113fe1aa449482b3029105b60828953028622847b786fd1d6e3d3c49f41438b2204144a984bb00b224d40a18f3d0a2e067c2b889ab0106251c36084d904a2242c46983270ce1050e47488bb0786092c47e40a782862554474816d02fe23f4125814312aa4204474810512a6161c0b688d303fa05ec37d8549028625540bf88fd1f66251c79b834b088e016449a891b001a102c1c0838f125213c48c982c321b604841fd8e7f014e0c445af417f820a254c469817b0dfa1b1437d81fd0a9212ec2c383c311763cf42aa85710ae6251c48d84d90c660e3422b416d91d2050c4aa810512a6033c25d8e530dea37fc1288249114223f40ca83c30d5222ec08d91cd0389050e082805909ee39ea02cc0590baa254a02cc059027b151c49f4059819e17344aa813d0492))) (q (ReplayFast.packedGroup 6 0xbe03182c3005210242d580050036033c79986f51bbe158c37d86fd0d8a06a4059803b02ba0d2c1f8802f01b6057c22e8283015e0242017c4f5058600bc025403b804e1024035812109ea01d416180b30352047c20780051e661bec32380311c2e012a018c0cd01b6401c00e9149127622740cc835d0162019200ec1fd1206040444a891501320a7c0a9801c8053018c002801b1e661bd46ef8e770ac607f437d864b0a92392c2d890b51ce2121c26b8409081e0d2c1619193005a090c014402da34e22da014c56303fa0f5c2ca80d30012057c11582290212037c11680f70c2a0d4c1338051029e245c05e89468037001446685470036230c38188c08037018c00288cd1c6e1bd46ef801b11a600a401688c9049606a437e86c509ea029405882c322fa012c46391491be6233c017c2e701c900b60028063119a38dc37a8ddf0a8e006c46980ff0ce63a7c46388cf017e39f44604029914e00144608e770e0e17a471b88cc803704a44608005019e3d9c37a8ddf1cee229c08880b7035216542bc80010a8216a406e809f118a0054123811b0036047c46480ff1051006e0028125014a028405780cb119a1bb446782ff00610056104820b0486015c0d9800e801b07fc11e4005805a064c2b18005009202c40c0825b1c9a1c2c33e85db00c60034067801502d200b40c98563000a0124058818104b6393438386590bb6018c07a8eb31432062200ac02d0326158c00280490162060412d8e4d0e0e196485b8251028500367e78148800b001400a8168800b064c0028149001a006c3848669016203ca00dc067005a39dc09f8196801b00140a48595032600b400685db031600540b4801b1cee065c05481430c7204ea00dc1690e1219a4017400d8326003400a8169005a068c73e870b1d6e04ec1258f4f0285005611a81a4801b00140a4800d0812385a006c005029200b426d81930ac616b46f8824902d2092c0a180cf06ae0fec006813b0a42114a002c005002a01ac204841500c600b40148193021a39f200ac029005a062415a80150226018a00ac189005a00a426d80ef05960054124824b0076033c0a18099003500560168193032e097c2b191190e1618ec014807d03b2092c0a14005819e00a4016811b000a0624165819321760054124824b0076050c04c801b00c6068c040401b82d2064c09185db031608b45d54015805a062400d819d0326158c0cb825f2232005438586c5224205fc7bd8007031503ce017818a800b033c01482cb0496092412281432186026400285db00c60c9c0dc819700960292002c169032600140c5822d01ba048c5d54029859600b40c985630162014c079819704be446438587070c6e187412581430996064401480cf01320b0c12480ed037605a408d90c302a2084c09b4029805a06240d18028802b00b40c481a3002903ce12580cf028606a404b81e30492401c06882cb1ed2064c058818b02d208b409d809902a62e4a077d1a3033900d627b803481d713dc0da40e989ee0582001c147000501ce039800281b7399400140d781ae000a069c0d3000503464f68002819b033400140c7818e000a062c0c50005032e42380028147028c001409f813e000a05fc5af000501ee03d8002817711b400140b18bb2000a057c507000502862828002812f13a40014087899e000a033c4cd0005016e2e5800280a71774001404b89ee04f2023c5410a92234a01ac00300a6016c0238197006a012c20483550206018c2048e17116e22b40e288b48097012c4ce40478006014c02d8035021622c201ac40d01fe1cdc0cb837f006a147c4568007116e011c0534053804a22fc0cb88af01fa009403383d700a61e7c01a817880cf000c012804280b7009445f405387ae014c3cf854100b1014e45f8c3d115d012e20688b0804b033c1248024809306bc0164029856a138c2d987071cd20f7428c8515030500962e685c90095000e01485cd0052176c4a6802511f6000c48c851f128a012446887d10496227c370893c8093009412488fa800705ec01485db129a15044a88de3000501162068f33007a1bd4383869b021e16b2014c02900060f5c022908101b501160bd800300c600f438380290092167437a869b210225443598e9f0d62251408d89f9005215d40bd80450496234444f883112790126024817a805305ec0018063123200a44a886730093151c49e402980060f5c2e480a11299000e029892706ae05ec014894d0a82000c473805b00ce012471e86fb0dea19a46ff891911f602ec4fb82010786465c20f88b902363cf435482390ae2124410e89451c5a24f2033c05b0052053202dc05302f600a44a685410006239c0248e3d0df619a448c82d519750126024806280a705ec2638909009200a40658097124d01266f889268053249c014824911a205ec2e489510a9a08d4150859301d23ccc2b680d10dea019c03f8ddf041201240d4824b027a016a014c5c911f600964a888e7071205ea001c92711ce106c0018025029a000c01289f9021645244a28def1c2e164c2b7854d00fe0ebc23580af03f603cc75182830f2a04540298e5f136d00966f7800302160d74065856f0a9a02fa001cdf30216107470b85731e7a0b0c6f784f10006189c382848d0f2a0c72001c3b3021617244a68def023613c4161817b00c6107401485410ae6) (q (ReplayFast.packedGroup 6 0x247c26383b9028a102403c4019800a032406b88a4802b164c04b8063000a00244aa8f670df619a42a08a550de60edc48f8def0186039c7be8ffd13a9004e00280b112aa033c4768541046a080424f8087114a032408d80ed0f89003602d800b802a008c00d800d014e002c1998015000a018c00c80e9068a001405380130df5006605380250b2200142a084bb11e21d443aa8917040213643f188af00d2167c48186fd0df61bd405480551129002e00d8015004a001400680a70a82018c25d801d1c7e00647d980230812002c01c88f08017029c2ae86fb0cd200142a080e9001629ba00ed1550029006600d8005001a029c2a080631c7e237c48886fb0aba03a400c401ba1020056002800d014e150403184bb0012161c47687850f02010c05683450dfa1bec362867d0cd200541bf801b12961eac34490e51a3e007c03b84fb02c6045c10c83bf065619d47a6808d0bdd006e006800911da001402180ad002a029c1a28541097615d400d801d0c060d2c04d803912010076006800911da001402180ad002a102406c401b801a00244768005008602b400a82010802240200ac0a700c600141a286fb0cd21a541eb85410012247c3cf80e9069a29bc4fb821b07290036004800d0b92018c06782491202247c00280950dea1a6c810892d1bfe1bf433e868311da094445281950d52046c74a890f064e026440d400d8b9200342b7800912021654101808a801b17240068005001223b4496820106aa439c04a86fd0dea1b1434d8dff1e6a08f42048491092e040c23583e312960a0c28a8456801b018c00280090b92025437e867d1be645241fd894b0f1e243a004c005002a12ec004800d00c6006c1c4859f0dfa19f47e7812d11b5006e0318005001200540e680050712237200ac01500120034031801b016223a42d48235000a238c2a3801d061e3abc37d86f50dfe19a46ef861f1be645246f783fb11ca046c06788db00ba3a7c04c8134803b021c00288e30982010408c88a88037018c00a80b1000a237447488e31c6e150437d86690de500560048389000900260048249001a018c00288d90ac6005425d84db11ee151c11880690812385c47740158162003446c88fd002a00140c388f6802b23f403188f10772103c002854111b2158c0be80138cd22972006c00d0012154c002801301fe01c401e87071d3e092446c88f111f2158c73e9165017623dc47e86b914aa09d41db8ed080270924479400d800a02140318027000900262d48009002a023c031801b0012004c00e80050a92167437d8669001a23648a488f105aa02c447e400d803607fc00280630f2e0024009801d0a92167437a8dff1bbe0b0c8a488dd0ac2103c167802b09220d2c006811b07ee033c0588000803b00142d481cd229223c43cb80e28027002400e8005003615242d4859d0dea377c738801300c60074002801b0a920024014859d0dea377c74f802d0586164c20484df059e157c22384f5006201b425b802f11e222540ff878b01920d2c8ca402f80c6001400d8009003a00a426f85490b3a1bd46ef82cf1d3e00b401882c30b26102437e86c5002a16a46f78035012200bc2b78043018d00d627a855f09be0a0c22e815f03c500c616180050a92167437a8ddf1ce23a7c2048dff0dfa1b142af84df031e069c0d5804f0236003444888f100620a0c22e88d9043a088c35d88f6806300142a4859d0dea377c74f84090586069c0d5804f11b200bc2b788fd0dda23da017c35d1f463f82016c009002a16a40474029802a0024002801b005223cc3cb88de80530074002801b011200742af84470012006c03180050812103c161802900e637bc1fb84bb11e20d2c3c540298236018c161840f0b2600740048005003616a479986f51bbe39c401488f11be600bc1fd802d11dd00be0518012805b00140e288f68053001400d8f330dea37fc37e82c30812164c3cb81ff047a063c0628e1700c6041c46d401d8012001400d88f90f2e239200ac06300360024002854901fe005471e86f51bbe1acc00e8037000a03fc788834b00c6006c00480ff003a00142a480151c7a1bd46ef8e9f0d361ac433983d7019e03c402f8001020623c200ec005003a009e02f80ce803b00142a480151c7a1bd46ef8e9f0ce623c447c80bf1cfa236200ac005090a122402240098012001400d854900c616a479986fb0dea19a434d8ddf003a39dc013879f084639f400a891105aa02c44944015819e165403180050ce61ac4457811b0352034404f8015048d009e03180050036033c79986f51bbe007473b85630d361bf475b8009049616542a48029004e03fc35881bf023606b48b381a901a2027c4f8800e8053001400d8f330dea377c37e8eb70012092c74f80ff004f225c7a78922803b001400d8f330dfa3adc125801c8013092c002801b1e661bf475b8009003b223c7a788e28013001400d80cf1e661bd46ef85490ac639dc014802f04623a7c2d684d7000a018c79986fb0c8e165401681a9004e0334004807b006a0074105811f048d007606680310836007201ac1fd000a018c79986fb0cd2152416a803500761aec058893e807702c4450403586fe087c0588001062203045b1402d800a3ccc37d86690a9200b416a803a805f001400d8f330dea377c73b86fb0c8e00bc4458035116a066401dc0b11175) (ReplayFast.packedGroup 5 0x85cd0002014c00480030016250a001c0050012000c4878781000210941bf80070a3e018402c400b800a033c0048003121e025437a869b0002247c6f8892d14ae240412480090006243c48f8005000237c4496834d088a131c46b858d11d9000e0678009000200141ff80030976003c48f8df1125a0cec1a68943012a151c37e86f50c6e1a6c006840907be0f744808497001609d436a82f7114a024c262824911ad002e00180050012000404a86fd1d6e002c4a1400d800600140048001012a1bf475b894307fe0034019400f800600041ff8009000a250c04a86fd1d6e0a14006c27500173bc42ed895480130004004800d01c2002a006c005000202e4001400b8002000c002800b226e1c1c2f48e371ae6176c49f400b8006001448a854701d62454000800907fe000c00586f51bbe1bf475b8ef1227209d420480328013000409180010012002e2ed8058801300140058009120600046f88d7312090026005874b0002000c20b851f000e241c00480588017000400180050bb6010c00085db00b2155c00285410006136c25d80111c06102437e86fb0cfa19a488240098aae00141a286f51bbe393437e867d0d8a12ec2c3912b037a43d487c8021039e0412001c0530003000c00085c901a9000600180250016000403180050a82002446088c3111a080475780c90236420401f88c702562322004c0050a82018c0008003004a002446c888f03fe37b4064811b210223742ad8a6f007e237a004c0050a82167403180030002420400285410df619a416a8895066e2452000c003001600140048047019e000402d80a7001a029c00283450df619a40118977014d003600283450dfa1b1401288c1118604bc4538f911f66057c87a88ce80131724001c00b0012000c4a181410009000e006800b0012235c47680050a92092c480812f117e067c00181c30149000e002800b0012235c476824b1202152409788bf09ea002447680050496240400588d70a9204bc45f819f001a02ac0f38009121e23b4002824b1202002c46b854900c604bc45f8f330dfa19f4006859307ae020c0018043064e250c0ad894b0ada005c03f820d016a0a1c140804d02c90036005800911ae23b40fe80050a92018c496800d0496240406781270f8a167409786f5025622fc34d8dff123e13d40cf8f3508120d54081882f03c6003c70389f1013a1b02006c009114a001400588d71062250a005c009001a002c124890080170014004800d001602c44aa8541046a02b44768201025e22fc00980150f8a032412888a4802b018c0028009016225542a082350b26005403783230032046c74a8def121e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22950 : (runProg 6 (evenMask 217) (s22950,get4 s22950 0) p22950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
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
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h64 h74 h78 h79 h91 h94 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22950 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4478,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1248 57),Z5706,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2386 106),(R Z6976 u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3382⟩,⟨⟨(R u65 Z206 65),(R Z4888 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1761 u114 114),Z6266,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2717,(R (R Z7154 u46 46) u74 74),Z2717,Z2717⟩,Z3674⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4978 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u103 Z2005 103),Z6618,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u128 Z2890 128),(R Z7388 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3879⟩,⟨⟨(R u4 Z982 4),(R Z5213 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2190,(R (R Z6784 u80 80) u95 95),Z2190,Z2190⟩,⟨(R u128 Z3090 128),(R Z7599 u95 95),(R u128 Z3090 128),(R u128 Z3090 128)⟩,(R (R Z4117 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4622,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1349,Z5974,Z1349,Z1349⟩,⟨(R u103 Z2444 103),(R (R Z7042 u74 74) u92 92),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3469⟩,⟨⟨Z270,(R (R Z4918 u15 15) u79 79),Z270,Z270⟩,⟨(R u68 Z1851 68),(R Z6324 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R (R Z7193 u80 80) u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3738⟩,⟨⟨Z645,(R (R Z5029 u15 15) u79 79),Z645,Z645⟩,⟨(R u103 Z2029 103),(R Z6682 u52 52),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2930 121),(R (R Z7419 u46 46) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨(R u117 Z1056 117),Z5287,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2226,(R Z6824 u88 88),Z2226,Z2226⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7679 u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4702,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1478 94),(R Z6086 u46 46),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u128 Z2497 128),(R (R (R Z7071 u74 74) u80 80) u92 92),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3548⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6390,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7268 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2062 103),(R (R Z6736 u74 74) u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2947 57),(R (R Z7441 u80 80) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨(R u94 Z1119 94),(R Z5324 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2264 u42 42),(R Z6876 u52 52),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3293 128),Z7798,(R u128 Z3293 128),(R u128 Z3293 128)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6160 u74 74),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2649,(R (R (R Z7109 u74 74) u88 88) u95 95),Z2649,Z2649⟩,Z3596⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1961,(R Z6502 u92 92),Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z7301 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩,⟨⟨Z926,Z5080,Z926,Z926⟩,⟨(R u121 Z2125 121),(R Z6760 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),(R (R Z7486 u52 52) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z5480 u91 91),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2319 u46 46),Z6919,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3319,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4494,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 Z1279 121),Z5814,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6985 u92 92),Z2401,Z2401⟩,Z3412⟩,⟨⟨(R u65 Z213 65),(R Z4899 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u103 Z1802 103),(R Z6280 u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2724 53),(R (R Z7163 u46 46) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩,⟨⟨(R u4 Z554 4),(R (R Z4998 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u103 Z2011 103),Z6634,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u128 Z2902 128),(R (R Z7393 u46 46) u52 52),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3883⟩,⟨⟨(R u68 Z1006 68),Z5226,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2196,(R Z6788 u80 80),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7619 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4649 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1363,(R Z5994 u95 95),Z1363,Z1363⟩,⟨Z2461,(R Z7055 u74 74),Z2461,Z2461⟩,Z3488⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1859 68),(R Z6332 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R (R Z7200 u52 52) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5033 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z2046,Z6714,Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R (R Z7426 u80 80) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u117 Z1064 117),Z5291,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2234,(R Z6834 u92 92),Z2234,Z2234⟩,⟨Z3211,(R (R Z7708 u46 46) u92 92),Z3211,Z3211⟩,Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4730,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z6112 u74 74) u80 80),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7077 u74 74) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u4 Z351 4),(R (R Z4944 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u117 Z1917 117),Z6418,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),(R Z7279 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R (R Z5049 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2082,(R Z6741 u74 74),Z2082,Z2082⟩,⟨(R u57 Z2953 57),(R (R Z7456 u80 80) u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z1129,Z5389,Z1129,Z1129⟩,⟨(R u106 Z2271 106),(R Z6887 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z7813 u46 46) u52 52),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩,Z4287⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4752 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u1 Z1663 1),(R Z6186 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R (R (R Z7114 u46 46) u74 74) u88 88),Z2662,Z2662⟩,Z3613⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1965,(R Z6522 u92 92),Z1965,Z1965⟩,⟨(R u117 Z2836 117),(R (R Z7305 u52 52) u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3859⟩,⟨⟨Z941,(R Z5101 u91 91),Z941,Z941⟩,⟨(R u106 Z2164 106),(R Z6767 u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3015 57),(R Z7516 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4103 u15 15) u79 79)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z5492 u91 91),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2325,(R (R Z6934 u80 80) u88 88),Z2325,Z2325⟩,Z3331,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4510,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1302,Z5833,Z1302,Z1302⟩,⟨Z2413,(R Z7018 u46 46),Z2413,Z2413⟩,Z3420⟩,⟨⟨Z225,(R (R Z4907 u15 15) u79 79),Z225,Z225⟩,⟨Z1818,(R Z6298 u80 80),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z7170 u52 52) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩,⟨⟨(R u4 Z561 4),(R (R Z5021 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u103 Z2018 103),Z6654,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2918 57),(R (R Z7402 u80 80) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3943⟩,⟨⟨(R u53 Z1027 53),Z5233,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2207,(R Z6794 u88 88),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7641 u52 52) u88 88) u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1419 u32 32),(R Z6014 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7061 u74 74),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4929 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u68 Z1864 68),(R Z6340 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R Z7233 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3762⟩,⟨⟨Z657,(R (R Z5037 u15 15) u79 79),Z657,Z657⟩,⟨(R Z2053 u39 39),(R Z6719 u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2939 121),(R (R Z7431 u80 80) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4049 u15 15) u79 79)⟩,⟨⟨Z1070,(R Z5301 u114 114),Z1070,Z1070⟩,⟨Z2239,(R Z6851 u95 95),Z2239,Z2239⟩,⟨(R Z3234 u64 64),(R Z7720 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z6138 u74 74),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R Z2582 u52 52),(R (R Z7083 u74 74) u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3583⟩,⟨⟨(R u68 Z367 68),(R (R Z4948 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1937,(R (R Z6450 u88 88) u92 92),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z7287 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3823⟩,⟨⟨Z864,(R (R Z5053 u15 15) u79 79),Z864,Z864⟩,⟨(R u57 Z2102 57),(R Z6745 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7470 u46 46) u80 80),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R (R Z4085 u15 15) u79 79)⟩,⟨⟨Z1135,Z5401,Z1135,Z1135⟩,⟨(R u106 Z2282 106),(R Z6894 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R (R Z7828 u46 46) u52 52),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4871 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,(R (R (R Z7124 u46 46) u74 74) u92 92),Z2700,Z2700⟩,Z3637⟩,⟨⟨(R Z466 u42 42),(R (R Z4970 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1969,(R Z6578 u95 95),Z1969,Z1969⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7339 u46 46) u88 88),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3866⟩,⟨⟨Z966,Z5161,Z966,Z966⟩,⟨(R u106 Z2176 106),Z6773,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3036 121),(R Z7542 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4109 u15 15) u79 79)⟩,⟨⟨Z1195,(R Z5502 u91 91),Z1195,Z1195⟩,⟨Z2342,(R (R Z6944 u52 52) u80 80),Z2342,Z2342⟩,Z3352,(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4598 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1343,Z5864,Z1343,Z1343⟩,⟨(R u103 Z2435 103),(R (R Z7032 u46 46) u52 52),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3427⟩,⟨⟨Z248,(R (R Z4914 u15 15) u79 79),Z248,Z248⟩,⟨(R u4 Z1831 4),(R (R Z6314 u80 80) u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z7184 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩,⟨⟨(R u68 Z581 68),(R (R Z5025 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u103 Z2025 103),Z6662,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2926 57),(R (R Z7409 u52 52) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z5282,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2220,Z6813,Z2220,Z2220⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7674 u46 46) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4682 u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1470 u30 30),Z6038,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u128 Z2488 128),(R Z7065 u74 74),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3534⟩,⟨⟨(R Z328 u79 79),(R (R Z4933 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6358 u92 92),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2754 53),(R Z7259 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩,⟨⟨Z773,(R (R Z5041 u15 15) u79 79),Z773,Z773⟩,⟨(R u103 Z2057 103),(R Z6727 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2943 121),(R (R Z7437 u80 80) u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R Z1100 u30 30),Z5310,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2248,(R Z6865 u46 46),Z2248,Z2248⟩,⟨(R u128 Z3243 128),(R (R (R Z7728 u46 46) u52 52) u92 92),(R u128 Z3243 128),(R u128 Z3243 128)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1564,(R Z6150 u74 74),Z1564,Z1564⟩,⟨(R Z2635 u52 52),(R (R Z7093 u52 52) u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1952,(R Z6474 u88 88),Z1952,Z1952⟩,⟨(R u53 Z2807 53),(R (R Z7295 u80 80) u88 88),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3830⟩,⟨⟨(R Z913 u114 114),(R Z5058 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6750,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),(R (R Z7477 u52 52) u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4090 u15 15) u79 79)⟩,⟨⟨Z1151,(R Z5476 u91 91),Z1151,Z1151⟩,⟨Z2308,(R Z6906 u92 92),Z2308,Z2308⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7843 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4883 u78 78) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1736 u42 42),(R Z6226 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2713 u114 114),(R (R (R Z7141 u46 46) u74 74) u95 95),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3647⟩,⟨⟨Z517,(R (R Z4974 u15 15) u79 79),Z517,Z517⟩,⟨Z1973,Z6606,Z1973,Z1973⟩,⟨Z2869,(R (R Z7366 u46 46) u95 95),Z2869,Z2869⟩,Z3875⟩,⟨⟨Z970,Z5171,Z970,Z970⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6777 u52 52),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3052,(R (R Z7576 u52 52) u88 88),Z3052,Z3052⟩,(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R Z1208 u32 32),(R Z5508 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2375 106),Z6966,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3359,(R Z4398 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4482,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1268 121),(R Z5803 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2388,(R (R Z6978 u46 46) u88 88),Z2388,Z2388⟩,Z3384⟩,⟨⟨(R u65 Z207 65),(R (R Z4889 u78 78) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1765,Z6270,Z1765,Z1765⟩,⟨(R Z2718 u114 114),(R (R Z7156 u52 52) u74 74),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3675⟩,⟨⟨Z546,(R (R Z4993 u15 15) u79 79),Z546,Z546⟩,⟨(R u103 Z2007 103),(R Z6622 u52 52),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u128 Z2893 128),Z7389,(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z3880⟩,⟨⟨(R u4 Z984 4),(R Z5215 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2191,(R Z6785 u80 80),Z2191,Z2191⟩,⟨(R u128 Z3095 128),(R (R Z7601 u46 46) u95 95),(R u128 Z3095 128),(R u128 Z3095 128)⟩,(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4626 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1352,(R Z5982 u88 88),Z1352,Z1352⟩,⟨(R Z2450 u79 79),(R (R Z7044 u74 74) u95 95),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3470⟩,⟨⟨(R Z275 u78 78),(R (R Z4919 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u68 Z1853 68),(R Z6326 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z7195 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3739⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5030 u15 15) u79 79) u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z2030,(R Z6690 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R (R Z7421 u52 52) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5288,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2228,(R (R Z6825 u46 46) u88 88),Z2228,Z2228⟩,⟨(R u128 (R u94 Z3197 94) 128),(R (R Z7699 u92 92) u95 95),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4714,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 Z1479 94),(R Z6094 u52 52),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2502 u80 80),(R (R (R Z7073 u74 74) u80 80) u95 95),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3550⟩,⟨⟨(R u4 Z345 4),(R (R Z4938 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6394 u52 52),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2759 53),Z7272,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z2066 103),(R (R Z6737 u74 74) u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2948 57),(R (R (R Z7442 u52 52) u80 80) u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4063 u15 15) u79 79) u91 91)⟩,⟨⟨(R u94 Z1120 94),(R Z5325 u91 91),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2268 u42 42),(R (R Z6879 u46 46) u52 52),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7799 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩,Z4278⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z6162 u52 52) u74 74),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2659,(R (R Z7110 u74 74) u88 88),Z2659,Z2659⟩,Z3606⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1962,(R Z6506 u92 92),Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R Z7302 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3841⟩,⟨⟨Z932,(R Z5082 u114 114),Z932,Z932⟩,⟨(R u121 Z2126 121),Z6761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7492 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5481 u91 91),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2320 u46 46),(R Z6923 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3323,(R (R Z4346 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4498,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 Z1280 121),(R Z5817 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R (R Z7005 u46 46) u95 95),Z2402,Z2402⟩,Z3413⟩,⟨⟨(R u65 Z214 65),(R (R Z4904 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u103 Z1803 103),Z6284,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2725 53),(R Z7164 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3694⟩,⟨⟨(R u4 Z555 4),(R (R Z4999 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u103 Z2012 103),(R Z6638 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2908 u88 88),(R Z7395 u52 52),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3884⟩,⟨⟨(R u68 Z1012 68),Z5227,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2198,(R (R Z6789 u46 46) u80 80),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7623 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4650 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1367,Z5998,Z1367,Z1367⟩,⟨Z2463,(R (R Z7056 u74 74) u88 88),Z2463,Z2463⟩,Z3489⟩,⟨⟨Z281,(R (R Z4923 u15 15) u79 79),Z281,Z281⟩,⟨(R u68 Z1860 68),(R (R Z6334 u46 46) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R Z7206 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3758⟩,⟨⟨(R Z650 u78 78),(R (R Z5034 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z2050,(R Z6716 u80 80),Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u117 Z1065 117),Z5297,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2236,(R (R Z6835 u46 46) u92 92),Z2236,Z2236⟩,⟨Z3231,(R (R Z7716 u52 52) u92 92),Z3231,Z3231⟩,Z4222⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z6122 u74 74) u88 88),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7078 u46 46) u74 74) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩,⟨⟨(R u4 Z352 4),(R (R Z4945 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z7283 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3803⟩,⟨⟨(R u65 Z849 65),(R (R Z5050 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z6742 u74 74),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4073 u15 15) u79 79)⟩,⟨⟨Z1130,Z5393,Z1130,Z1130⟩,⟨(R u106 Z2272 106),(R Z6888 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7819 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4795 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u1 Z1672 1),(R Z6190 u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R (R (R Z7116 u52 52) u74 74) u88 88),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4964 u15 15) u79 79) u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1966,(R (R Z6526 u52 52) u92 92),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z7318 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3860⟩,⟨⟨Z950,Z5134,Z950,Z950⟩,⟨(R u106 Z2167 106),(R Z6768 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3026 121),(R (R Z7518 u46 46) u92 92),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨Z1186,(R Z5493 u91 91),Z1186,Z1186⟩,⟨Z2330,(R (R Z6935 u80 80) u92 92),Z2330,Z2330⟩,Z3337,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4590,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1310 u30 30),Z5837,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7023 u46 46),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3422⟩,⟨⟨Z228,(R (R Z4909 u15 15) u79 79),Z228,Z228⟩,⟨(R u4 Z1822 4),(R (R Z6302 u80 80) u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R Z7173 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3718⟩,⟨⟨(R u4 Z563 4),(R (R Z5022 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u103 Z2021 103),Z6656,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2920 57),(R Z7403 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨(R u53 Z1030 53),Z5234,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2210,(R Z6795 u92 92),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7656 u46 46) u88 88) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,Z4163⟩⟩,⟨⟨⟨Z35,Z4667,Z35,Z35⟩,⟨(R Z1420 u32 32),Z6018,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2482,(R Z7062 u74 74),Z2482,Z2482⟩,Z3505⟩,⟨⟨Z310,(R (R Z4930 u15 15) u79 79),Z310,Z310⟩,⟨Z1871,(R (R Z6342 u52 52) u80 80),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7242 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩,⟨⟨Z663,(R (R Z5038 u15 15) u79 79),Z663,Z663⟩,⟨(R Z2054 u39 39),(R Z6720 u92 92),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2940 121),(R (R (R Z7432 u52 52) u80 80) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4050 u15 15) u79 79)⟩,⟨⟨Z1076,(R Z5302 u114 114),Z1076,Z1076⟩,⟨Z2240,(R (R Z6852 u46 46) u95 95),Z2240,Z2240⟩,⟨(R Z3235 u64 64),(R (R Z7723 u46 46) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4238⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z6142 u74 74),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2585,(R (R Z7084 u74 74) u92 92),Z2585,Z2585⟩,Z3585⟩,⟨⟨(R u68 Z373 68),(R (R Z4949 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1945 u46 46),(R Z6462 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),(R (R Z7288 u46 46) u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3826⟩,⟨⟨Z882,(R (R Z5054 u15 15) u79 79),Z882,Z882⟩,⟨(R Z2105 u42 42),(R (R Z6746 u52 52) u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7472 u52 52) u80 80),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R (R Z4086 u15 15) u79 79)⟩,⟨⟨Z1137,Z5402,Z1137,Z1137⟩,⟨(R u106 Z2284 106),(R (R Z6897 u46 46) u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7833 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4875 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1706,Z6214,Z1706,Z1706⟩,⟨Z2701,(R (R (R Z7126 u52 52) u74 74) u92 92),Z2701,Z2701⟩,Z3641⟩,⟨⟨Z493,(R (R Z4971 u15 15) u79 79),Z493,Z493⟩,⟨Z1970,(R Z6582 u95 95),Z1970,Z1970⟩,⟨(R u117 Z2847 117),(R (R Z7344 u92 92) u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3868⟩,⟨⟨(R Z967 u91 91),Z5162,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2179 106),Z6774,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3037 121),(R Z7573 u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4110 u15 15) u79 79)⟩,⟨⟨Z1198,(R Z5505 u91 91),Z1198,Z1198⟩,⟨Z2344,(R Z6950 u95 95),Z2344,Z2344⟩,Z3353,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4606,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1344,(R Z5958 u74 74),Z1344,Z1344⟩,⟨(R u103 Z2438 103),(R Z7037 u74 74),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3428⟩,⟨⟨Z250,(R (R (R Z4915 u15 15) u79 79) u114 114),Z250,Z250⟩,⟨(R u4 Z1833 4),(R Z6318 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7186 u52 52),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3733⟩,⟨⟨Z599,(R (R Z5026 u15 15) u79 79),Z599,Z599⟩,⟨(R u103 Z2026 103),Z6664,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2927 57),(R (R Z7412 u80 80) u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u53 Z1041 53),Z5283,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2221,(R (R Z6820 u88 88) u95 95),Z2221,Z2221⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7675 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4686 u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1471 u30 30),(R Z6042 u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2491,(R (R Z7066 u52 52) u74 74),Z2491,Z2491⟩,Z3540⟩,⟨⟨(R u4 Z335 4),(R (R Z4934 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1903 117),Z6370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z7260 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z5042 u15 15) u79 79) u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u103 Z2058 103),(R Z6729 u52 52),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2944 121),(R (R Z7438 u80 80) u92 92),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R Z1101 u30 30),Z5312,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2250,(R Z6870 u46 46),Z2250,Z2250⟩,⟨(R u128 Z3245 128),(R (R Z7772 u46 46) u95 95),(R u128 Z3245 128),(R u128 Z3245 128)⟩,Z4247⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1566,(R (R Z6154 u46 46) u74 74),Z1566,Z1566⟩,⟨(R Z2637 u52 52),(R (R Z7096 u74 74) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1954,(R (R Z6478 u46 46) u88 88),Z1954,Z1954⟩,⟨(R u53 Z2808 53),(R (R Z7296 u80 80) u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3832⟩,⟨⟨(R Z914 u114 114),Z5071,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6751,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7479 u46 46) u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z1152,(R Z5477 u91 91),Z1152,Z1152⟩,⟨Z2313,Z6910,Z2313,Z2313⟩,⟨(R u128 (R u96 Z3309 96) 128),(R (R Z7844 u46 46) u52 52),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4884 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u106 Z1740 106),(R Z6234 u80 80),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2714 u114 114),(R (R (R Z7143 u52 52) u74 74) u95 95),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3651⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4975 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1974,Z6608,Z1974,Z1974⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7379 u46 46),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3876⟩,⟨⟨(R u4 Z973 4),Z5176,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6780 u80 80),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7582 u92 92),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩,(R (R Z4114 u15 15) u79 79)⟩,⟨⟨Z1235,Z5570,Z1235,Z1235⟩,⟨(R u106 Z2379 106),(R Z6967 u46 46),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3373,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4486,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1270 121),Z5809,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2391 106),(R Z6979 u88 88),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3385⟩,⟨⟨(R u65 Z208 65),(R (R Z4890 u78 78) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1787 u39 39),Z6272,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2721 53),(R (R Z7159 u46 46) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3677⟩,⟨⟨(R u4 Z548 4),(R (R Z4994 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u103 Z2008 103),Z6630,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u128 Z2896 128),(R Z7390 u52 52),(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z3881⟩,⟨⟨(R u4 Z987 4),(R Z5220 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2194,(R Z6786 u80 80),Z2194,Z2194⟩,⟨(R Z3102 u92 92),(R Z7602 u95 95),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (R Z4119 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4638,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R Z5985 u92 92),Z1353,Z1353⟩,⟨Z2454,(R (R Z7049 u46 46) u74 74),Z2454,Z2454⟩,Z3471⟩,⟨⟨(R Z276 u78 78),(R (R Z4920 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1854 68),(R Z6328 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z7197 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3741⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5031 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z2042,(R (R Z6694 u46 46) u52 52),Z2042,Z2042⟩,⟨(R u121 Z2932 121),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4035 u78 78)⟩,⟨⟨(R u117 Z1059 117),Z5289,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2232,(R (R Z6827 u52 52) u88 88),Z2232,Z2232⟩,⟨(R u128 (R u94 Z3199 94) 128),(R (R (R Z7701 u46 46) u92 92) u95 95),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4722,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 Z1481 94),(R Z6106 u74 74),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7075 u74 74) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3551⟩,⟨⟨(R u4 Z346 4),(R (R Z4940 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6406 u92 92),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2760 53),(R Z7274 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),(R (R Z5047 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2070,(R (R Z6739 u74 74) u95 95),Z2070,Z2070⟩,⟨(R u57 Z2950 57),(R (R Z7454 u80 80) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R u94 Z1122 94),(R Z5326 u91 91),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u106 Z2269 106),(R Z6884 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3295 128),(R Z7806 u52 52),(R u128 Z3295 128),(R u128 Z3295 128)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6174 u80 80),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2660,(R (R Z7112 u74 74) u88 88),Z2660,Z2660⟩,Z3609⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1963,(R Z6514 u92 92),Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R (R Z7303 u46 46) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3854⟩,⟨⟨Z935,Z5084,Z935,Z935⟩,⟨(R u121 Z2128 121),(R Z6762 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),(R (R Z7508 u46 46) u88 88),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨(R Z1178 u88 88),(R Z5483 u91 91),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2321,(R Z6928 u46 46),Z2321,Z2321⟩,Z3325,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4502,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1282 u91 91),Z5819,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2404,(R Z7006 u95 95),Z2404,Z2404⟩,Z3417⟩,⟨⟨(R u65 Z218 65),(R (R Z4905 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u103 Z1808 103),(R Z6286 u52 52),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2726 53),(R (R Z7165 u52 52) u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩,⟨⟨(R u4 Z557 4),(R (R Z5000 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u103 Z2013 103),Z6642,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2914 57),(R (R Z7399 u80 80) u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3885⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5228,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2200,(R Z6790 u80 80),Z2200,Z2200⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7624,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4651 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1398,Z6006,Z1398,Z1398⟩,⟨Z2472,(R (R Z7057 u74 74) u92 92),Z2472,Z2472⟩,Z3491⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4925 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u68 Z1862 68),(R (R Z6336 u46 46) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z7221,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3759⟩,⟨⟨Z653,(R (R Z5035 u15 15) u79 79),Z653,Z653⟩,⟨(R Z2051 u39 39),Z6717,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u121 Z2937 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5299 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2237,(R (R Z6837 u52 52) u92 92),Z2237,Z2237⟩,⟨(R Z3232 u64 64),(R Z7718 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4226⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z6126 u74 74) u92 92),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7079 u74 74) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3579⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1925,(R Z6434 u46 46),Z1925,Z1925⟩,⟨(R u117 Z2782 117),Z7284,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R (R Z5051 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),(R Z6743 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z7459 u52 52) u80 80) u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R (R Z4074 u15 15) u79 79)⟩,⟨⟨Z1131,Z5396,Z1131,Z1131⟩,⟨Z2274,(R (R Z6890 u74 74) u92 92),Z2274,Z2274⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7823 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4868 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,(R (R (R Z7119 u74 74) u92 92) u95 95),Z2697,Z2697⟩,Z3633⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1967,(R Z6570 u95 95),Z1967,Z1967⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7323 u95 95),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3861⟩,⟨⟨Z956,Z5135,Z956,Z956⟩,⟨(R u106 Z2173 106),(R Z6770 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3027 121),(R (R Z7520 u52 52) u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R (R Z4106 u15 15) u79 79)⟩,⟨⟨Z1189,(R (R Z5498 u91 91) u114 114),Z1189,Z1189⟩,⟨Z2334,(R Z6940 u80 80),Z2334,Z2334⟩,Z3341,(R Z4365 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1319 94),(R Z5841 u114 114),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u103 Z2429 103),(R Z7027 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3424⟩,⟨⟨Z236,(R (R Z4912 u15 15) u79 79),Z236,Z236⟩,⟨(R u4 Z1825 4),(R (R Z6304 u80 80) u88 88),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z7175,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u103 Z2023 103),(R Z6658 u46 46),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2921 57),(R Z7404 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5279 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,(R Z6797 u95 95),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7657 u88 88) u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4672,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1447,(R Z6022 u52 52),Z1447,Z1447⟩,⟨(R u128 Z2483 128),(R Z7063 u74 74),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3527⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u53 Z1879 53),Z6350,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R (R Z7244 u46 46) u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5039 u15 15) u79 79),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z2055 u39 39),(R Z6722 u95 95),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2941 121),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4052 u15 15) u79 79)⟩,⟨⟨Z1088,Z5308,Z1088,Z1088⟩,⟨Z2241,(R (R Z6854 u52 52) u95 95),Z2241,Z2241⟩,⟨Z3237,(R Z7724 u92 92),Z3237,Z3237⟩,Z4242⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z6146 u74 74),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2613,(R (R Z7086 u74 74) u95 95),Z2613,Z2613⟩,Z3586⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z4950 u15 15) u79 79),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R Z1948 u46 46),(R Z6466 u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2805 u114 114),(R Z7290 u52 52),(R Z2805 u114 114),(R Z2805 u114 114)⟩,Z3827⟩,⟨⟨Z885,(R (R Z5055 u15 15) u79 79),Z885,Z885⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6748,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R (R Z7475 u46 46) u80 80),Z2999,Z2999⟩,(R (R Z4087 u15 15) u79 79)⟩,⟨⟨Z1146,(R Z5424 u91 91),Z1146,Z1146⟩,⟨Z2293,Z6903,Z2293,Z2293⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7835 u52 52),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩,Z4310⟩⟩,⟨⟨⟨Z175,(R Z4876 u78 78),Z175,Z175⟩,⟨Z1712,(R Z6218 u46 46),Z1712,Z1712⟩,⟨Z2709,(R (R Z7139 u74 74) u95 95),Z2709,Z2709⟩,Z3642⟩,⟨⟨(R Z514 u15 15),(R (R Z4972 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1971,(R (R Z6594 u52 52) u95 95),Z1971,Z1971⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7349 u46 46) u92 92),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3873⟩,⟨⟨(R Z968 u91 91),Z5164,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6775 u46 46),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z3039 121),(R (R Z7574 u46 46) u88 88),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4111 u15 15) u79 79)⟩,⟨⟨(R Z1203 u32 32),(R Z5506 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2346,Z6952,Z2346,Z2346⟩,Z3355,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1346,Z5966,Z1346,Z1346⟩,⟨Z2439,(R (R Z7038 u74 74) u80 80),Z2439,Z2439⟩,Z3452⟩,⟨⟨Z251,(R (R Z4916 u15 15) u79 79),Z251,Z251⟩,⟨(R u4 Z1836 4),(R Z6320 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z7189 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩,⟨⟨Z609,(R (R Z5027 u15 15) u79 79),Z609,Z609⟩,⟨(R u103 Z2027 103),(R Z6666 u52 52),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2928 57),(R (R Z7414 u80 80) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u53 Z1043 53),Z5285,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2222,(R Z6821 u88 88),Z2222,Z2222⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7676 u52 52) u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4690 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1472 u30 30),(R Z6054 u88 88),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u128 Z2492 128),(R (R Z7069 u74 74) u80 80),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3545⟩,⟨⟨(R u4 Z339 4),(R (R Z4935 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1905 117),Z6374,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5043 u15 15) u79 79) u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u103 Z2059 103),(R Z6734 u74 74),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2945 121),(R (R Z7439 u80 80) u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u94 Z1107 94),(R Z5318 u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2252,(R Z6872 u52 52),Z2252,Z2252⟩,⟨(R Z3263 u95 95),(R Z7779 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1568,(R (R Z6156 u46 46) u74 74),Z1568,Z1568⟩,⟨Z2639,(R (R Z7098 u74 74) u95 95),Z2639,Z2639⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1957,(R Z6482 u88 88),Z1957,Z1957⟩,⟨(R u53 Z2810 53),(R (R Z7298 u80 80) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩,⟨⟨(R Z915 u114 114),Z5072,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2121 121),(R Z6755 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R (R Z7481 u52 52) u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4094 u15 15) u79 79)⟩,⟨⟨Z1154,(R Z5478 u91 91),Z1154,Z1154⟩,⟨(R Z2316 u46 46),Z6912,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u128 (R u96 Z3310 96) 128),(R Z4337 u91 91)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4885 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u106 Z1743 106),(R Z6246 u88 88),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2715 u114 114),(R (R Z7148 u46 46) u74 74),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3670⟩,⟨⟨(R Z543 u91 91),(R (R Z4976 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1975,Z6610,Z1975,Z1975⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7384 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3877⟩,⟨⟨(R u4 Z976 4),Z5177,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z6781 u80 80) u88 88),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z7584 u46 46) u92 92),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩,(R (R Z4115 u15 15) u79 79)⟩,⟨⟨(R u57 Z1239 57),Z5571,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2380 106),Z6968,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3375,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4490 u114 114),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 Z1271 121),Z5812,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2398 u78 78),(R (R Z6980 u52 52) u88 88),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3388⟩,⟨⟨(R u65 Z212 65),(R Z4896 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u103 Z1797 103),(R Z6278 u46 46),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2722 53),(R (R Z7161 u52 52) u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩,⟨⟨(R u4 Z551 4),(R (R Z4997 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u103 Z2010 103),Z6632,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u128 Z2899 128),(R Z7392 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z3882⟩,⟨⟨(R u68 Z999 68),(R Z5221 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2195,(R Z6787 u80 80),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7618,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1358,(R Z5986 u92 92),Z1358,Z1358⟩,⟨Z2459,(R (R Z7051 u52 52) u74 74),Z2459,Z2459⟩,Z3472⟩,⟨⟨(R Z279 u78 78),(R (R Z4921 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u68 Z1857 68),(R Z6330 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R (R Z7198 u46 46) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3754⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5032 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z2044,(R Z6702 u52 52),Z2044,Z2044⟩,⟨(R u121 Z2933 121),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4038 u78 78)⟩,⟨⟨(R u117 Z1062 117),Z5290,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2233,(R (R Z6830 u92 92) u95 95),Z2233,Z2233⟩,⟨(R u128 (R u94 Z3200 94) 128),(R (R (R Z7703 u52 52) u92 92) u95 95),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4726,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1499 u95 95),(R (R Z6110 u74 74) u80 80),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7076 u74 74) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3566⟩,⟨⟨(R u4 Z347 4),(R (R Z4943 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u117 Z1914 117),(R Z6414 u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z7278,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3792⟩,⟨⟨(R u65 Z843 65),(R (R Z5048 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2072,(R Z6740 u74 74),Z2072,Z2072⟩,⟨(R u57 Z2951 57),(R (R Z7455 u80 80) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R Z1125 u88 88),Z5388,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2270 106),(R (R Z6886 u74 74) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3296 128),(R Z7810 u52 52),(R u128 Z3296 128),(R u128 Z3296 128)⟩,Z4286⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1659,(R Z6176 u80 80),Z1659,Z1659⟩,⟨Z2661,(R (R Z7113 u74 74) u88 88),Z2661,Z2661⟩,Z3610⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1964,(R (R Z6518 u46 46) u92 92),Z1964,Z1964⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7304 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3858⟩,⟨⟨Z938,Z5086,Z938,Z938⟩,⟨(R u106 Z2163 106),Z6766,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3014 57),(R (R Z7510 u52 52) u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z5485 u91 91),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2322,(R Z6933 u80 80),Z2322,Z2322⟩,Z3327,(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1288,Z5822,Z1288,Z1288⟩,⟨Z2407,(R Z7014 u52 52),Z2407,Z2407⟩,Z3418⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1815,(R Z6294 u80 80),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R (R (R Z7168 u46 46) u52 52) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3699⟩,⟨⟨(R u4 Z560 4),(R (R Z5001 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u103 Z2014 103),(R Z6646 u52 52),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2917 57),(R (R Z7400 u80 80) u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3886⟩,⟨⟨Z1023,(R Z5229 u114 114),Z1023,Z1023⟩,⟨Z2202,(R (R Z6791 u52 52) u80 80),Z2202,Z2202⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1415 u32 32),Z6010,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7059 u74 74) u95 95),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R Z304 u39 39),(R (R Z4928 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u68 Z1863 68),(R Z6338 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),(R Z7223 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3761⟩,⟨⟨Z654,(R (R (R Z5036 u15 15) u79 79) u114 114),Z654,Z654⟩,⟨(R Z2052 u39 39),Z6718,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2938 121),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z5300 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2238,(R Z6850 u95 95),Z2238,Z2238⟩,⟨(R Z3233 u64 64),(R (R Z7719 u46 46) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 Z1535 94),(R (R Z6134 u74 74) u95 95),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2581 u52 52),(R (R (R Z7080 u52 52) u74 74) u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3581⟩,⟨⟨(R u68 Z361 68),(R (R Z4947 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1931,(R Z6442 u52 52),Z1931,Z1931⟩,⟨(R u117 Z2783 117),(R Z7285 u52 52),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3809⟩,⟨⟨Z859,(R (R Z5052 u15 15) u79 79),Z859,Z859⟩,⟨(R u57 Z2100 57),(R (R Z6744 u46 46) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2976 121),(R (R Z7466 u52 52) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4076 u15 15) u79 79)⟩,⟨⟨Z1134,Z5399,Z1134,Z1134⟩,⟨(R u106 Z2280 106),(R (R Z6892 u74 74) u95 95),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u128 Z3301 128),(R Z7827 u46 46),(R u128 Z3301 128),(R u128 Z3301 128)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4869 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,(R (R Z7123 u74 74) u92 92),Z2699,Z2699⟩,Z3635⟩,⟨⟨(R Z464 u42 42),(R (R Z4967 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1968,(R Z6574 u95 95),Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R Z7328 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3862⟩,⟨⟨(R Z964 u91 91),Z5136,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z2174 106),Z6772,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3028 121),(R (R Z7537 u52 52) u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z1192,(R Z5501 u91 91),Z1192,Z1192⟩,⟨Z2336,(R (R Z6942 u46 46) u80 80),Z2336,Z2336⟩,Z3351,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1338 u74 74) u92 92),Z5852,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u103 Z2432 103),Z7028,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3425⟩,⟨⟨Z243,(R (R Z4913 u15 15) u79 79),Z243,Z243⟩,⟨(R u4 Z1827 4),(R (R Z6306 u80 80) u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z7179 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩,⟨⟨(R u4 Z566 4),(R (R Z5024 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u103 Z2024 103),(R Z6660 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2922 57),(R (R Z7407 u46 46) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u53 Z1033 53),Z5281,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2216,(R Z6809 u95 95),Z2216,Z2216⟩,⟨Z3158,(R Z7662 u88 88),Z3158,Z3158⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4678 u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1469 u30 30),(R Z6030 u74 74),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u128 Z2486 128),(R (R Z7064 u46 46) u74 74),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3531⟩,⟨⟨(R u103 Z323 103),(R (R Z4932 u15 15) u79 79),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1893 u39 39),(R Z6354 u88 88),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2753,(R Z7257 u95 95),Z2753,Z2753⟩,Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5040 u15 15) u79 79),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2056,Z6724,Z2056,Z2056⟩,⟨(R u121 Z2942 121),(R (R Z7436 u80 80) u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4053 u15 15) u79 79)⟩,⟨⟨(R Z1098 u30 30),Z5309,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,Z6864,Z2242,Z2242⟩,⟨(R u128 Z3242 128),(R (R Z7727 u46 46) u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩,Z4245⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z6148 u74 74),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R Z2634 u52 52),(R Z7087 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3589⟩,⟨⟨Z387,(R (R Z4951 u15 15) u79 79),Z387,Z387⟩,⟨(R Z1949 u46 46),(R Z6470 u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z7294 u80 80),Z2806,Z2806⟩,Z3829⟩,⟨⟨Z911,(R (R Z5056 u15 15) u79 79),Z911,Z911⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6749 u80 80),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7476 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z1150,(R Z5473 u91 91),Z1150,Z1150⟩,⟨Z2295,Z6904,Z2295,Z2295⟩,⟨(R u128 Z3307 128),(R (R Z7838 u46 46) u52 52),(R u128 Z3307 128),(R u128 Z3307 128)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4882 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1734 u42 42),Z6222,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2710,(R (R Z7140 u74 74) u95 95),Z2710,Z2710⟩,Z3644⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4973 u15 15) u79 79) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1972,Z6602,Z1972,Z1972⟩,⟨Z2859,(R (R Z7351 u52 52) u92 92),Z2859,Z2859⟩,Z3874⟩,⟨⟨(R Z969 u91 91),Z5170,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6776,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z3050 u91 91),(R Z7575 u88 88),(R Z3050 u91 91),(R Z3050 u91 91)⟩,(R (R Z4112 u15 15) u79 79)⟩,⟨⟨(R Z1207 u32 32),(R Z5507 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2347,(R Z6957 u52 52),Z2347,Z2347⟩,Z3357,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1347,(R Z5970 u80 80),Z1347,Z1347⟩,⟨(R u103 Z2441 103),(R Z7040 u74 74),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3456⟩,⟨⟨Z264,(R (R Z4917 u15 15) u79 79),Z264,Z264⟩,⟨(R u68 Z1848 68),(R Z6322 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R (R Z7191 u80 80) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3737⟩,⟨⟨Z644,(R (R Z5028 u15 15) u79 79),Z644,Z644⟩,⟨(R u103 Z2028 103),Z6678,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2929 57),(R Z7418 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z5286 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2224,(R Z6823 u88 88),Z2224,Z2224⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7678 u46 46) u88 88),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4692 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1473,Z6082,Z1473,Z1473⟩,⟨(R u128 Z2494 128),(R (R (R Z7070 u74 74) u80 80) u88 88),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3547⟩,⟨⟨(R u4 Z340 4),(R (R Z4936 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 Z1907 117),(R Z6386 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R Z7262 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3784⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5044 u15 15) u79 79) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z2060 103),(R Z6735 u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2946,(R (R (R Z7440 u46 46) u80 80) u92 92),Z2946,Z2946⟩,(R (R (R Z4061 u15 15) u79 79) u91 91)⟩,⟨⟨(R u94 Z1110 94),(R Z5320 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2259,(R Z6874 u46 46),Z2259,Z2259⟩,⟨(R u128 Z3291 128),(R Z7788 u95 95),(R u128 Z3291 128),(R u128 Z3291 128)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1571,(R Z6158 u74 74),Z1571,Z1571⟩,⟨Z2648,(R (R Z7103 u46 46) u74 74),Z2648,Z2648⟩,Z3595⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1959,(R (R Z6486 u52 52) u88 88),Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7300 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩,⟨⟨Z917,Z5079,Z917,Z917⟩,⟨(R u121 Z2123 121),Z6759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R (R (R Z7484 u46 46) u52 52) u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4095 u15 15) u79 79)⟩,⟨⟨Z1167,(R Z5479 u91 91),Z1167,Z1167⟩,⟨(R Z2318 u46 46),(R Z6917 u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u128 Z3311 128),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4887 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u106 Z1749 106),Z6262,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2716 u114 114),(R (R Z7150 u52 52) u74 74),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3671⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4977 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1976,(R Z6614 u46 46),Z1976,Z1976⟩,⟨(R Z2883 u64 64),(R Z7386 u52 52),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3878⟩,⟨⟨(R u4 Z978 4),(R Z5202 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2189,(R (R Z6782 u80 80) u92 92),Z2189,Z2189⟩,⟨(R Z3075 u64 64),(R (R Z7586 u52 52) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u57 Z1242 57),Z5691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2385 106),(R Z6975 u88 88),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3376,Z4418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22950 ok22950)
