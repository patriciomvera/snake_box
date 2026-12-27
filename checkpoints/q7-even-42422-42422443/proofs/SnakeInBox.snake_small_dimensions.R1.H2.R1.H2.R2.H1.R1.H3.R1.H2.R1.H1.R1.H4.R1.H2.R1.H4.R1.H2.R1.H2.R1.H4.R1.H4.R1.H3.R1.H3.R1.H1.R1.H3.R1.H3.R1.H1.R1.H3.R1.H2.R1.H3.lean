import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s15264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 104463671476246) (lf 90117) (lf 90117)) (lf 91277957943850287122169894) (lf 69825364451415) (lf 3408255)) (node (lf 9887797121270329483268) (lf 103916399583387) (lf 7584194605) (lf 112159112216652)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 1720444884831944766) (lf 138550143057966)) (node (lf 10847144904496058220550) (lf 113813078204559) (lf 3350935) (lf 16912449638))) (node (node (node (lf 1597579) (lf 127554489745446) (lf 1597579) (lf 1597579)) (lf 62126769446959) (lf 1585318752055656528) (lf 13691314252)) (node (lf 5435957263) (lf 103916399665325) (lf 7584211023) (lf 125353251864666)) (node (lf 2080563215) (lf 13490512069) (lf 3260685) (lf 113262180548666)) (node (lf 11879653543) (lf 941365585509941392) (lf 3490127) (lf 113258154115150))) (node (node (node (lf 1237127) (lf 127555697705016) (lf 1237127) (lf 1237127)) (lf 31339638464533) (lf 1908841) (lf 1032197)) (node (lf 10134659219) (lf 69823216607263) (lf 811091) (lf 112160789856286)) (node (lf 105014031999119) (lf 1679437) (lf 3162395) (lf 1032256)) (node (lf 12550791339) (lf 48934106488855) (lf 3514795) (lf 5682272792713718054926))) (node (node (node (lf 1646745) (lf 114362497499206) (lf 1646745) (lf 1646745)) (lf 12819161239) (lf 909387) (lf 95666438012974)) (node (lf 1677910037) (lf 11806208975238779568176) (lf 1007707) (lf 11543461932)) (node (lf 11476967587) (lf 8707854109071898132620) (lf 3457327) (lf 835670)) (node (lf 130304812916909) (lf 8389369947) (lf 3252619) (lf 108861181181966)))) (node (node (node (node (lf 548871) (lf 8191210137324945391642) (lf 548871) (lf 548871)) (lf 131403519221927) (lf 69825364418591) (lf 3539327)) (node (lf 1171471) (lf 104466155389082) (lf 8389501005) (lf 112159112495180)) (node (lf 102815008776339) (lf 109964519030918) (lf 3416479) (lf 112162266251316)) (node (lf 1384489) (lf 8781650092566125297806) (lf 3178821) (lf 1032304))) (node (node (node (lf 172037) (lf 107763951239216) (lf 172037) (lf 172037)) (lf 62126769446929) (lf 107598678076773038304280644) (lf 704519)) (node (lf 401425) (lf 138551150198964) (lf 8523735119) (lf 9060728922)) (node (lf 6375596047) (lf 15638012101) (lf 3244303) (lf 12483166266)) (node (lf 15637749925) (lf 6107619411) (lf 3211609) (lf 8456634458))) (node (node (node (lf 1187975) (lf 108864268189756) (lf 1187975) (lf 1187975)) (lf 103916265447573) (lf 66528037642343) (lf 86870478995486)) (node (lf 1243006692703223812) (lf 105015911243935) (lf 8389599349) (lf 125354929586206)) (node (lf 855771350710796430) (lf 51132458639373) (lf 3211553) (lf 13691043916)) (node (lf 33538393350181) (lf 8120901719) (lf 3424615) (lf 8191029986742780477454))) (node (node (node (lf 1812045835) (lf 122060555403356) (lf 1812045835) (lf 1812045835)) (lf 1515577) (lf 109412288176133264657432618) (lf 98964972961844)) (node (lf 204821) (lf 1613893) (lf 14020088513050675347548) (lf 138550008840236)) (node (lf 88253503491431971867082756) (lf 44535523139599) (lf 3424565) (lf 1032278)) (node (lf 8707655931444491223180) (lf 16913244364) (lf 3449251) (lf 96766955749396)))) (node (node (node (node (lf 286739) (lf 114360215797796) (lf 286739) (lf 286739)) (lf 105015105872015) (lf 14966964382) (lf 11543830572)) (node (lf 6420178585566483398790) (lf 68723839311931) (lf 15906676941) (lf 113258758094926)) (node (lf 102265185853586) (lf 5973286983) (lf 3178761) (lf 125356405981236)) (node (lf 7046766631) (lf 5436465229) (lf 3293509) (lf 86867459096606))) (node (node (node (lf 1220741) (lf 120958090969136) (lf 1220741) (lf 1220741)) (lf 97318457409704) (lf 129757943210180) (lf 15301910628)) (node (lf 14026940559) (lf 35738356244527) (lf 13577312605488510992464) (lf 1135032459349426276)) (node (lf 34636696870927) (lf 1663051) (lf 3227925) (lf 13690830912)) (node (lf 3154485291) (lf 14832672917) (lf 3440987) (lf 13959454800))) (node (node (node (lf 1187973) (lf 120958896275516) (lf 1187973) (lf 1187973)) (lf 103366442524820) (lf 15638233288) (lf 86870479323166)) (node (lf 12147957909) (lf 4362592317) (lf 8389566517) (lf 138549069316126)) (node (lf 999903581552427150) (lf 121510062301381) (lf 3227941) (lf 13691240524)) (node (lf 59927477723149) (lf 51133398212635) (lf 3285391) (lf 7010456380421731205134))) (node (node (lf 11476770955) (lf 11511308769138242289688) (lf 1958091) (lf 102263507845178)) (node (lf 5973155865) (lf 125907840311491) (lf 114852565098911132447113276) (lf 11677466670)) (node (lf 125906229502117) (lf 52232104501263) (lf 3277113) (lf 983130)) (node (lf 1433647) (lf 8523604059) (lf 3391869) (lf 6493947550754970746902)))) (node (node (node (node (lf 1138823) (lf 101166210285606) (lf 1138823) (lf 1138823)) (lf 8781505959233624260750) (lf 778321) (lf 12080701492)) (node (lf 1187857) (lf 35738221977645) (lf 15906480301) (lf 125353251864662)) (node (lf 2080595991) (lf 7047028805) (lf 3326217) (lf 138550545711156)) (node (lf 3825606697) (lf 7583965257) (lf 3342663) (lf 1135019264605519936))) (node (node (node (lf 188423) (lf 104465953177656) (lf 188423) (lf 188423)) (lf 3959857203) (lf 57731273252903) (lf 1106040)) (node (lf 1204243) (lf 69823350956063) (lf 13577312604388730732592) (lf 94568603549726)) (node (lf 122606218076311) (lf 13758980291) (lf 3211543) (lf 835648)) (node (lf 3959775243) (lf 14765555860) (lf 3318163) (lf 8560136003903971360780))) (node (node (node (lf 1253521) (lf 120959030493246) (lf 1253521) (lf 1253521)) (lf 12819308695) (lf 909421) (lf 94566926385196)) (node (lf 84023517438318590189256710) (lf 35738222010417) (lf 1693419988130267192) (lf 102266124582956)) (node (lf 1297071879068254224) (lf 130306155323533) (lf 3309863) (lf 138552290541646)) (node (lf 97318390292621) (lf 104576584816600607743361050) (lf 3457393) (lf 96766553096206))) (node (node (lf 1155085) (lf 94905178124558541550665754) (lf 1941613) (lf 125353251864640)) (node (lf 12416393365) (lf 47834058006599) (lf 139104060407996) (lf 11677679662)) (node (lf 8412526040113757855876) (lf 122609573945543) (lf 3440955) (lf 15301804132)) (node (lf 34637904994319) (lf 6376054815) (lf 3506557) (lf 84672461881366))))) (node (node (node (node (node (lf 155653) (lf 122055857782806) (lf 155653) (lf 155653)) (lf 91277957943850287122169870) (lf 69825364451407) (lf 3441023)) (node (lf 774698310208405636) (lf 104466222637226) (lf 8389501029) (lf 1026932874152804428)) (node (lf 50031738707987) (lf 98531217821732469624815622) (lf 14093884496544365527102) (lf 11677974574)) (node (lf 11745435815) (lf 122609439662223) (lf 3375425) (lf 1032294))) (node (node (node (lf 1597587) (lf 101166881374256) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 827491) (lf 13825531982)) (node (lf 139277) (lf 139100906021045) (lf 7584210991) (lf 8926396506)) (node (lf 4228112407) (lf 14027399367) (lf 3326221) (lf 12482953274)) (node (lf 12416524455) (lf 114912791199888) (lf 3424599) (lf 7516930134))) (node (node (node (lf 1368199) (lf 104466221613116) (lf 1368199) (lf 1368199)) (lf 33538661720085) (lf 62129454243941) (lf 1089662)) (node (lf 10403094675) (lf 11732417495893935505438) (lf 811059) (lf 113260301500446)) (node (lf 122606218043535) (lf 44535388921869) (lf 3244315) (lf 113263388508236)) (node (lf 12550758563) (lf 52232641372183) (lf 3457381) (lf 6493929531958414721038))) (node (node (node (lf 1646761) (lf 122059079008326) (lf 1646761) (lf 1646761)) (lf 1564823) (lf 909355) (lf 837768495663366196)) (node (lf 204823) (lf 1597507) (lf 1007675) (lf 125355869110316)) (node (lf 93469629776035) (lf 8707854107422429315212) (lf 3211569) (lf 917590)) (node (lf 103915460010125) (lf 68725718605901) (lf 3375481) (lf 114358739402766)))) (node (node (node (node (lf 155659) (lf 122056126218266) (lf 155659) (lf 155659)) (lf 105015240155279) (lf 1827022) (lf 10603446277)) (node (lf 81604190059559036492267526) (lf 1548349) (lf 8389500973) (lf 1135019265209892940)) (node (lf 102815008776331) (lf 113263121064070) (lf 3514795) (lf 113261777895476)) (node (lf 2751782949) (lf 8781650092566125265038) (lf 3195205) (lf 16912449656))) (node (node (node (lf 303109) (lf 108863462883376) (lf 303109) (lf 303109)) (lf 91880723694654925561987088) (lf 107598678076773038304280612) (lf 1106006)) (node (lf 663569) (lf 138551150198956) (lf 8523735087) (lf 125353251881060)) (node (lf 6375858207) (lf 14564335817) (lf 3326223) (lf 12483231802)) (node (lf 12416589993) (lf 14832836805) (lf 3277145) (lf 11811971120))) (node (node (node (lf 1253511) (lf 8560226102284798001212) (lf 1253511) (lf 1253511)) (lf 101716973625493) (lf 66527500754985) (lf 86870344810526)) (node (lf 10182836929063844724740) (lf 12819226783) (lf 8121131109) (lf 10604036126)) (node (lf 999886538786652302) (lf 100344827939109294114947140) (lf 3244321) (lf 13691125836)) (node (lf 26941055082509) (lf 12691900403601495359512) (lf 3457383) (lf 82472901722126))) (node (node (node (lf 1812062219) (lf 127558247841886) (lf 1812062219) (lf 1812062219)) (lf 66524816023605) (lf 1958125) (lf 102263507386426)) (node (lf 3825410069) (lf 11953832472922519257092) (lf 14020088513050675347516) (lf 11543756844)) (node (lf 88255274378863047984037892) (lf 52232238784583) (lf 3178809) (lf 15301640282)) (node (lf 8707709976289488486540) (lf 1826911) (lf 3187075) (lf 103364025614356)))) (node (node (node (node (lf 548883) (lf 122056797306916) (lf 548883) (lf 548883)) (lf 7010555477762724118670) (lf 778333) (lf 11678031918)) (node (lf 7600770206283894702214) (lf 33539064504365) (lf 15906676909) (lf 113258624172110)) (node (lf 102265185853578) (lf 7047028807) (lf 3211529) (lf 12080431156)) (node (lf 3288670245) (lf 5436465225) (lf 3342661) (lf 86869875015710))) (node (node (node (lf 1351813) (lf 122057602613296) (lf 1351813) (lf 1351813)) (lf 97318457409680) (lf 129757943210148) (lf 1089648)) (node (lf 11879456909) (lf 35738356244511) (lf 13577312605488510992432) (lf 8926462054)) (node (lf 52231030431771) (lf 6107537483) (lf 3277077) (lf 704576)) (node (lf 3959791659) (lf 14765719748) (lf 3473755) (lf 78074720927756))) (node (node (node (lf 1253509) (lf 122058407919676) (lf 1253509) (lf 1253509)) (lf 101167217803412) (lf 15638233256) (lf 94566925991980)) (node (lf 810731505810817156) (lf 35738356228145) (lf 7852564533) (lf 10604232734)) (node (lf 532511) (lf 114912724033677) (lf 3162407) (lf 13825163342)) (node (lf 90673421238059478307651620) (lf 104576584825608357357961290) (lf 3375473) (lf 8191048001141289992206))) (node (node (lf 13624254603) (lf 101716906541208) (lf 1958059) (lf 1135009369605242938)) (node (lf 10268893333) (lf 15369609413) (lf 16980476124) (lf 112161863598126)) (node (lf 6641602578041397330052) (lf 100949364644900102929465414) (lf 3309881) (lf 16912449626)) (node (lf 34637904994347) (lf 6376087583) (lf 3416479) (lf 6789095455934860443670)))) (node (node (node (node (lf 1204359) (lf 103365233573926) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 761945) (lf 12483354682)) (node (lf 1140973581) (lf 68723839311925) (lf 1957999) (lf 8926396502)) (node (lf 2080595983) (lf 5973352521) (lf 3178765) (lf 12080627764)) (node (lf 7046832169) (lf 114912858316945) (lf 3457357) (lf 138546787336256))) (node (node (node (lf 319495) (lf 114361557975096) (lf 319495) (lf 319495)) (lf 1482805) (lf 13208364209916567371846) (lf 16912523388)) (node (lf 1543675923) (lf 34638576082975) (lf 958563) (lf 98966650126366)) (node (lf 105014032031887) (lf 13758980235) (lf 3227927) (lf 917568)) (node (lf 11745468587) (lf 120960776175764) (lf 3375457) (lf 103363488743436))) (node (node (node (lf 1384593) (lf 122058542137406) (lf 1384593) (lf 1384593)) (lf 12416508055) (lf 893027) (lf 94566926450732)) (node (lf 10256777031044749778950) (lf 4362575929) (lf 1693419988130136120) (lf 11543248940)) (node (lf 1335331) (lf 121509793800333) (lf 3375405) (lf 13825458254)) (node (lf 103915728511141) (lf 104576584825607806998102042) (lf 3482023) (lf 103363622961166))) (node (node (lf 9887652990688889487364) (lf 94905178124558541550600218) (lf 7584194661) (lf 8926396480)) (node (lf 14563877013) (lf 56630151012419) (lf 139104060407996) (lf 125356003328046)) (node (lf 1368103) (lf 114912858267791) (lf 3473723) (lf 138553766936676)) (node (lf 34637770743823) (lf 8523604047) (lf 3539325) (lf 96767089967126))))) (node (node (node (node (node (lf 90119) (lf 96767358402586) (lf 90119) (lf 90119)) (lf 97318524510351) (lf 69825364451359) (lf 3473791)) (node (lf 918813498284261508) (lf 104466222637210) (lf 7315693645) (lf 112159112347724)) (node (lf 10404224882845061103626) (lf 113812943986883) (lf 14093884496544365527102) (lf 102266661453876)) (node (lf 11745419427) (lf 8191291231262545068174) (lf 3522881) (lf 983152))) (node (node (node (lf 7158066364012550996100) (lf 103365904662576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 62126769446957) (lf 843875) (lf 704517)) (node (lf 3288473613) (lf 139100906021037) (lf 8523735143) (lf 8926462042)) (node (lf 6375596055) (lf 14564270279) (lf 3162383) (lf 12482986042)) (node (lf 11879653541) (lf 114912791167120) (lf 3490135) (lf 8456454230))) (node (node (node (lf 1630343) (lf 8560172059089269456956) (lf 1630343) (lf 1630343)) (lf 93091568025198314593337380) (lf 66527500755045) (lf 1032199)) (node (lf 10403111059) (lf 12819325103) (lf 679987) (lf 10603905054)) (node (lf 122608365592727) (lf 42336231399437) (lf 3277083) (lf 13690912844)) (node (lf 1417261) (lf 12617996333166656897046) (lf 3359079) (lf 6789077437138304417806))) (node (node (node (lf 7379454317793767374980) (lf 120960238452816) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1368215) (lf 811051) (lf 98964972503092)) (node (lf 3825410071) (lf 4765294659) (lf 2072701) (lf 11543642156)) (node (lf 1351717) (lf 8707854109071898083468) (lf 3244337) (lf 983126)) (node (lf 6936768500368374268044) (lf 8389369933) (lf 3408249) (lf 122055320911886)))) (node (node (node (node (lf 286731) (lf 96768029491236) (lf 286731) (lf 286731)) (lf 131403519221903) (lf 14966964382) (lf 10603446279)) (node (lf 81605370651179753903570950) (lf 35738222026805) (lf 7315497005) (lf 113258758062158)) (node (lf 837756402512576650) (lf 4899528773) (lf 3547567) (lf 12080300084)) (node (lf 3288670247) (lf 8781650092016033906830) (lf 3227973) (lf 1032312))) (node (node (node (lf 565253) (lf 114361021104176) (lf 565253) (lf 565253)) (lf 91882494649641645491159056) (lf 130307766132901) (lf 737287)) (node (lf 9731956877) (lf 138551150149804) (lf 7449731119) (lf 125353251962980)) (node (lf 17044242358287) (lf 15638077641) (lf 3178773) (lf 138550948364346)) (node (lf 15637815465) (lf 14832836757) (lf 3359067) (lf 11812167728))) (node (node (node (lf 1384583) (lf 114361826410556) (lf 1384583) (lf 1384583)) (lf 103915996881045) (lf 66528037642341) (lf 86870479028254)) (node (lf 1243022085866012676) (lf 35738356260921) (lf 8121131061) (lf 10604118046)) (node (lf 999903581552459926) (lf 100344827939109294114947084) (lf 3277089) (lf 13691191372)) (node (lf 33538393350157) (lf 14564262040) (lf 3359083) (lf 6493947546356924235790))) (node (node (lf 9597722763) (lf 66524816023593) (lf 1941707) (lf 1026922978548154426)) (node (lf 466969) (lf 97926681079912863791333380) (lf 14020088513050675216444) (lf 98967723868206)) (node (lf 88255274414891845003001860) (lf 44535523106831) (lf 3211577) (lf 835674)) (node (lf 8707709974640019669132) (lf 6376087639) (lf 3219847) (lf 122055723565076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127554355527716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8781505959783715651726) (lf 6376071249) (lf 11678048302)) (node (lf 7600842263877932630150) (lf 68723570860085) (lf 16980484301) (lf 113258758389838)) (node (lf 102264984453258) (lf 5436416069) (lf 3227913) (lf 12080513076)) (node (lf 3825541157) (lf 7583965263) (lf 3162439) (lf 86869875048478))) (node (node (node (lf 1613957) (lf 127555160834096) (lf 1613957) (lf 1613957)) (lf 97318457376912) (lf 127558718357668) (lf 1106032)) (node (lf 14026940557) (lf 69823350956091) (lf 13577312605488510795824) (lf 138547391594598)) (node (lf 87421577519247) (lf 6107553867) (lf 3326229) (lf 737344)) (node (lf 3959808043) (lf 14765719700) (lf 3490139) (lf 90169349013516))) (node (node (node (lf 1384581) (lf 127555966140476) (lf 1384581) (lf 1384581)) (lf 103366241058964) (lf 15638003880) (lf 918828890909671468)) (node (lf 1237015) (lf 4362592313) (lf 66527500640313) (lf 95669054717996)) (node (lf 532505) (lf 130306960662733) (lf 3227943) (lf 13825261646)) (node (lf 90673421238059478307651596) (lf 104576584825608357357961242) (lf 3408241) (lf 91268994875406))) (node (node (lf 10403045515) (lf 1531963) (lf 1663147) (lf 8926183488)) (node (lf 12416393367) (lf 8412634141899923931268) (lf 16980476092) (lf 113261375242286)) (node (lf 8412490009117514285188) (lf 100949364644900102929465358) (lf 3359035) (lf 1032282)) (node (lf 34637904994343) (lf 6376054863) (lf 3441021) (lf 7010456384819777716246)))) (node (node (node (node (lf 1204363) (lf 104464745218086) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 761937) (lf 1105984)) (node (lf 139279) (lf 68723839311917) (lf 7584211047) (lf 8926462038)) (node (lf 4228112411) (lf 7047094345) (lf 3195149) (lf 12482773050)) (node (lf 7046897705) (lf 114912791199944) (lf 3490125) (lf 113255738163278))) (node (node (node (lf 581639) (lf 118759604551736) (lf 581639) (lf 581639)) (lf 33538930286629) (lf 13208364209916567371814) (lf 16912449543)) (node (lf 1812111379) (lf 69823216705583) (lf 958547) (lf 102265185058846)) (node (lf 122606218076303) (lf 13893198019) (lf 3277079) (lf 983104)) (node (lf 12550774955) (lf 52232775721031) (lf 3473761) (lf 114358605185036))) (node (node (node (lf 1646737) (lf 127556100358206) (lf 1646737) (lf 1646737)) (lf 1515687) (lf 893003) (lf 1135001673023848492)) (node (lf 10256777031044682629126) (lf 4362575921) (lf 1024123) (lf 112161729380396)) (node (lf 2617548835) (lf 8707854109071898132676) (lf 3457325) (lf 737366)) (node (lf 97318390243469) (lf 1810525) (lf 3359091) (lf 8191210130727875624974))) (node (node (lf 9887797105876965343236) (lf 94905178115550791936065562) (lf 8389533805) (lf 8053587973)) (node (lf 14564139161) (lf 56630687948871) (lf 1720444884832075870) (lf 11677859886)) (node (lf 10846892702916925472774) (lf 122609573945487) (lf 3522875) (lf 15301853284)) (node (lf 34637770711055) (lf 8523603999) (lf 3359103) (lf 101165136543766))))) (node (node (node (node (node (lf 155655) (lf 103364428267546) (lf 155655) (lf 155655)) (lf 97318524477583) (lf 69825364418639) (lf 3506559)) (node (lf 918828891648401540) (lf 103366643761306) (lf 7315693613) (lf 112159112429644)) (node (lf 10404368998033136959498) (lf 927851487757353094) (lf 3195139) (lf 12080119860)) (node (lf 783718705347707014) (lf 8781587041621250719886) (lf 3547567) (lf 16912449648))) (node (node (node (lf 106501) (lf 104465416306736) (lf 106501) (lf 106501)) (lf 62126769446953) (lf 57731139018789) (lf 1089622)) (node (lf 5435957261) (lf 139100905971885) (lf 7449927759) (lf 8926511194)) (node (lf 4228112399) (lf 14027399365) (lf 3211535) (lf 12483084346)) (node (lf 12416524453) (lf 114912656949392) (lf 3178841) (lf 8456634454))) (node (node (node (lf 79791760605869320014184452) (lf 107764756545596) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 93091568025198314593337364) (lf 57731273498665) (lf 1106046)) (node (lf 1220629) (lf 12819325087) (lf 13651140117477859147826) (lf 10603937822)) (node (lf 122608365592719) (lf 44535388872717) (lf 3178785) (lf 13690945612)) (node (lf 24741897609229) (lf 1777753) (lf 3408231) (lf 7010438366023221690382))) (node (node (node (lf 1006739467) (lf 122059750096976) (lf 1006739467) (lf 1006739467)) (lf 104465954029718) (lf 614443) (lf 98964972896308)) (node (lf 5972893719) (lf 13356277955) (lf 68727329366109) (lf 11543707692)) (node (lf 55528894341157) (lf 1695823) (lf 3260721) (lf 16912449622)) (node (lf 8707709976289488486564) (lf 16980353229) (lf 3424633) (lf 127552879132686)))) (node (node (node (node (lf 548875) (lf 103365099356196) (lf 548875) (lf 548875)) (lf 105015105904783) (lf 1826974) (lf 10604306462)) (node (lf 113811198828687) (lf 35738222026797) (lf 16980484325) (lf 113258623877198)) (node (lf 86871821664394) (lf 5436416071) (lf 3383707) (lf 12080332852)) (node (lf 3825541159) (lf 1712209) (lf 3260741) (lf 16912466044))) (node (node (node (lf 1155205) (lf 118759067680816) (lf 1155205) (lf 1155205)) (lf 797232803100295312) (lf 128108474179749) (lf 1106010)) (node (lf 11879456911) (lf 1564735) (lf 16040714415) (lf 125353252028516)) (node (lf 52228882915351) (lf 15638143177) (lf 3195157) (lf 12483280954)) (node (lf 15637881001) (lf 14564237461) (lf 3391835) (lf 12617277500))) (node (node (node (lf 1646727) (lf 118759872987196) (lf 1646727) (lf 1646727)) (lf 103366442524836) (lf 66527500738601) (lf 86870345105438)) (node (lf 12147925139) (lf 35738356260913) (lf 8389566565) (lf 10604183582)) (node (lf 999903581552459918) (lf 114912724082829) (lf 3195173) (lf 138552156323916)) (node (lf 33538124849165) (lf 52233044189211) (lf 3457387) (lf 6789095451536813932558))) (node (node (lf 10403029131) (lf 11511056563710483300376) (lf 1941675) (lf 102263507779642)) (node (lf 729113) (lf 11953940559313576148996) (lf 14020088513050138345532) (lf 102266258800686)) (node (lf 125906229436579) (lf 52232238784527) (lf 3227961) (lf 917594)) (node (lf 8707709976289488437388) (lf 6376087631) (lf 3375485) (lf 127553281785876)))) (node (node (node (node (lf 1597573) (lf 96768163708966) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 778329) (lf 12080685108)) (node (lf 7600842271574514024582) (lf 68723570860077) (lf 16980484269) (lf 9060434006)) (node (lf 1302559) (lf 5973286981) (lf 3260681) (lf 12080578612)) (node (lf 7046766629) (lf 7583965261) (lf 3211591) (lf 112156226453568))) (node (node (node (lf 122887) (lf 103366441533496) (lf 122887) (lf 122887)) (lf 97318323159184) (lf 129757741613220) (lf 1089656)) (node (lf 14027202705) (lf 69823350956079) (lf 13577312605488242360368) (lf 138547391594608)) (node (lf 105014032031895) (lf 13893214411) (lf 3162391) (lf 15301640256)) (node (lf 3959775267) (lf 14497120404) (lf 3539291) (lf 96766418878476))) (node (node (node (lf 1646725) (lf 114361960628286) (lf 1646725) (lf 1646725)) (lf 12819308711) (lf 128108407095464) (lf 1026915281966759980)) (node (lf 10256524826167014998022) (lf 4362592305) (lf 1693419988130267224) (lf 98967589650476)) (node (lf 532497) (lf 121510062301325) (lf 3260711) (lf 13825343566)) (node (lf 90673421238059478307602444) (lf 104576584825608357357895706) (lf 3441009) (lf 7674638246268285353998))) (node (node (lf 13624270987) (lf 94905178124558541550665770) (lf 130857723052202) (lf 8926216256)) (node (lf 14563877015) (lf 1630279) (lf 16980345020) (lf 11677646894)) (node (lf 8412526037914533249156) (lf 114912858300559) (lf 3391803) (lf 15301656676)) (node (lf 26941189316623) (lf 8523604055) (lf 3473789) (lf 8191048005539336503318)))) (node (node (node (node (lf 1335435) (lf 122056931524646) (lf 1335435) (lf 1335435)) (lf 62125695688749) (lf 729169) (lf 13690830855)) (node (lf 3288473615) (lf 68723570810925) (lf 8523751535) (lf 9060728918)) (node (lf 6375596059) (lf 7047159881) (lf 3244301) (lf 112162668904506)) (node (lf 11342766245) (lf 941365585509941392) (lf 3457359) (lf 113258154082382))) (node (node (node (lf 1171591) (lf 122058139484216) (lf 1171591) (lf 1171591)) (lf 33538930286613) (lf 13208364209366475784230) (lf 16912539772)) (node (lf 1812127763) (lf 69823216705567) (lf 958515) (lf 10603724830)) (node (lf 122608365592731) (lf 13893197963) (lf 3293463) (lf 16912449600)) (node (lf 11745452195) (lf 52232775720983) (lf 3490145) (lf 127552744914956))) (node (node (node (lf 1384601) (lf 114362363281476) (lf 1384601) (lf 1384601)) (lf 1515671) (lf 892971) (lf 1026916381478387758)) (node (lf 711652314142883974) (lf 4362543153) (lf 1040507) (lf 11543429164)) (node (lf 11208532131) (lf 8117504253868195217548) (lf 3522861) (lf 15301640278)) (node (lf 103915728511117) (lf 6241869901) (lf 3424627) (lf 104463134605326))) (node (node (lf 81000834017446539126980612) (lf 105016045559963) (lf 7584194637) (lf 8926462016)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 11677925422)) (node (lf 88859811084653856798556166) (lf 131405666967695) (lf 3277119) (lf 983142)) (node (lf 61027123585039) (lf 52232909938767) (lf 3383707) (lf 103364159832086))))))
set_option maxRecDepth 524288 in
private def p15264 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x179222ac1af08a916c62c585b09153064428a409780ea025a00ac0150a4d0d76248835c91431254279489f80ea024a270c3df066613822f6c3df0bd921fe1f2887b891213a2439c49105e610c22f9c4c909120f8c2f988a109d117fe24a83e709e517ce1d483e30bdb0ccc1e945eb866a0f4a2f4c3c909ad179e0d684548bc306c4234438588e20e122bec4e30af908ce26e823288b7137422d45db89ba21ea2ecc4df10e5174620185848b8b138c43f45c18072238a2dcc42511cd169626f889e89c31384468442989ba236a13dc4e304f5108e21184288877109421d416b805605aa0b6c02b02d905a6015816885db00b417642eb805a0baa177c02d05dd01fe013807e80f7009c03d407d804e01f2040c0270101036601c80d881bb00e406e40db8072036a06bc03901ad032e01480ca811700dc045408d806e02320bfc03b02fd060601d818082fb00ec0be40cd80520332064c02901910c0601e8300860700f418142ff807a0bfa280c4df0a0110f6212843c8b1f17fc2e2458d8ba2163a2abc5d10aad14862e885208acf17442b345878bc216322aac5e10aa914ee2f0853a8a631784298455f8b0e157a2cec5c10b4916662e0859c88d3176c23445938bb617622c5c5e90bcd15a62f485688b0316042c945598b0216622a9c5b90ab100562f680148a3317b42c545138bd6154a023c519008d144628980468a0f144402340158a0e00522d7c405057e040413c84c509be09ec23384630a0618042f985af07b509de271827684f3138c13c427d89c609f2274c4dd09d113be26e84ee87af13841eb43db89c20f6a1e9c4e107a50f5627083d487b313841ec442b884610aa44ec1a1113922460de88ba910312bc4544175833e05d23dac03111210036018800c830f010c0c34309808a0c22183c045060d0c2e022830a810b00bc04240d38062034a04ac03f0129025e01f809681bf010406f4091807e0242049c03f0125021e017808682e700cc0b94179806605e20bbc03302ed0bd601a82f4839b13744404077807e01da0e4c1cd03921ed2436c84d083e213a2d0c83705be2092282c4df09520dd4282886d0b4101de058837700ee024a40ec48702ce074a0fbc7df03ee207247ac0190036043a479c73f02a61b42478c2bd095617f626e85fc91df133c24184eb89ba13aa2aec5db0ab913b626e84ec90ff06d443f489f875210041ea45fd89d6227c2fe459f8bb6167a476c40109f923ae2fd850d05c123a644685828b87176c2e148e7894a10ea28ac5e10a2a011a472c0f500c914de2f58536917b0f8445e48df91be14ea297c5ed0a5d238e05d80d88f3f0fb41f783f10f3d1e863d283f50f411e761fb83fb0f3923862a385258bd6149246fc5e10a9514762f6851c8aa317842a848dd81620192438c87105c1044e07e80648223044c00e81108afb09ec2be83da91b7122c14e84ee8afb15f42c385b68b4717a42d148d9816e019246bc5870af9172e2ed85ca91ab087410145fd8bfa22ba469c88d0bdd23461d483ed07a5233e271810107e60f5a466c0b7074e018c11b443f884a10fa465c4a509f9232617e843a918f110c25948c588a6230e0d582728a8317ac2a048c18a9a145e28b80468adf17842b745738b7215ca2f8c3a90789143e24f850e8b9f127c27e44698b9e11a2284c5090be122ce2708333091222ca1c4c08f07110d76179835c8a1f143c27e48bf837a228a2d6c5ff0b5916fe23084fc8a07137c281450f89ba17f4300850f0a1217bc2d788be8a17142c2df48bf87ae0f5422e84bd09d10cfe1638288867b0fa44344285858e0a12119c48b117e13f2118c23300b608c2012c33f067a009227fc4df094a13fa45fc8a509dd173628785cd08d116d628585b4917b100c26f88bd09d217bc28785fd0b0922f620183350952137c25e84fd07460f4a19dc5f30b5d0ce619d833900490e8e1d185ae91770a9424b81e68b37176c2cd48b9896622de2f885f30ba922d643785d29127126444948b38c0214242d785fd0a1e17bc1f184e9097a0f4a458c49f115f137c27f48ad844a12d2455c48f086522a604781c105920852453c4931125229644f85fc8b9317a42e4443f85fa10fa2d9c4690b66176c2e748a3858e0a0a27ec4df09f922862d6889f8bfe17ba2b0c5db0ac1145e2e88516913b010c1048186913700cc0cf815f02ed226629785ed0a91225e0518158912b00c407c806482eb057c0ba4893837a11da0d1c04303460192006c0c301a500060068001032a05a2448c0c301f2034a2efc3230bbb0de41d245958932079a2bac27f0219020e01780828a9f17b42a744f18bd61652263c48f09e91196196806488b7116c27885ef0a1e15d42ee827708ca131a22dc45b08be131c13b85df0bd215e2447c4af071922362ff85749117222c21043a38a1218021cec39d00ba0e8a2c2c4df095213f2286c50d0b09222e43785ba85e30bc4012488982e2221e179843691031344245829f09d515de26f88810a1e17bc43d85770a121804280487b84f212fc43d48858c02220e2f985769103137c2fe850090ff08e413b487d83820a0a43dc27b08be13aa43cc4df0b5a16bc28785090bde1804274845909f921de1e48875899a09ac26d4873843a12ac15b82e109fe21c62c1886f8bfe17f2436c50b0c0d114e02c805f046d1146228806308a5) (q (ReplayFast.packedGroup 6 0x3c428a4a0f805a161c28a800905d528360598a00941702bc468438d88e611d41c64a09816a0d5c4af454d823626ea232c5670a9906b60d6846486a702d41a94a0786fa02c41cf4979844212ca4a2c9d7017e251210bc05d12f1084e10b84730425080e2518202940b0a0c23784fa94070f044244a0180de020a4ffc47d131927f626486fe82d302ec0b4496581c225924fdc06713f5221e248888693f7026c03e49f982ba05f24fbc2e5061a0baa4ecc06b13b107be01380ab01c6046401c81ee92af050c4ab49f586460dec183435386a602124d6c0b5135907be28b853d01ad07960f2846f03dd27ce1bd83a493c703f44f1432f865e0f324f8c353073d27be034807c93db06bc032427181ca067406b8271137f15cc29f416981c226fc0b44535868e14d24f5c067013602324f4c325060d279e03680ad0109279609a89d28ca31944327806493c706bc13949e186560f324b6c03d12d9148e09c89d28027004c00583490a4601f24efc34900f92776195896092c700f417288f88f6b049406e424981d2258a039c2490f6901c6038807308ed276e0fe808a91ff067c47f49d986da02324ebc12d128d25f6014897c86030b9421c830093ab04ec46849d381ee176a4e8c0ad01050dde1bb837f08ed273e19583a6939b13242754955856a25524e5c2a712d10816102820d08ed272609c85da938f0f0406c49c5817a090406549c38056039c01c831f126127060ca82d504dd05b60c5815d02d926fe49a80c891fb0c841c188fc88cb02dc2324207840e061c00f8094937b00b418b8516937701ac04541e783ce07b40598084929b02744a64081868e029c04049b9847e03ac06549b781c205a605d80d6802300440b449b5815a01b404849a7934e05624d9c033005e07b24d8c0a3135f01a403d49ad86ae02124d5c73d0e6e111439c49a980da0252030c06100c609ca4c8c47b1321241e0798906934f151c29b80d681a7021400e80d28eef1124226877692af0df44ab477f87da0ea41ea46178c2e186403247798ef21e14221877e93330c9c05a8353074d09e6300888304f125de05a897689a702d41cf424589a6109c1224993865a02dc1d24265807209943e54943892610c2483c0c101a5099601d82650fa916ae2c685aa91ff057c0b941c383860a0a464c0fb00191bf61d483da82cf059c37e48b7854613d237fc8ff09f9109621288c88deb241c45b86fa82cf059c38146ed8bee164c25846d5871e1104258442b889a135a11ec23d0855059e378849f132613f430085090dfe1c0430285930aba166c0b386ed0de60e5c23f84b50436089436a8497037a07ac27d807907ba26641a646ed893e264c27e86050aba164c30085090dfe1c040b381d7892a269a0b3c28b054a0a8c36a86ed044a120437d84b508820e3c1ca83970dea1bcc24a833702ce075c03c8942934f0f9c27d49a5834a08ba4d1c8af08c609da4d0c4d90b16175a4cfc22503a51bee24082250965059e0b2816708661bea4cec49f056a254a4cdc5b50bf213ba474c8e905c1266619986f8932f127c23f8397096126560d9827693270fc437c4991893e11344c288ae9113126444448e38c0a180c2e1858b085613640b288e29313263c302494b9296180a37fc47d0dfe13244c484e8931f164c259498d89a20a54275498b916a13f24c4c3e10df1261e17983b88bc3124c2f04985916a12c24c1c1fd02f925ce03680ad010602144ab80910ab30cdc25789728a571564295436581ee037a1afc36508da0d7a29ac30d05ca032429a82ea82ff10e40bf4981892610ca4bfc027014e141a4bec5110a5e03221c5c32d074d0e161c2838a8a470bac2c0852292f7017c1e6497980b20f324bbc357074d25d605a83a49253017c49449738932248229ac5810a6925c6031805b074922e623e88b892df1064416496d862614524b5c47d09a20a6c2754969892e13ea4b3c195005600e4072851692cb02ec0644963817a03224b0c379060d257e037808492bb019c046807d12b714742934959819624d406c4945928a14a22a1c0bf020e036429d854292af01b4056809292ab21bc457495389c6254c2348605115d254e2618951915e253e4428276917322e4274494d8242038c4a380bf0a5214ec06c494b8b161362486c4011219252605f80d6928f01ac04649458a76035a4a1c3e706c125060da8202927f162c301493d853a1c1a49dc29b0db524e645284ee926f032c49ac52f0a7124ce03a810e9263065c28b492f899213b2496c5210a6524ae11c828d04f124a602c8234924f0b140e08288924b145c2d583ca8bb7031406f42b382020acc14885da9247125c27a45c58b6a181c15f8500842b0a542e241bb83760852490c1bb08ed247e24584e88bc305c421944ad895a17821e2c3c90789247626884ec918323040ac491b8a2a14a248cc4c910fd245e23a81ea822309fc088491582e2124c21b4913854613ea488c28f036609ea487c4af08ed243626488789217120c26784e8921306f4141490789160a74275487990f20f4c22e846109d2229427e490588b213f22dfc86f0b7e0f4a481c5b507a924061e384d691ff229427548fd85ce0c1a2cbc5970a320bb247dc33b07a523e61758581008d23de24784f28b1f163c2f148e783820862471c269049d236e247843091a301d404848bb8a12) (ReplayFast.packedGroup 6 0xfac01f804507420ffc34a888f04321aa416583f30ca10ffe1d0869f07fe1aa210cc043007e11d4238821887430e84201868d08021a42201c40708061a5a1d0c045008600fc1f584af071a086416583a10c931024202869687431924200864c864302c41d042f586420bd24d3c1091311252e19189f287430c8c1bd83a0826304c44dd45c38232038c4d3423d889a127c24185cf0c0a27f44a585c304790bfe17282fe925b028c124892d13dd27561878516815f02bc4ea4a938a2214744f74a91817a25f2547c11b138d2566070895891a703844694543879e0f0c2a14a11862228424adc95b00f52a3607d89e095170f841ef874e94f3030453c4a898ee60f943a349af8a3a26ba543c0eb032a090413749d584162752542c52f0491033605e80cc9507078c4d4417d831e05f2232c0ed015211941154443888a110c3c2410182021b4a540c4d109d529fe2a3815894fb06ac50945d18ba21362475c8eb11dd29ee533874094f3050c1b24a6782a61b4a531c78d0efa11143c149a18f061e342248788931f028c46ec0e902b121a619588dc90cb219420c8868921b20b440881cb0f79218e53385e290c30a4427747e38752243225dc7e306e22182169c86710c60db43f242cf871212ec53142cd899211f424f82d3131e0b34167881c931f0b4c264847d093e22c44d0860505b2263a169c47d09920b4c4e647a387ee0fc43d148d5836223520e8c1d100f5272616e82d71085253e07a89c890f712ac4a747dd854621f2261c3e310f5130608d87dc89770c8c184445b898212ec261845a929f17f445784bf129d29de23e84ea84fb12fc13e4a4f8b6a181c15a850094971ffc09087da894f21bc2d683a90802293c476443f894e10fa43cc3a9080221e250fc335143d265626284bd05220ad450d8a4b132a13aa52cca590e5d094e019803104a51e863cf87a08b2b06f41508594917720a4213880c8ba322ec4e642d3893e17dc2fa85ef0b26162c43784b309b20b4c45845bf8b5a16fa1d1c3a30ba10e0623a8381043121ae228886a94eb0a7439e4a73893e140a52fc21f040528762218a5e8ae3145c2b8826e8b4b100450e85a489530cd4254494b9296173a4bcc5f70b2625e2538c92d12c927b619689ec94df1f94090880294db09ac26684d8895312a447d4a6b87ee173a534c3e11215299e4378a3e941b019c04541df83be28324b4c2a512d120e616b8838921f070448745eb87520ffc2f545bd8b7a1082469c0bb12f90afe15f88d2945f0a4451741bf856e06fa471c4cb11c50d3619983df06992996074897c86c30e3c1b0448f891e28d2531c08f111d298625083950961297e24e84b094bb11343be48db85d2110446d49598176256252dc1b504ed2966148878e89c70a3438c42f585ce0bd21e8c3d109c5295e1ca84b494ab0e5c23f84b49203127c258446588ca05621d9c87305e6110448083b289c7138c0d9848108d110ae265842a94a7162c2bc4a21892e2882528c3c90841234e2d7888511a5293e23083da8bdb0fc42f6442588921092526c3fb072a1082525ca1b0bf924ce09e893289d311f4274489583562252524c041007e052245bc32d073d11be151828308de22da523c449087529162d28a43874623b24a8c49f11d9237e15e84ab036a25420a8c08f02a111ce46f80da838711cc0f541879446070c0c342078342081a2bbc2b50aed2906427885509aa20da2adc9550ab5176613585d8830b03cc0c24a3f856e28ea51ec08f042522b624088ac947712ac45749a3893e11f42fe45d9853217622bcc5790c06268a512c26b14490a06140847694730a9448449378176038449b4921892e2482218c221086128de11084a3096928d601a8033086d04060808774890f251c0768486928308842518423023625020f3c49d03cd10f624e8449087924de49b80d69467112426c4487863a246a211c2b1036a09ea1afc4870b86157421181d505d201e41af4423890e108a474c28f11d20a4a518c033005e07921a1c343096928be14786e8945b0a845114a2b837a0a8414341ed854224220f3c449096501be0f3806f03d928a605980868863128c25942f1892210c4178843294470b1443e4a13816e08da502c48103a90ca624981db086610dc19485e685e305bc1784389895e0e224c4c1c105920a2247dc8ed0752100447d86008b9b17342e941bf844226220c2c0c101bd058e0df818502c525e625189789343252c4584989893e11ec458844d131126562f784631445234e2028500918f0884463481d934212ca2afc81d0abe17ea10ac98d11a60852149c239052626524b1c30d12c516ae18885aa93b30c7c509497988fa25e24a2c12d1289270607189c083df02fc0f749c581d627124e3c0a113b10c0618c830092bb039c4e34207815e081a49dc09b12b905fe0c8817e853f0a7c49d4177835205da4e8c2a314091096253842492c30c8c4b045c181c21702377c1670ddd26a603689d084cb00dc13240ad815a26a20bac03302e9289e257808f0431289614d822111d625aa511c88d04ed288615384f4943f100c1eb4a1d8746140a50dc45908be2542089c1ab022516ae07382e507820bbc2d583ca94330c8c1bc830a942f018c02e8234942b018c02e8236913f0644213816b82ba05aa217c0b106fa04f444f4177885e05da509c19d1423))) (q (q (ReplayFast.packedGroup 6 0x139e271879507da1e4a271c3f707e21e42107c79f041d137e3fb81210fa5083e3ce87a080ef083c03b8476897b117425e84e707a509ee4018259107d06d60da82bd04f509de11c828d04ed110e10d84428687127c0d98225056a0a3c4aa820312a6174c1a144dd8912266c27044bf856a22bc442892a890f028c2474469817626e222dc3f109f90ffe14a83fe88470aec1f88902876b0fc42804369818e0ed215dc3f10c0e1402101c1b3093e08942ad8a04840312fc53b40a188b606d426e847d0946088427785f70bde17ec2b0859308d222342868203040228dc218842305760b8405083690322121a26cc47d127229aa037c4a511d9002e24981bd054228ac0b8888900dd000e00580030142246c0464001800221a2178c00105e1044e0008112835b00040d640258002009219cc0010671068e00081a280cb000403244cb895616920e5c7bb0396203a245c0010656236221ac03d086909f6245827c891f02fc2e14485807a284210cc3df04310e06257838085ff0c3417f4483831627e223dc09d0a99115e04d8a0c85770aec4a043478902267a02bc32d0bb9003e0168962800b0d1c507851f00fa00140078056886b02ac4ea442b8856216c09387e4885704ac09487de884f0b5441b43ff8a12220c11c898d08be09da1f7c5c5119d09f60d9829704fa13aa1ecc06b013a047c29685250a82251c1f78106877702c41d243b9800227b21dbc0271525036608c80d8837f1dec3c7873f0f0e06fc380429f853e24f436b42ef85ca0c34177435386a626b41dd4255811e12bc16488e684a7028c4f7422b879210aa10cc39709c20fb42d685bb14a1008e01080230229085616f883883e70c5c17541e5805624c20e7c45d09dd071e000804111c9015e0168347062a23e202ac97912d501463f3885d03fa208201ac4d109d100ce1d483d8805f20943db81cf101900063218633000200d40f281bf005e123c318400183ca07cc30285930002014402a8235005e123c01a84ab006619ec33c847b089a12cc10f865300ae28c44488665038e0a2c0e641f3806a12ac51f867511da19da0f2c02f091e00d433f87850d5e1acc23d82b70956231c45a84fe839b08e446f402f805e18ea0e3c035005e19c433582190cc6132c135886309b1015e000805100aa0a9c11a8a30806b00043094031857a0792017c02f0bde21bc0188a6b0c4d00be017803107720f7448584e9099200cc34488870d5d00be1dc83dd006211f4028802f006600d402b8341074e0e5c40887bd039a17dc48c887f038e13bc24286af039e245432d41cd80a2015c0188341074e00bc1cb87bd006a217c1a2803310221ec424f83b907ba073423e84df0002164c23484b1096a110421384350cbe07cc45841cd872e11f40008033006a181430085930a1212c425a81c709de110410d828b086a28c432f821f0cad00c63c284c9000219842558031006600d443f83b70bde1104437843509fa1ab41fb822a8063073401880330d0e199c32c888709321ab424182150002198415b867a842b13440008661095608542fe866f051606f44d941e5836a21ea0e6c0310002014402a86870cb208d401988870d5a133c1ff80010cc200bc0f28595051623c43374031800200c401981cd0cc21a1c44386ad04aa19ec1458253043a0adc22b41cd800200cc33086870cce19ec0d888870536073410e855f0d59121626484d10cd111e62e788a509d111c630285931201115e13488ea888721c42814437893e12ca20ac3f1149e17b2201c49f0df50a4e10d8880848700e446941c7899e21fa0c9c49f08fa1bfa029c2b50525000600082430326071c265864300a6014402a8057002e1a1422288cb0c06162c2f486808487100c32181c70326014c028805500ae005c12186a28807190c0c981c707e218cc121c485093e11341cb89850b9d071e00086890c860ee435283dd06661e1424f88fb0d39064e0c980010c86137c028802f006600d402b82430d5e1a2421b847909261e141d381c70cb5090e3218193000201440178033006a015c121848f086e0ee423c8493074e0f74201868b0caa1a1c264891f093e22e42fa85ef0436162c437890d09ae10542e7440389be00bc019803508060edc35b81c7893e0e5c3de881110be1ec42588345038e17321dbc031006a132448c85f50b16135c1e383b68807197432c8919093e0e5c37642438326000432186830d5a127c23f83970962174c43786a107e2173a0c9c033006a110421a86af0d5a1124355407f87f61612000c4030066221c000807f03261ac422286b48327190c000807f0066221c0c983e10fc61a64115c44d0d35064e351844d0d4101fe01988870d5e110c35940018c6e00cc02a8057110e115c3198033102a00c43f7802f0f7e100c31d8643093e0d040f884c908fa0b3412183b907ba13a445c85f5039602940c9822b0b1615942b184d90aa21474000807e8487132412182410ba1100e018803508050ee601880350771100e1f383b887ff11e4241847d146a1ab21d0c47d09dd0e3614884e2859f023c1c68a26843319b42478672808b019c04d895b1419005e022806504320e84047801707d60c241678385066e0e9a1d0c04500ca0e8402280650d260fbc35343a187e20fec3474219808a019410c86a707fa192a10cc04500ca0fc41f9864e808b) (ReplayFast.packedGroup 6 0x16c1c54295852a0e3439f45578166155a25ac2910c390a5614882950e0d00de0338027006d07e609382d703f2001a1a3c6730ae10b8609b8184848f062c24f8481051e06cc053822512220d1c17084b5032a0c74076823c8407080c1e38239051a15e42b484cd04d6091a0d2c69311fe069451e45f187ba1a322cec4c9134508064418509040218da210c5b50a1616743bf84210d2a17c22f5c6f10df21bdc3778703056a0aec2da81cf0e0213842ff86f28b1f1c7c3a6870904061d422bfc5f905ed138e19a82f682030404397449d90b604944004031852200c2204c8711161101633b82d28713101427142bd857a1272061c0c312650e061c08388880b1014204875c893b1274523429f8cca0a7a2bbc6bb0da20a6c35f44c18aee04ac26045778982047c09487d088cb1afc15a86bc85ef100417b401181c6004216fc2df08c90f961488576839f0a440e74203851a0f92053c28f0405020e45985ce806f00dc053401182460042003c09d0105000e003800281430a44050446583321192089c0b70656044a2b5c2b50e550b0615b82c10d7d155e0ee89a489ff05140c244df827e044226ac6990ad50486090811b02321f12069c05b00be034a1b0c8410fde090440a41f783ee209c40b81fd0fb109be13783610fd109c626a827088ef155c2bf446d8162252a1d2c3230749070e0de8497038611b423b443d809a012c13984fe8877125419b43db899211e21d1c2ad10490da643986d50ccd0d8626f882285ef0ea41ed421f8746287a0eac1ed0462209a0d8c481043e06c40ea42cf890208940f38726857b163c5194079933a12d403c833106c10ac624e8449087a10ec0bd82f7059d091e1b4824681430ac405041b5857a06d22d9c3350b6617aa2fcc0ff067d0cde19b890e8b730a9414243bd88fa132424f8a770dfe17dc2fa85cb0b160ef226bc38f096d0ef622485b9077a135a13cc2b504f2140a1d0c5b50bf20e82265c2b7099506d651d8885036913ce24b84f28d3b198c418448f85aa123a34dc11b12751a660c78199102d130634c811d09811a6640481270fa50b464e4882505a2209a16ec85305ba20ca321c11b0c851a5e42d812310051a56055848e8d2723fc0b08a2689d31964274469188fa1204374447188e229ca347c0b512bd184e04e86128a5714ac2a343db893e290c1ed44238752108a346c49f14890a7e14f873e852f19b438e86db052e1cfa321c09d0c851a2620d882e8cab106c42744ed8e9a0f7c3b844e989d21d2a25ec2cb04cd0f9615a823914a621d21e9c65507c20f943cb41218fe604843e741838306099a0e7c3e1039d0ed627784bd09d9073e4ca82b507e20ed4527860107a614240e746378562296a2d2c60107691686432841d0d11137e120880c83ef07dc0fa81f90fa909be41187fb04de1fa21dbc0b1139d0c0e172830d06050d0e2d284df024a18da06cc0bf01b10b4e1698a6e831711fc1a140d981c603620b5c18b02d508f605183b68267133411e4051904e20140998832808b1f9c3df80510089085610a85a1104d1a2e4b685288d13104c4334687882620ca342c73507c21cfa002c7b91096211405180048d0722c445a84368d0311f44fe45ed8e821cd420087328b2b16542f687688b2b17b42ca467f931612d233bc0b111a112ee33b8119023e200a169c129024a1f2a0e4c1c909760b4a33dc24301d61ff233cc47d08fe1d3a33bc7f9024a202a33ac7fb0246209a339c09d01461eca338c7fb0cdf05a43f446558caa1e62336ca2f0db20a7439642db85b620d22d0c2d5104507ae24c81ea85b7205c21c882a8437086c2d082db104519ae45d88348a9b153408d81190f8516ee2dd88048c9f193c3f444dd87c21372334c3e10d8d199e19b835c8ccb0a7c37482990e31198e5458a888cc3088410f86da8cbf0a6c396465d80c625ea32dc3970d8111b62368916838711ac0e1465989d20e543a146578eee1de232ac3df0f35194e46e865191320922075c0eb12f9193e0748a908c9b134453b464b92e2284a192c3250799190e03586128c7723fc4a1889a8c6f04a43e044b9815212e2239c0e308e605622e1c7d902421fea2ddc1190ff5150e2dd85c3024e048c3e0412f825e150a25cc09d01561f5a25bc4b908b212da319c8310c631074416421b84360b742d04627823627aa309c08d0a4a29fa2fec0b5074d17ee1f087748bdb0fdc1f68774801303a41248a910a6600242c682ea8bbb04640b445d18b8224d44b245cd864a171607b83cc8adb00b447c452b8a6e26da1c8c52b05fd029e05385070a2a149428f89eb072201f22b5c819031a208a041c15911c2022a038ca29010612440384011832a27042b5856d0a6e153c00880d684df03844db89bf04dd170e3fa81210fa116ee08e811b02321f1a2d2c11b0232047c3e4436f94e201ea096c12d02d1072e3ec836d10550726169836f06d61f82002c315000900be01781c9039516561f8875c8b0b1cc41ef87348acb229448f45638e760fce39e87330e6a086439843ef87e60f7c19983ee896311fc2c9859b0696236c258455f8672224a000c03f000105860b081728ab702d419389f08aa302ec3da454d8f9a04843f8414d82920534047840a8a1b20f420f883a89ff0104021826689d7222c53944e9872e0e443ab44e789ce0ff41fc83f30f49)) (q (ReplayFast.packedGroup 6 0x20a2017c7b70ff6045c0518081106604fc01783c1105e0eb433740818146009c3fd80130312045c1e1802f02761f641b889eb0a5214ec2428551024d00be00987fb04d2045c10a84728057003c415801304d2016c08b8135026e04e43ec8215106603b41b8895f0f6e019c309400f905600ac418802f001e0204402400f802603b4418834104d2062408b80b90826106c419882f028a08540078653022102e641880b90d0d00be015883110561a1c08b801304d20d0441887fb01ca024c402802f0fb2016c0a38827042a123c24380ab0f6e20b4036837d03060252017c7fb0312027401780d9129a14e41b386310a3a003c12988290ab61eda017c7fb017e00f40c483c1105e003c4148171075e14b43f485250cf60be44a3402b80561edc1a0882b0026062407680a3005e20b41a8800f105100be415803d022e0c3c11e897f100a149401789eb083210443ec402f9056072c1b5841080570d04415801306ae0d6c416882901da02ac0c4800e8027017c02d80631046068c0d381af102e203441a815d002600bc082882d02d620ac01583410c660d6c414866b05ca0bb42c885890aa613c40bf830103e20d9c05681ca805720b40d7802f034e203402d806300be068c40b86330312016c4af8805005603bc0748127849620ba015c0ab005600ec2838525151e049a0b5c823020a20b405581af002600bc0d3880d0056016c031805f0346205c01d8189048614442a7816d02d6257c40282990762193a14cc835101a20a444f81c5010d05ae4118105105a069c0d7801302da20d40b5835b117505b620e883082d7208c0d78013005e069c406802b00b6018c02f81a3102e00ec082882d0156062412185110a9e045c0b6823b118205ac14c85ff038a0e8a121c0e301de1fec2e6882e820b004c03189751046069c0d78013133219ac414802f106a016c031805f0346205c1b383a70682041441582e50b2e0c02082c01300c6016c4bb80519062177c343402f906a0c7418c882d133220a2009c823034e2034015805b00c6017c0d18817007606bc41a87b7002600bc0288833028a04fc0a387fb100a1f64082831d06320c4c2ed882c820b028c0c4805b00c6141c0f7823d0a4a20b41a0862706ce0e7a028c823035e20d420b882f00a20c6441483ab082620c2028c1170312208c02d806300be068c40b803b034e203401587b70146105c4178013005e0abc28b8511118214cc2a2851d082620c40288805026e0eb4066c7fb04861fa2028c7b700d226c41d687e9017a03344748104805f038c12c87fa80271edc05181a7101a00ac02d806300be068c40b815d035e20d40c48117104e0e343ec802f0ff6050c09a8833100a01a420b882f05ce0efc07487e9075e20a41e7851b0a820eb4418801300a10b9e18e8319062620b4414882b06f60b9c4f443bf871a1f6405188170076141c11e8513068210640c0882d06420b6a017c1170312016c031805f034606bc0d3880d102e05743db8827071a1f64051883501c600bc41789c30a7a036e06d8949077e2014208c13d106500be07180d50f6e028c0d7883500b6018c02f81a3102e069c0c48671101a00ac01d83af10520c6428b85110a7a153c4a4889f100a01cc01743cf8f6e01a405189df075a20c21c6c0a3102e019c4ed85290aaa260a1b2c37d0775092e1d687e880a320144198051079e041a0cfc3b11051061e125863a82ef0d9c4eb4171875e04a64b287e8824f279c3ec4093906218c40498011023f03f44f0411190520ebc3f4410d8156027441680010fb1026612c825b13ca209c40b87d9042607f42f540938d1220c2008c0110132086c0888011012620c204cc0111062007435f8093827e1a1a008c831003a085435f8011010304e43434011842a02043838827104603b400e87fb126e1fa41338093049a20344e080110ade07142a58159112e026450087b68127209412784f7033e061c14b817108a226ac41a40818476007410a86bf01021fa404981390bda20ca049c01d02d21fea040c83111921a2200ec01d0b76170c3fd8125106610bc319801d0b86045c086801d0ff616ec2e181251066030c3f48081003a170c2dd87fb024a20cc217882d022e18dc05d841f105e03f419283ab105614d441440819046045c00e85bb0b86047c3fd8125106610bc41680df00ea024c01c86750c6e107c1c68631105e1edc41883ad09be1fa4128882508d214cc29089670a2e203426a819d02be23fc41a8177038a0204414411f804e04364b987b681bf0c3c18a882b11fa20a200ec117003a20cc094811f02561f644028827030a031412c80750fd2208c086827f04a2209410d823f0e0d02e605580a3013a20b43db89570fb1007608b8365105a00741be8410803b00744178365105a199408b81850172037c07a88230fd200a431b82650fb2027408d8127100a209c13084d502a615c411f84df1049199618b83110bb720a441582e712c10d9600e80c1883e20ba05cc0c5100a04741318826803b045c33286670bb6209c411852306ca201400e80b90182098408d87e9102e13543ec803b012610441be8383105a20ac18780ea81270264055809306fa20b22edc0f7022e20cc08f85db1009199e3328259104d199608e812b100a148c419463781c603a43fd81850fd115e64b987d8871b045c4b9438b8682) (ReplayFast.packedGroup 6 0xde001882f068200dc1db87d8806f003c4028003105e000401b803d93a61fea01bc02b0f6e019c001882f00260eb43f483dd071e028c00e87ad0f560eac4b285d106de20a4296848d068a1494046845707ea12b42de401f80ce01f400f851e8057003c4028093001e20145048011905a000420c8010803f14ec4db400f8002003c051809d003d003e0078013906200042098011881e20ca007c003105e0eb4001882f000218dc00e87e9005202f4124852d0a6614942a080111062004c41983d908321f64416803f01620cac1dd837b105625dc3db8069020e0fb400785d100ca03dc3fd401f8af21eda009c001081d0046001882f003a00043188413065620cc1b287d900d602341b3840c8007007400086cf07921b12000c001105e004c3ec800300222012001c0130fb200ac41680b1003e1edc051802700061474000882f006e1fec0718039022e02fc1298341064220ac188895d0a7a14dc20b85170a8e20cc0ac814706fa0b4445b883502d207940c887e9101a014440b402b80020302004c3410011007e00987d913ce0004417841f105a0d5c20d8830802304f401540038a72000441780370ff6038c00987d9022e036a000c0370ff6038c00987d9022e00044168419106604f440280bf000614e406b4003800218c441883ad0a5e004c3ec8001105a1064419813d00b62012000c0370ff6004c3ec8003022e000407d80fd0fd2208c05d8011042a26dc29f85390a6e15cc2978547150e26e44c7880d104a2a0c3db40118fd200dc3fd80130fb204ec0a388051066104c418801f06420d041ab87b704a6004428f401f80261f6405880370ff6000c08b882b078617044ac853f0a7208ec11f82410aa61474412880d007a23fc0bc817302c2205c34c801f02b606040be82db03e210b41bb8094806f004c3ec8003028620cc01b87e901e6017c000896e80bf20bc00987d9028600aa01bc0130fb2031c01b80ab014620b43db806d06a6000c07b810c806f00dc00987d9028620cc0a08003022e237410a8417083203d44178001105900de00987d9026a194440240218a562372009c0370026201401087fb026e04e404c8833042a17b2010c013100a024c01080378026201404980c1105a28243db8067006e20cc09c87fb027e20bc077811700c6017c30989eb042a14a403985310251017e01b805f1065018e0098805012603044168a090f6e019c01b8833027e209c1ee882f01de027408b87ad0f5620941688159000e184c39987350a9207ec0ff85b30a3a0742009c0130ff603fc044814b005f038c04e805f1289004e1318117013a01ac07f8089029e0524009882703fa205c01785470a4a023402fc3670815016e12487e88023045c29d80108027045c23d85290a76004c00887fa80a3093447f803d838a078c4d887b68027004c130801308f614942a3809d005f045c12d8823042a03b40ac4013811217ac16582128023038c4a4400985c607ca001c02f00221fa4001882f0012201400982690312045c10a803d106604e43fd826f017606a41388834807b000c01bc417105d00be001882f001200bc4024011800620bc0048805002200be09f802b882e20ca008c013000620bc0788009100a09a40c4805f042a024c1d8800d105208ec0168317082e107c419882d027a282413283468007002440280030ff6004c134801100430eb43f4811702d1000e2e68002801300ac010800300b600241ab8050801300bc3ec809d005600844168341031218c420f8831105e0d6c4148315075a00243f4402f8056000c236882d005e02b41c18419106500be047800300c60c2a015c0210682004c13481170f6e01a401580ed04a6147c28d851d0a7615042a48897042a05040a387fb106602fc06e83ed020d00ae3ec82650f6e00841a080030026062402d80ed0d3608f41b38393074a20b2010c0030026016c0318117005609943ec8021073e17f41b383790f6e27ac41985270826105c418882f075a00ba010c09d01da062402d8063105a00f401b802106ce251c2948515005200b40b6819f0fd100de01b87b6804302140108306807b0c5418d8829105e0bd41d588f70d3900ae0018321105a279c3db8189083220cc0a1802a805f2a143f4402b8ff6037c0f7400f807a062405c8516800700ac402800f105600f400982690312016c031811701da000c3db8027014600bc04087d9010e20b418781ef11821fec0a08214810f045c031805b0312004c415800f0056201400187b7005e02043ec80a3004e00f45038833010e20d40d4880d0172028c01380ed0a2e105c299882f138a092a043c01301da00f41348189022e0c4c20b88c1105e08541d6814101990206051802701da021c040882c810f0c3c01b4081807a0e7c1b389470a5214542428080805f000c3db80a3004e00ac00980ed100a003c415818900b6018c08b8831005e1f640b6882d073e0d9c34d89470a5225b41c58834805f000c3db80a300562014034801301da20ac01787fb025e123c4198147104d00be0a186868007003c001883100b6021c27986628007004c076800f10560624031811712ee279c1f4882d0fb200bc18781cb000500be007882b007a004c0c4805b00c6021c4bb89e7144220b425c80d3061e03ac3f4402b812600ac007882b00b6257c01740b986220206186882f0756)))) (q (q (ReplayFast.packedGroup 6 0x27c134826b04da0b5410d871b1086093c12882cb0aae2a3406883af045e0cbc002891514c5027e42784c909b620dc2f280fd0a122784497841d109902663b48095810e1d8a049c0870ed102460a98014811311243b04087811a18042848605011217ac04387670e6625ac3868091044a1b7c5168723039e1d72048c08d0c0a021c3b3847d0b26127c52a84370e8a11044398656811302140f880890e460b1c0488a390dbe01dc3994091810a022439182c703e2023430085090ece1ccc4b58221056e075438640898c4a18a404480910ecd0226399808d0c0a164c24f822114aa0222048c0530e65023624f808b8b2a13f2043c087011317fc3a240878b260e5c23f849f0ec228743af805f0eb9021600a81530e6502063a0878d0f1e1d6c3b48789009f013c3c1400180020a143c489270102120415182a502ce00f4251871b0e821e3413584cd13422072040c2a50dd50006142892701020a9401e82310001020615280810e2a1cec37289270f0a17640b3406586660192040c2a3050901f615184c680f30f841da4077844a007a039c727056a1ce2036c5ff1442125c27a82a50e9a1cc42c783c90e89019623f849f11f60fc41cb82bb09d611c42da859901de0c7c1e5815707ae0d344d785a880c71e8c3d483ed0f4d005e24f801680bf0f7c19983970961014e23e80a100a6175402dc41d146d014e1488200809f11f4264842505fa171c2e482bd0a12175c53b82d903cd00de1fb85e9127e232a00ac0150da21b4c366804f0bde21bc1c485ce802b1b3c36980150bd612ac27386bf0582140c301858b006e1aec43b86c4802b139c35f80150d72017c35e80370d761b4c15a805311ae182453986cc802b139c366801507ba125c367805b09f10056369849f002a248419881c5006e1aec02f86bd047207c4305860d0d7e119414682790076140c2cd859f0b26180c3008569110609dc22f80630d861564360865b14aa265c1a584b105be09143644063893e140c303850b072a0dd41b98a4d00b2027c4dd831101de089c48d401580c6125c1ee84fb0da61b34365849b095e1b0c1fd84fd0c02220c30285930b3e0e5401b86bb00be1af411c81f10c16183414586bf08ca12fc13b8a1b08ce06e40db80590a0a0dcc11486c713760bec081801480c71b4c366849b095e1b0c02f86bd03e200dc35d860b0d7e11941fd84fd0c0e142c1ca8a4d01de180444186050b26167c11c828d04ee055c50d846703720164530850506e6022c113868a80bf017c35c82a51445017e35f86cf006e1aec366826b0da6133424f8481044a207422486ca80b71b4c01b86bb054a1afc35e8465040500de01b8a210d7100de0e286d30d7e00dc36086cd093e089452a85d310de29ac36240378d72125435f83e70d9a1b4c48986bd006e062c360404f8d7e013c360806300b61ae402f842880c7013c360848909ca1aec2bb8a8080b71afc02786c10912016c35e886100bf0f8c363405b809e1b0400586c9099e130c363404f8d7e19a4214890b0d721b2444484e50d7615dc48e404d89c216c443b40118022044a025c01111290126008855e80870044245404180220ee201fc01105e100c600881ac804b0044012402f80220ce200dc01100c9006624f867e802f25542e984028023005c008861b058e0b14307801911ea010a00cc0170022186c1638019037a23d4143401180321874008863f00360a3c49186108037191c00b801b0c2a0b2c30782bf0c5d006e30e8019002218fc51f8601067618ac0eb862109c218ba00cc61d002e0abc008863f007e010414580190036186c16586470bd612ac31c81cd147e237c0da86190c0a180c26280ff054e15842d1814b0c220fac46a802f078a18aa00dc2c7002d006600b801b003215d401886388087184430e8049007e010402685eb045e08742a640318c8e004431f860f00620a8c30d8041007e0d0c1f5828b002e0abc2808601110616bc31740318c3a012c024803f00820134027861704e609ac0904017802e006c00c8115007e01042a18a490c1d005e30e80170c1e292407f862f00620f743238043043e188a021c04304aa17ac265862a8063004431f89d10879005e01f804100b6150a008c61d0c6a005c32380110c1e0ae453986010a12220c018861b056618ba018c0310c3a18d400b86470022183c15c8a730c0214244b58619009200fc020804d1456184411b82250a9900c600888f4802f004430786490c8d004631a861d002e00442f5401780be03fc00b861b0c5e18d423e86470086095445e8622802f187431a847d0c8e012c024804d009e00c41f280170c29017e3238635093e11f40258049008600fc020804d009e187402f861b096a0ad40188615059612f400b821304d2110a02fc2c71491016e08b88f48023012402681f10442004202cc4a114ad014610e86e4807b19842f5403b8c0a140201bc49f090208940d98955051e029c2e9807880571d0439a82bf0e3900860a987410e6a1c741f78730803f08c4001401d893e0ad412386fa80270ccc17b4011846a000a007c03b1151000e008800f100a000c4178001007a000c4178013075a1fa401587b7014600740108003105e0cac1e68013006e000400e800f100a1b041aa8003105e0eb43f4832b00561edc051805901fa085400f87d900ea0eec1bf80770121) (q (ReplayFast.packedGroup 6 0x2ec0708119019224b429683410a4a00b2018c011100e2144007841310a6001c3ff8119002a00c408f8837091e210c0a387db025a1faa016c32b0bfa0e741db87bb06ce0332008c011085e009e0038a4b0037003c3f5800702d21ffa008c01114121eec42980070ffe003c3f580bb01c2006c013812510920fb41fa80c90a5a14944f587db06f61d4a013c0070ffe049400785d10fd5006e00387ff024a003c3f583c30ba100460218852801f009c0078041109e0ebc1d6884710a2107442680b500220c64186885500ae2122008c041109e03ec01383ad10a2107442680b50656006c0c483af108e00b40078011000e1ffc07180390a2a011c294858100960d044fb82eb10920b8c4ee404b8082213c1d68851083a2134195800f0022009c00387ff13ce1a3c26987db02ee201a020c041108e0ec420d885080830f1c0078011004e0ba402588250166019c034883701f201c4020886c80e321540cb8191101e061c40d40118156027442687db06fa0042034c027016606540c7880f103607740af889d00e205d2025c0a900ce0664025883680cf0f1c01380070ffe038c01c89bd0a7a106c43688511412201c4bb80bf02320c8c4ae88488097063412e881a804f003c00387ff01c600e43dd80a301360eb41d8884f108e21b40138807017e0464034804b00062864424895d0a7214f429b851d137a151c03d822302b1012e04d83ad10da213c1d88847062e1eec051800f000e1ffc0718039016e02641e0884906f20c8c4c9830700960e7c42a82e3106e0d040ce856c804f026c1d6886d0762211c42787bb001e001c3ff80e301861f6c5258067014a005409f884303f2209405b8993004e177c42440a5800e1ffc1bc8a0306ce0de44f583911091026e4288655001e03ec1d7884710a2107442687bb0692026c40382530a3e161c4fb8a191091026e21787db13f6147c2c389f7064a2122007c00f10a5001e00388530832105c426884f06561712035c4191099010e20988508063028c06987ba802302a4051809d104a1eec3ed89e7015a0d3c1ac8204801f104c20b8851075a213a003c0d7000e213c436841b10a2026c008894f04b2201c42180d901b603d407787db00d607e441280b90062211c42a802d01ba04c4294800f018d0046003884f01de21b406b88370022010c40380a5028a050c42182650fb6109c03581590c2607e42a58367104a264c42a8a410cfa2762052c0110029010e09c840e8023045c20740078a46201c0038143002a047405240078a46201c06b87db023601ac2e6884900861fac01480e9017a001c12c884303f22094008884d061e271c2948531019608ec4f1825b10aa003c40d40078b9a212429188070fb6046c07b80071086051400a40dd83fa031a06dc1430029010e291880701ee061427f8a79022e210c3ed825f000f01ac41b842701da190c00381f906da07f4412884d0086206a06cc11d04b2210a06bc0ab0146027442687bb12ae1f6a052c2631085026e18b8311082e211c424885306a20de41ce402781ce0f0442388550626009c01c80a5104a035c17785ab0b121604278830305fe10e422583671036026c02340d78072215442383c101ce0c4c01380d709e2169c1e5844f0146141a06bc0a5104a0c4c013830305fe10e4222844706ce206c492809b840e026c3ed40a58626009c052819b0a22141c492851909e20bbc222830281a702ac054809d109a20943ed89e7135212641a781d906ee081405640cd93d61f6a063c25b10350306196839b003502e60d58327016e071a021c1a10085029e01e873a8103139404040a18c0a173a043c08706820e74107840b10cd024e37080190ee9021e1a0865880fb25ac452808c80ef1d6421f878080330064300808c8033023400c85090852127c3028593003b10744564019810e01f453586050c0215742c9888300ee006431e801d0e590066240822507ee00641cb8a6b0c0a15742c98601110617fc38f861f003901de0e280770126054c240822507ee006400a849f0592070414480ff083a2912049ca6b0c02220c30285930aba120411283f700320e5c1ca807d012617ac05087730e8e10ec3a940a18e4a18b400e4093838a07c403b407d80fa160a044c491066d01f6437808c802f1204112807d002e1a0c15b80930bd501f6050807d0516131c32b407d838a01dc32b80a1089211042408225093e22ac0b2807d00e622bc302855d0b26074c0d982ce80fb028422088ab089208940e2807d058a249c07f871304d6102415c8015034a02243b684e30ea9028605081c5089219b4039859d0f01028605081c5058a01da050c1c500ee21f414584490902127c3c0859513f9024e2408225086e0b342e9886f0b9e028404987728143120411284370ba621bc2e783eb0bae1a0c15c80150b920abc050872705621c842038098814312041128683055e1f742408225086e174c43785cf0bae162c536870f0127100404940058792001414580a10bea162c053877d04561e22053c3c9000a0a2c05085f50b1613242f48441014e21cc3a840a78792001414584dd0ee902862fd892e800b13943a084c9000a296414d829d0e361bac005877d0142136c2f285090bf6242a050ca2b03da1d0413482d904a2000c17088bf1446282c00a809f881e0b4a002c741109e197410b815514ce) (ReplayFast.packedGroup 6 0xaaa03fc0010f1501c6000877280df0004374406580021d9a02fc0010e590176000873e80b300043ac404d80021d3a023c0010f0d00ee000878e807300043bd403784b20614128403180020a5a015c0010559007e0008038802f000400d82a9000e0a5432f871c8003000401b8070801f164c26b835e8003000402687070e82019400783dd0e6a165447d84fd0666181c21083c9006100062ca8001055e00dc00b802b0022000c00f88810047102c039401f803e0894011402b855e103c03940238f120ad4394401f806e017c3754017806e005c2ff88cc802f00dc118801f00021654015840f00b2005c2298023055e023c1c38475144e0f3412e803a8047165400f802b055e0174011804680bb0c2402cc0371429011e01b8453060a0f3401dc2d50a19008e2078037046206ac11b805d0612097c0a6802308de2312015c03704620abc04882d502a2023c41f8a7d04b60e041c2401f8b2a00dc205864b10ce17fc2744017806e08c400082af095e2854106840b0c960c2c0e480470b421d4c3ad875701fe17c2000c037007a17fc01b8017003e000401b84e10b6a0aec3c486eb072e08940378856803f1cec2ff83f2800300dc00083f7003e0aec2da84e100fe013438386db0e62125401481d712260a2c38e803b005606cc2ae85610b26005416585eb0e76029c2408a5f0362016449d407f803e000415d85b509c200dc03d8001003e0aec2da84e1003217fc3a5407b80821b72018c5ff0e99007e0008037006100063ba80010e8200dc37585eb043a007a00ec2c70121000600082cb058a0402000c07b07be1d043a881d7003a1cbc13f8001012100761ef875103ae0a2c01b86eb0e820ea41f68911036615ec2be859308c200743c4407b87520fb401b83d50b6e235c03d87410dd62444397407b858a17ac01b81f1002101ce42d82d7000500de03980370e7901ce03980ff00f600de01b8a21003501ee2ff87650ee213b43c68423055e0ad451c872a80e717fc03985b90132248c153801b006e01343b8874d0e560ea420a878c80e717fc048856280e31d8c036c76900da1cca037c8cd0005013639e803780e213342ca804d0e661ce41e4873500de00dc222860708821cdc21088730b0901362ca8071012a01c443b85e310de01fc28088cb0eaa01c443b85e310de28fc2f5876d00e6013421d874880e31d043ba85ff0ea201343b4406d80321b7a035c7510e62006436e406990e2140201cc2970071019e09586968087010c060835c80cb129439c405f8db60ad436c4057842607dc2f54051917e139c0de81c303d60b741e9833c80971d1c3a8874309c61d2a023c4c1029e0052020c0410dd5010e43982f309220d741b1832d12e9010601e83f10dca00a42ff86e900821b9c2e784c90c06162c1d940418dca17fc3748691093e1b8c37385cf089a04cc4fe801b0516238a01ec77500631dbc37080190e6900a601483e70f1e00a43c680050ed100a601e803107ba010402185eb00520fc4023872b124e03fc2878784808f1f8c04c40298ee21324014891e808712ac02187710992247c2f7886f0115010e25583f1008629d411940438992159422d40418dc21b9c3f186de807b0f9c3c383e70dd2006439f403187ce09d401880398556001a018c3e704ea0a5a016c3a90b7e17bc277845908ba23ea014c5ef10de1654465876c8037006c385870f0e361c5401680290e3100b638a801b010e17fc3844027804e00c438c83e7005900c638787150e36006c385802988fa22f2013c01b0e12021c38a401b8e1e1c3438d802707ba00c42f5801b0e320f9c01487088037006c382871b0e1e0fc438683a9004e0f742df85ef09ca242c1f480890e2100c638d870f0e1a009c1ee84ab11f60ccc38483e70e321f8c38b401b8e361c3c018801b0e3100c6018870907ce009a018c02707ba1c3c38d870d00530ccc47d84a50e25009e38a871b00521c140168719004e1c3a016c7150e361c1c00c89690dad00a638a871b093e1c3c01487190e0e023400c82b50c0a1b5c036839707be017c03289910e2100a638d870f0e2a009e1f8849f08fa020c38480a10b26009c26783690e21009e38783e10e360fc423c4021811a2294430401b839e1c1a007c00f09ee0a8c45089cb00220b2c0108014802308c40088002801f22844e5800f002f1d34398874b0dba005c3a8400f89ee0a8c04c88a11396003c1f9809307be086442c856b0f19003e27b82a311421cec3c48729056a003c42c40118bd600f402880a6801f1d2c1ef876e801329743c64007804e00444278007082e214a003c011001221244368011109e001c3ff83c1085e201c00787eb000e1ffc08c85d080130e0c008884f000e1ffc00787eb0176038447e8847019214cc2c6886d01620c8c4fa8009073d004600d8853002201aa00dc031005a004442680070ffe003c3f580bb01c200a400d81171496048c50580971086000c1c180c9109214cc21a818d0332206c12b88368063001c3ff800f00621faa016c02d0022213400387ff001e1fac05d80e1015600e452580408073001c3ff800f0fd602ac0f880bb01c200e406480410a66048c2b3884304160844001881b031a29941cc822c8083032444c88dc80631774403402d801e1fac00387ff02a605a2008c011100e0cac01889770f76001c3ff800f0fd6))) (q (q (ReplayFast.packedGroup 5 0xdc0de833f01fe228c145801b0b2a000c2f58025004e00b4251800d09fa00c430083310a12229c326808f00fd00363c68775007600342f984990ea100c625584fd0c020cec37e873500e200c43b840278e6601943b4875d056e009a012c02d093611ac00684fd0c021424326805d00fe0adc110826b00d100363a0803b00aa110421980088007000c2ca817b037a0cfc08480ff11460a2c01b82c70036058c0068025008a126c0168047009213f43c687410076013c3ad40498c0a18042e585090c9a01da023c76500ca1a043b44045837a01240dd893313ce00b40f48493008d00960168209010e01240258744801b042444084af004a07841404003837a0cfc01b88a3003601142f6820f04aa00b42f58221000624a450b800d1186179c194865706c101160de82c7114609d4022802d022e207c42d881300a2000c0fa80730139014619480478cae21aa022c1bd006e0b1c19f88a3022e071409c813d04ce0184016845500ae26040ef8657008900de15081bd008e228c2078036808f0a840de8a2b050602bc4518015013e09641708250806f06f4150828300a2288c45189b5002a00dc1694043886217aa020c06f00320172018c87707ee162c018400f844a005c47785f7099e003c23186f4807313242688716804f0fc40134031802e028a016c7890ede018c02383e10ec600b400b873a805f261c443816f10e606a406780d1005e010a013c0170056169200ec42b00ea043c06280670939005e00b80310536009c00e829d0dba1b8437389190bde16b427086de8063005c0188039003b00740f64039853a0102018c29b0035007e00f809880431004016401f802e1d0402e805f0e6a17b439d895101061804398850913fe006c00f888914d21cda00fc0170e6a1d0439d89510c0214244418605093e17b402e805f0062022436d802d0f5e0f4413e4017802e007c010807f0076011c04686050c06164c2c58099045600e42f08441132e2224026402180f2007c02f809500420a441f085fb056a023405286008043025402f847d003e0084320864500a602042ac85ea812b017c23e8291012a00843ba875109ba0262052c50907fe23bc00d88890ed501e63c2805f00f20ad4052407980be0a4403c859d014901e63c481cf0edd017e39787290e56017c264807881430ff41ed407981421c92015c33b0a1201e2003c405097500060158001000d0296002876880670ccc1f183a10065028e2fa8603120a2732050c3f107c211e2002c03b000a1e3204ec48308ee0b0a000c001053d01de0008076813700043424097800219e204ac0010cc5023e00081be8117000447940898002) (ReplayFast.packedGroup 4 0x6c326807d0bde1da43ba85ad003300cc3a885950ab21bf419a875a8013007c0028989021603fc4d3801300160a2c006844100da0004049803300d600fc0048015803201ea009c00b05160034002801f0e661d0400980111312001e07f87350bda020c01084a70e620f742f780068027007c3a0800b051600340f6801b09a217b40c9400d803e00ec02e808d0c0a164c02081bd00ca0a2407f80710d1a0bdc009845d066a013402c855900b617aa002c0050115002e00f890910fa0042003c64d11de001c00d4005810a005400f83f9001a29ec2e786010a12024400280351216006c39b800b058a0042006ca7b002a0fe400f85cf0c02142400681ed003619341458908801b00541fc85cf0c02007c008887d051600ac01e4007805e1cda002c0910135000e00282c5055e000c00a8037000e103c016801b0bd600342d0815307ba0174050873c801b1e343a08a250075001e00282c5000600dc00a85950122103c045801b0136001c06a890704f61fb401687330e8208fc26c4005837a0a240018015081e0072001c0030e821cf439c873300ba06f4451828b077a00b2001c2c7037a228c00181db05160cfc07f80050bd622041078022800b00dc00d8595004e0014255803108ba003401c86fe801b12ac27e86030b16017443b807e8007)) (q (ReplayFast.packedGroup 3 0x26000806500e2007c01d8041037a001402c83350afd001e00380010076010402e808d0c0a164c00185590bd6088420e84b6800f0004038805d007602343028593093e01040328003095223ec02c845d0ab2010a000c01f000e07b400d84d100021ccc3a08735013621e2003c0010e66007c3a08005002221f44c4828b000d0006001801f002e00240e0800b00da000414480ff012600cc03580150dd600a4007802f0ef9002e00f801703da006c32685ef0b5a01f400481c1000a17e43ba80190ed10026001801f0bd6004402a81ed0035000e00f800900060042004c01300160a2c0068005003e262407f800903da) (ReplayFast.packedGroup 1 0x5a007c00282c7000a007c00180010076017424f808d0c0a164c0048007012e10c425982930bd5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15264 : (runProg 6 (evenMask 217) (s15264,get4 s15264 0) p15264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have good : Claims4 f s15264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7264 u64 64) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1151,Z2413,Z3882⟩,⟨(R Z254 u14 14),Z1481,(R u53 Z2757 53),(R Z4478 u107 107)⟩,⟨Z615,Z1788,(R (R Z3234 u59 59) u64 64),(R (R Z4782 u14 14) u78 78)⟩,⟨(R Z941 u27 27),Z2016,Z3613,(R (R (R Z4896 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z7632 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1191,(R (R u48 Z2475 48) u64 64),(R (R Z4004 u14 14) u78 78)⟩,⟨(R u4 Z341 4),Z1531,(R u53 Z2809 53),(R Z4626 u109 109)⟩,⟨(R u16 Z710 16),(R u68 Z1848 68),Z3376,(R (R Z4815 u14 14) u78 78)⟩,⟨(R u68 Z1002 68),(R Z2079 u120 120),Z3686,(R (R Z5731 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1302,Z2666,(R (R (R Z4045 u14 14) u78 78) u127 127)⟩,⟨(R u65 Z415 65),Z1573,(R u57 Z2926 57),(R (R Z4739 u14 14) u78 78)⟩,⟨Z748,Z1924,Z3441,(R (R (R (R Z4837 u14 14) u78 78) u96 96) u127 127)⟩,⟨(R u117 Z1064 117),Z2198,Z3763,Z6901⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7822 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u91 Z1384 91),(R u53 Z2728 53),(R Z4238 u120 120)⟩,⟨(R u4 Z548 4),(R Z1628 u64 64),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4760 u14 14) u78 78) u109 109)⟩,⟨(R u65 Z843 65),Z1974,Z3540,(R (R (R (R Z4871 u14 14) u78 78) u107 107) u115 115)⟩,⟨Z1117,(R u48 Z2351 48),Z3854,(R (R Z7021 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7367,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1162,Z2420,Z3886⟩,⟨Z281,(R (R Z1499 u89 89) u125 125),(R u53 Z2761 53),(R Z4502 u124 124)⟩,⟨Z637,(R (R Z1815 u107 107) u115 115),Z3331,(R (R Z4787 u14 14) u78 78)⟩,⟨Z970,Z2027,Z3632,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1202,Z2581,(R (R (R Z4015 u14 14) u78 78) u107 107)⟩,⟨(R u16 (R u4 Z351 4) 16),(R (R Z1549 u78 78) u96 96),(R u53 Z2820 53),(R (R Z4648 u109 109) u127 127)⟩,⟨(R u16 Z714 16),(R u68 Z1860 68),Z3385,(R (R (R Z4822 u14 14) u78 78) u120 120)⟩,⟨(R u68 Z1012 68),(R u57 Z2095 57),Z3726,(R (R (R Z5834 u109 109) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7753 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1326,Z2671,(R Z4088 u107 107)⟩,⟨(R (R Z462 u14 14) u42 42),Z1593,(R u57 Z2947 57),(R (R Z4745 u14 14) u78 78)⟩,⟨(R Z752 u80 80),Z1942,Z3470,(R (R (R Z4844 u14 14) u78 78) u115 115)⟩,⟨Z1087,(R u48 Z2248 48),Z3787,Z6914⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7850 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1394,(R u53 Z2736 53),(R Z4302 u124 124)⟩,⟨(R u16 (R u4 Z557 4) 16),Z1712,(R Z3179 u64 64),(R (R Z4766 u14 14) u78 78)⟩,⟨Z885,Z1981,Z3566,(R (R (R (R Z4875 u14 14) u78 78) u107 107) u127 127)⟩,⟨Z1125,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3861,(R (R Z7117 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7556 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1172,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z3980 u14 14) u78 78)⟩,⟨Z328,Z1504,(R u117 Z2785 117),(R Z4524 u109 109)⟩,⟨(R (R Z648 u78 78) u109 109),(R u4 Z1827 4),Z3351,(R (R Z4793 u14 14) u78 78)⟩,⟨(R u4 Z980 4),(R u48 Z2032 48),Z3639,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7684 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2607 u113 113) u122 122),(R (R Z4026 u14 14) u78 78)⟩,⟨(R u68 Z367 68),Z1555,(R Z2880 u64 64),Z4686⟩,⟨Z719,Z1871,Z3415,(R (R (R Z4826 u14 14) u78 78) u96 96)⟩,⟨(R u53 Z1027 53),(R u106 Z2180 106),Z3737,(R (R Z6669 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7765 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1337 u89 89) u122 122),(R (R (R Z2713 u115 115) u120 120) u124 124),(R Z4120 u127 127)⟩,⟨(R u106 Z482 106),(R u16 Z1609 16),(R u57 Z2953 57),(R (R Z4749 u14 14) u78 78)⟩,⟨(R Z756 u80 80),Z1961,Z3491,(R (R (R Z4848 u14 14) u78 78) u127 127)⟩,⟨Z1096,Z2304,Z3823,Z6923⟩⟩,⟨⟨(R u65 Z207 65),(R Z1419 u27 27),(R u117 Z2744 117),(R Z4410 u124 124)⟩,⟨(R u4 Z566 4),Z1744,Z3183,(R (R (R Z4771 u14 14) u78 78) u96 96)⟩,⟨Z908,Z1995,Z3585,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124)⟩,⟨Z1129,(R u48 Z2404 48),Z3874,Z7176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7587 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1181,(R u48 (R u16 Z2463 16) 48),(R (R Z3988 u14 14) u78 78)⟩,⟨Z334,Z1511,(R u117 Z2789 117),(R Z4598 u107 107)⟩,⟨(R u16 Z706 16),(R u4 Z1834 4),Z3359,(R (R Z4797 u14 14) u78 78)⟩,⟨(R u4 Z987 4),(R u48 Z2047 48),Z3651,(R Z5596 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1242 57),Z2623,(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨Z387,Z1563,(R Z2885 u64 64),(R (R Z4733 u14 14) u78 78)⟩,⟨Z744,(R u117 Z1903 117),Z3424,(R (R (R (R Z4833 u14 14) u78 78) u96 96) u115 115)⟩,⟨(R u53 Z1043 53),(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3756,Z6846⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7793 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u91 Z1373 91),(R u53 Z2721 53),(R Z4174 u120 120)⟩,⟨Z515,Z1617,(R (R Z3074 u59 59) u64 64),(R (R Z4754 u14 14) u78 78)⟩,⟨(R u16 (R Z779 u14 14) 16),Z1966,Z3505,(R (R Z4857 u14 14) u78 78)⟩,⟨Z1105,Z2320,Z3829,(R (R Z6981 u64 64) u128 128)⟩⟩,⟨⟨Z228,Z1470,Z2753,(R Z4446 u96 96)⟩,⟨(R u68 Z586 68),Z1770,(R (R Z3208 u125 125) u128 128),(R (R (R Z4776 u14 14) u78 78) u109 109)⟩,⟨Z916,Z2008,Z3593,(R (R (R Z4891 u14 14) u78 78) u124 124)⟩,⟨Z1137,(R u48 Z2408 48),Z3878,(R (R Z7187 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7291 u64 64) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1153,Z2415,Z3883⟩,⟨(R Z275 u78 78),(R (R Z1495 u89 89) u125 125),(R u53 Z2758 53),Z4490⟩,⟨Z618,Z1789,(R Z3235 u64 64),(R (R (R Z4783 u14 14) u78 78) u127 127)⟩,⟨(R u91 Z948 91),Z2021,Z3614,(R (R (R (R Z4897 u14 14) u78 78) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7642 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,(R u57 (R u53 Z2512 53) 57),(R (R Z4008 u14 14) u78 78)⟩,⟨(R u16 (R u4 Z345 4) 16),Z1533,(R u53 Z2810 53),(R (R Z4634 u109 109) u120 120)⟩,⟨(R u16 Z711 16),(R u68 Z1851 68),Z3380,(R (R (R Z4817 u14 14) u78 78) u107 107)⟩,⟨(R u68 Z1004 68),(R (R Z2080 u112 112) u120 120),Z3719,(R (R (R Z5792 u107 107) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7740 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1305,Z2667,(R (R (R Z4046 u14 14) u78 78) u127 127)⟩,⟨(R u65 Z418 65),(R Z1574 u27 27),(R u57 Z2927 57),(R (R Z4740 u14 14) u78 78)⟩,⟨Z749,Z1928,Z3445,(R (R Z4838 u14 14) u78 78)⟩,⟨(R u117 Z1067 117),Z2207,Z3780,Z6905⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7831 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u123 (R u91 Z1386 91) 123),(R u53 Z2729 53),Z4258⟩,⟨(R u16 (R u4 Z551 4) 16),Z1659,(R u57 (R u53 Z3123 53) 57),(R (R Z4762 u14 14) u78 78)⟩,⟨(R (R Z859 u89 89) u113 113),Z1975,Z3546,(R (R (R (R Z4872 u14 14) u78 78) u107 107) u120 120)⟩,⟨Z1119,Z2356,Z3858,(R (R Z7026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7396 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1163,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R Z3973 u14 14) u78 78)⟩,⟨Z302,Z1500,(R u53 Z2762 53),Z4506⟩,⟨Z639,(R (R Z1816 u107 107) u115 115),Z3337,(R (R Z4788 u14 14) u78 78)⟩,⟨(R u4 Z973 4),Z2028,Z3633,(R (R (R Z4901 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1203,Z2582,(R (R (R Z4016 u14 14) u78 78) u107 107)⟩,⟨(R u16 (R u4 Z352 4) 16),(R (R Z1550 u78 78) u96 96),(R u53 Z2821 53),(R Z4674 u115 115)⟩,⟨(R u16 Z715 16),(R u68 Z1862 68),Z3390,(R (R (R Z4823 u14 14) u78 78) u124 124)⟩,⟨(R u68 Z1013 68),(R u106 Z2173 106),Z3729,(R (R Z6489 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7757,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1328,Z2675,(R Z4090 u109 109)⟩,⟨(R Z464 u42 42),(R u91 Z1596 91),(R u57 Z2948 57),(R (R (R Z4746 u14 14) u78 78) u115 115)⟩,⟨(R Z753 u80 80),Z1945,Z3471,(R (R (R Z4845 u14 14) u78 78) u120 120)⟩,⟨Z1088,(R Z2266 u42 42),Z3789,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7852 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1407,(R u117 Z2737 117),(R Z4370 u96 96)⟩,⟨(R u4 Z560 4),(R Z1734 u42 42),(R Z3180 u64 64),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩,⟨Z887,Z1982,Z3581,(R (R (R Z4877 u14 14) u78 78) u109 109)⟩,⟨Z1126,Z2401,Z3866,(R (R Z7136 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7565 u64 64) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1176,(R u48 (R u16 Z2458 16) 48),(R (R Z3982 u14 14) u78 78)⟩,⟨Z329,Z1505,(R u117 Z2786 117),(R Z4550 u127 127)⟩,⟨(R (R Z649 u78 78) u109 109),(R u4 Z1828 4),Z3352,(R (R (R Z4794 u14 14) u78 78) u115 115)⟩,⟨(R u4 Z982 4),(R u48 Z2035 48),Z3641,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7686 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2608 u113 113) u122 122),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨(R u68 Z372 68),Z1556,(R Z2881 u64 64),(R (R Z4698 u115 115) u124 124)⟩,⟨Z721,(R u53 Z1879 53),Z3417,(R (R (R (R Z4829 u14 14) u78 78) u96 96) u107 107)⟩,⟨(R u53 Z1032 53),(R (R u106 (R Z2183 u105 105) 106) u122 122),Z3738,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7767 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1338 u89 89) u122 122),(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z4138 u96 96)⟩,⟨(R Z487 u78 78),Z1611,(R u57 Z2955 57),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨(R u48 (R u16 Z768 16) 48),Z1963,Z3498,(R (R (R Z4851 u14 14) u78 78) u109 109)⟩,⟨Z1098,Z2316,Z3826,Z6929⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z1446 u96 96) u124 124),(R u117 Z2745 117),Z4414⟩,⟨(R u68 Z574 68),(R u106 Z1755 106),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4772 u14 14) u78 78)⟩,⟨Z911,Z1998,Z3586,(R (R (R Z4881 u14 14) u78 78) u109 109)⟩,⟨Z1131,(R u48 Z2405 48),Z3875,Z7177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7596 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u48 (R u16 Z2467 16) 48),(R (R Z3996 u14 14) u78 78)⟩,⟨(R u4 Z335 4),Z1513,Z2806,(R (R Z4606 u107 107) u120 120)⟩,⟨(R u16 Z707 16),(R u4 Z1836 4),Z3372,(R (R (R Z4798 u14 14) u78 78) u127 127)⟩,⟨(R u4 Z989 4),Z2060,Z3675,(R (R Z5630 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1288,(R Z2634 u59 59),(R (R Z4042 u14 14) u78 78)⟩,⟨(R u1 Z389 1),Z1567,(R u57 Z2916 57),(R (R Z4735 u14 14) u78 78)⟩,⟨Z745,(R u117 Z1907 117),Z3425,(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120)⟩,⟨(R u117 Z1053 117),(R (R u106 Z2188 106) u122 122),Z3758,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7795 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u91 Z1375 91),(R u53 Z2722 53),(R Z4178 u124 124)⟩,⟨(R Z518 u27 27),(R u16 Z1618 16),(R (R Z3075 u59 59) u64 64),(R (R (R Z4755 u14 14) u78 78) u96 96)⟩,⟨Z811,Z1968,Z3527,(R (R (R Z4858 u14 14) u78 78) u127 127)⟩,⟨Z1113,Z2321,Z3830,(R (R Z7000 u64 64) u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z1471,(R u53 Z2754 53),(R (R Z4454 u96 96) u120 120)⟩,⟨(R u68 Z587 68),Z1777,(R (R Z3209 u122 122) u125 125),(R (R Z4778 u14 14) u78 78)⟩,⟨Z917,Z2010,Z3594,(R (R Z4892 u14 14) u78 78)⟩,⟨Z1143,(R u48 Z2409 48),Z3879,(R (R Z7237 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7342 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1158,Z2417,Z3884⟩,⟨(R Z276 u78 78),(R (R Z1496 u89 89) u125 125),(R u53 Z2759 53),(R Z4494 u115 115)⟩,⟨(R Z620 u14 14),Z1792,(R Z3237 u59 59),(R (R Z4785 u14 14) u78 78)⟩,⟨(R u91 Z954 91),Z2025,Z3619,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7651 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1197,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4013 u14 14) u78 78) u107 107)⟩,⟨(R u4 Z346 4),Z1535,(R u53 Z2817 53),(R (R Z4638 u109 109) u124 124)⟩,⟨(R u16 Z712 16),(R u68 Z1853 68),Z3382,(R (R (R Z4818 u14 14) u78 78) u109 109)⟩,⟨(R u68 Z1008 68),(R (R Z2081 u112 112) u120 120),Z3722,(R (R (R Z5795 u107 107) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7746,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1310,Z2668,(R (R (R Z4047 u14 14) u78 78) u127 127)⟩,⟨(R u65 Z424 65),(R u91 Z1590 91),(R u57 Z2928 57),(R (R (R Z4742 u14 14) u78 78) u107 107)⟩,⟨Z750,Z1931,Z3446,(R (R (R Z4840 u14 14) u78 78) u107 107)⟩,⟨Z1076,(R Z2212 u59 59),Z3784,Z6906⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7839 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u123 (R u91 Z1387 91) 123),(R u53 Z2732 53),(R Z4262 u96 96)⟩,⟨(R u4 Z554 4),(R u1 Z1663 1),Z3158,(R (R (R Z4764 u14 14) u78 78) u120 120)⟩,⟨Z864,Z1976,Z3547,(R (R (R (R Z4873 u14 14) u78 78) u107 107) u124 124)⟩,⟨Z1123,(R u48 Z2362 48),Z3859,(R (R Z7035 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7511 u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1165,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R Z3975 u14 14) u78 78)⟩,⟨Z303,Z1501,(R u53 Z2763 53),(R Z4520 u107 107)⟩,⟨(R Z646 u78 78),(R u4 Z1822 4),Z3339,(R (R (R Z4790 u14 14) u78 78) u107 107)⟩,⟨(R u4 Z976 4),Z2029,Z3635,(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1207,Z2599,(R (R (R Z4019 u14 14) u78 78) u109 109)⟩,⟨(R u68 Z361 68),(R (R Z1552 u78 78) u96 96),(R u53 Z2822 53),(R Z4678 u120 120)⟩,⟨Z716,(R u68 Z1863 68),Z3412,(R (R Z4824 u14 14) u78 78)⟩,⟨(R u68 Z1015 68),(R u106 Z2175 106),Z3733,(R (R Z6491 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7758 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1331,Z2677,(R Z4092 u109 109)⟩,⟨(R (R Z465 u14 14) u42 42),Z1607,(R u57 Z2950 57),(R (R (R Z4747 u14 14) u78 78) u120 120)⟩,⟨(R Z754 u80 80),Z1948,Z3472,(R (R (R Z4846 u14 14) u78 78) u124 124)⟩,⟨Z1090,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3801,Z6920⟩⟩,⟨⟨(R u65 Z202 65),Z1412,(R u117 Z2740 117),Z4398⟩,⟨(R u16 (R u4 Z563 4) 16),Z1735,(R Z3181 u64 64),(R (R Z4768 u14 14) u78 78)⟩,⟨Z888,Z1984,Z3582,(R (R (R (R Z4878 u14 14) u78 78) u109 109) u115 115)⟩,⟨Z1127,(R u48 Z2402 48),Z3868,(R (R Z7171 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7566 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1179,(R u48 Z2459 48),(R (R Z3984 u14 14) u78 78)⟩,⟨Z330,Z1507,(R u117 Z2787 117),(R Z4552 u127 127)⟩,⟨(R (R Z650 u78 78) u109 109),(R u4 Z1831 4),Z3353,(R (R (R Z4795 u14 14) u78 78) u120 120)⟩,⟨(R u4 Z984 4),(R u48 Z2038 48),Z3642,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2610 u113 113) u122 122),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨(R u68 Z373 68),Z1557,(R Z2883 u64 64),(R Z4702 u115 115)⟩,⟨Z742,(R u53 Z1885 53),Z3420,(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109)⟩,⟨(R u53 Z1038 53),(R (R u106 (R Z2185 u105 105) 106) u122 122),Z3739,(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7768 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1339 u89 89) u122 122),(R (R (R Z2717 u115 115) u120 120) u124 124),Z4142⟩,⟨Z493,(R u16 Z1612 16),Z3072,(R (R Z4751 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z777 16) 48),Z1964,Z3501,(R (R (R Z4854 u14 14) u78 78) u115 115)⟩,⟨Z1100,Z2318,Z3827,(R (R Z6970 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z1447,(R u117 Z2751 117),(R (R Z4434 u96 96) u107 107)⟩,⟨(R u68 Z580 68),Z1761,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4773 u14 14) u78 78)⟩,⟨Z913,Z2001,Z3589,(R (R (R (R Z4882 u14 14) u78 78) u109 109) u127 127)⟩,⟨Z1134,(R u48 Z2406 48),Z3876,Z7179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7604 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,(R u48 (R u16 Z2469 16) 48),(R (R (R Z4000 u14 14) u78 78) u96 96)⟩,⟨(R u16 (R u4 Z339 4) 16),Z1515,(R u53 Z2807 53),(R (R Z4610 u107 107) u124 124)⟩,⟨(R u16 Z708 16),(R u4 Z1837 4),Z3373,(R (R (R Z4813 u14 14) u78 78) u96 96)⟩,⟨(R u4 Z990 4),(R (R Z2077 u112 112) u120 120),Z3677,(R (R Z5717 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1299,(R Z2635 u59 59),(R (R Z4043 u14 14) u78 78)⟩,⟨(R u1 Z392 1),Z1568,(R u57 Z2917 57),(R (R Z4737 u14 14) u78 78)⟩,⟨Z746,(R u117 Z1909 117),Z3427,(R (R (R (R Z4835 u14 14) u78 78) u96 96) u124 124)⟩,⟨(R u117 Z1058 117),Z2194,Z3761,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7796 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u123 (R u91 Z1376 91) 123),(R u53 Z2724 53),Z4182⟩,⟨(R Z519 u27 27),(R u16 Z1620 16),(R u57 (R u53 Z3110 53) 57),(R (R Z4756 u14 14) u78 78)⟩,⟨(R u1 Z814 1),Z1971,Z3531,(R (R (R (R Z4868 u14 14) u78 78) u107 107) u109 109)⟩,⟨Z1114,Z2348,Z3833,Z7006⟩⟩,⟨⟨(R Z250 u14 14),Z1472,(R u53 Z2755 53),(R (R Z4457 u96 96) u124 124)⟩,⟨(R u68 Z592 68),Z1782,(R (R Z3232 u59 59) u64 64),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩,⟨(R Z938 u27 27),Z2012,Z3596,(R (R (R Z4893 u14 14) u78 78) u127 127)⟩,⟨Z1146,(R u48 Z2411 48),Z3880,(R (R Z7247 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7361 u64 64) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1161,Z2418,Z3885⟩,⟨(R Z280 u78 78),(R (R Z1498 u89 89) u125 125),(R u53 Z2760 53),(R Z4498 u120 120)⟩,⟨(R Z621 u14 14),(R Z1813 u107 107),Z3319,(R (R (R Z4786 u14 14) u78 78) u96 96)⟩,⟨(R Z966 u115 115),Z2026,Z3620,(R (R (R Z4899 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1200,Z2576,(R (R (R Z4014 u14 14) u78 78) u107 107)⟩,⟨(R u4 Z347 4),Z1544,(R u53 Z2818 53),(R (R Z4646 u109 109) u127 127)⟩,⟨(R u16 Z713 16),(R u68 Z1857 68),Z3384,(R (R (R Z4821 u14 14) u78 78) u115 115)⟩,⟨(R u68 Z1010 68),(R (R Z2082 u112 112) u120 120),Z3725,(R (R (R Z5813 u107 107) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7747 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1311,Z2670,(R (R (R Z4048 u14 14) u78 78) u127 127)⟩,⟨Z440,(R u91 Z1591 91),(R (R u57 Z2929 57) u59 59),(R (R (R Z4743 u14 14) u78 78) u109 109)⟩,⟨Z751,Z1937,Z3469,(R (R (R Z4841 u14 14) u78 78) u109 109)⟩,⟨Z1082,Z2242,Z3786,Z6908⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7841 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 (R Z1388 u89 89) 91),(R u53 Z2735 53),(R Z4298 u120 120)⟩,⟨(R u4 Z555 4),(R u65 Z1689 65),Z3175,(R (R (R Z4765 u14 14) u78 78) u124 124)⟩,⟨Z882,Z1977,Z3548,(R (R (R Z4874 u14 14) u78 78) u107 107)⟩,⟨Z1124,(R u106 Z2391 106),Z3860,(R (R Z7036 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7530 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1169,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R Z3976 u14 14) u78 78)⟩,⟨Z327,Z1502,(R u117 Z2784 117),(R Z4522 u109 109)⟩,⟨(R (R Z647 u78 78) u109 109),(R u4 Z1825 4),Z3341,(R (R (R Z4791 u14 14) u78 78) u109 109)⟩,⟨(R u4 Z978 4),Z2030,Z3637,(R (R (R Z4903 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1229 u96 96),Z2602,(R (R (R Z4020 u14 14) u78 78) u109 109)⟩,⟨(R u68 Z366 68),Z1553,(R u117 Z2848 117),(R Z4682 u124 124)⟩,⟨Z718,(R u68 Z1864 68),Z3413,(R (R (R Z4825 u14 14) u78 78) u127 127)⟩,⟨(R u68 Z1016 68),(R u106 Z2177 106),Z3735,(R (R Z6565 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7762 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1336 u89 89) u122 122),Z2681,(R Z4118 u127 127)⟩,⟨(R u106 Z476 106),Z1608,(R u57 Z2951 57),(R (R (R Z4748 u14 14) u78 78) u124 124)⟩,⟨(R Z755 u80 80),Z1954,Z3489,(R (R Z4847 u14 14) u78 78)⟩,⟨Z1093,Z2299,Z3806,Z6921⟩⟩,⟨⟨(R u65 Z206 65),(R Z1415 u27 27),(R u117 Z2741 117),(R Z4406 u120 120)⟩,⟨(R u16 (R u4 Z564 4) 16),(R Z1736 u42 42),(R Z3182 u64 64),(R (R Z4770 u14 14) u78 78)⟩,⟨Z899,Z1986,Z3583,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120)⟩,⟨Z1128,(R u48 Z2403 48),Z3873,(R (R Z7172 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7577 u64 64) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,(R u48 (R u16 Z2461 16) 48),(R (R Z3986 u14 14) u78 78)⟩,⟨Z333,Z1509,(R u117 Z2788 117),(R (R Z4592 u107 107) u109 109)⟩,⟨Z705,(R u4 Z1833 4),Z3355,(R (R (R Z4796 u14 14) u78 78) u124 124)⟩,⟨(R u4 Z986 4),(R u48 Z2044 48),Z3644,(R (R Z5590 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2611 u113 113) u122 122),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩,⟨(R u68 Z379 68),Z1562,(R Z2884 u64 64),(R Z4714 u120 120)⟩,⟨Z743,(R u117 Z1900 117),Z3422,(R (R (R Z4832 u14 14) u78 78) u96 96)⟩,⟨(R u53 Z1041 53),(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3741,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7786 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R u91 Z1372 91),(R (R Z2718 u120 120) u124 124),Z4166⟩,⟨(R Z514 u27 27),(R u16 Z1614 16),(R (R Z3073 u59 59) u64 64),(R (R Z4752 u14 14) u78 78)⟩,⟨(R u48 (R u16 Z778 16) 48),Z1965,Z3503,(R (R (R Z4855 u14 14) u78 78) u120 120)⟩,⟨Z1102,Z2319,Z3828,Z6976⟩⟩,⟨⟨(R u65 Z214 65),Z1469,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4438 u96 96) u109 109)⟩,⟨(R u68 Z581 68),Z1765,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z4775 u14 14) u78 78) u107 107)⟩,⟨Z914,Z2007,Z3591,(R (R (R Z4889 u14 14) u78 78) u115 115)⟩,⟨Z1135,(R u48 Z2407 48),Z3877,Z7185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7631 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1186,(R u48 (R u16 Z2472 16) 48),(R (R Z4003 u14 14) u78 78)⟩,⟨(R u4 Z340 4),Z1518,(R u53 Z2808 53),(R (R Z4620 u107 107) u127 127)⟩,⟨(R u16 Z709 16),(R u4 Z1838 4),Z3375,(R (R Z4814 u14 14) u78 78)⟩,⟨(R u68 Z999 68),(R Z2078 u112 112),Z3684,(R (R Z5724 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1300,(R Z2639 u59 59),(R (R Z4044 u14 14) u78 78)⟩,⟨(R u1 Z398 1),Z1569,(R u57 Z2918 57),(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨Z747,(R u117 Z1913 117),Z3428,(R (R (R Z4836 u14 14) u78 78) u96 96)⟩,⟨(R u117 Z1062 117),Z2196,Z3762,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7807 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u123 (R u91 Z1377 91) 123),(R u53 Z2725 53),Z4230⟩,⟨(R Z541 u107 107),(R u16 Z1623 16),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4759 u14 14) u78 78) u107 107)⟩,⟨(R u65 Z840 65),Z1972,Z3534,(R (R (R Z4870 u14 14) u78 78) u107 107)⟩,⟨Z1116,(R u48 Z2350 48),Z3837,(R (R Z7008 u64 64) u128 128)⟩⟩,⟨⟨Z251,Z1476,(R u53 Z2756 53),(R (R Z4458 u96 96) u124 124)⟩,⟨Z599,Z1787,(R (R Z3233 u59 59) u64 64),(R (R (R Z4781 u14 14) u78 78) u124 124)⟩,⟨Z940,Z2013,Z3610,(R (R (R (R Z4895 u14 14) u78 78) u115 115) u124 124)⟩,⟨Z1149,Z2412,Z3881,(R (R Z7256 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15264 ok15264)
