import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38828 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90169885884436) (lf 90119)) (node (lf 88859811120685952419553286) (lf 139647037456462) (lf 14496235580) (lf 88859811120685952419553286)) (node (lf 6107521091) (lf 1026940568519524406) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 1022431474152505358) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646745) (lf 3309929) (lf 828744798835245078) (lf 1646745)) (node (lf 1062946280693858444) (lf 1135043454465704056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726246480931749908) (lf 9372026955618059157562) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 1022431476434206768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 1144008872412823596) (lf 7674674284960909033504) (lf 10403094675)) (node (lf 11363716799950563344404) (lf 9298140892434703007788) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 119311441764553) (lf 981902372551442510) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121147479) (lf 666609714691473420) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328845) (lf 1026922978548154426) (lf 8191210143922015158310) (lf 14832328845)) (node (lf 12819243169) (lf 8043744282121173909550) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 9298276023513268551766) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 7231844330904412749838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3359055) (lf 9932603412) (lf 1597575)) (node (lf 7046766629) (lf 1135023663390621780) (lf 999903577860980798) (lf 7046766629)) (node (lf 53331750412361) (lf 1144046255204073526) (lf 53331750412361) (lf 53331750412361)) (node (lf 614443) (lf 124804636573718) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 3473779) (lf 7969885235038023893014) (lf 11476885643)) (node (lf 105015240155279) (lf 837764092583657516) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002018649834406084) (lf 125358553464916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990543024) (lf 104460248924220) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1237015) (lf 95666572099630) (lf 114359947362336) (lf 1237015)) (node (lf 1515577) (lf 954858784151748654) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 1144039658134208590) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440295481) (lf 7231952416195958210572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6375612439) (lf 14227767303) (lf 96764003057712) (lf 6375612439)) (node (lf 8338874188302428700867) (lf 9150611976940543574062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 1035953265466703968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 828740400788733966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3178841) (lf 5903651740395191353366) (lf 1613957)) (node (lf 3959808043) (lf 1080983766262743130) (lf 13288407110) (lf 3959808043)) (node (lf 5839167571) (lf 963872580610670650) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 1022407286104293408) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 3473789) (lf 7969714100451206758426) (lf 783705509597364358)) (node (lf 11879702701) (lf 8855274919476792344620) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 126458467762266) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 1022431477910601798) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 8926117942) (lf 96768029491236) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 9150422825756193669166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1026937269984690260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 666610817155891214) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613441822734) (lf 15436144742) (lf 7674701319752812838968) (lf 10551960982613441822734)) (node (lf 56630687899719) (lf 102261024309302) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 9372063007504822370404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 8117504219226196017166) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3473761) (lf 7969714098252183502870) (lf 335897)) (node (lf 33538124849165) (lf 1117018059967332359) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 9150548933142830039098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523751535) (lf 124805576097828) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 94567060127788) (lf 8191210137324945391642) (lf 11879456911)) (node (lf 417811) (lf 1080958476085739564) (lf 417811) (lf 417811)) (node (lf 8191327264458147414166) (lf 131956831289446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 14496325720) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 136348368306230) (lf 108862657576996) (lf 6107389979)) (node (lf 4228341815) (lf 95663954706478) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001999) (lf 9372026969911710318676) (lf 53332690001999) (lf 53332690001999)) (node (lf 139105000128732) (lf 82472901722126) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3020202019) (lf 117656670355534) (lf 120958627840056) (lf 3020202019)) (node (lf 5973286983) (lf 117653516173366) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 1022407284762116108) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 7969669061156398088212) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 91269397528596) (lf 286731)) (node (lf 783718705347707014) (lf 981901273039798279) (lf 14898937916) (lf 783718705347707014)) (node (lf 119860392116362) (lf 125351037239350) (lf 119860392116362) (lf 119860392116362)) (node (lf 108807751488355205487591464) (lf 16845488142) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812045835) (lf 3457387) (lf 855766396733718550) (lf 1812045835)) (node (lf 26941189316623) (lf 1144050653854679160) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530389) (lf 14362001486) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312605488510992464) (lf 11812167728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 837765197128482862) (lf 855771894291857440) (lf 12013723795)) (node (lf 34638441930791) (lf 1144008871808598060) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 1144031961552699470) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800631) (lf 82472767504396) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832279693) (lf 1080966174076698682) (lf 8191291208715307974694) (lf 14832279693)) (node (lf 12752191648) (lf 981880382721572910) (lf 12752191648) (lf 12752191648)) (node (lf 17047478490) (lf 1080983764853325914) (lf 17047478490) (lf 17047478490)) (node (lf 3416479) (lf 8191075022739054264334) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3211601) (lf 882786897804951572) (lf 1335443)) (node (lf 11342766245) (lf 117656670437462) (lf 114362363281476) (lf 11342766245)) (node (lf 62128917192777) (lf 12482887738) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 1022438071759241238) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 114359276273686) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 981879282806997036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958515) (lf 124809065988156) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 1035923580867362862) (lf 8191345248612301635616) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 1026916379263418414) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584816600607743361050) (lf 1135039055815114830) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164280) (lf 9395732492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 14362001415) (lf 108863462883376) (lf 1812127759)) (node (lf 11953868501719538221060) (lf 9150620984139798331438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944727638820388896) (lf 1080990361923141728) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178773) (lf 990869989521588238) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3293529) (lf 7231817313704694988822) (lf 319495)) (node (lf 11611234467) (lf 125353386082400) (lf 8191345275000580702288) (lf 11611234467)) (node (lf 5839151123) (lf 1116994970222968890) (lf 5839151123) (lf 5839151123)) (node (lf 8389501029) (lf 1022424878290599968) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 3383707) (lf 87971265249306) (lf 1140973581)) (node (lf 16174686383) (lf 11543363628) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 139652607492186) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 124807858159686) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 117656804573238) (lf 7674674287159932289060) (lf 10268893333)) (node (lf 105015911276699) (lf 116559910174766) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605909) (lf 1144030862041153620) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 6124994650483552600078) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 16644087928) (lf 8117450199120411656248) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 1144016568389681206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820260036) (lf 9298276032309361573990) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309863) (lf 118756785979406) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3391845) (lf 87970996813846) (lf 1187975)) (node (lf 97318390292645) (lf 1144039658738401380) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 9150566947541339553850) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449927759) (lf 124805576458276) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 94566926106668) (lf 118757591285786) (lf 14026940557)) (node (lf 102266595197074) (lf 954857685445673004) (lf 102266595197074) (lf 102266595197074)) (node (lf 9076798001593970114710) (lf 136355548954736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958565) (lf 16846127196) (lf 958565) (lf 958565))) (node (node (lf 14698111123) (lf 138547525812278) (lf 11006705700) (lf 14698111123)) (node (lf 8523341883) (lf 1116988373153202222) (lf 8523341883) (lf 8523341883)) (node (lf 6510338127) (lf 981902372954128470) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902529118) (lf 7231817309306648477710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905692598437) (lf 8926265422) (lf 936853181466918972) (lf 125905692598437)) (node (lf 7047028805) (lf 131948912164918) (lf 7047028805) (lf 7047028805)) (node (lf 1108012517094375590) (lf 124803965485068) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391797) (lf 6125039689778361270292) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1026937272199315540) (lf 108864402407486) (lf 1035923583015338118)) (node (lf 52232238784527) (lf 139646433230902) (lf 52232238784527) (lf 52232238784527)) (node (lf 893003) (lf 124804502355988) (lf 893003) (lf 893003))) (node (node (lf 2885804043) (lf 3408241) (lf 7969849206241004863510) (lf 2885804043)) (node (lf 91277957943850287122169894) (lf 6862972516317008347180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007239381) (lf 15435874382) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488242360368) (lf 882806688678707256) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 95666437734446) (lf 7969849211738563002400) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 9150620983040286703660) (lf 34638307680295) (lf 34638307680295)) (node (lf 977398781112287384) (lf 1135026961187029070) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114800375) (lf 8191093036038052151308) (lf 17114800375) (lf 17114800375))) (node (node (lf 120956615032972) (lf 1135009369605242938) (lf 120957419880486) (lf 120956615032972)) (node (lf 1597507) (lf 9298140893534214635566) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 9298185953719744233562) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 738668408241160206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8191291198819703324692) (lf 1089541)) (node (lf 12416524453) (lf 1080981567239487574) (lf 13154189380) (lf 12416524453)) (node (lf 12396716473473078722576) (lf 12483035194) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056431) (lf 124804905009178) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3473785) (lf 120956346138646) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 1144008871808253996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 125358687682646) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 811068) (lf 811091) (lf 811091))) (node (node (lf 117657945956486) (lf 1135002772535476270) (lf 10738270240) (lf 117657945956486)) (node (lf 16711622825) (lf 1144009971319881774) (lf 16711622825) (lf 16711622825)) (node (lf 122610379350171) (lf 8855401042256591503444) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641107641) (lf 8191345237617185357836) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375563279) (lf 14630469639) (lf 120958090969136) (lf 6375563279)) (node (lf 125908377182403) (lf 9372026949020989390894) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 1144046255204073568) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 7674701296663068655630) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3440987) (lf 8191048005539336503318) (lf 1368199)) (node (lf 12550791339) (lf 131950455947360) (lf 8191345279398627213400) (lf 12550791339)) (node (lf 14698586323) (lf 954865382027067450) (lf 14698586323) (lf 14698586323)) (node (lf 16980517101) (lf 1022438072430329888) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731789) (lf 3506559) (lf 7674638252865355120666) (lf 2214731789)) (node (lf 16174686381) (lf 11543511084) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 16643981408) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 1022438075651555408) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 6442893319) (lf 855774093315112996) (lf 10805780629)) (node (lf 1126002723126591642) (lf 125356003328046) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353243) (lf 9298185950421209350228) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 7010438366023221690382) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 108863999754296) (lf 87650737709102135901454371)) (node (lf 963880284776317062) (lf 14630469686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074083391570215076) (lf 9372081028500401651824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 122055320911886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3539301) (lf 90170020102166) (lf 1187973)) (node (lf 130304007577765) (lf 1135033558861054054) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076869) (lf 1080966172667281466) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449731119) (lf 1022418281623388198) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 94566926254124) (lf 122056126218266) (lf 7674638256168252850316)) (node (lf 3422855189) (lf 9371900847131911159852) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769431) (lf 139654620758136) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114389) (lf 1859688) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073868947) (lf 12483354682) (lf 7674674288259443916838) (lf 120409073868947)) (node (lf 8523341871) (lf 8043735274921919152174) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 1026938369496318038) (lf 6376087639) (lf 6376087639)) (node (lf 115457101795695841518534718) (lf 8191048001141289992206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 126452897726542) (lf 12751192124) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1026937269984591926) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 1022435872064864268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359031) (lf 8191075026037589147668) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 101165002326036) (lf 1597573)) (node (lf 3825541159) (lf 1080980467727859796) (lf 972881980096708670) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1117019159478976566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 124804502716436) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3539313) (lf 104463671476246) (lf 13624254603)) (node (lf 97318524510375) (lf 8855220876281263800364) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704738771093) (lf 17046683726) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990128) (lf 124806918635576) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182981044251920580612) (lf 963865986695086126) (lf 108862389141536) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 9372080991117006307372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018828214424) (lf 131948912312398) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 17114783959) (lf 6789194529629104635916) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128795) (lf 638983) (lf 7231952435987167510576) (lf 4228128795)) (node (lf 13356277955) (lf 1135002771931267118) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 9372026973210245202010) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 91268994875406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3408215) (lf 8191345242015231868948) (lf 565253)) (node (lf 3154485291) (lf 119855693693018) (lf 118760544075846) (lf 3154485291)) (node (lf 16107839632) (lf 136351925076026) (lf 16107839632) (lf 16107839632)) (node (lf 1859755) (lf 1022438072027676698) (lf 1859755) (lf 1859755))) (node (node (lf 5301985295) (lf 3375485) (lf 720660606801412122) (lf 5301985295)) (node (lf 62125695688749) (lf 7896044227642150830124) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 138552827412566) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 12751495230) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 102263507337270) (lf 91270471270436) (lf 3825410071)) (node (lf 34638710399003) (lf 8043618181331607306286) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 8412697198885266473044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521802424) (lf 5903624714399380570126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375858199) (lf 15301910628) (lf 882806686598266936) (lf 6375858199)) (node (lf 8412670170696942895236) (lf 102259816349750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 855762001505796110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335879) (lf 3318163) (lf 720658407778156566) (lf 335879)) (node (lf 33538124898341) (lf 1035953267547095140) (lf 122060555403356) (lf 33538124898341)) (node (lf 14430134467) (lf 9371900854828492554298) (lf 14430134467) (lf 14430134467)) (node (lf 16980484269) (lf 16845635616) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436088337) (lf 116557158711303) (lf 999883785980313626) (lf 5436088337)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 131956697071716) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 990910671921840216) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 126452763508790) (lf 11006345252) (lf 14563942553)) (node (lf 68723570860077) (lf 138550143057966) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 9298194957620464107604) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050138345532) (lf 7969669057857863204878) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013854883) (lf 17046741118) (lf 8117540271112959230008) (lf 12013854883)) (node (lf 1035945575395639430) (lf 16107044918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798918) (lf 1022398488668962828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 6789077440436839301140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3457383) (lf 792716001816215574) (lf 1253521)) (node (lf 1062946280693907620) (lf 1135039056419192944) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 64327135043605) (lf 9150611983537613340730) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 124805710676006) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 1080958477495304236) (lf 91270202834976) (lf 3422724115)) (node (lf 4093943829) (lf 9298122878036193493036) (lf 4093943829) (lf 4093943829)) (node (lf 103971162662587912732344344) (lf 1080980466318344270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748884) (lf 7674485122781442850828) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10805797005) (lf 963872583764852794) (lf 990883183661121574) (lf 10805797005)) (node (lf 140200551866543) (lf 8855392014166615818286) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 1144031961552781398) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678910) (lf 6493974567954688507918) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 56628540137507) (lf 136347495546887) (lf 999907975236206652) (lf 56628540137507)) (node (lf 14564270277) (lf 117654187327542) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 15234859020) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522871) (lf 7231862348601457147924) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 6789149498030877360148) (lf 155655)) (node (lf 96218610196643) (lf 963886877416013908) (lf 999920069864292412) (lf 96218610196643)) (node (lf 6107521035) (lf 1117012562409111606) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642313) (lf 1022438071222370318) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3359083) (lf 7674674279463350894614) (lf 1646761)) (node (lf 1433647) (lf 1135043454599921784) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 9298276008120105762874) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695761) (lf 124806381764656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 95666437537838) (lf 7969822190140798730272) (lf 12013707411)) (node (lf 34638441930803) (lf 1026915279752134700) (lf 34638441930803) (lf 34638441930803)) (node (lf 136903762043093) (lf 117654187327566) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147447) (lf 7231790286609372577804) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747853) (lf 1026922978682372154) (lf 104464745218086) (lf 10805747853)) (node (lf 12416589985) (lf 963865984212058158) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 9372062999808240975958) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227907) (lf 7674566188674247294990) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3440975) (lf 8191210134026410508308) (lf 1204363)) (node (lf 3825606697) (lf 1144030862511161428) (lf 122058542137406) (lf 3825606697)) (node (lf 62128917192783) (lf 1135043453861691446) (lf 62128917192783) (lf 62128917192783)) (node (lf 109412288176133264657432618) (lf 1022431474689376278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 3506547) (lf 108861718052886) (lf 13624369291)) (node (lf 131403519221903) (lf 11543167020) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117540287063797563540) (lf 126458065109076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974965) (lf 124807320944700) (lf 974965) (lf 974965))) (node (node (lf 5838675991) (lf 1026916381478387758) (lf 8117540257918819696672) (lf 5838675991)) (node (lf 3825655849) (lf 963865983540707374) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961290) (lf 1080990361923141710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 101164465455116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128783) (lf 14228185172) (lf 11811651632) (lf 4228128783)) (node (lf 1613893) (lf 9298185929530488422446) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 1080989262411497568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260685) (lf 8191183109130111352846) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3211609) (lf 6493947550754970746902) (lf 1105927)) (node (lf 3959775267) (lf 1117012563281772634) (lf 8117540284307098763344) (lf 3959775267)) (node (lf 6107603027) (lf 102261024473146) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 1022408385615937568) (lf 7584194661) (lf 7584194661))) (node (node (lf 95667176464518) (lf 3506557) (lf 8117288053041151606810) (lf 95667176464518)) (node (lf 132503030849709) (lf 9150422824656682041388) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 131956025983066) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 1022435875957178438) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 9060335670) (lf 828752495416639524) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 9297996778346138517550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 1035944469373648980) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 81373390077966) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 16107217008) (lf 8191210153817619808312) (lf 1318945)) (node (lf 56630687948871) (lf 1026922976333217846) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359011) (lf 8191291195521168441358) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598057) (lf 3490145) (lf 8117288050842128351254) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1135032459349426276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 9298122885732774887482) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 1022425978070679588) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 837764097616855084) (lf 855768598575562778) (lf 14026940559)) (node (lf 3959873587) (lf 1135001672419491884) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 136354877866086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 15235481688) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 136347495350279) (lf 114360215797796) (lf 50031738707987)) (node (lf 69823216705591) (lf 1026916379263615022) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 9298276022413756923988) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105000063196) (lf 5903651735997144842254) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6778331173) (lf 117656804573262) (lf 999900279326097464) (lf 6778331173)) (node (lf 7047028807) (lf 119852807864374) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365720846534) (lf 1022408384273760268) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260721) (lf 8191029990041315360788) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 96766955749396) (lf 548875)) (node (lf 8486285992611741450374) (lf 981901276059746388) (lf 852028) (lf 8486285992611741450374)) (node (lf 44535523139599) (lf 126450683084854) (lf 44535523139599) (lf 44535523139599)) (node (lf 108807751488355205353373736) (lf 1022405086275698708) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885787659) (lf 3539307) (lf 999881586957058070) (lf 2885787659)) (node (lf 34637904994319) (lf 1144052852743716988) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 14630469710) (lf 121510330785989) (lf 121510330785989)) (node (lf 13577312605488510992432) (lf 16845766704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 837765197262700590) (lf 999887084515196960) (lf 14161207443)) (node (lf 34638441930775) (lf 8855464070661142249516) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762026697) (lf 119853210615886) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798679) (lf 7674566187574735667212) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971266199692) (lf 1080966174210916410) (lf 114360350015526) (lf 87971266199692)) (node (lf 12752126112) (lf 8486484154289517969454) (lf 12752126112) (lf 12752126112)) (node (lf 17047478486) (lf 1135026961187078234) (lf 17047478486) (lf 17047478486)) (node (lf 3482023) (lf 720654012684435470) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3244369) (lf 107762072190996) (lf 1597587)) (node (lf 11879653543) (lf 1026938371710943318) (lf 118760409858116) (lf 11879653543)) (node (lf 62128917192721) (lf 116560715481146) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941707) (lf 124804636934166) (lf 1941707) (lf 1941707))) (node (node (lf 1206973497100812292) (lf 3408249) (lf 8191327228716233981974) (lf 1206973497100812292)) (node (lf 8781442908838841073806) (lf 94564442882092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834291348) (lf 139652204838996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974947) (lf 120952923586620) (lf 974947) (lf 974947))) (node (node (lf 83573018345606) (lf 1080959577006932014) (lf 120957017227296) (lf 83573018345606)) (node (lf 66524279136281) (lf 1035923578652377134) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 1135043453861691470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 104463000387596) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079639) (lf 14362402902) (lf 114361021104176) (lf 4228079639)) (node (lf 11953940559313576148996) (lf 9298194936729743179822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 1135033558256894048) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 999877188910546958) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3342681) (lf 7674539171474529533974) (lf 581639)) (node (lf 12550774955) (lf 126452763508832) (lf 120960238452816) (lf 12550774955)) (node (lf 6107586627) (lf 1135009369000886330) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 1022425977802244128) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3408255) (lf 90170288537626) (lf 2214731791)) (node (lf 11879686313) (lf 116559775957036) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 15301640288) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 15235334214) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 119855693643830) (lf 7969822192339821985828) (lf 10805780631)) (node (lf 1126004372998078634) (lf 117659421818926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057749) (lf 8486529211176512684116) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056411) (lf 6493929531958414721038) (lf 2056411) (lf 2056411))) (node (node (lf 1319065) (lf 16643981319) (lf 107764488110136) (lf 1319065)) (node (lf 118210990497987) (lf 639030) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099008066820260004) (lf 9372063008604333998182) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375405) (lf 8191345238716696985614) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3424613) (lf 6125057705276382412822) (lf 1253511)) (node (lf 97318390292621) (lf 1080990363466727526) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995625029) (lf 9298140900131284402234) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449927727) (lf 15235055652) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 94567060324396) (lf 8191345245313766752282) (lf 11879587985)) (node (lf 4094107699) (lf 8855392013067104190508) (lf 4094107699) (lf 4094107699)) (node (lf 1777753) (lf 138554572243056) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 124809468772446) (lf 958549) (lf 958549))) (node (node (lf 12550627467) (lf 139646903238710) (lf 792724800862027814) (lf 12550627467)) (node (lf 4228309039) (lf 1135002771931119662) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8855419057754612645974) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 7674539167076483022862) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774711505958748292) (lf 9060483150) (lf 972881979022753852) (lf 774711505958748292)) (node (lf 5973352521) (lf 136347495546934) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 1022421578413490188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 6789122476433113088020) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7674674278363839266836) (lf 1138821)) (node (lf 1384489) (lf 1026937269984591879) (lf 7969930293024530235454) (lf 1384489)) (node (lf 43435743043599) (lf 1117018059967332406) (lf 43435743043599) (lf 43435743043599)) (node (lf 892971) (lf 1022425976996937748) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3441009) (lf 8117423158830949711894) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 95669054717996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 16107044942) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507191877809) (lf 1022425979412856888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 95666571952174) (lf 8117423164328507850784) (lf 1220629)) (node (lf 34638307680279) (lf 9371981911925203976236) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117012018962530456) (lf 1144034160575987790) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16712130791) (lf 90169349013516) (lf 16712130791) (lf 16712130791))) (node (node (lf 120957017686156) (lf 1144016568860000314) (lf 122056931524646) (lf 120957017686156)) (node (lf 4765294659) (lf 9371927869829187059758) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 8855473103149164445786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 738668411193950222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3424597) (lf 114359142055956) (lf 106501)) (node (lf 12416589993) (lf 1117010364258517078) (lf 8191291226307494019142) (lf 12416589993)) (node (lf 16107839688) (lf 125356808634426) (lf 16107839688) (lf 16107839688)) (node (lf 1958091) (lf 1022425977399590938) (lf 1958091) (lf 1958091))) (node (node (lf 11611021453) (lf 3506553) (lf 999881587628425238) (lf 11611021453)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 65427317923927) (lf 126458199326806) (lf 65427317923927) (lf 65427317923927)) (node (lf 811059) (lf 1859644) (lf 811059) (lf 811059))) (node (node (lf 117657878806662) (lf 1135002772669693998) (lf 747687702123823140) (lf 117657878806662)) (node (lf 16711622809) (lf 102266258800686) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 9298122900026426048596) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905708437720) (lf 120955675049996) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375858203) (lf 14630838362) (lf 122057602613296) (lf 6375858203)) (node (lf 125908377215173) (lf 9298276001523035996206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892579) (lf 1144050653250650208) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 7969849201842958352398) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3473755) (lf 693636812966674454) (lf 1630343)) (node (lf 12550758563) (lf 138546787385349) (lf 120960775323736) (lf 12550758563)) (node (lf 14295916739) (lf 8412670162993851039802) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 1022439171941974048) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 3539327) (lf 96767358402586) (lf 3288473613)) (node (lf 16174686377) (lf 125355869110316) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 16912449632) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1022439175163199568) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 9060483126) (lf 936838887815741476) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 126455514972206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 9371972926716181774420) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 7231799294908138962958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 16912449543) (lf 7969930289725995352120) (lf 11208532131)) (node (lf 1035937878814244998) (lf 786486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 9530310670) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3359079) (lf 747680005542428694) (lf 1253509)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076821) (lf 1135009369001033786) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194343) (lf 124805710315558) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 10335617050) (lf 1204243)) (node (lf 4094107685) (lf 963864884700430380) (lf 4094107685) (lf 4094107685)) (node (lf 66526963769429) (lf 139654889193596) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 2056296) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868939) (lf 102263507501114) (lf 101166210285606) (lf 120409073868939)) (node (lf 12819325103) (lf 954858784957300782) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451407) (lf 1035945568885276758) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204310257855) (lf 693632414920163342) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1026915284316102788) (lf 131950321729614) (lf 999906875724562492) (lf 1026915284316102788)) (node (lf 14027399367) (lf 1080980466318344246) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1022438071088152588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408183) (lf 87970862596116) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 855765297222090772) (lf 1138823)) (node (lf 7046766631) (lf 1117009264746889300) (lf 118760007204926) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 1135033558256894006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909355) (lf 15234924564) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3359091) (lf 7969876227838769135638) (lf 10403045515)) (node (lf 97318524510351) (lf 9150368781461153497132) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330671253) (lf 117661971955796) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 12348842040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408787) (lf 963865986829303854) (lf 7969930276531855818784) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 837765192095285294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 138546787385422) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8191147079233580695564) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612443) (lf 1105998) (lf 101166881374256) (lf 6375612443)) (node (lf 13624713411) (lf 1144009971320225838) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 9298276025712291807322) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 7010555459613533536270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3424599) (lf 120956211920916) (lf 1155205)) (node (lf 3020251171) (lf 119855827910746) (lf 8191345269503022563398) (lf 3020251171)) (node (lf 131955422724240) (lf 138550948364346) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056363) (lf 124804905369626) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 7010483408616565243930) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 8043618180232095678508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 139652339056726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 15235268670) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 102263641554998) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 33539064422427) (lf 837765194645454894) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 8486484175180238897236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708208312) (lf 6124985643284297842702) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375858191) (lf 15301927012) (lf 936849882932019256) (lf 6375858191)) (node (lf 1026937276495052932) (lf 954865381221548086) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930430971973) (lf 9298240002412830916708) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522847) (lf 104463134605326) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598023) (lf 3375457) (lf 7010483406417541988374) (lf 598023)) (node (lf 33538393350181) (lf 1035953267681312868) (lf 14764802140) (lf 33538393350181)) (node (lf 14430134419) (lf 963872581281824826) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399366828) (lf 1022408385884373028) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5436219409) (lf 783720902088310828) (lf 10335256602) (lf 5436219409)) (node (lf 450611) (lf 138550008840236) (lf 450611) (lf 450611)) (node (lf 135804653068439) (lf 136354743648356) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 1022438076188426328) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 126452897726518) (lf 7231979450987862016036) (lf 14564139161)) (node (lf 8389107757) (lf 139649654702126) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034767) (lf 9371981933915436531796) (lf 53332690034767) (lf 53332690034767)) (node (lf 114852565098911132447113276) (lf 8117243010447808053262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013887651) (lf 17046683655) (lf 8191327247407931654200) (lf 12013887651)) (node (lf 1646665) (lf 16643981366) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022399588180606988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506479) (lf 7010438369321756573716) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384593) (lf 3506535) (lf 7010555464011580047382) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1135039056553410672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632900) (lf 9298185936127558189114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 15235072038) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 1116987274514333740) (lf 7674638256163890004000) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 981879283209945132) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 103972048106303450790821912) (lf 1117009263874179150) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023543) (lf 78074720927756) (lf 2023543) (lf 2023543))) (node (node (lf 14832378011) (lf 963872583899070522) (lf 11140562982) (lf 14832378011)) (node (lf 139650796044462) (lf 9150539919346505515054) (lf 139650796044462) (lf 139650796044462)) (node (lf 6376054863) (lf 9298185951520720978006) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443547838) (lf 6789122473134578204686) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628540203047) (lf 136348502523982) (lf 13288128572) (lf 56628540203047)) (node (lf 14564335817) (lf 1080981565829988406) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 16845471756) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227961) (lf 7674584206371291693076) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548871) (lf 3440955) (lf 7010510426915794632724) (lf 548871)) (node (lf 127005338443943) (lf 981901273039798277) (lf 14764703804) (lf 127005338443943)) (node (lf 14698504387) (lf 1135026961187029046) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 124804100063246) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 8191183113528157863958) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 1144050653720461432) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237843) (lf 9372080998813587701818) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129722499121) (lf 11811971120) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 95666571755566) (lf 8191183119025716002848) (lf 14161191059)) (node (lf 31339772796967) (lf 1080958476085887020) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764505) (lf 1080981565829988430) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800679) (lf 81373255860236) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378005) (lf 1035930177802911802) (lf 7969885243834116915238) (lf 14832378005)) (node (lf 104465954111648) (lf 8855401021365870575662) (lf 104465954111648) (lf 104465954111648)) (node (lf 14967062742) (lf 1026940568519573594) (lf 14967062742) (lf 14967062742)) (node (lf 3293443) (lf 7969714093854136991758) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3457359) (lf 104463537258516) (lf 1335435)) (node (lf 7046832169) (lf 1144030862041055239) (lf 12751536190) (lf 7046832169)) (node (lf 53331750412305) (lf 1144050653250650166) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958125) (lf 972859989528608790) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 7969930271034297679894) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 94563234922540) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 131955623329876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958563) (lf 124807857881148) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 1026916381612605486) (lf 8191327234213792120864) (lf 47832447000599)) (node (lf 3825655833) (lf 981880382318624814) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 1117019159478976590) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 999876089398919180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612431) (lf 14362001413) (lf 104465416306736) (lf 6375612431)) (node (lf 55531042021443) (lf 9371972905825460846638) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600452128) (lf 1135032458745249888) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 101164599672846) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3227993) (lf 693636810013884438) (lf 122887)) (node (lf 3959775243) (lf 1135026961791287386) (lf 8191327260602071187536) (lf 3959775243)) (node (lf 6107619411) (lf 1026922976333381690) (lf 6107619411) (lf 6107619411)) (node (lf 8389533805) (lf 1022413883174158368) (lf 8389533805) (lf 8389533805))) (node (node (lf 95667109314694) (lf 3539325) (lf 8191075029336124031002) (lf 95667109314694)) (node (lf 11879702697) (lf 9297996777246626889772) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 136354072559706) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 1022438074980466758) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 116557158711350) (lf 7010591500505180471332) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 9371783754641110941742) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817045) (lf 1080980466318442580) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007675) (lf 5682272792713718054926) (lf 1007675) (lf 1007675))) (node (node (lf 6509830169) (lf 16107233392) (lf 104465953177656) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 1116994970222805046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 9298240003512342544486) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 114358739402766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 8191075027137100775446) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 1135032459483644004) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51133264076883) (lf 981886979791339578) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584210991) (lf 1022435873675477028) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 11543814188) (lf 104463939911706) (lf 10805715085)) (node (lf 12550824099) (lf 7896161321232462676012) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 138553901154406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024117) (lf 16846094424) (lf 1024117) (lf 1024117))) (node (node (lf 50031738707979) (lf 136348502523958) (lf 118758262374436) (lf 50031738707979)) (node (lf 4228341807) (lf 1035923578652573742) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 9372062998708729348180) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 6493947546356924235790) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6778363941) (lf 119855693643854) (lf 122058139484216) (lf 6778363941)) (node (lf 5436416069) (lf 6443089974) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 1022413881831981068) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 82473304375316) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 828743699323617300) (lf 548883)) (node (lf 1035920284480454790) (lf 116557158809684) (lf 7969885257028256448574) (lf 1035920284480454790)) (node (lf 52232238784583) (lf 131948912312374) (lf 52232238784583) (lf 52232238784583)) (node (lf 909421) (lf 1022407285298987028) (lf 909421) (lf 909421))) (node (node (lf 5033271307) (lf 3285391) (lf 10066821142) (lf 5033271307)) (node (lf 25841409253391) (lf 1144052852877934716) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 786510) (lf 121510330785941) (lf 121510330785941)) (node (lf 111225344864161882050265136) (lf 101161714024504) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013756563) (lf 11678031918) (lf 10737909792) (lf 12013756563)) (node (lf 65425170178103) (lf 9371972904725949218860) (lf 65425170178103) (lf 65425170178103)) (node (lf 136903762026649) (lf 1080983764853276750) (lf 136903762026649) (lf 136903762026649)) (node (lf 7986798647) (lf 87970325725196) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017735316) (lf 1116994971095728186) (lf 118758396592166) (lf 120957017735316)) (node (lf 104465954111648) (lf 8855419035764380090414) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051161) (lf 1144034160576036954) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 87970459942926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3260753) (lf 108861583835156) (lf 1597603)) (node (lf 12416524455) (lf 1026938369496236039) (lf 8191345268403510935620) (lf 12416524455)) (node (lf 12396644407632502259728) (lf 117660227125306) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941675) (lf 16845553686) (lf 1941675) (lf 1941675))) (node (node (lf 1206988890263601156) (lf 3424633) (lf 118757322850326) (lf 1206988890263601156)) (node (lf 8781505959783715651726) (lf 1116987273641377836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 124809468690492) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 1080959577141149742) (lf 999887085186564128) (lf 963853893275631750)) (node (lf 8120639513) (lf 1116988373153005614) (lf 8120639513) (lf 8120639513)) (node (lf 122610379350227) (lf 1144050653250650190) (lf 122610379350227) (lf 122610379350227)) (node (lf 113643491687329514818043960) (lf 114358605185036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375563287) (lf 14630469637) (lf 118759067680816) (lf 6375563287)) (node (lf 97926681115941660810297348) (lf 9371981913024715604014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1144040757645852768) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 78072305385486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3359067) (lf 7969687076654419230742) (lf 1171591)) (node (lf 11611234443) (lf 126452897726560) (lf 122059750096976) (lf 11611234443)) (node (lf 6107586579) (lf 1144016568389845050) (lf 6107586579) (lf 6107586579)) (node (lf 8389500973) (lf 1022431475360464928) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3441023) (lf 91269800181786) (lf 3288473615)) (node (lf 132503030833321) (lf 117659287601196) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 15435874400) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 16845946950) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 6442893317) (lf 828752498369429540) (lf 12416393367)) (node (lf 1126004372998078618) (lf 119858445107246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766869) (lf 8855464092651374805076) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056379) (lf 6789077437138304417806) (lf 2056379) (lf 2056379))) (node (node (lf 1319057) (lf 16644104312) (lf 7674737348549831868472) (lf 1319057)) (node (lf 127008023060679) (lf 14227767350) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062975421309026468) (lf 9372081023002843512934) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440941) (lf 120955809267726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3457381) (lf 738672806287671318) (lf 1384583)) (node (lf 95119232770189) (lf 1117019160351539302) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 1026922976333529146) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523735119) (lf 16845668388) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 954857687928700972) (lf 120956614574106) (lf 14027071633)) (node (lf 3825623077) (lf 9150539918246993887276) (lf 3825623077) (lf 3825623077)) (node (lf 53332287348821) (lf 139654083887216) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980582645) (lf 15235530846) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111115) (lf 139647037456438) (lf 96768163708966) (lf 14698111115)) (node (lf 69823216672815) (lf 1144009971320078382) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 9298140915524447191126) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902398014) (lf 7969687072256372719630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 125353251864654) (lf 999903577189630012) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 138546787237942) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 1022425976460066828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 7674566191972782178324) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7969822183543728963604) (lf 1204357)) (node (lf 2751782949) (lf 1035944471454072916) (lf 114361960628286) (lf 2751782949)) (node (lf 52232104501263) (lf 1135032458745249846) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 1022431474555158548) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 3457393) (lf 8191210135125922136086) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 8043564137036567134252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 16643981390) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 1022431476971077688) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704425491) (lf 954858787440328750) (lf 8191210140623480274976) (lf 5704425491)) (node (lf 34638307581975) (lf 9372026947921477763116) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150562459341049888920) (lf 125351037239374) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16712130775) (lf 747674507984289804) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813719) (lf 1144016568994218042) (lf 11140923430) (lf 2214813719)) (node (lf 5570601027) (lf 1035923578652721198) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 9298194960918998990938) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3490133) (lf 8191327227616722354196) (lf 172037)) (node (lf 828759099802173604) (lf 1135024762902249558) (lf 114362497499206) (lf 828759099802173604)) (node (lf 14027391120) (lf 126456320278586) (lf 14027391120) (lf 14027391120)) (node (lf 1958059) (lf 1022431474957811738) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3187075) (lf 122055857782806) (lf 774698310208405636)) (node (lf 26941189365801) (lf 837764093925867564) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 131955757547606) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 2056252) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 7010510435711887654948) (lf 1677910037)) (node (lf 136351858360472) (lf 837765193437495342) (lf 136351858360472) (lf 136351858360472)) (node (lf 122610245066907) (lf 9371909876321398472788) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905708437688) (lf 122055186694156) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228046863) (lf 1089632) (lf 11812012080) (lf 4228046863)) (node (lf 954873085387358340) (lf 9372080992216517935150) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859779) (lf 1144052852273938528) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 8117423154432903200782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3490139) (lf 84672461881366) (lf 139271)) (node (lf 12550758539) (lf 138547391594592) (lf 122060286967896) (lf 12550758539)) (node (lf 14295916691) (lf 8855392020763685584954) (lf 14295916691) (lf 14295916691)) (node (lf 16980484325) (lf 124805308022816) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 9060139013) (lf 101165404979226) (lf 5435957261)) (node (lf 16174686353) (lf 126455380754476) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 17046683744) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 124808529248336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 125353251864630) (lf 972867685371576356) (lf 14563877013)) (node (lf 4094124077) (lf 131953073193006) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944788) (lf 8855473099850629562452) (lf 138553297944788) (lf 138553297944788)) (node (lf 14020088513050675347516) (lf 7305586271203111387150) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 16912539772) (lf 8191291218610912624696) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 15301640246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127207) (lf 124805308178464) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408175) (lf 5903633724897170210836) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3408231) (lf 7674593214670058078230) (lf 1384581)) (node (lf 130303739076749) (lf 1144040758115811430) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1144016568389992506) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 1022425978204897318) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 6789140497428692369440) (lf 1543675923)) (node (lf 4094107669) (lf 8855401020266358947884) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769417) (lf 981901273039798350) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549845) (lf 5903597691702104670220) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983751221386) (lf 102263641718842) (lf 855775192826740774) (lf 981886983751221386)) (node (lf 17114325179) (lf 8412670156396781273134) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 1080981565830070358) (lf 6376087631) (lf 6376087631)) (node (lf 140203773386943) (lf 84671925010446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1368103) (lf 131950455947342) (lf 107759119401020) (lf 1368103)) (node (lf 14564270279) (lf 1135023662652096566) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1022439170599796748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 738671706776043540) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 936830091722719252) (lf 1204359)) (node (lf 3288670245) (lf 1117009263874179079) (lf 8191345265104976052286) (lf 3288670245)) (node (lf 100949364644899552838074382) (lf 1144040757645852726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 16845537300) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 3391859) (lf 8191237156723686408214) (lf 11476787339)) (node (lf 105015240155303) (lf 9297942734051098345516) (lf 105015240155303) (lf 105015240155303)) (node (lf 134705007206549) (lf 119860995244116) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 15235219512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295441557) (lf 981880385338818606) (lf 8117504229121800667168) (lf 14295441557)) (node (lf 93696104703966975552176150) (lf 11677384750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52233044189211) (lf 139646433230926) (lf 52233044189211) (lf 52233044189211)) (node (lf 2039929) (lf 96766418878476) (lf 2039929) (lf 2039929))) (node (node (lf 2214780943) (lf 14227767301) (lf 990888681219260464) (lf 2214780943)) (node (lf 14161584323) (lf 8486529190285791756334) (lf 14161584323) (lf 14161584323)) (node (lf 53332555735073) (lf 9372063002007264231514) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 7674638246268285353998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3473751) (lf 122055723565076) (lf 1220741)) (node (lf 3959791659) (lf 1026940570734198874) (lf 120959567364166) (lf 3959791659)) (node (lf 131955422724240) (lf 139650460008506) (lf 131955422724240) (lf 131955422724240)) (node (lf 1663147) (lf 15234973722) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 3416479) (lf 7231844337501482516506) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 837764095133827116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 14630518874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 15235317828) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 1089590) (lf 8191147092427720228900) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 8412553062806469427246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 8855419056655101018196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905573990584) (lf 7231790287708884205582) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10551960982613844508694) (lf 15435874309) (lf 101162049568824) (lf 10551960982613844508694)) (node (lf 1026937276696404100) (lf 963872580610506806) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731139018789) (lf 9372026978707803340900) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 107761669537806) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3408225) (lf 7231844335302459260950) (lf 335889)) (node (lf 26941055082509) (lf 1080989263820882020) (lf 14899019870) (lf 26941055082509)) (node (lf 14698569923) (lf 8412679170193105797178) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 1022413883442593828) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 783720902222528556) (lf 7674701303260138422298) (lf 9731956877)) (node (lf 483379) (lf 139649520484396) (lf 483379) (lf 483379)) (node (lf 135804116066455) (lf 138553766936676) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131093) (lf 1022439175700070488) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161576596) (lf 131950321729590) (lf 8191210142822503530532) (lf 7969822190145161576596)) (node (lf 1564735) (lf 954858784151945262) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 9150666041026793046100) (lf 69825498701915) (lf 69825498701915)) (node (lf 1139548161054703836) (lf 8191029986742780477454) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8338730055520019054755) (lf 17046757502) (lf 118759604551736) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 16912449590) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 1022401787203895308) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 7231799298206673846292) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3178857) (lf 7674638250666331865110) (lf 1646737)) (node (lf 1062946280693907596) (lf 1144046255673950320) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762089264516544363790356) (lf 9371972912422530613306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 16845684774) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 96767761055776) (lf 1812127763)) (node (lf 11363716799950966112276) (lf 8855419034664868462636) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103972048137830297584074776) (lf 1135023662652096590) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 102261024309253) (lf 7674701309857208188966) (lf 10403094669)) (node (lf 12819308721) (lf 9298113871936450363438) (lf 12819308721) (lf 12819308721)) (node (lf 8523604055) (lf 8855473100950141190230) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 720654009731645454) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88859811084653856798556166) (lf 138547391594574) (lf 13959299132) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1135024762163740726) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1022413881966198798) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 7969732111551181389844) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155659) (lf 3473723) (lf 7231871355800711905300) (lf 155659)) (node (lf 127005338427555) (lf 981901275925528660) (lf 122052770775100) (lf 127005338427555)) (node (lf 14698504331) (lf 1144034160575987766) (lf 14698504331) (lf 14698504331)) (node (lf 108807751456828358694338600) (lf 15234875406) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3441003) (lf 101165136543766) (lf 1006739467)) (node (lf 34637904994343) (lf 1144050653250650119) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530437) (lf 14227767374) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129454063665) (lf 15235153968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 837765192095219717) (lf 101165807632416) (lf 10403111059)) (node (lf 31339772796951) (lf 1135001672419639340) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043081) (lf 1135024762163740750) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 8191029985643268849676) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832377997) (lf 1035930177937129530) (lf 108862791794726) (lf 14832377997)) (node (lf 12752191664) (lf 9298122879135705120814) (lf 12752191664) (lf 12752191664)) (node (lf 139652943790294) (lf 1035947767908532314) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326211) (lf 8117288046444081840142) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3490127) (lf 7305793440084505690132) (lf 1597579)) (node (lf 7046897705) (lf 981902375437156438) (lf 108864805060676) (lf 7046897705)) (node (lf 62127843434513) (lf 1144052852273938486) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 3252619) (lf 8191291199919214952470) (lf 1155085)) (node (lf 7010555477762724118670) (lf 954857684640120876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958547) (lf 124808529051708) (lf 958547) (lf 958547))) (node (node (lf 5838921751) (lf 1035923580733145134) (lf 118757993938976) (lf 5838921751)) (node (lf 8120639543) (lf 95663954509870) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 1135033558256894030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 76972793757708) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858209) (lf 14362386518) (lf 107763951239216) (lf 6375858209)) (node (lf 55531042054213) (lf 8855473078959908634670) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738332016672) (lf 1144039658134208608) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162383) (lf 855761998687207438) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3277145) (lf 7010456384819777716246) (lf 188423)) (node (lf 11745468587) (lf 1135026961925505114) (lf 118761215164496) (lf 11745468587)) (node (lf 5839151171) (lf 1080966172667134010) (lf 5839151171) (lf 5839151171)) (node (lf 7584194605) (lf 124805307662368) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3359103) (lf 720660609754202138) (lf 1187857)) (node (lf 11879702673) (lf 9371783753541599313964) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 138553095848026) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 1022439174492110918) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 117656670355510) (lf 7231952429390097743908) (lf 5973155865)) (node (lf 105015911276715) (lf 11677581358) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725987057755) (lf 1135023662652194900) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072827) (lf 5903633721598635327502) (lf 2072827) (lf 2072827))) (node (node (lf 6509830161) (lf 16643981317) (lf 7969876246530466807864) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 1135009369000722486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 9372026979807314968678) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227943) (lf 8191327224318187470862) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3375461) (lf 720658410730946582) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1144039658604183652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972369477) (lf 8855419042361449857082) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735143) (lf 1022439172210409508) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 11543830572) (lf 114359544709146) (lf 11879456909)) (node (lf 12550824083) (lf 8043735273822407524396) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 139653412798566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564565) (lf 15235514460) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 138547391594550) (lf 122056797306916) (lf 12550627475)) (node (lf 69823216705583) (lf 1080959575597367342) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 9372081013107238862932) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 7010456380421731205134) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 119855827861582) (lf 12348883000) (lf 125905692565667)) (node (lf 5973286981) (lf 125351037091894) (lf 5973286981) (lf 5973286981)) (node (lf 1071983720075411622) (lf 1022418279878557708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375413) (lf 84672327663636) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7010591491709087449108) (lf 548899)) (node (lf 1035923583082487942) (lf 116557293027412) (lf 891817186803892286) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 138546787385398) (lf 44535523106831) (lf 44535523106831)) (node (lf 893027) (lf 1022418280415428628) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 3375473) (lf 7674701301061115166742) (lf 1812062219)) (node (lf 34637770711055) (lf 783720896786710572) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237829) (lf 15301640270) (lf 121510599237829) (lf 121510599237829)) (node (lf 13577312605488510795824) (lf 124806918275128) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 11678048302) (lf 7674701306558673305632) (lf 14161240211)) (node (lf 31339772698647) (lf 8855473077860397006892) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962530504) (lf 1117012562409111630) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 120957017735308) (lf 1116994971229945914) (lf 8191345251910836518950) (lf 120957017735308)) (node (lf 12349472928) (lf 9150566940944269787182) (lf 12349472928) (lf 12349472928)) (node (lf 53332690051153) (lf 8855464095949909688410) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7969930269934786052116) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1035945570965700694) (lf 120959433146436) (lf 11879653541)) (node (lf 12396716465226540187664) (lf 119859250413626) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1958115) (lf 1022418280818081818) (lf 1958115) (lf 1958115))) (node (node (lf 1206988890464952324) (lf 3449251) (lf 8191345243114743496726) (lf 1206988890464952324)) (node (lf 8781505959783715618958) (lf 1135001672419295276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721043) (lf 14362083414) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 15234564156) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 1116988374160179246) (lf 122056528871456) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 1135002771930923054) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350219) (lf 963886874932985940) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775325369) (lf 118756651761676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228079631) (lf 14630821978) (lf 8191345257408394657840) (lf 4228079631)) (node (lf 125907571876035) (lf 9298239972726016966702) (lf 125907571876035) (lf 125907571876035)) (node (lf 811043) (lf 1135039055815114848) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 9529950222) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3391835) (lf 8117261029244364079126) (lf 1237127)) (node (lf 11745452195) (lf 131950321729632) (lf 13959495760) (lf 11745452195)) (node (lf 14430150867) (lf 7896161328929044070458) (lf 14430150867) (lf 14430150867)) (node (lf 16175177957) (lf 1022435873407041568) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957263) (lf 3473791) (lf 7010555466210603302938) (lf 5435957263)) (node (lf 11879686289) (lf 119858310889516) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 16107044960) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 1022435876628267088) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 8926265398) (lf 101166076067876) (lf 14563877015)) (node (lf 1126004372998013082) (lf 11677728814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853205) (lf 9150611997831264501844) (lf 14832853205) (lf 14832853205)) (node (lf 2072701) (lf 675618013457858574) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 16912449541) (lf 8117459206319666413624) (lf 2617548835)) (node (lf 127008023044291) (lf 14362001462) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 9298276037806919712880) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457325) (lf 999877189581914126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3506533) (lf 8191093041535610290198) (lf 1646727)) (node (lf 97318390243469) (lf 1117019160485757030) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1035930175722487866) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735087) (lf 1022413883576811558) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 981879285692973100) (lf 999883786651680794) (lf 14027202705)) (node (lf 3825623061) (lf 9298113870836938735660) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 138555109113976) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 16846143582) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373275) (lf 12483338298) (lf 828753594928267302) (lf 14698373275)) (node (lf 8523341879) (lf 7896161322331974303790) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 9371927891819419615318) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 8117261024846317568014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026913085091496068) (lf 126452763508814) (lf 104460584468540) (lf 1026913085091496068)) (node (lf 7047159881) (lf 139646433083446) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1022431474018287628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 7969714097152671875092) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8117396136133673811988) (lf 1335429)) (node (lf 3288670247) (lf 1035944471588290644) (lf 8191327250706466537534) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 1144039658134208566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007727) (lf 1022435872601735188) (lf 1007727) (lf 1007727))) (node (node (lf 11476770955) (lf 3482023) (lf 855766399552307222) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 783720899605282860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 16912449614) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990160) (lf 1022435875017654328) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5704458261) (lf 954858787574546478) (lf 104464342564896) (lf 5704458261)) (node (lf 65425170161703) (lf 9298276000423524368428) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117012018962432152) (lf 126450683084878) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783975) (lf 91268860657676) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813711) (lf 1089614) (lf 828759092486406192) (lf 2214813711)) (node (lf 5570617411) (lf 1080959575597514798) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 9298239996915272777818) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 7305658328797149446158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3359063) (lf 118757188632596) (lf 303109)) (node (lf 1400875) (lf 1144031962022789206) (lf 8191327255104513048646) (lf 1400875)) (node (lf 131955422724240) (lf 131953878499386) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859787) (lf 1022435873004388378) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3219847) (lf 10067181590) (lf 1171471)) (node (lf 26941189365777) (lf 7822257251347178405932) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 972881979761164350) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 7305658340891777351716) (lf 2214797335)) (node (lf 1531963) (lf 7896044228741662457902) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 981901273442500692) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521802424) (lf 9396092940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375530511) (lf 1106016) (lf 855785088431390776) (lf 6375530511)) (node (lf 1026930679425286276) (lf 12482723894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 8191210130727875624974) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204807) (lf 3539291) (lf 6789122477532624715798) (lf 204807)) (node (lf 1417261) (lf 138547525812320) (lf 14496366680) (lf 1417261)) (node (lf 14698602707) (lf 9150539925943575281722) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 15235022880) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 8925921287) (lf 855768595756974106) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 131952938975276) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 126459138850916) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 15235416144) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 125353386082358) (lf 999889283538452516) (lf 12416458905)) (node (lf 8389107771) (lf 136351119769646) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 9150621005030519259220) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 7674521152677973508110) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11476983971) (lf 17046683653) (lf 114361557975096) (lf 11476983971)) (node (lf 1035945575462789254) (lf 15435874358) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273252903) (lf 1022395190134030348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440943) (lf 6124994653782087483412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3424615) (lf 91269531746326) (lf 1646725)) (node (lf 792728653582860428) (lf 1144040758250029158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132995510293) (lf 8855464078357723643962) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194287) (lf 1022431475763118118) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 1035922481355735084) (lf 90170691190816) (lf 1812111379)) (node (lf 3825508373) (lf 9150548925446248644652) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769369) (lf 116554675683406) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547861) (lf 7010402336126691033100) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805797013) (lf 954865384510095418) (lf 882796790993616934) (lf 10805797013)) (node (lf 17114325167) (lf 8486457132691753697326) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1135024762163822678) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443678942) (lf 6125039686479826386958) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 30239724216359) (lf 136348368306254) (lf 13153894460) (lf 30239724216359)) (node (lf 14027399365) (lf 1144030862041055286) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 124803965845516) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473719) (lf 7010501419716539875348) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 81370840268820) (lf 1335431)) (node (lf 3825541157) (lf 1135023663256404052) (lf 120959030493246) (lf 3825541157)) (node (lf 1712209) (lf 1135039055815114806) (lf 1712209) (lf 1712209)) (node (lf 811051) (lf 1022418280549646358) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3424627) (lf 107762206408726) (lf 13624270987)) (node (lf 97318524477583) (lf 9371729710346070769708) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470204565) (lf 14227865684) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124760752) (lf 16845832248) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 954846693886673028) (lf 95666437881902) (lf 8191291205416773091360) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 95662746550318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278171) (lf 1035953265466703950) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440295513) (lf 828739301277106188) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 4228128791) (lf 14228168788) (lf 999895880608219184) (lf 4228128791)) (node (lf 14161600707) (lf 8855464071760653877294) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 9372081016405773746266) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 96766553096206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3490135) (lf 9932963860) (lf 1351813)) (node (lf 3020251147) (lf 1026940570868416602) (lf 122059079008326) (lf 3020251147)) (node (lf 1728595) (lf 954865381221711930) (lf 1728595) (lf 1728595)) (node (lf 9224444023323630321834) (lf 16845586458) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 79174434898054) (lf 3441021) (lf 7674566195271317061658) (lf 79174434898054)) (node (lf 11216124826914660876304) (lf 8412553061706957799468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511405016791359471638) (lf 125358956118106) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 16845930564) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 1105974) (lf 792723701350400036) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 8855274920576303972398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 9298140914424935563348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 7674512145478718750734) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613844508686) (lf 15436128358) (lf 12348522552) (lf 10551960982613844508686)) (node (lf 1630279) (lf 981886979388424246) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 9298276031209849946212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 108861181181966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3440993) (lf 7674566193072293806102) (lf 598033)) (node (lf 33538393350157) (lf 1117018060839911524) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 8855401027962940342330) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 1022418281489170468) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 94566925910060) (lf 7969849208440028119066) (lf 10805715087)) (node (lf 417827) (lf 981879282807193644) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 139653278580836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991349) (lf 124809066119256) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 131950455947318) (lf 104464611000356) (lf 1269787)) (node (lf 34638576148527) (lf 981880382318821422) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338139) (lf 9298239993616737894484) (lf 6510338139) (lf 6510338139)) (node (lf 139105000128748) (lf 675618016410648590) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1351717) (lf 116557158711374) (lf 8191345261806441168952) (lf 1351717)) (node (lf 5436416071) (lf 17046683702) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 1022405085738827788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 7674521155976508391444) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384601) (lf 3260777) (lf 96767089967126) (lf 1384601)) (node (lf 1062944631225090188) (lf 1144046255808168048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 9298239979323086733370) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 124806381404208) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 828750296393383968) (lf 10134659219)) (node (lf 11363716797751540088852) (lf 9150566939844758159404) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 103972048137830297449857048) (lf 1144030862041055310) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832328853) (lf 102263507648570) (lf 8117423167627042734118) (lf 14832328853)) (node (lf 12819308705) (lf 9371900848231422787630) (lf 12819308705) (lf 12819308705)) (node (lf 8523604047) (lf 9298239994716249522262) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 7010483402019495477262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 138547525812302) (lf 999917870841004092) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 119853210615862) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 124804099702798) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309881) (lf 738671709728833556) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p38828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2afa4c1c983256a0d5c4c0498386ae260a9e1c0ed01094f0636186bb0e6929965318a65275d4efe059827ca77b1b0c35d87332777056c39a4abf86b62afa51fce3f032a38b251eca3f147a02129dcd2850fe51e663cc8119111a1eb297ac06525ea211a9dbc797114e20aa9daca6714d202129d9c15b01094ec6164838ca75f0b541698084a75b19dc15644aba4de1b8c30887528947128c35f84aaa7571d0c171816125261494405c80b101e215a9d4c7490e2e19e43bc53a78e8a0d8c9ad52a3a54621329c1c70f27054c1e3a59306a4ff1d1c37a927e86970d2c3bc483b915e20ea92fc45124bd209e4328826a74b056c11993a381de02129d0c80f10154e7e16082a8a73b0b04156539b8fee4e6644b8878a6231d141b19310a72f1d14171836106791dae46388010e821dac357833ca72b21742d15393a55222e29c8c4450ab2148a9c7c74502c2157c293538d917a21729c5c16f069d4e260b792749043232441053138b5a4c4a9c3c7050cce1da29c2c6370d9e14fa9c1c127063d4e061e185d8a677218c99d534181c202fa3afc6510ebd4a7e0fd829686a31d34424835124ca0b9417393408ec31d343b087630d824a7a931d2f500c921263a6863d04a6095493147fb914e1fea3ffc84910b21ffa9bfc44509794dae330936a86971b241a5537d8cc21da29bdc6770d3922264448622a6f319d43bb53778e321dda99fc74d0da60b94173933f0a814dd63a6853b0da60d4a3c4c78911751e463c888b90ea90d3e3a6825106e60d3a9b9c2510c7d4dae3a1886326d64cea9a9d35310754dc636086d309494dbe3a6825106f219f41a586c90efd4db627584a4a6d721343b487910d4622e43a953699192213299dc7430a4e149430c933aa6cf19bc959476f8e821dba9b2c6f50aa61d829b1c66d0edd1d963a68764a6c319d43be535f81723eda9aec12721294d6e384876c90c71cfc46388cb0f221e2445c884f26b51e363c68862a6b7149c29286110d4e1d4a9acc10702654d5e33092b28a271d341a7450f89da12f2273c50f0102144a229c45308aa00ba270c4e70d8e13829aac66f0e821c241b6876aa6a722bc46653518e821d4c401934f8e821c14333876aa69b16b42ee534b8452172a9a4c5b30b6e082a441c7911106188a42ac78d10a94d1e3a68350a68b15cc3a093450ea622e43c8884d118e4a629a2c57307fe19b43a086a30d4e1da421c8522a68722f44275341880e4cfe202802e887310e4427533da63a233299dc6ad0ed14ce62da85b7005d4cde2119214a66b1c1c2bc8768a6671a2c998c8bb117a2242997d269111d4cb63e988c9111d4cae33093298e821daa993c5b10de619542e5532583b20842991c5b10cae4b7a442c2b90d1d200e98188c68fbb16b431188850f121f5443a88cb052e177420a87708f1716b440188070f121e2c3ea887511120a5c2ee84130c451e3e3c787dca643176c98fc7d7263b22bc43b531b84820a4298cc23905720a4298bc6350c4a09e298ac6350c620d2a938d2710c454c4e1e185dca6230b8c19e42858c261884347828508314c3e21182970c421062986c24105c60d12985c14f02554c2622084baa60f1bd42a6875c8ed31d043b45305909a4c0e46488b8a603225c3ec52ff8fb2225c467412d818a030c011807902594bf6104867b04194bee07f811ea5f30144104867b25914bde19780650ffa4bd64468798a5e70e641e952f1807e08a40e981eea5df0144115829d04114bb622b853aa5d7041408186d4a5d31b2436984dea5cf00f40a98084a5cb074c0f652e3a5be18fc3a58174a5c308ac1148278a5bf1d34125863ea5a7091c96952d780a24b5a96ec051045a021296dc5370c7d4b6645b87dea5af083401683d4a5ab0fcc21d52d38cf60aaa968d1310d0e4482967c37d21f94b361bf838323494b1602892c4a59308a496452cb86fe460a964c05103a60832963c29d25854b16106801701094b0e028822b041d206e45a881aa5831d2438892baa57f0d140e08803117a1eda95ec73f100220243c8878d1172215429285270d4e18443ad52bb8cfa0ddc3bc41bf86ca02e40df52b9849609fc0c08350a56f1d1c32a86f30ebd4ad6198833301094ace3a0870906de1dc2958c89f115e2012957c0790a214ab622084ed09754aae38a850709bd4aa64648800a54f1d041718709068a4a1c3b552a5a5221682951c8c910b510e63c488ca886710cc03e8438a4c349842a052758e9a49d2950c65904f949ee2d586e90c9649ea94fc62d06954a7627685a0a53716c42e44765869a0d3c360862d0ec94a663a0866d07fe1da43568522a52f1bb43a385510ec14a561fc8732a52705841a25291a4d2216a947c12703794a36376928b8e8e1d82944c6e50c9a0d6c3aa52838e824a221a0c74125061e4445c834110061e2446592898eda1dbc351860d0ea90d0619f86a906814a1e4659285917a200a941c7411002231c19f86af0ed94a0616e833ca4ff154c3b2527d8e8e1d7a93dc1e50b850d061a086130ea949e63a6834aa4ef1d04426884f0f221e2445c88cb0ea618343b4527584960d3a939c1610482149435a8344a4e322f4442526f8e86110c2a48522a4db0e641f886ef0de20ee2935c74302c20d02934c8c9118d499e37a8764a4cb14fc3698350a4c714fc930c45d08be00ba92fc54d0a71) (ReplayFast.packedGroup 6 0x104e9c688ba8183177443683651e75019e0338075002e18c44e885dd1496235c104940106ba1cfc0208877118e193406089231302296411c928103f61c34335878b13d903064e886310bba292c46b88c70c9a0b6c372806700ea005c104940106ba1cfc01e80410b5607940608909124e08f419e870d1002201446488af11721d5444f875b122a1adc2a186f1087e12a2060c63113a2177452588d7118e079400b80130c9a019c03a820928020d7439f8071003200fc03b823920064a0440088c9281a19d406083d3137e265c20989d8a0070794a00803f27d226127f4d3f111b53f5e0fd85da9e7700ec01f93f111c5292e01d803f27e20d5c1ad88e291af177446b88c6945f19bc3b5c73f0ed5235e326835d0e7e010443b80310e3a1b9449c895511ae240c12082dd250216ac0f288011192219c3e587e70b82170c13182fb060208941f482b7123304fc97b48c786ba21b62ee803b007e4fc4372873f008221dc46d88e311e64a0432487908feb1afc26387368bbb019c03a80170412500401f803b2822010443b85dd281e1fd4436835b007a00fc46d88ff11ea0db40fd913505f24012436c06700ea005c10488c710da246243cd31f052121b60338075002e0824436892310f22962436c64d03ca0b6c372870900ce01d400b8209007e1f641b6886d05f60c2489c486d8b561cfc01e80410fda1fbc44b880f10da231445285c30eb61adc2a1843f08d6245437884a8923300fc49a8a67282629d2463c8db11fe23d443cc36d03f645d23fac03f007650444aa890311be19240f2823906b61fd4131890300ce01d400b8209007e1f6414391388feb1cfc3e8880f118a4a223ecc03f22bd17760338075002e01cc1049401007e00eca08804110ee0054095941b0bba0d6c009807100ce02f401e803f11b623d40fd913905e60be48018f3b1fae0dfc0ce8fe88bbb010443b8075002e019c01f803b28220824a008375282e0d7439f85dd124623cc52c823905b607ec944866f0e12230445f88b9112e22bc46487d90fea231c14b9419063d1776020887700ea005c0338073007e00eca08820928020dd4a0b801502561774384835d007e0b6c0f2913310f2249c33789190e2a401c51749198dc21cfc52589192841292e39f86f1142a1d5448cc8c9118e1dc42b58a4a90f30b6c384835d007e199c0fd88790e2a2464803c12720d921e6370873f200e21e4a10c7e705f60c8439a50078e7e1bc448a875510f3232446387710ad6247a3aac6e10c9216ac39f88670fce22e42e1830108ee1d6a2eec6e10c921c241ae94010e7e00fc46d88f50cde07ec899875505b616ac46088bf112e22bc43c87f50bba176c18c83bf0b7a0bdc803541f8dc21924a0ec73f0ea9506e01f803b2822019c0098071017a255448188df06b607944a080b91f2150660db8770a82f019c03a8017041200fc49a8a6712d623fc53a941586b6504e0f281fb226550062d99400a8230b44125827aa81f1c44813540d8f96098c1598698a817450c836830f226550263f687cf912e1f3aa03d159280b408417b91bea8070ffc93747578e7e1d5a940c241250150063899136a7ff0acc14853fd83ca45629fdc6730d314c0e222856f0a491dae3aa93030ed5209644b8824a7f315bc3b453f78a6205d23c8c79110014fd617486d4a7e71d14120835f06794fc61688280a05300ec01f9028a7df0bec9f6c86d112e1fb29f5c03b007e0b0c123827aa7d307ec89c48f78bb623dc19e53e78c6a1a72990d301100d2996457843f14c94ac695886b6852b19ac38681fb26420a523e9c8c90fa54f960f28e60a7c716f477853e1842a39e29e7d3cf00c94f7e03293cf015d40a6125827ea04f19d43bc5007807a010480390270bae40a2209c2390c96079420951378ce617927c7c4510a9e12a2426c84d1192216c2d047dd8cee0b2434c44138e0a19b43a0836d03f63e3c89b84130fb921de2d893de904721dc4578822a7bf1bbc2e453dd912e21b29edc6670bb11e5e453879700c94ede9db8064a7b321ac45788bea7af05340424983930613f23d8c8b50f6118ee0ab863a913b22f444e86b6a68b151c9a247998f32019296cc8430f5722dc3d5479f8f3e4b6415f53d586ae2af29e9c357158d4f4603280a9279f1b0c3ca4845908a229c9e6c7bf03914f1e2a393c6a7970c3c48253c98a8e26da9e3c549193d4f169e285590ab6157468453c5a78a34742b68d78a78b15bc2b98d02a783342c2bc8d689adf35bc2b08d129a03158c2b38d00a77b331c669854519513bce45787f49d7f15540c94e6d8dd22afe4578a65913e1ada3f4c8bd0fd1261e45388448f4f22d43d34983908a229c3df48f7a732201a361c8b70f3d1aee0ac863b81d60212318c63b13061b2c36186310d761a6434b8735277a08cc07788f7130e021496e80530bca2afc53948f791ee261e01f80411de639b42de8ebe91ef03bc35d86c30e6a08cc9de87490d9618c43a6808525ba007c02985e505a20df45328abf130e29dc4ad88f703ca0d5c1b19150957f3bcc73e85d71d9918ee4c186cb0d8618c435d93bd0c761a6434b85c90e6a172c11980ef0082021400f8a6584660b440f5463b8c76260e36186310d761a5c1fd87328c774f049de863b14ca1d3475a82d5130518ee9e0863b0c621d3434e8cdd1d6a260c074827d06ae)) (q (ReplayFast.packedGroup 6 0x514616e8344a89f4a8c2d1544d906a21baa25c5510eb9512638c92baa88f4c143a9544581c6030aa21c4f124a9510627985450b4150fe0cb85a4a87b132428b529d8a964a72a1dcf8d033e3d82a1cc22325ed50de11781f2a86b1bb439a5433888650c61ff8522a85b0b3c1658084a84300ac0955411820e04aa9f8c6dd09e61c9a9efc7950fca0afa22dc4e109be116c09553db8c921d6a9d5c24106894e4641d84baa7030384061535b8472222298fd18d0bae48e298cd1e50e4a4952986c39907a94c0e2478514a59f050c97b52bf8f021e1a95cc4ef0e4d1e2e374942081831e2c06052a780664f7a142c67105094a663a692b8a5271d1495f527386ca49ca940c23d2859027e026809ea4cb0d849d544ab8e7e12aa930c74b24c140161b590048b9316c42e442958b5a0a52464c70b27010d2e3a4834a918f1d3493248bd8ae64a6245bc745252522d61b192a6915f16b498f47f58d8e1fd2456c74b118d229e3a29280914b16b49ed48a38ca64fc2450c653282118ee119863a91371d0498148978e864e4244ac665263104b6027812c911b0d7c986488b8e824d6a43fc3fb086921ce1bf92ce8b7f16ac2df45d98b5a17621d5c03907550ea601c83a8875b00e41d640ad806602b2054c033015102ae01980aa815f00cc0574129808e04a205dc045017507f602481fc83ff01240ff42018092080208cc03502310f1e02583c68793012c1e443c580960f123b6c7410ed9176e2d685da90d322f4434479d91921e720e8c8c903a121964648872906f232441b47f191921fc240bc88d102d1e8e44687a2905b223443f47e3911a1f8a40ec88d10591e0e4538782902b229c40a47c7914e1f1a407c8a710391fe640787f88fdf203c3f747d1901e1f423ddc80f0f7520fe432883e906b219441a47b990ca1ee2444c8971111220644b889490d722bc45647eb915e1faa419c8af10652066457886a901b203440c484b901a212a417c80d105d207e406881e90b3216444047e590b21f923e4c8590f91204e45b88128f0322d43c047c5916a1f1235bc8a50d6d221e45186b68f87228435b479d91361ada311c88b0c451e6e443862283a31f0c0e840658f3a01923cac79b00c91e4e3ca80648f0f1e4c03240118f0e00423c2c78500211e0e3c18010909f232c45e884f0a554d8e3a09362867b1d1419e43458e8a0d1219fc745067d0d0e3a283428ea71cfc3a9475b8e7e1d6a3acc73f0eb11dc63a087708a4f1d0c293452b8e8614aa291c7430a4514963a185248a531d0c29445c18b5617022e1c5ab0b854176026905c91ef16d447b530b809e4c2aa07c749281d409e3a49026a68301349a051378b6644da318c7470c614d863a493608ebf1d1c3af53798e924de29bbc74926ed4c960289324a5f308a497c52fd80a24bf2933c74724cd4d963a39364a69716c49a552fb807a4bea979c05325e54d660279358a66b19b499a52ed8e964bb2972c22925c94aee3a492ba84130144104420b80a2082a106c05104190846028821087ab014c1ea43d980a60f621e9c05307a50f4602983d087af014c1eb477b8e921dea3bcc7490ef11df63a4877c8eef1d243bb477f8e921dfa107c051041d07b601f81ec8a7b1d2c29e453b8e9614ea1a9c74d06a515063a585408a731d2c29c453f8e9614fa92fc74b24bd07762db81dc874316d41d040c5809a03122f5c5b30bd504be027812e8267013c0994131809e04c2061c04d018502f602680bc817f013405f40b5807602d208fc03d023d04ae027812a8b9716c42e545cf8b62173a2f4c5b30bd1179e2d985e68bcb16cc2f245e38b66178a0f5c03f03d507ce01f81f283df00fc0f741f1807e07c21dbc041076d0ed602083b4877701041dd43b980820ee21dec04107790d363a6834ca5131cfc94445cd8b6217322e8c5b10ba11d8e3a387628ebb1d1c3ae50bd809a42f2803c73f200d3f5e39f8fd6917700fc45d542f8c9e21da9f5c65327d54e163a59384a69301449a4526d808249b2a16c35902c24af49354f1384be096c789542b878649023c0c781002150a69908296813f02f404e809f0c7d509e86690f9032e3e62a12d1950d0e462aa11cfd3032e43caa0dc63904aa094c36a941988b2116c0175417a21a47f42cf9200a81b18e431b80a526714fa6015802308114e360c9818d012a02d298fc6670bb542f6071905ca0db1af43628732a0bb027c05f50078e861d1463550058cde15fc05c92b325fe0a5a801c6ef0e653fa632581e504c53f5e3a187411b3d28be517805309c13e06378850d0e6d3cee7dd82892305172637792950b911cf6493873c94cf1c5437885030e6d292e3378667175528be38a84e109c60e7c1e949278ace1574688473d9a3615cc6c5473b8e761ae439e48f787ea0fe41d048d7829e053439b48c78de2114436a48bb80da007c0f7489f9f0241740d490bc90db430c83181a91f0d2006378850b0e65019e3ee80668f231cfc3c847d9a4d2219a3c5c8df11b60d7c47145dd8b5a19ac3868fd6818323d446f88db11c616b4335870d03f6090447b40678c62019ca0789d10bba292c02088770dca0304326878b12462604533823906ce28ba3c5c63113a21774525806701820794a07878b121224d41b487d88f1718c4a07878b06ca0dc44c9478b807e1d560f2915e818300ec01f80c11fd1) (q (ReplayFast.packedGroup 6 0x572e3068752ab931934371941cab8f522c3ab55b7a832138aab5c705269e4cf4452555784820a4a986c3f1261954ce43588cc9a4709bc0f641f783ee333a1cbc7092ad507deadb853117b20d3c2a785510a86348c3a0836f0e1207dc1cb86e52ad61db430788cb194a32d416d844111390e5e3848d5f175e35fcac68127119a20ec28741f7ab6e14c45ec8d230e120dbc3a0834f0aa2150c2569557119e232c98088250f120b6c67586e52a661d4ca4a8c930cde184c307861101724014a9a889d083a10640fd81f701b60afc1cb83df0792203c3f04d239a4633b2ae2c1fb2009570e12595972b831b049a355bf877e106aadec14b026156ee8f8837f237d3e460f28f90ab73037c06155b79a461622adac1a91efd348eac28d230a6256ce1ba95aeab631104aa855af869a144c36486350ef156b63d187acab53498cad455ab8dfa1db2a85c3792a1556a642384faab4f041c09755a58d5a186429155a385b60c6aad0c2392a69567e3b7876d0c1a1a8c3a9559d824e0c6aacdc63506a556662758732ab17215c42a93a111a2562aacbc65924f956560f286e90b81564e1b7888aab230b6c55f558f8c420d12ac6c3710ed9562e1b4876f0eda186c3578344ab0f0dc4ac3558986ae229aac3c66f0edd56161ba950faa1a543c93e55838dfe2afaac0c365048222daabfc6130eb555f6123827caaf7091c156557981a202baabbc161068555d62218524aae719f41bc877eaae307ec8b9556f8cf217aaab6c1fb27051fe63fc86b68c471e3c311535f971a0dac9af877f0e3235aca96935ca6bf4dbc5c686350a2651ec9af8d0caad71d4c401876ca57b0d5c95e5569a8364d1aab3c71b0da928be378874d089e1c54533850309c60ccc0958a2f05ce16cc36a54df8dde537aab2c61d0a455256372955e945f299c2819495145d558e1ba93158ef61df43649314aac31c443bd54fd8cfa53f2aafc64d0ea5557605c8294aa87199caa188cd2565556e3378ba6aab30b041c55523aa46149aaabd2b32aa619bc5b3555585b61b94aa155538cda4acaaa8c1272a9f13bc25e554d829204aa691cd230b11552e384885110aa2afc4688615256555263268ad6aa8f1c6c2f2539ba7360c62aa2c70929c1550e2d6870d157d55061b08c80aa7f218c3b6535b8ce24d6aa9ec2550a2554ce2a1875316aa19043268251069e2b5c0c09532aa770d84171953982c20d14310938eaa6f08f41ac9396aa6b02e43388292aa670b0413e5531832a0664848552f8c1e1d4aa96c13326b204241a655258f3a22e2691cd23198552ee1719382a00f020c03f85189a47401c2a18bd91a4652ec675816117b20d842a1928116aa4aec38c8bd921ca05ec9ac838b21320b040938af4a9771d0ca928cce9a47348c61b950b16a9348e6918c36a64b0e642534d2386d60a0c9d485850e321de431a851324f251ec99294bb1a4654ae0fd9182aa534aec38c8584a9031c0ca405007a00e330aa93d4b109795486093870f0a1f1104287500786ea401c2a18ccf06ee2f64a908b552a4b0584446880910aa4e3ca91c3ff192554861ba8c36aa3f18f413e551d824e1c3c276937eaa37049c387937eaa330ffc05c86710831545e171833ea57b4af419f5515829e04c2a89c36b06c22cfaa88c22d041d543e312862d0695543635c86c1262a1de2a85c67d04a20d2aa84c4a50946541e37b83b6aa0b113c252550384a649e2a80c079087953fe0a5812aa9fb0ddc3bf54fb80f21462a7cc6590eb953de254815907f2145aa7ac24b24f153ce419886b157e11fc177872aa9e30fb411394efa76e10baa76c6fd0db249daa75c8cb0f121d4aa74c6490dc21d4aa73c09d0189539612994e384aa114aa70c44329ad537e389934a873b0e741da54dd8e2e19e43bb54db86e651ca93bd2770a46184430c875310061da2a6cc6eb157d535e3718549095649dc29188cb299d53569a984bca9a7217442d878924d21d4c3068768a9a349a429194cf8c321da2a66c3bf0bc5532e42a8524a993092ca63c16f268d52ee05c8fbaa697178c2f486250cf64d2ca5d8208a98b114425054c390065072a60c67b0bc552fe0ea81eaa97b05bc1a854bb83a6172aa5cc2dd06ae52caa5bc39907a152d60ca84bca96750749c9833ea96320fc44354af8cf21c5c1fa85e2a95b19e438b85e2a957113c25054a9832a4262a53c377275144668909119081e3e32a52c8c30ea5528e9a18522a9430ea44068064a93f1954379875ca93b0fd4399549b91921c9ca4cc8651151525e3c48838a92b1c5440054938dea153494554698caa51a2a48c09b0179523e378850b0e6d523607f812aa9171e244555489820e521e0a6812a945f1c54517814d0256116c01583d2a90b1b6c2f78728a907092c9a3539589564e52a40c6d90a8e13cc25588ab0e5521ee1ff844510ea21ec9a18827107e14ac20e81a9098551fe25d883b10a11f963f28794a8fb07943c5547b81360312a3cd131224e1c9488354778f2a1f9415e5319a6324972a3ad3050eb551ce1289278a8e3067c2d144aba6861e24255546f825251b63d88786a8d71bdc94d54698de64a6aa33c5090e754d0604d9340a8cb026c05f546381da10daa30c67d28bf1c443bb545d858e0b14042545b8caa49faa2cc4510a71515e1bb94558cfa1df2a25c6f30caa512aa29c16121d1) (ReplayFast.packedGroup 6 0x38240248f9900963efc26a85e1093e58cc02b89f91f91015e53085b900923e64b138fa51c0e38240258fbf09aa178424f96331fa6174c02d80590e4a181c41688470bbe015c0974a6180923e64b138fa525e228b67ca8a1d85e63eba2e3c1d905d1127e0248f991fa6171c37886f72c4e4bc47d28f95093e3f2424c8a1c91b3195c94d44d580923e640258fbf1c12381c46c820d0052076451684d525ae04ba516c04b1f7e01247cc88d9041a00a44fc8fc925923e542e386f12c4e3e947e9849f8dee1bc45308fbd093e287617b8f4293f3053caf948d980923e649648f9500923e641168fa500fe0bdca468f4280af171c231805700b6052c0a78f8d1f925a8c27f45df8b8e118c0258fbf00ae016c25684cf09f63f222e3c9f900963efc2ef84cf1f925a7c97d8f4311b23ef493683990b8e3f4a46cd2fb1e865a7c0258fbf0bbe133c7e484d91fa212b40248f9908ea23645168a1d0b724bc47ca85bd1fa528b602785950b263e347e2814b01da021496e8229145a3e92b56c0ed0869298639285bd14c15a961cc83b8ad3f012c7df85df099e3f2426c8fd1095a01247cc83cd07e60fc49648fd31f8a3ef47ca85930b7a287423a92fb1e852876002805700b613e41d68a13902e211a2efc5df010204c22efd6a51f92012c7df8fd30bbe04bc0a4814d1e863e9439d8725143a11d4a5b8fbc8bbf27e40258fbf005603fc1ea8f430bbe171e4fc80491f32589c7d28725143a11d417b8fbd1f2a171c1dc45df80963efc0248f990bbe1ae493686ef2d3e3ef47ca84750b7a284ab52c04b1f7e01247cc89f9029e0fd4097851501fe1cc43778f431f4a4bc4516c2f71f2927e60248f9900963efc7048e0713f2053c26783f5025e00acb1985e107a91376b19812a89ab135426e86d493f301247cc804b1f7e38247038a2d09aa137436a963303b227e41068a8780fe04aa4fcc04b1f7e13647e88e071c121374b198fc900923e64b5294dd1fa627e439294871f4927e6543857f13f128b60248f9900963efc51685e11c0e3824b54d633026528b67e480491f32012c7df930d1f7a5aa49648f950b9e3f4c2de8a13145a13bc53056ab873e0f6296bc08100fe4b5ab54d6a9029a1ceab54c12f00521cecb53c22d04195a962f08732ad47012c7df859f0b2a3f147e883f32bda1364015812f00f210d297dc14925f55a860e981eaad3f4bc42f2569d8d921b0494d83992695540e1729502ad37108c5a3417382e654f2b24c6db2c9151063889440a33f03b4077838a9e4b3c948ab825d233d58f627986fd2c7a168ab4cc0df29214cfe369933ea4c318f4129825524c15a5e1ba9360a9af110c2b994d6ad2b0b4434c56938e124ca2b20d64111515a4611881f2ad1f00a40f7568d91521caab45c707088a1a82b44d4c30ed15a0e22296828d43151c93b469f8d42189434f48c98b5a2322b43c6ed0ebd5a16369852d0a6a21241a956838a8e4c163a99305286151061ba8778909b2134a1852a3a5465102a1fc42307fe198c32285470ea6230445c88c3104a4da43c68419287e149ab40c8550c8a5292b3fc5810efd526e33185ad0bea526ab3ec14d026159ee43288b8a67f1504203933ea7f31c1c9fc56798a6a0d429e6c797279959de32b827caceb17e4393567385e61702b38c8cd10d61c9ab37d6470b8159b606982bb01521b0c3ef566bac8e1c9ab34d3290c360cf2234c7eb10d62afc17e84690e55599e394966590d6224ab31c71b0bc559863398696acbf19d49bb565daa664ca2b2dc39d076a0e6426f5295a52a0ef2b2cc2db0f39595e4128416acab1aa435186a70dae3bcc41d831b097a0c842758736aca708f419e565183a60822b27c6610dfa17e4b1d9328a9c71b4cb1894e3268d4a3e1b7928eac87590c467486990d22242aecd5d9119959362fc85c12c8e1ca2b25c44f0a2d59262fc85beac8f21a44555645a4d24ca2b21c8810d1559069348768ac7f1b941ab941cac7b4a443b4563ba65e1a22b1cc54b15df1b8c3a94ae995d258e4573854715dd58e62a2854b16012ba65748afb0a922c1ab1bc14d0e621cbcb1ac12f2c67042c08486d4ac630b941299346ac5f0f741c981192c1a0ea20fec5d703f958b60f3962b8cae172ab14c0010155589e0a6822d066958960688033008e03d43cc406180c6018402e884509f1588e23a962187260ea2b0fc6790efd58762cf9254ac370ea4b0cc80d0f49585e03f8516ac2b03bc21e561380f2145a98fd31f24ad5846074843aac1f1bc457bc7110e692bb635c86c709492b9657684f309e22b92576caed09da2bdab06c80d0f5d582e0ac8516ac131a1c92e53338c8a4ccab03c3e30f2d581609395bd2159580e315863d04f158060a080f5096e04a2affc5170a221bc438986d4892b121c24a86d4abfb4e643e155df81ba577aafdc25703d557e608686d4abef03d408c55f583aa07baaf9c4cf025d57c6ad68118abdf03dc08c55ed89b20f42af5c7ab023102ee04380baabd3024c06e80beabcf1aac35995e5a652578e943833cabc308bc0f75333a6661d4aa9fc5470aba54faaefc093016957762a585491b0d576e22b84e2abb321ac39455d7888a110469f55d58c1a4ca2ae9c72b2ba31e7445446af8d5e0cf287dc0cd019643ea7bcc0d9019e3de27fcc035007200dc7fc55cf87d63b52ae6c4730231)))) (q (q (ReplayFast.packedGroup 6 0x506a939c74524e5284e1f08a12af33051cbcc57598dfa5d62947c57d251d589609b9624a87f15a4a1f56798a5a59e2af3c6152bcd56c638795b0af870b8cbe156938cc25a4abcec14d2f395e6e09d979aaf1b0fbcbc653c3809e4f0ab09c2332c255bbe07096ee859b194c16657c9827a0462b11c3e12c4507f610d81fc83ef155c0fb54858ad6564a255c549095516be37f948483a316bc0e8530387f24c0abe3c1592e315c760a4971cac93190cb2456df8c4e5b7abe2c153023d232633488c8abdb0fccaf640bb819202ea691c22f1a4543ee06790fa9ef3036c7bc55498c8a5522aa9c57f2aa522be38288ae914b1c14452488d8e8a2232b28c2292ca1015e0228056ad4b0fc4b52569f87f25a7ab0fc7172c3d18c63148630a5f3074c97c52f387e24bca972c03f25c95f0e11e836306793e8e0ce81a11f4553aea759692af83530cb4957bfa5fe54d296cc14125b15ef6161957caa3315d4a8c57bba74223143ab57b98e224de2bdbd2a906795ed62b98526af671bcc3af57b184960d2e1ba834aaf5f202c1a157ad8a4e5eae21c8770af53183430995e4af4f02e433883710afe1dc44679301104a0a5c310841ca76708cc9d957a5876e009c05a57a3845e07aa509c13b072612dc1d68a1309f55e8637b85ceaf3f0fcc1eb579d866a1c54097579b896e03f409457998e4a0cbabcbc71b0bd15e56023813b0f2d02be37785ca80bb018c02e80af2c320eaabc9c0e328c9573607b81412b995e460a38796af1f194c34d578d828e1c9427f4005807220543cb800507515e2e0709490af1319fc21b40a380420eda050c0a3014218fabc3c1a51e9d5e160718434a787052c9e153b985c60c7c9dc833cae7f5cfc1d457838e32409abc0c16b02ce4ce2bbfc29b2efb038404f577ba6621a3abbcc6bf0d8e1cda3fac4e10e2a1fd426f57778b6a16cc36786c509be5dd61f983d2ac2708c413b42af80fa584a153c2af0c6a0a9abb9c66505255dc633e867916c95dbea7a86590d821d72bb6c53d0a7e115c2c5528fa51e1eec46992b2aed7079c0ee576991824f742e157678b6a16c41dc5765a6fa4a442d3576381be5192269c4d32b4e14fabb0c4570b0214e29d6c2c927595d7e211975d81723f12a4dc70b09de526abadc6452c7d5d6636c9688aeaf090445a52379f8e49142079236aeab19cc2f155f7826a57daba9c4d9025d211e931884709f95d463619730ae9f193c2e5574d84ae07c2afcc10f2bf15d2e04380c9015509b6136863eae930fd404257478e5e1cc4975574580964f32ba1c67f08655d0604480d5279e5cca140c1590a3109de13b862d050157ae27d95eb10855cfe50984f8ae7b083497e85e2ae7707ac46c81ee9307260c0e4573987320fc41da573787f21442b9ac67d27525a9c154573381aa02aab98c08901555cbe1ef83c4ae5b153cb95c4510a7d5ca606183770b155c9e06f80beae4b01041fc8084ae47193c34c572187f62982b8fc3f507a15c7607f812eae37114429d571987f6145ab03c04b2c0d5c5e00a801d01095c560ea82e8ae270fecb565711913a21d49a6570f80960e4ca504099827a57ba04bc097013218fab86c4cd2e0d000e01a81c90f7a1efc3d5879700060462b50c2292d411e6601a8798ae1700d40a083eb0f315c2637a928aae0f053cad357058076039404253bdae0a4ef465e854b19395c169e393bcae074adc2aa429b85360a8c31f570181ee11dcb1756ff80f2020421a56fd829e133409756fb80920f8c2eb87950f9207fab7cc02d03dd4b6608c92d909f1134e269810b025d5bde083930aadeb0f5c1ec807d004e02f2957c07d255d5bce11885caade3113c28186f1094d52de1f894b6addf0a7c10596ed804a02f2b75c03907ce498ab74c6f303dd5b9e25b8e2aadcb026c99c56e39c6e167c71a56df8c725b7a426c44310995b86b678e5f1d1e0be47074e0181963802b6fc27f2bc209f2b6ec6bd24f9352e2fa8d4aadb70fecb0a56cd8bda338a9f0d6cd27c239a2b6cc145027a385ab6bc6390b6616dc970d2e104195b1606e96c4adab00fc01d827eada7022405455e18b6216dcaf056d182aa124c28c56cfad9e38441798e0cad9f0bd417b8e60ad9b088410d8e5aad97034406c8deead93126c1dd56c79daa167c76f56c5812602f2b61d6650d1539be7378e83042e39e2737c225043639bab13c3f52c4d394e76e8e4f1ca6164c7264edd9dba3b3c2ca8ed29dbb167c2cb8edc9c2b385c2cf8e14ac9f190cb274d579a9e17b46ab56c1994e328c2f78ca0ad7f032493156bd8b6216dc3ff56bbad7236842fc8da8ad7317bc2fa8da2ad6f4aa43f34e498b7a3922b5ac0d727bd3a767788ee30e4a3a72b59d6b30b3e167476d56b39da2166c76756b18c4214a2b57cebd08ea3b8ab51c559088a1492b4fc5b10b6a123c1dc563790b21e52b13c5b30b6a13241ea55f39dc63b5c2cf8e56a7830fdc1db42cd859a1a622efc03d0bbd4bd61fb9610949316c42d98a4d149217b452852d78fca0aea681d2f105512986074843493f31f143c3482d8afe340a3ffc23103dd17863b393c52781177e08080952671135642b93a1067d05b60b68169005d127e33086fd2651015e02380571ec1016e97a84f880b30cbc3ff84fa80af3824703804b00923efc7cc84d50bc2127c02b87330e6a133cb1b40579c0e) (q (ReplayFast.packedGroup 6 0x5ea4bdb963eb20f34645828b9706b602e40fb8fa8b20b17e46d059038e0213bc220883b299a12eaae4c3592b915eee1ab97bab2031614b0f58ff85ba5494b1f58fd8c862222c7dd2a92aed63e632697d0b1ef06340c9809502e95bbe11596eeb14322e49b498a0b1eb0d94be858f382ea062ac78d5e90315526e36e8caf199e3234a4d8cccb1df57a415558ed919a222ac75d7610c66629ac74d20124161c948df58e78c66637ac72c5812cbd638e11e9396b1c3010401e8fa2b1bb4a2c35f86c131b9637e22b85810a8163760b78551268e636e31e853eacff1c64b3f58d98cde530ac6bc6c90efd6356c3a88beab1705842bb958b0a49634e81d925308ea48bac68cabf319f4d0cab258cd8cde4ca2c65d269093d632689390ad032a43a2416c57d105962fe33798beb18f198432294c2ac8b591445c58c5887250c2b34c805119a59a2af3c61f2bcd630e2a48752b18363042bf85771a1563066c685751a3962fe3368b60af775eec45358bd9f5e069488653738cee4dcac5dd20123ee11d481058b98aee2beac5bc57729c15f8e33b97e2b16b1afc274445989c6138422c83d2b1671d2433e9372b027316c621981318dd62c638c85810ef562be89398ad9f92067485658abab22303ac54c469117d629e2c09376b14b48247d781b72119628e05c8faeb1433194c3d8c42a10b4214a9a51139f6a424c0ce9112b13f0fdc1de589da9d2332ac4dd8230bc5513e2a2944f2ae92c3e58585ef161d4a8e211855b25466242b2cc7032cb162462a29890b13319e42f1589787f20ef2c4ac5572c3d624e020803f0ba1027e06f809eb123156ca1946ad8dba20cc435872b0d5a6212ac1c5ad2b056216c42847ab11f1524664588d8c6e1b52c45c3ef108d12ce2598abea80715b4a0158898a9255d2c0dc5493035621e1f68796ab3b1c3cace588587464a6a586cb0d0bda2c4ac41c7130bc5620636086c90e7161fe338888888cf1c9c2339648b0fb014402985eab083197cc2052b98bea4ae2c3dc54930ed61e6c3a88bf0ead61de2ba9432b0a7110cc2958758e060b6c234587383f622522edc65f0bea1bfc2ed5871806a00e4240586f8bea1bfc394586d82c2610ac35c6630d1561862d69860a7eb00ac01693f4a89b51342e158698b5a19a4444586788ae1b5295cc6dd257160a636e9828b0b71b74c2d52b98e024ae2c32c6430bf21a22434c8690d11618e40285290c3a2afac30c70b157d617e09084e8ad87190c2fc96c32fb96176980984f05211e6e40c879ab0b716b437f9814b0b319e438b85e4b0af040408f5855a64254d280bc74510a2215c55f93a10c3e0d12234c6dd08d140561fc83b490f70f0c43d88c89f4740547d19016b0a70ffc2945557911e1f4caab4f8ba25a3e2c0db906688c311840ba5851807e00ec13b584f83ea1792aa7c7012a9d61363218cdcb09700ac0ba5849abf205d2ac8c7032b21611eb9c85ccb08b1c6c89b578781ce02d28e3d535308642169a187d488133df482c81b722150e6e1cd8408a02b405c2398477238d40467c39063036e44a27bdcf7b2f0e422a7bdc1a1033a3eaa7a6cf4d1ef53e8e808847120293dee8829057036e3dea7a6cfa3210a06947a64f399faa3fc40db8f38b087110c2ba83ff0a55605e0fd9816b08317d4345583f8bea0a52c1ec2510a254986930933f268d373e6e78dbb0bde3712c1dc5f91b9160e60ef82feb06f1c54271564d8c8659323f8c7f1115160d61fc83b8b067199434558318e261792c17c19301ce4e32c16c6ef29be60aeb9c85ceb0531c04277872ab04f077c2e5582582aa047ac11c053079e00bac10c22d0415607e0418514b03b17b46e6486590ca223a8ecd465054d47262fa8db8a02f476480b84752391606e2218528a6eb4dd431e853cb0334ba498584e8b02f1bfc32f85f50bb652643944461804e1182c0ac74308862272c09c6dd29355c46930933f06a5221e38785ad07865c444438315107e130ac08d3992699528e9fc84450ade528c465580f9106223ac06c2d12f1d602e12082e303f60c641489809a6021fdac03d15f04c23caac02c36117ed600e9ee88810b82096c3455801a8f60314bffc09d268d5ff60cb8faeaff719dc16197f98ca61a62bfbc6490dc2170222fd7f502da14ec29e845f080e00babfac45d080a14e29cbd41d27264e5a311c3ff0c4654d2bf9c6532fe3092c13c57ef8bf25fb6aec849e90f307ec43c97ceafd7194481386b924f95fa63308643093e17e4b2157e78e221de29cdc1fb27365f962f785dcaf6f530c45c861b2f6d5f8e12386530c7d5f86a0e88032b255f7e94488032b0d5f7637485f92f955f6e3b1928b2fb3189435c8778accf599c34557cd86aa5f32b23c64b0dd217e4be596472b295f5e2fc97d586da5f2ca99849ea987530c99457d38c8a1b9437e849f0bf2233c46688cb27ba21ac3c485c10e520bcca0e57d1ac7e4e4cac457cf8bda1772b29c2dd06aa594abe6c2dd047a0cf440388050f9e1fac37481e51fd20bec1598321070d352e2fc8d4aaf970c9c3818728ae2316b4b884003827a000a02cc14700b157fe2d995feaad31d34ab454eb8c8a53aabe0c6452f815cfe1f3973eabd70504af5570f87ba5c3ab7dc21b2df55b5e31396d6a72b15149ca487b8aea21eaaa8c70f2aa1552e3a0954aaa871d04aa1541b8e9a) (ReplayFast.packedGroup 6 0x233446593430a56361e30e95909ad30c4435687030dba118c7558eb90aa236241939219171262fcbeb9817119a36146c3886b0de6195439698290e3635a290cca3b1472540c381834f29b605ac0b3802f06de5fbcbf68d850bea1954b4e8d869d735dbc3b2949f02de36146c4964715f53aae3569551197936b61ad94951d5664c2356c6ad19a9369e38d92188e7b16aca9294e88d5b1cf435684430e861b746d3870317320db4c5f8eb9315623326d3c703316d1cf618894db05b20d3c0af86ad0886146c38186dd08c64ef4c5b873d1ae7552c2924a8791964d0cc218d1a82e30b9c0b8834c8d5b369c65e83112a06118c0b78513069a0d3c31686350c7a1b04364929b2e72178c16c831124ea1c0c3568db5161236b439f832725120d6c2d698a88d5b1b4c2a085570a7e150c18882e70d921b0493a87031ae61ab45434da78622500c6c68da731425ae2a01c31102de0d343698513069e49d438198951b6a2e6c58494e71a3a4dce1ad98a2a43319cc32785e3226e5944c234eb78e9a536c36893729ae71b0416c831124ea1c7423184e70e061d041938eb706da62fc6b998da9d6f2e0c5ca84410b5a48626d3c6dd1b4e3f5c6c28d69280616ac1939659115260a26d3c3110dba05bc93a834d069e0b6475b8db51b4e2c246bc85ab088264ca75bc7410e3a118c2738703064e2d3c1b698bf1d6e636e56888cd30ea64f41ad8d76b17f0db4c664a87b17e1da2356c46325365ce422b88cd064e1ab427585cb09ca2a1c0f558a186221b4c3818cbd312b05bcc2d8513069e150c31e98bf0a82155c3b488cb0f12627466957f385a25fcac2dc16f31b6144ab5cd5030e0651cc93c834d0c6a09540b781671b1a28e46c28b8906de19bc99488cf27325f946c3871b31350c461888bd2a43313bc35bc6dd32550c4618892b70d6d1fbe19398168e5b4a6cb9c934a8d6f30c417187030fde1adc36e871d08c66254c5084e73242369c6d18d71275213bc6d096b930b6486443a88ab0e5a176ac90d8a1312a30c417187030fde1adc36e85ab302a21d44558cd52752642e38e846309ce1c0c36e8ccf0bf232bc66684ef0bb61cb490c58a1b12a30c428d87ef062233549d487192fb61dec2a199208e5b0c243965895997a1fbc18885512fb63352c09c5512fb51fbe5e98c310fde32f4c08c6fd0dba64dab34c24732155596c8e849e8fdf0c44ab287ef28963022ab3c4572acd1fbe35b9565181a30c417687eeaacb0c44a259564abcf0c9c1b182e30dfa1d14b3495e730e9559635b8c3106c6333c24f82ed1995254611e894d86c60b8c29c853f0aae057cc9d876c8f87119c24f46b786225fac66a871d06220b3433f8c310dba55943e18951129a2aac5ff84430d6e4adc60447c39862559437e83110dba64dc3e15565862255462a89926859b0b441c5838702ae0cd411893170599553e0fd88051de60c62a01c443088235a275bc71d08c6139c2d58eb709de35c2637c5f50e064c7443585db06121ca2443c57d2b610c4e35c875e8623651c1898310907b22fc45c8abf26d25592189c36117a50c46ca38c7317821cfcca6831118ca110c41e936132865e0c2ab831318b6553c41c9343280520f6ca38c73329a0c446328bc10e061cfcc50989486232f0439f98b118b611041888c713026587c2ab9551106e22a41939828862311045e087030dba4d849d4855718de310c33483c3110e554418898111079653663a8bc106de651aabfd2850f1255fc19e5947b28e30c2ca5d6592d1964ce39f9932b2930d6ca6155c584725712ca3ccd306ae47c2ca2c66129d564f636e993cb287110c63987030dba4ea4637958310a26254bc18c5b2807500c6214d738e3a118c27385ad1d6e13bc6b956b1ad620d12ca0d3a731a2233430a8abeb12b110c36e8c7318e215243228753117e22e455f958326d2187463798950a4564fe11e88b6b1ab3a84c6a446b88d659aaae4c23d06b257249c9833cacd717e4b359648b1431b741718c7318ca31c42a4864531421d4ac9ec44109de3adc55f593ba50e0d12c9bc577326d64e60fd85dab26f0d84171874508860584c97852b326b188430e92b1116d575639f889d157e232c45f95d4b2674a24c98d659117164be1b082e302c2405ac96c6fd26f963463a18769119a634446548a786ca229ac95c79d106262129f6c1e52b2a4fb4180592986e24ca2b5bc2dd047a07941a196b706015f361b49652a6f70b249bd54b58afa52d2af2c3670cde0904af242ed8bf2190c37e86dd119e233423393dd10d6170417687288d6f0d5435b52b99ae24ae46d056e9957e214429144678bf216ac37e87410dba233c46693dd10d6119c55f47ef86d2127a3e1d2b71b0a649c3af83692f9a2bec1689919070e061cb0988a325420924b7446b785ba08f437e87410b56192c0f287c30d6e4f743e787ef274256547f4826705f60cf430085ff01a60cb41b39476b24f19443b159258686648e9548866b243155c65e84430e8a1b740b0852510a2333416e9582b23f59fc31997609f4f06947d3591d91964a14b29587f87fe61fac8dc5850ef56466168838ab22f0b241535391a7222332c8ac63504f9644e327929ab22319b43269758abab57543a9590f8cda15fc3b4590d8ca609f2c85c2c104fa57a4abd54ed8aee53b2c84c66726995ede1b4835705ba))) (q (ReplayFast.packedGroup 6 0x7d4be04d458e061b74279992091a7554465295511a8a1544469815f326218ac29f86bf251564c627986dd0aa21c0c3ae86bf0a76155cc9593a691a713cc36e83630e06234c30d9329325723344359921864e1caa469c36305c6234c1a2590b8622327a6b4cd692f85641eb249675074613ac25056758db659d2c81c423191d63b61fc84a8b18b611c2b998c4b1cf36c496457ad868a186c31097acb1c317fc1d458dd874612a26a2c3111a89636e37a875eb1ab091c13c48d3a742234cc55c56b274d628e9d088d310122154222856f0ee2186429558a189c61c6c979589da5e6129ac4ac7030db2559ac3ac72b26db044c9b658638ace108c2d0584f8ca21f72c23c66d0ae61dc2bd4c66d0af21dc2bb7c66f2edd559e17183632f525074ab394c2b087091c15558178c5618cc34c58038e365f0633d85e4af6f01ec03c8334aedf19b45b5575784be3caab61c37b070d5ae61c792ef07115ac60809824ad3b19cc2f35697a96e179aafec5ad2bfa1772b3bc71b0ce60f342f1566385920deab22c66f2ead1ab61b786acabcf0efc20b55a185725682aeec24b2ced57561888bd2ab470c9cad15591b1ce629aa61d7a92985559e45c861b25524c42ab2c2412431552e2d99566aa4b19ecb31461f8e361cb2233c6732cc50c46188846706ea335430f846706220dcca928703169e552c33784430dba332c2bb949f0a860b6cc68554b8b56110c3a087030dba62fcac888ccaa6f110c6b955258c3e119c65e8da78aa2637230fc31108ce0dd466a861f0e0662dc669461f8622119c1ba835d0dba118c30f8da71b164ef46c699451b11369e188846706ea3354233831106ba1b746698ccf1b4e150cca2461f997a0c44233837519aa334c233831106e61c0c1ae86dd1b4e150c19382db0c3d369e4db89b52979187e231861f08822d3cc5f88cd11963bcc3c48319313a07ec6578da719993a8600e8ea0a9370b8c3a18161325e618cb585403821204ca90cd21906794e4e1ac953724334e4c3ad4db18ce65c8a233c467186232f438186dd08863234c97986c9ae30c9cae9461fabaa183c30a96450ea5119e30f846719a62c0e2a888878cb21d8a233c61f08ce221c5818db12432334c2a8944b25161d8c35c86bf0c4a18ac3bb853f0aae057c56882e306220d7411e8345100a20ec43595b11ae1486638e846309ce1d1418883770e061b746d78b971aea154422084ef024e4a2c3b192190d7e18ac29f4db199a631b62a898ea9607119c443831106ee187c55e8b3b18e231cc15c866528965b0c636488786220ddc30f87030dba1c7423195510cea31cc5cc98a70e8a0b8c2738d77088213bc0938ee12c0a449c90c889d21d220e40cd95b088cf187c4438c3119aa36c4233944b19a5119e171831106ba127c2339565160536c66d88b0506aa579a4a8cdb112a22c12443c61f2aa2334a356c8870afa20ecc76461f8d5a30c466786450e7e1b7419383572c7e4e5c45f861f30e94e762bf8d18a5731984be0521985c6057c9ac888d1c4a4ac28e3c6790e2e613a6b4c5f930051ab6356865305a235a46d6c6750d3135a66188d6919a9361e3f582fa9ad31c0c36e97b6952f4a2455e46ad86220d746188ad105c657221cdc55129790c465e98311152e1ab4ac2839b064e53d436490271b5e1b746b4961f2ae636acc0b8b989ad30c4454b927502d61ab4ac2839b064e53d436490271b5e35a417395030dba361c5cc8dad302e36aa57dc67d27390e6e356831107364c523f7c6450ea50e6e1888a970d5a53d436490271ad2361cac2950305ce49d40af816b1b5a1fbc10885570d82118c2aa91c70cae4a6c1cd932315f6487c8c8812b061205348f051c7b13a22fc45c886b26d255d495c4eb987ee10ea750c06b023d1fbe36e85492bba2e243f78d889b5b19e4a5685850e3a118cc4d84c900ea01cc19a83270aaa63826c3c311152e49d40b58d690d5a53d4173824b2a0619f416082a9055a57a46c392c904ed361e16098510b0a608ca564d6986224e2454b4afb8cf208446b44a9786221ab4ac28cd306222bec54b85130c6a1ab41a686c90efe155c16c95852432118c9de8eb90e061b7439f95490ea6361c221883c9b0f500c57dc3110d5a561490c8463277a155475c936f069e155c0af8cd30dba1cfcaa48753117e22e49b4988915f60c9c6d6835b0d6261d254bd2191d720c44356958502be2a5c5838b991b1636bc15c823906d6471c68d4a9782be3ae436e873f2806110c2a48a971d4219143a988bf11724da46c3981a9d432c14c99835b06d63a8254bc4430dba2a5c9449933117218749b4981aa8071cfc90c8afb17120c9c944835b06d6635295ccd892fba361290cceb906221ab40b78513069a18b431a86c12cfe486494d94b7295a526a90cc3110d5a561466986ad062205bc1a686c9069e05cc28986350efe03142ab86d30c7a14fc2a1967f1d726274c8388c1117e4e64435921932164ae290cc86b320635c6bee8d709d730c4435696972f0656cc755c16f0b0935a690f90b1062a4642356c6ad19a91d9603c82d68d5b35a435687650a863aac18886dd1d720d3416c84430e061b745a7866f0aee634275cc44302be0b6c6b94eab8d5a35a43b285430622110c36e834f29b6057c16c8d738aee35ca3b2c31108861d0438186dd0eca057c1b785770eda) (q (ReplayFast.packedGroup 6 0x4fce36e831109e636ec6bd8cc327e6526a430c665084615a405c95c70b4207d443085eb104a56faae3c5690172168414b87d310b5526638185f5327252649f8549b9af6331a9f9c3111af61c0c17192b7197e0d8427985f90c8659d464585a990d6108c2d444dd8e921c6436a84e925d2053c26e45a99126217c40285a10d1216a430d819b06894b4e32a86f309e61b7441998849ab315246ac4d7b9af61514aea4dbb8e060c9c1ab95c70e55187e30f8dbb002233226ddc0111af615246794d7b88861b743818d5986c2526a690c2e327e5187e30f831100223324bd984f30dba004438182e3064e1cac4559343302a62442d58d208c3f0044664831109e61b74008870305c61d146ac86f30caa1514221846325360e8c23d88310f3a16b430f8ce69ab31b746ac93f1115660542d58cde9ab3337c2fc8cec9aa316acae896749a8b198c211986495fb363c5048afc8fe31fc418c4d3b87de016a587d3d90ea52bd6161978e940b107cbc7495187320eda4a6d28526862bd2469c6f711b11f0e2788d328b5f108c347401191a60044c55452186c6594a28fc6610d1109161fb83b48023232c9428011161e14841b1965315b5090e2118cea80231b7c3818521161e004412287c304861c0c29088d3161e1f0c466886b1de60d8c171832706321cac0fa84f309e2147c0fd85af1ab2354469998452fba357a2d7c521161e1c0c46987c3119a21ac779836305c60c9c18c81f50e5613c428f82410a9e11444a684070a422c3c466886b1de60d8c1718703064e0c640fa88d30e5613c428f964506361d9c19b837b018a06a47dd451f864e2e8c5c397dd0b5e147a121c657002223344358b0f11a6148438182e3064e1cac2798ca90dee609c121424580222c3c469852106c60b8c1228951119a62aa4a8c2c1048e195c13c81df04fa0c9c3818ef310d60c64be5872b2bd207d427992d3055619dc1218d5f0bea3562121c54f08a21bdc121424591a662ac1938b0f11a614841b1870305c62334779886b06321cac0fa84f309e209142d789511a66600c6ac4951919a21ac29088d3161e0c9c1b182e30e063bcc18c81f50e5613cc27882452fba28144a842459aa235ecc018a051b6e61bc6dd40118dbe00445878521048a331a28fcbaf308a2eaa122cd3b11a5004658788d30a421c0c1718543277a004432b82450a3e5dbc466886b0dee1c0c193872b09e2172c6b681df089e090a28fc521161e234c9de8011048a291c32b86f73126150c38182e3048e0b0413e82790162077c0f3832708a6090c4668927274d090e3f5886b048509162a18b0f11a61484171855d274e233446587eb10d64a14122958116b109164ea86570dee624c3818247058209f413c80b103be079c1938453048761d417f40118a422c3c663852111a64ef42318b0f06c61c0c17187450aba4e9c66e89d3139e233c46688cb0b5635149ee886b250a2afc675851f089611341688653068a08dc3098245048609e400881df101a5f2cc7085c2aedf4e9cc5f855d17215cfe2b38ac8ab1f1924569525f8a8e2b3a6e2d4d30b4135fe3c6841f0b4135a62a7971a940b194c168824704fa09e40598a049a8b127c466886b2c9e1664b3a4d37894a172c089983891a7234c587c35731292bd6ac7852a940b091c33b86532bd20aac97886f725365e3c1d9843492a31c0c19385af06320c6c6e281f5024e600c6bf48d38a42334a3e1c3632ede4ca2290c3630e060b8c3a287c31a6e127c46788cd27ba148437a855324fe527c32c88d315a6127c4659285327d234e4358a048fc30b8cc9f452186c634dc24f88cb250a4d0c3e188d30a422c3ca4f45218f86234c4a8855d06c634dc24f88cb250a2334435870305c63514650964f2cea10a42cc97ad0db60d8cb2797e901b6127c46793dd2c92190c2d588cd0e060b8c3a297ef157e0cac19480050fc2148457a82ba9a8b351465048d3a56e0d8c69b849f119a21ac46793dd0f861c0c171874511a632842d586db2fde5924b3a8abf06560e54222973e9a8b1b6c1b1849f11964a1446786610c8e35a269bd3651a6d34ee2ae93a711964d0c942953a9a6f1f0c5328951194a1f0c2ae93a711964a149a19927161f150ca9d49518e061b744a84af58e8a19bc120888894cb575464f4a098db60b8c19381e52ca60d546c3880491a760443e1c8d3161e34dc9b287c2940b16ac36d8a65320d1f0e1b1849f11a21e343e1949f0a863274279986319151f0e1b182e3197e1f0c5028a0915e934de4698d370de61d7c6614d37a6ca2c3c46983630e0634dc36d8d3b09e60c9c39588a924d24ca43368c8a9a77234c1b1870305c634f43af86b9064e35144668ef310d60c642d781f5226e34ea6a2c363265219b467a4d37961e234c3818d390dba13cc193872b115249a4c554b0f91a657549b28d3696171b7cbe54af586c6127c46793dd119a1c0c17187450b561b6cbf497ef2c9e592455f80db06560ca421483952941254617187450a8a1574221994091a75544a2585510e06234c37a927f08a218ac32c925f129a155c11e93a7119e23349ee8ef310d62544c838ad292a31c0c228894d047a09041b1876705c6254454c8b0b0db61c0c19397cb0e560c6458784f103ea600c57a48d3a8960d8c4698d45093e233443597dd194135161b1849f119a21ac6a2990aaf83) (ReplayFast.packedGroup 6 0x1d2cc334d839b7636cc2768d829adf4f146b757e58e2e19e4a5697e50bc9667e5ec8311186d5ad67d29087033a441a5fecbfd0622318a3dbc7450f6d55de1bb967ea6b70584abb86b50a4914ae22281610a551ede2ba816107fe65e4403885326b656020dfc56906ca05841ff81bf0f6e201c429999ea6b71ad429547b7838a02e433883ff06ca09043a285ab26022094cbc935b2a6a0a5ca8c8643042e108621096b4837f05841ff81bf0f6e4d0c942999f8a561ad49d5599d82de56ca9adc5ab26b55ef632997bcb3371924cb64bef86222fbab4ac6532d29666634b99990d314c6e980931ab33303bc21a4d138ad2344accbc31117bd66561888bce914b17bc45259938afe322abfbc26701a6098aaecc21f2fed53469b494d0887310e4aec4999933253ba9adc64b26b566461be869eb31f0ffc64b57a78ce661142f181f52f4d6636a9a8becb31700445ee598980222f62cc3c7e3057566160088aa2b30719843378b78b3031bf4c9695332ce95e9e1df97a693f327e410046af86d21abacbfc56b2b0d65f6401876ea33b1924b1c517986b2559a7d4d19d1f520a248bc597b82be0ff429f46af8ede1db430d86aeb2f30904c3f5017a02e14aacbbc375204d617e18f83bf30bd4ac63a082e325624c42cbac5ed266565ce2768d80b2e319843b7551d8abe5472a93c44109da549acb7c5ed052965b6221854926094a762f688c88827108cb1c84132539549e3a282e3024e1c3ca935293824e4a4a43dc70b10f565ae3849566ab8f199405c95a10846571a939d369255249cacb4c377204d64a63379928b2cf1914b1c5085a10a61eacb2c0b91f31658e0bb838eb2c307ec1b59182b2bf19f43bc595d8ca62b4ab3dc4cd09cd176e32285db2cf61d4acadc8370a1d5eae06f80bcabb319b42b987689abb15bcbd5889a9aaf1bf4aec992c9aab35346ae85ef1aa9352e6a58d569b7f17d42f68dbeb2b31bc439b56378dde58dac24c2d10d3d58de33a871130911826b1b860885db0bb4c96595783463f32b1dc6612c764df2caac2d13219654e2508185094d6546372943eb093193cb9190030b921a5c9d2d3a50e6952960509848a677218c99d953f0ede2154351860d2949653e09390b0b29b026c0ba5947881e42a2ca1d10d032e6506af48faeb27f3f440ce90b4b27b15443b1593b8ac61c1c9be5937884619142d084130ea564ce37e87688b971bdc2e559318dee1c54c90c5030e65642e2a394e8b213076c17454e18aba5382c83c2db0dd62272c70c55d31ab1dbc25588caa64f077c9934299889e140c27141d78456075c14c8208b17f209420e58ab826204ac38a9632b1331bb43ae5895a35a402c23a91a6b1270b9c1a95879823e062ac3ad49506b607946c3cd87117d6196222856d28614f66bfb93d929d1613607a8798b0574c9cb5085e4af33089cbcc568b8aba5a2abd4c7072f51552e3a5954ab0531c14c84581f8c8a6132acac64b2b295dbe0ea87fe918f15440b793470d825dbc46354f38dbe53cac08c2c131a94fbe325959503ca4fba933c5530cb2499ac06c13d0f31553e2f78dbc9dc30b8caa78d20879b193c1e64e9b904e20221e6c71b0ce61a6434b85e305aa0f3421a4d718ef61df435c862524f935662218549107a1d6c3078611157e214493745a988863562235c24130aa3482188c74505c61c0c2d48311064e13bc22086dd08c61c7474d43119ae2150c2d4870305c61d1418884f30a9632e4c93949f196a11ac6584e9bb05222ac44e8e9b1dc2056cc0f8334af670d5458c5501810254026b8d7b31ae21ac436e8745064e0d5cc3c57e5aca260aabe5c1d704215ece6b884410b521c7423184e7062213cc9298cb90aa211042218cacaf1f19d4c064d719b761c742d4846309ce35c26ddc4f32ba935c636e870305c61d147708d708d6f13cc35b486186c20d1230fc2e306c206541a245a98c3e16a42c088610a865d84319937690c31b74430831109e636ea636c6553125218630f85a90b02597c30f85a918da160438c94fd062233ac2d4871916b20d84120949919ca19e4430564599d617e466e486189e633ac64b949910c233922d4d6450b520044bc78310ac8b0c4436e85a909e659129c9c64d27255eb6238902a8b5316a4aa8861ea9f701f4a7d576f8c561d722d4c5a906220044bb7978f8a9633cabb7c3110b5213cc36e9645802236ec679549b884632629f9c88115f916a61b085a89af7190c2fc96752cca2bf22d4cd7b0c3e1544a25831109e6004438182e30e8a10cc2d4846b19bd16a62d49903249516a627986430bf259d42d48c989aff079cb014d7b802233b26a8c64529652bf633184230d11187e231861f0e3235ec57e8675062213cc6bf874f0a96409c1bb965f169a155492984c9295a33040fd8d512322193c96386989aff2bf42318d7f0a86649c9de4d7f9af6331c30f8afd2cbe155c38c902706ba0c4433a8d7b256e32fc27986dd0e060c9c504872b159e22cc6bf980c9aa332fc38185ef27e222c49cc97e516992bf69f98afd0a96575257ed3f30a86187c6bd87190e060b8c3a28afd062213cc2358d5129362e441af82410cca52646ca8d11084615a405c95d18cf21794c4c81f5077e0a5cae3c41b2b7f209c3ed549ba93e32fa6a8d4490c3d11ae36e846b1aa12bf66cb97db293e1d8c1ae865915f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c2d885b7061e388458a812b00fe05240f796ce962b265474785b10b6616dc2da80ff2d9e07bc75780830bae0f4c7524a77809e014458c493594ea18bc31c86270b6629dc5d296df126a0b0458a8278926b18e43688bb506ae24d45a24ba58c721b4458994db126b24d49a34b13a7a65ecc6424b0d8b6629dc6e68a75175a2c345d285b3162616c46dc85b703e24f925d2c5b30c5e18e431382c104f209f458ad2c931dd2c362d986d129b60d5c61a4a778c4e5b7253ac5b30b6e0a0c1088e7b161a07ec2d98a75050629dccfa4b0d962a16cc2db828304222c3473d4b199c420c3c7394b158c4e16cc35e8b1503f649f475983571b992c562d985b70506084473d4b0d986a07ec5a249959de25a9c31786390b62189c2d98b0d162a265434c8dc7184207ecb5e8e5b04f267a24cacb15161a0c8431c86d10b660acc1be9279132a371c6108c81151b1c34335835f3015265611999f102b60cd4368863906fa49e415986bd0c4e49f4190862f0b621a5c16882d500ce0fec9d793b5151a24041ad8994962b2c345d286d10c720df493c823305661af4313927d33e2056c19085b12bc22c6419a8dc11b7a2ec464082c106ae679c58a4dc18d7a189c93e99f10c5e1a5c3ee82d500ce0fec49b92b4974b2c3435e862724fa18bc31c85b10b6e1a64aa78dd117620cc4d0b81ef190209e41ab99e91cc12c3635e862724fa5a9c31786390b6216dc33f8dc1066207bcce38ba5342e370c154827906ba67cc5864dc38d7a189c93e8dc305826862ce3cdc10b6e16c419881ef0d7a189c93e8dc30c721b442d99a1506fa49e47598357338e31f2d0cd3d31d65685631c862704f22c34d0a835b1cfd37466e18dd0b42b0ae45864ba58b6216cc5d68bb10bda2e92cf8c6c50d7a1ccccf89a14b42f1b44a6d59f18b6e16c4313862f0d320b4c16881ed0da218e41be92790d7a1d7ccf85a15aa9e3bc2721ce431c95553e6e085b10b6633a4aa78dc6ab9f573c1f783ed1d9d573eae78edeb42716c42da93c0b42316c42da854f0775390e72185d71ca9683ed078ef0aed31924370976929d15a9e2d985b72d4d211e25b8846b41f39ec2eb8eca94ef25b453b81fb126d370e2d885b31b8568367788ebd0b7a39aa724ce491ca967a6cf48dbcb3eb18e436899f4b417309c1ab8bc8963316c45da8c8505822c62d04cd5b03f62fdacf8ceb333e239aad03d5953246594a4cad9e7132967ae2d885b733d56816722825b1c8d67c6cf893d386b64f4ad01c5b10b6a0eeab57d6af1c355e066e58db4926b24d449b9780b4030e8c25359f38b62680464299f133e568062d8928906b622e473092a903ca594c63e58fd87fe63f2cffc54b195567f62988588b3f71c9497b59f9a51258fc56359f79ab617bc6b259f5af024d1a724ce491c8160760c181772819370ec0e8dc2963367c458c99f386aa3982cf8cdc303ca2c626e5ccc90a8e3352587c5b70b6a372a2dfcb0f0b7d67be0a293cca3930b741ab82fa9d0f39ac743825d1bf137062d98dc09b9705b49c24b0d8b6216cc5864dc19b8217e42f68dca9b8316c42d991c91b8167b63438e86b3d708bc0f659e983ca2c52cf3c2dd0dd208f40f28fe928120beacf2c6cf0b6216d435e83f9094a0eeacf1c5ef1de15b9608396e4b3c30fec21d4d499a923342cefc62d0c6a1a62ceecd611aca17e46a94d49abaa3522cedd5d519a16766895924b0b2e4962cebd12b24a6167c92559d5abaa2832ce9c59d0b36491ab46c6fd0aba151436e8dbb29a25a32ce8cdbb0e55673e9248fcb081e48eace6cfc5082a48d2ce5d24d247e103c7e859c98e32115cce059338cda64ca9f9c649270e17b49f988ceb38f17b461a585f8cf21c5cc3e54238bea29f6a119130949f617c5278a7cb383013c02984e8a73b0b6c193846894fb29f42b5939c9a0b293cc2f8a7d0afa15fc6824a7d8aae29fc53e99c0b1bf17bc58558198d926062c2fca4f190215fc62358298e0a07ec9aa836d119e23349cc8ef330be60a2bf2c6ef2fc959fec1886572ca202ba527d9c906ea671c5278a5182de59fa527ca4f0ad215ec6ba4a4f949e15946824a4f8aae293c52898deb38f671cc588c5eb393311c2b48c70b38f15ec623554d81fe5532ba4c0532e9167161b783711659670e2af856b1b3967060b79260b1bf05bcb885809a706602414b567fb1be18ccb3f529385c64a4acdfd47b1f854c464659285119a1fac46787cf27ba192c11e82dd06aa1ba40f295952622098c17d97f70602170c1f4822512310a4633582908ed719bc3b559bd84660b5acddc659049657043ae59b98c9a6522a5dc361297554f605e94912a7966de0cb8fb6871b56f41c658a38ade1114c51894d068a232c30d8770b36b4d3c99e88aea7630ddc9d859b385ba1b9490c46a98d525072cd8c12727714c4e3859312b11b1d2cc468540b35f1c143b855c985ba5722770c70d1dc1536622194d8b1fb15d429353218b5663f2935c2412a6a4c8493547918f220d0aaf1d3dd2b291dae3b599af0d52578acd7d3290d461daacd6c3632d2566ae322941c85230d7c69081fb26420a42cd4d3012a694e7e123939e84a70b941298352b34f42340ce8faeb34b3e840ce9080b3470ec425453138cd24c4acd0c44524ef15bc3839276af6b0ffcbda434b8cea0d2a9cfc67d273d619e04a802e9b67) (ReplayFast.packedGroup 6 0x5b8a001cebd342600340e195f3000525f6ba887928007308475e9a132b9e02945d685b10b6a0edc03783bb0936118c04c800d0082154ccfa80031c22347c529835712f9347e1e399ee975b3af4d09800d01b2035c6f796cb1d025b1416095de8e731efc0e4800c882b00dc0198e4a878f5a9c70040a59ce63af204ccebd1842684cae7800d0b6216d46fe83c7014a105476f8ed51bee5b1c06c96c91c320eec1db803508c60fc4764804b00b61e4c6ea87ab175a026471d44159d7a30841e380a5001a37f4d0995cf0b6216d468f84630936105474b8e951bce383c2cf80d9006a0edc1f88e930096016c3c984b70f56387c04c8bad1c5d10566108ebd1a3e126c23183c7014a1b1435e8739001a37f4d0995cf082a39447678e171be203640c0879901ee38da728c72519a2167c70a82f51d4d105675e85b10b6a1af41db83f134261b1439c800d00963b0c760859f0829388e07b87989a3f680c75e43c78c7216c431385b30b6e084c1e382270442086c72f8e7125c207b21e3c2130b6616dc74c8219041a39e2052c0a5001a03446fe8ebd1842684cae783c71a3e118c24d80031c31347e00680d100663af42d896a52e8a3b221e3cebd34260f1c052800d01a200cc6fe95cf1ce65d1474943c7814a1b1435e87391d7a30842d885b5078e1054b648e16878f029400686c50d7a1ce46fe8ebd3426573c73983c7082b1c9466843c7878e3b0a052c00d1bfa3af4d0995cf0b6216cc76e96c7082a38540528e97044e0f1c761930d2d4a136423196251c4d0f1e113800d01a200cc75e85b10b6e012cb0387930f421eacd0184632f920bdc0038e652e9a02a2052c00d1d7a3084d0996c7082a385476e80d1006637f4ae7859f1d2a1c9411380a50a62347c760804b00ca212c1e384fb095a161268fc00d1d7a16c42d9930d2d4a136423196251c4502960068ebd342603442d996e31a3e03dc2d885b50096029220acebd082a3082727c225043a088c73496bd1d31392e6f096bd1bcd38d61f093cc98433af4d098c209c675b7c0f84e1381ae03446f24e0b832a3772610c00d2d6618bc3138c209c03012c0248e748c6f18dc7624c21a0da334434b8c211de137f60a281431d2d37be06c8e009a83350c2f78d409bab3b7cb738ec88127024c04d8190882b16c42da96c8814b0eec2318798801b003472b8ebd1bb23af46ea8e07082a037c06194650d8a0294563d2bb0b111056313862f0d2e41b47788dfd1b790296d089384801b3af400680a51d7a1054bb383f70b664bcc765840f1dad105675e80b71baa2b1c2d992f3082a396c36785b10b6a1af46ec84a502f668440c383b7010616246f786c50c5e0e043bc4def8b6e16c4313863904fa07b42d992f3041a382c2078e351cee3a047538def011e383610b825f051259b2705ce131cc60be47524dd98b6216d41fc83b69bab684c75e40a58b664bcc725840f0149003675e85b3001a37549798e4a9bab3af42d885b527823af405b8ac71baa061c73d4dd5816e39cc7098dd5019e011402085b10b6a37b404383b71cf601bc04183f91d8605040bd940d1c6667d407983bb08c6154caf78dd90f5a095c3d180a89bab16cc68fd2f31d81003675e800d1a3d2b1e0c28ac69a3f684c76b43c78b6216d423183ba81f704d4c2640f987c25e42052c5b10b6a4f04726400d9d7a680c0528ebd077e16c42d985b70b6a0edc041800d01f2347a006c5b10b6a3af41df8ea3014a39441db80830936382c2a984632d3e39547278dd5019e01142d985b7001a349c07cc20d1c8500360a0803507be1b84a749769117e0884b858065001a03ec07c881f078e6184b9740a5814a3af231bcedb096e38a2052c637016e033c02280410c721b442d885b70b6a3a3c563969f02f60614052934707760edc2a9806f010600bc07996df1bb3118c2d885b30b6e07b46ec8e0d1cca5c2c10693e09c1b0be47548eaf04425c2a6eccdd91c2238341308ae306ae2ad2747c1871d1d3a8e05b8ebd0a862b1c72b4e8f830639ee36785b10b6a1af41dd83b707f21292563c5b10b6a0eec1db806f33ca046c5634e738b664bca680cef133da3b5a4a4c30f1291178668085e09cb73b4c2078ec68b7f1b8432485be9bfb3b5c77685931dc537460a595a6975b013c0838bac882b104420a8ec09b9b331c0b08c3a9b8f1b14367804f00a613926e1cadb24be2b426e0c6270d7a1d726decc2119a136e61fd96d0984b0554b8c4c218b6216ccb5d4c1d81fe5bf253ac04d14e913f627c8dbb09f92eb62db85b50076619a5d2c22b053e4d2258cc08901a602a20fec2a12921003e0fe85d7001e0f22004c00901512c3606580d71bf92b1e01e981c932b17bc2f68ce8926b159c9f941498292265458c835d0c72189c1b0836b168a2c3449a82c104f124d60a4835d163226541b58361168a2c342d88ba5158e079449a8e68974b0d8463e4b1982920d7431c86d124f12c56026805105612c3631786390b664b24af082a894ef1a2c99899aa829305244cac9950d8a1af439a85b3183a16c460b99e3184929d601e85b70b6a026c080802e926b265436286270d7a1f7439a954e8bbf08f490c414994ea2c3449a8ea3132a3a3c53b85b30b6e0c8c0a48e73041a084415292c7259201fc6ff8e7f1cc25b84a468e21035238c42ef8de904ba021cb364149932a)) (q (ReplayFast.packedGroup 6 0xc742758121096a138c50148af9bb2290c45788cb1c3f1e2494448af915e38666ec9289148522be1bc8dd913ee4d3c1ae807100ea01cc03b85d3258a290c37e894f0e8222fc45785f51c32297450889550cee0b2418882a904a22602457c37913ee1bf4c8788ae9c3316b401f80410bea1734327895d14320d6c9ce48af917e21ac460939906f237644fb934f0db21bf439488af0612250270bc64f0b99290e4a78a431c23378c4764a439486378c1bc8dd913ee1bf41a7816f316e23ba521c9f706f2378c471801111bd27de4fb8de311f527de6ec894f14361b8c1bc8e1112c21c24ab3898d13ee4e2c52149f792c237644a78a1b06f21c24a6b89f69c230d6c6ecc9d11c2237644724e1193a2384470acc6d137138464e4894f1c2a38444a24e1583ca27244a7807300ea0cd4039803d007e01dc28c8dbb1ffa455417a914a9c2700ec01f8041228e3c8412e91989c230de4008897718da28446f188ed29b6591c360875f143137f615692fd054d379e6f188f2946f1d9c51b8de6929f26d44e48dfd06f224f4008896f129e27447088547271626ba708c64905b60c9c36d98750ea6239445f93eb10d65f744e14e0f864e0b6c17d4e0b808e51ba703c1e527b138062b389f69bfb010401f97a11371253e37a894e9bef159cc9943d58ace19b4b44437987aa0de44ec497f80e600f402080770946592c254494f80e600f4020807712fe113c4a7497f807a01044bf4ded807e010437b864f0ba1289e2d58e6c94471114a58951a930b097c89e48e980e600f402080770d7223a24bfc5530951253e28b8553094523c6322875891d31b1c38c8517094d0de61bc898525750de601e803b002a004c020854f129e25fc511818b02ea0de4a3986c10da6129c47884eb26de155c1bc94730d92150c6f19977144e07dc36c993706b623a2478cde306b623c2511c9b51446289e96089c89447150c2a7894f12fe289c1bc94730d9255cc2ab803d00821b4c36084a709d601cc00a812b00e2004c03a871d0db20cd43ab9977118607dc05f878d326e168c51199a4944f00f401d8015002663ca4bfc55313a1253e2a989d10a864b046f1817b069e272436c8a2712fe23c49c9894e944f153c6f685570aca157ca7e8719144d37b62a1854f2582378c0bd834f139237b445c92a926d226bc4b78df72a760d6446f4df7a71e18849ad4ded8db237b26f7c1b103524192503cf89035a3d1a4c9c03d007e3fac87a82f921fd261601e804112f31ae436384a892e71b4c2534959a17656d482d43d587aa4b044ec44d589aa1492209c6450825231e12888c687ab281c1ea899288f300f401d818a87ab281c23c83d492971c64aed44798cfa01cc00a801300ee252c4ac898d12c204ac0ba98a70a2a28ccced8127007a01042b284ed1c4a3f8484d84792a4d25664a5867d002a004c0ba98a71bde01dc039867d002a004c0ba98a70a2a252ccea8973062224f24a5c67d00e60054009807712ee25140ba8361314e1454501894b14190f5650383d512ee283403980770a3225141b0894b2892280a4a5c073002a04ac4a28a1b09e2049c1bb909087ab0f5466895d507ab01cc00c80770a320f544a584ad07a225cc188894112f2529c4ac497989e625e24b9c077003212b41e884f312e60ddc9d4898512f30f0c91c494b929651244bc494b89e619f41888947314e514c4a54def928e0c444bc43d592c201cc0388015003201d403b837725764ea438c92c514da0f540978a3309da27dc1e1918521420c5490644138ac2104a6f6d55f11c92a164c08c6d132128e64aa8c6d12cd28a637f85f527e1281ea858a069447250419389f6940f25ac5428a23064e01d40398335007a010403b8a070a323e8a503c34f00ea01cc19a837302f60e224c9c96b14462a1418889928bbf19342ef49e9940e157450649e1945227842b189e89453159c2bc8a2893cb37b451c856713c937b62ae857313d137ae9da857913d9379e513857913c9378e16098509bbb19149a84a378aee15c451b4c6d8de631b26edc36905ba0d5ca614dd9848e1964b6a42b180a2013431e86330561279e2bb857f13cd25461f889509baf00cc02296be85770a2415d4dd58d0e0fb4a3b4d5785ee407a68fc70d2bf930861939480975b17e433086490dfa4df446797591aae4f74b3940598e4a01625d2c3f507a507f606880cb175a5b2c6eb81fd1bb65e4c70541fd81a22eb40fe96cb1bee032c6eb8ba51bc6294c6f685d71a3e0134b728c209a3f000c2d885b3007e29642de8de0984303445d68ddd175a03440fe80cb1bae5b2c61081991bd530861509444975b032caf48e06961b1c2417198a294a716cc2da97748e730a8405e441587260f120fece132bd22c32001cebd1bb2000a052d5ad2e6102661f19262801b0a84b62400781c207f2001c00301325af4b5393e080073af461085b10b6a5b2400180a51d86001c0068ebd34263b3c06c8edf2db2385c01a96070e71001e0018ebd1842684cae7800d0b6216cc76e8a531be2001c98696a509b2118c24d8e272c4a3852003c0990642294c20a80031be23af4d0995cf078e003475e8c2134263b3c06c85b10b6a0eec231849b2db238543c986c30f32001c0554a53801a3af46109a1300063b3c06c80992b9e16c42da96c92db238541dd83b708c60fc41e38e230302) (q (ReplayFast.packedGroup 6 0xbe477f497f807e1b6c32185f9227e599c17991a092bb23b44ae495591da257415998510ba20ae446f48f58dfa17441bc803d007e26244aa82b30572614447a88e30db617e41b3897f2fda0bcc17a8ffe93131bf44cb8c6d11da174401e803b14ba26242d586db06ce0b744bf98cd06aa232c47c928524ce4eac50c815f302a06442a88a4092ab0de451c86fd0ba219bc01e86db0c8617e43459667112620644aa85c0932f0de44e8497784c2468a476c97711da00ec4cb89df04ba3ca24efc8ed12ee27264cb803f22b1265e01d803f1e2525de4bb89972d0e26d60398075135f269c19a899e934f00f401f82f305ea40024cfc03d007e453c17c9018932f0de42e888ed04720dc452a997f119e4c04a9a89fc92ff0b74af2497786f22744476803d007e010463696870ebe3ac48ac902123ee1b5c37a81e50e82297c50882f705e21bf423a846f2ba523be36d803f1c2644ec2de872891db00ec01f88a312fe23ec37e837911ea16ac2e889770ca21d043af99270a8664f4c9488cd0dea23b447784431b7653ca4bbc03b007e25da4bfc379007600fcb438977914623f24aac2f31aad228637695968ed70d5c3b5437986f226d23b5c3670ed50de61bc88a112aa232c3c49967133d255600c997f121922861bc8019007a010445088b924d224344da993b134e5bc44aa89c8914322842a18379122b1b943f748a1807a01044da88a10de25bc425489a708a226bc372968a914326d401e8041094613ac1bc897f13921bdc37e89b91af6265a1bcc379003200ec01f891513862434472897706ce22824bbc99f1bda26e43248019121a00ec01f97d1114322844b7492b8ce6620a3b5c2410ed524563268379003224f4384891512560db433786e53291245603a8019002e082401f8041122a5004a17890d137250544df4915803200fc02086e513924a2416d832706b622fc45c87eb24d20bec9aa81e5122a5e84491437986f224f24a0c64f1281255637e992886f3270c1bc85d0928300fc02085cc8ba300644864379a6aa1c242e88379139117469aa88cb0f124a242e8874f00cd174632988e486f3233443586e3064e674217ec041285e500452c401985fa00641bc85d11282551449e494f85b6289a4a3d37d10061fba2e8c5d113ca0de24a0c9af0ba34e2c6f1837905fa00644b785d111c91d86330836f29d51abe95492690ad61aba2e8c3692b910c767f890310b3e40d217ec5d127161d845228019088617446f1876111fa0bf453181e50dd60dcc1bc803d007e01041a794db02be259c16c8d7306de3fdc23b915a85fb0bf401f804106391d862e8837300e601c403a807718da1d844a08a39128e154451e494780321bac1bc94db05b20dcc3b08543069e057ca9b49418ba2536c16c83730ec2150c1a7815f00320de437388c7127a54dc4d745d18ba225ba457c8cf1102147a2e8c93d05fa378c4a085d111fa5a1c47c45d18032174437385ab06f21c2401e803f047a251c1aa81e5256222bc2378ff4928f0bf4376875f1385174617e85d118da1bb43af8a5c9283378c4728379335a0de41b1991c91eb23f463688f2915f23f4be1992324f51d563849178896b19843454019803224f470a84b48ba30104531942f14f112d602084b5003200fc2e897a114c5174625a80190eaa379c17e86f1008200fc2e8865711c91d5625a8019115e387c46583790eaa19b4020803f2f4227b23aac3790e12010417e803d2de21d9c039807100ea01dc3b4875506f21c2499483630ed2010417e803d2de250bc6828a36915f12d400c88ae81f7011c07d48af86f21984326870900820bf401e96f10ece01cc038803f00ea01dc1ad86e52d125e843aacdeb145512d600c82fd007e0104508831d8dde173a00cc31d096a24f41bc870905fa1bc43a0801911961d549b289d08eab16ac01e80410dc253a42a184a9087e148616d889c8033010417e803d2de2250433d82fd008200f4b78801900ee22ba25ac379128a23d44a288cb250a38441bc836f0a4200fc4bb83730ea90c761bc88b924d20c7425a894511eb1c244a388f50ed1251e506856713bd12d619088b924d20bf401e80412de21bc425a89410e261cd247ac66d13bd0c7618e8379096a1c2417e86f1008200f4b7888b924d2250447a89470cc21da47c78a36928f0de445c926914624cd44f9494186f227841bc87090ed24e1c33689ee91eb010403b801905fa00f4b788677115f0f44c4144b585fa010401e96f1117249a41bc8947266a2502234c8f9280223d218ec9451c221ba41bc8709117249a445f87eb03ca0b6c17d835b06aa287c4bb984f118e28644f4937c85fb253c6ec89f70db2290c17e831d128a4a241ad81e5064e0b6c6c3431d927a0bf42d58a4306f237644fb86fd0e824a241ad832705b662a217eca4306f237644fb86d90dfa253c3a08073008201d470c88bf10d60cd418e8a1112aa0c9c1ad82fd0e550c7670c88b92552290c1bc97cd1c3222e493488bf10d63bcc45783791bb227dc36c894f007e01042e785cd0d721afc36086250c9e0c7470c88bf10d60de46ec89f70db21bf425a872b064e11a225acdd914860d6c03a8073066a386445f837913ee1b6437e874100820bf4234d4db12710bf63f5832705b611a417e84751d210c7637e8945142a28642f2832705b664b40fa872b0aae) (ReplayFast.packedGroup 6 0x1b7c275872b064e25a24a2c71d00d6014c026806f0b1628d428b84f1246d2506a258908927b014c027850312731c542724931828a050c39549238dfa59c4c87491f88ae014c02794c50d721392488c1a3033e3d72486c599223d24264ee858900a601344f399cb1335240e029804d339d23fecb38803327523f6bfd96a091f71334a8a48f5829a04ac09884db2c6523ce3368567088a0ffcc6284bb0b32105a477c25f163123b600992b491d300cc4be43ad87260f741d648e584625a3cbe248e387ca00e406c81430f25237e01980c90f0d0f160ac85192e8e5f121c8c0330f0e206c1e283910769236e33382970c264d42411c5d91046105a348c663084617d451496650d21228e37884a48f1715e4cc0452d8e0213c4b3a44c59de61c0c19391c70631120e38a86f1324111f6160957b054e4be498b42638c8e08e415c82628293354c0f286e90c960b7411e8355029256549f693ef10ce21c409f92a90fa20d0cbfb8267014a57ba0a4c1491aa6192c12b8d67066e2894cfc847986aa08f416e81e50dd2192c46088bf11724f743e787eb255249ec13197f723920c041a183e9044604fc711414986aa354c0f2825702926774cfb86510ce61a6416981f322b105263a38355047a0b743a28d5303ca1bb45fb847902921bec38a87131a6a356c2f68d61309e2dfc690835f341219ac403880527724e6451384b92699052616e87450dd216ac0a4878b0e661b54954843f1a421e745bf870d0e1e356c69a867b098a178a23ccd5308f235945fb9805141111e61aa81e50d920b64360878b25526014b2943799b76676c2768c608417120c353847c80eb004c03a407780264e9203ad3b30e6901ce32780ae80e3004c02793d680831b8c2a49475303500fe01c83e5294100f63bc80198c4a18d413f40178a861d6200ac0711fa5004e4728019002a005c01e80131219005e01f80410b9e5f642e64013802e01d400c88e5002a4ea4105801300e348941479194807b239400a93a906f226fc2f689b8802700640098071017a00f401f8f931e820be47d6403181720d947dc40158a5a0b6c4728073002a04ac1ba835d06f2004c0388019017a00c423c80770876228c4988911123e2424372864508460d5c85494b303523f12451c8e506ea0de423c89d105fa25ba234c6e508d114b6472837506f211e400c896712060bf449c446986ae55921bcc03113850bf632298f483c30d7cbe840c19b761e62033d65303ca4aa43c5403b8c9263d2018c03108f2019c312803b007e228c1bc80c103c22a2c47e944106aa26420f0c37906ae0d6c471944111fd030649e80750032005c1049401008250bc01d803f114611e4060893111fa298ca098a7081830b6c03a8019002e0824a00847900ce1894020942f007600fc451867f06f21cfc0f088ff11b611a4479944103f6030489985bd22ed078603a8019002e082423c80670c4a0104a17837900e601c401d803f00ee07849da82fd124651040fd89811e2a44cc12e829083c300fc9fe4031807600fc4518479003201cc00a801700ea00c447d8a8106b6082419a89611282297c0f2812b281500c601d803f114611e400c8073002a005c03a86df03c2082419a852d1bda23a4cbb8031025626044c888e312720d6c0f2940a8a5b01d4039833511da01d4039833500ee14648df8327128a36ec90041e1807600fc451837911fe11e41bc8a8b06b601cc038803f00ea01dc4b58335064e450c0f28941276900c600c8017007600fc451902706ba01cc00a812b00ea082423c803112ce240cc7c88de8063004c00c8071017a11e41938703062200c447e88db06ae66948b78fa113260a241c0919680630b743a2835d007a00ec018803f00820d54b29940b1e3e46e48068e8d22de3e84840880503c2097455f8049010e03d48cb83950f020e043d497c921fd11e6039803f00ea11e429688ef22b20bdc19a91be91df11e44da452d88f201cc01e8075135e408223cc8e50e221bb493e86250ef211e41bf943488f32394ac2801500261c44376927d0c4a1ddc94586270e8e005c17486d50a5a05d423c48ed934e267a148c241052123961bc89d88ba319446d64379932e31b447685d10cde0de4472865911426144b6a8ce914be0acc1258643131a0d9c4778a6d0bda590c9a748ef932e239445083790cb25b54125898d24ce286c16e85d106ce31b452f86e90b5623b46748635046e6144159866f0e8223bc99588cf119a617455f871b088228ca477c99711ca22841bc86592daa092c4c68cd10ba20d9c4768ce90c6a08dcc2882b30cde1becc2e88cf1c0265c2472c8e50ba223b447a899711de07944e448f9a28225dc78e48f580e223b400c807505ae00f401f914120160be48d148ef80e2006403a82d718da00fc52e88f3057245044ef91a286f3265c63688ed0ba200640398071007600fc03a871d11ea0cd41bc82d711de297447982b9064e465c89d82611e3123be47685d10db623bcbeb807500e61c7419a803b007e23e40f283272286097c78748ef80e223b400c807505ae17449aa88cd10d601cc38e833506da1bf4bf488f9064e23ba1bcc8f5002217441b6899706f21964c2896d50566092c4c497e9150923d64cb88f512aa1964814495592aa01d447686fd0ba219bc1bc801900e20b5c4ae897f1471277e01e803b04c2)))) (q (q (ReplayFast.packedGroup 6 0x49c28748f38d4620fc41383c311e50ab61288373055937b638486a310aa15743a085450886148c30c861d0ee2641c46546a38aba23443b6855d11a21a8c3b74deb8e261bbc39a46a38cda1c242ae88d132e237ac3518be89bd72344461855d0a8e567a67dc3f32f091a8e468855d0ede1a8c468855d0cda222c5f646a38d46649a575c6ed27f65984c3e873300ef0fec03b46a38d4633ec6f5855d11a265c445096871bda2baa6a6c2c711da50d2575d2b726ca2bac62a8d4d17e61c243b8998329b60dcc17281f103ca07dc8ae4ded99f6157446899710d465a1c4508deb10124d94575823d116e0b8c5f94cfb9bd6157446895ab1bda4d8c67d4ded8aa61a8e2a1855d11a2230c6f693630eda1dbc351860d0ea62fb26f6c55d11a2222a25dc71312560efc39984eb097537ae2ae88d12b56230c6f69363111665c46f54dedb1c21834b1c4deb97da2fa4b438bea9bcf199ccd74de38a920ffc02098530c265eba6ecc6250eed36b62799884812f025c05a4d87857260ca6b9c375281d359e8b491610bae44e26b0c7110e6d356e2be812729aa356a6aed2eb3049286e1b68a1a9ab715f4959420b807200d46dd820a9ab3110cc384d57860250241334d538af63f42682c54f14d92c660698217279e2c62009c01333e92c3e0098b0e98db004cba44bf780265c425bfc0132c6d2bee009989a9517004c930439b80260e6a542c01330452a06009982e88bf004c22f4a7980264f0a538c013276529b600994bc82db004c0b64a6380265a1252fc01329c9297600994e294b3004c99f4a55802659e2523c0132ad1291600995b69487004ca0c4a418026517251ec013283528e6009938c946f004ca1646bb80261aea31dc0130c75212600988489467004c9d7435180260d42229c01308a528c600993389457004c96e402f802600ba042c0130109286e0fd8a1a94533ca412e9158944b1b3cc6e800294431b849ed4a1f961625ac4544a1ba6264cf4bd44a19aa221cea290c5ab0dd21482366c6cf0d8e1b3435f96a8942b184c30d997d0ea52846cbe99aa941b004c1fd93a2941750ec0da81a320d1280e1b0929293fb1564b4149f78aca549a4f9c5692b8d27be39f8d5893db1d0ca6c49e986d655b247ec8fd2ca111a616e846881f3012c07c49e786ae66ca4f2c707314527861b2926a93bf1b4cc0c49d98dce666a4e8c7071ab927263a1997893871b94c3a49bf8dc665b22d4c6e30b511cf6370873c93730d54cf349b58c66179243dc66910f526be2b8951a8bb71b642ed49a786be3b82166c8a1059925de1aa897692bb1b6c4ae441587ba105239cc0e10e71252e2c0894a933f0ddc9cf49978c9e657201fc377007d24f6227893c93271604ce449918e2e5742311c7430c451cf639f873c907b1d0c41e498d8e0e52d24c4c6df2fa921e632f887893031c349cd497f895a58124bec6db2cd525de37496b692e31b94bdd496f8e8661fa4b5c6df2cb1259e36d964c92c31bf4bf6495d8dfa5fba4a2c6df2fad24fe01c970e8d431574350403f848e2bea000c0050f4202ac000800b007d248e8f892b726ca248c8af980704b64694bc3802305e60be48e297c52049248e0f981f100f608bc01291a5016a5d5a48fc789250a0b74b1f86130679243e009816f2d0a5c42484d0b11f9a06748954903832e3d6a473c71b30f91f66c9687d92c91236e46d85470a8a288246dca0b0a96291a463c44f0a06228a3f2c9dd136e266c4638423138a01bc46d8021076e26ec2b3890900a601343f2955113aa152c4d188e712c11f963f288cb0f1253a4aa889d491cf115c0298051127a247c4e684eb0db6248c2f7969d1381231e03788db00420edc4cd893f017226dc2b38909118e118c473806f11b600841db893f136e266c2b3890900a606740da936311a21e342d384eb123e162c4a289aa91cf013c85389030b15231e05c890f11ce159c035804f00de268c2a589d5118e25c41b4936311a21e3491484710b4e0674852928d0a31255623b80f5026a58ba49fc9b71336159c33689090fca233c41284190c420ff4bb6893f02be22d40b789708fcb554c49f42bb842e1f9415d49418d721afc27248e7809a255246dc99b136e2504484856711b6152c37288e70b32257422b89a3127a273437e9933119a21ac3958327127d2576029804d12c1239e4db856700a601344b08941121226dc46d854b0dca159c336806b009e01b422b89a3127a273437e99331bb6233c4b8882502de5db419a893f07fa0c9c20c88e72105240e22b890f27162572473c4570ace014c027819d036a4d8c46588d10f121e342d384eb09ca1b24944895d2992239a46dc9b70ace2504484804d1206162c4aa842308ae159c33680530dca271423389c10e0a4e1c6ed88cf12e24c04c2d938b06ba243c49f80b903f6236a4aac9551f8125862c599ca92bb25c449f89a3002224f44e6495580a6492c207923c928b12dc91949419282527c54186ef136e25142d88909003e01b44aa8a7b00e61a7c16881ea92ab159c3a5801d003e01340278423249a42a47e2858b017206d422b87151266485436a837305d125064a08945a93e27fa4a0c9b71bee23344358ef30ace1bf438e890900d6014c027806d12821b7c4a2845712aa139438d8969066a29cc1b7832716160b6c39583190bae47342cc91ce92ab) (q (ReplayFast.packedGroup 6 0x32924f9c263119a3bccb4386ed0e264adc4f98c37091a49f45ec8625286a179419081f5139127ce3898263119e228437689f318661234330927d124618941b98b51057208e4c2e49f38e26098c4668ef3119e4c0445086ed03ca49f4a1a862506420cc42f281f303ea22543b889c9176e2c741b9915e93931c2418c4771891a30f49608b3289bb32c44f48b5084c727241318c8d09ba554c5e944ddad0e333c2468cd518624b0411e9653169e201c15c99a884c7272437684dd05ba0d54b2992a904c61dc464c871128fa27cc6474771ad0e3664649426393925a1c26e87712ca6202442a968704c639dc94b8cc29cef5a1cc488885a6ca3292131d65325520d5416e86ed04c61c54a3e8885256e337a442c6ed05ba0d54b2992a90e2a51f42118663258222145a889f38caa49f2131c6472ca6201441d88070f9e4aa411e835505ba1d1445086ed13e62f7c65d870f1cf2339c3898e7728fa2d6c66f932704c539e62b09399253a0f0cc348cdf255a0ffc32a8cab260e332273bc6ed0cf61c4ca3e982b19bd27ce21186632ca6201441d880727324b04388888516962c7438789f316a6537494b858493e71584376929d07862d449569469293e1ccc2478b48910b191cb2988071102221226ed6871cee39e42468c37187a4b043888b3309ba30b47388bb70472198c4f980b9077e0f0cc048c3503ea55ba26ed2c116665a1c61b84230dda56844f987db077e209ca8c8c2f08ae629c2c0862f09b939e6b4387718cda159ccb887710e122f6273bd687192630a46cc848c93935a1c4508ad115ae2724559848d2e7e65c24e4c8a12d0e2b5c376928b24fa4adc3208ad30aa24d942d58acf15962b24c48855b10a665c44e48e7595ba4b045494d098ad21594684482d8ad620b22f0d3c50bc139ce24798969b1b020c03f85108bc317846b78d8c967b2f0c0fd8b3c9ce30b6c5db4d9d86e22a423a8c6110d4e1d442914d9b8dca0d5ccb54d998ad665c26a6d151236e0bdc80d4c0786d20d02544c3690ad6058499d4a7f880a101c0174a69864e25aa52fc9ed10a122de0fd866b06d609041719429116d297603d8208943f088c9e649dd82f643f24c6c6d509420e8c001496d8bda5652393c701263a21acac185d909621c9a4b5c6dd33a124066dd944e891b4adc246489b84964a82261c3270e061caa246c48d2b0a3324ac28bdf26ca130a41ec83d0411130e44d889709861bb493e864111425a1cac28add0b5633b45ad8239057219945ad836b0c46326230cc713260218642f2489b89861bb493e862b251656141b994db069e540c36486d305ce4a540b5817b071627740178d4d293a0e8244bd58519bd186630c883d845a1cd230cc1f5041222541ae95028987561466f84c30c311eee1df9796898716ac2618659091a561493f87bb17be33246558ced0e86110c2fc8a1e8f77092cc9382d12b86060495044c3898656142468cc88987561466f84c30aa61ba42d587bb0e8620f422186191b760c9c381994a907b561465547bbab0a2f7a261c4c32b0a2b72261d58519be130c30cd58519e1130e26199272b0a33b42fc959510ce1d0c2d595852e1232ac221896b17bd130ec93848d2b0a36646ce85f92b2a4f7445897dd180d1236ac2816f07361544946944b2aa266ec036806b120222ec5348a7f151225b419a81e50bf20c9c8a6448b8c323354246848b1136225c30c843f0a9e150c6648bdf187a156417186e506ae20f43ab448d8c32154c679448b8c32277452f898d1136225c30c854f090a122c227848d0da610fc2a185870d9a297493c815f03020d746cd85590a4a2f7c4288857024e20ec3dd8fe321563c1c84e84c30382588cb0c974a9b37301c09385652169263630c8cd4913718642278cba912f18642278cbb0c321c3c5ef4619912e263430c854f089e1b946cd889b1989366e2428a4b8d8e1afc399498d912e153c227843f0a8632bc37292771979226eb458cb6912f153c2a9844f087e3f5c30c8cd31136122c6778cb90e0e2634a17889719ba232c2908bdc944f0b74513498d8a9e154c2278cc70a8632e46758661331e528a44dc5630aba35b244bc707299e121436386bf0aa6153c44b87331b35225e383876d06ba1da49c386d3087e1afc2a98543112e214441d889b0976292ca39958b1869226e99a8d2a8c33153c2a98e71087e113c65c898d0a86186446688cb11a220ec9a1878d11366194663498d8ac615bc6c5489b99a613c42d18d11131a226a30cd3351a364cd42a18d110dfa158c3b486190eda13c4a68852310b621442d1883b033e12f2738c54f089e39c4656848b0d7e153c2a18e730db2232c3c494e90fde32fcc898cc29ce71b6437e843f0a8639d42b18e730ed222e4ae54e75a66a153c6854e73906e1b6437e84f10ac612f4a6994710ed939c62a1843f29d939b6c7684a49a9f1ba43758d4e9cd3199c330955a9ccb0924bb54105ae5614fc082811e9cc7194433a86969cbf00cc06992629cb7011cbcd83e128d9394609d83e1096e13f2725c6fd0aba1da248fc357123d38ee2a894f8926303643958727126253c230ac6190c2a5ba2717d61b2e65389e54980b915912fde0b78bf69c4b16c437786d49c3f1a8c2ae94ca9c331574351876d0ede2154ad24e15844e5762709c657015d37561128dd49c23055424b97369c03) (ReplayFast.packedGroup 6 0x41540cb8f60a30b3f140ce90a89fb3050c09b8fd8a2f3013406e8084a1f753f4b6250cba1963fca7bcd0fb1ef23e728bbc5f5320945be79285f9320545ae2ce91aa94ef191436c8a76a2bb3e7c87e819d20fd456e44786889fbf0dfcc8d4f3f9fda3f7c0ce8f3ea2ab2b442118ac8a29b04e47f2514ba10e43540d48fa4a287439c8a19120a1030e3c0ac9080a28f5a6c5a75145819a3e0a8a1c195215144fea44818a9eab01147aa513d84ba1dc289dc023016944e607a8128a2670f8c07d439fa96e0f441cf84a8a23f42dc0ce8fd2a1eb06940ce90b2a1973f940ce8f428133012c04c50ab854a5942850d61125ea0fec253509f89b204ca84ec65710ed426e0ac9736a1030734042503588c65ce2818c547178d344e2af8d12a0530f94ba04f338e921d2c2c34e2f9e6648bc8768089072638ba80fc26f2f0d406e80d8219044e088c8b5501ba2e6085c8cd500d83a64bba7ffc0871c5d3ff617a82f922893fd631f853729493fc6b0683ac9fc7089cc434fe198da53027ebc26f2f453f0614f8fad845608227d1c4411ab71c1c6ad4fa189e226ba7c9c4432d193e3e17389de9edf0e6c6624f4186e20dbc58e4e1f8886387a792cce908463252790c32703f62722195c32b063604ec3954f1f8bf2681a78cd047217606747b3495992b206bc0cc81ab1e8d25664ac8197032a3d423b2ca070eca06540cd8f5c9d2b3a548784a079e321d945034f199ec641040db90c49e2b324c6528ccf3122330a789c13f0f313c460c2928a9e1f3e7c20791a88823672c208840d1f7d3c1e7a1840f20593bfe1f292a69dc342c423b909e80030f9400048f991f228a67898a289dbf3d0c7f381a91fc93b7630a98d08f8b07ec2bd83c30f893b6e32682390e7e0ffc3388edb1112214c46094310d4e557a76dc6b10d4a4c1276ac89315f93b4e222947f30c93b3e07399bc8d530d6411e864d0d520cf2502c3c3140a106a575c71315d52c360b08b0c9d97091c763c5b10cae18fa75ec26319a11fde2278501094d1f1605c8671270660243fb8621317d003e3e2881b001d3ac607483f708693aa60ac85109d4f1cfcc7f4ea5888636b636e8dac9d47618c9488df69bdf2f641938ce88ecb065c6f7407f80fe1d9274cc3c3113a20e49844e81804a3a02106c1d904192bce555812715e53a5e090886d032a06747b74e95a1ce165c8644e938b3e439a1b3c35f06ce2f7a748c2b905213a3e07080849d1b441c8ee859f23ad3a0601182e89cf7216c2d14e7985b61c24c684e77a50e65c268fc2db1a3d39d68fb989f23f931f60f983310e7531660ea81f080cf0b741aa8066982f1994331865f16c92c567928985930a096c1308f1a930b2614788446fac3a4932131c46f04c52bc613087718b7a2b4a3a3c07d01060b5a14cc7150531186661b854d9862108c61444dda1a6439c34390f288df0d74376927d0c5a189495b88a109ba11ba0a4caf102923162237c6ed24fa18941ae97e708de123461e836117bd11be376928b08de153493e86190c4e1d1c3b8833331560dbc58a834f03ca05ec838819f21ed153637692b724fa18941ae97e70a9a123463e8361182d153695b854c98232d1473a8c109adf15ac6b74e7586c231d2700c7150e652f262cb8595248d1dc630c86ed25160d741c4817b069e0a0c93e86252fce2d145ef83610ee12d161b78b1586d22eda515c62d0c4a2c5230cc7470dda228494592b724fa1894313862d0c320d74515851302f65e2c1c483333156282a515c6ed24fa18941ae97e711424adc5a289d193a228aa5a2c35d2fce2d125cdcbc918ea30441af8b9a97932f2459d836d17812f261b38363164d2d168ac8b4513a30dac1b28371179118661ae97e7070e0e2c1988333039a05ec0c298ab0a26248cc1886191c0227445a2cb1b06c22a3c0f28b2896372d141b78b1a93a30d944e8917a9c0328ac1b289d105f24022515c9f306c20dbc5a249f3951e0d5458d49d1986a2cf40fd81e51541248e1078a2b0e2652742f14619a19606ac83844ddafce07cc0f884dd066208bca8196c28a9b0dbc5ea44ddad4207cc16282a888df22842378ab309ba0dbc246446f91422a8c1b1835f1ce9098e450826311964a14237965315462b44376928b0a864a14b29934311421544a9d8ace88df098c467846f05b20b6c26e8bb727ba5a1c37694db24fa4adc5ec8b1d0c4a2f5430c896d17ad13764508aa288df098c46793992d0e22842378ad715664adc5518ad309ba1b2438994db15aa5f3c54944dd891a228455186ed24fa189495b968715ae2b4c4668ef3119e4e64a1a8321139207d42f28ad50bda5f3c9128373152511be26e826313e611bc4668ef3119e4c04450854d186a2f5c246870912460dcc5a982b9047250d4bb988730642067418d454d84c627cc23788cf26024f74450896d0a9a4adc5ea987312460dcc5a8454d84c6233c9ee89f30a9a11ba26ec26313e611bc46793dd09ba30d42a6c96d256e30ca26ec7150df61b2413188cd10763bcc46793dd0dda1234a6d8661251649f495b862d268e057c2a6896d09ba2f522a6c543199a32cc5eb856313a23804660854d194511be4668ef311965a1c61b8ce1091a1c143a092b717b23364290846f0d921c54a6d8cb513d22d52237c8cf27ba4adc66c927b03ca1ba446687eb286a0c8417f936508de))) (q (ReplayFast.packedGroup 6 0x14d43a488010de212a439a83831d5605e413e84870de218bc31296f3015d431e8839069061e43e2859d71d12b1423e3439228a09704d409f908693df1b8c4f7493fa3ce46d49279241246242dc09c80db127d3f7609b8143210d3de685b907f0d0e42a27b5c68724493da67bc9144913f0c5418791c4884f426483b8309210d002e00584e700164abc7b592c11ed25454061867f33c2439c95792c1018619fc6c682d70e221c7460b909d00ae109c949919712b229f444f85fd06fa0fb401c92b52d6a083c9679427061e46527b5c67f00164abccf092c12b661c44a8a8f6907020e0c2c297e720ae1cd431986bf0a7e06147ee4f579eae412c7b581b521b93d5e84790f51ead423e0d781a9211d3f7687391470a9a3b7c9a6836505ea47127b4d2c100165454957867f33c2030c78fc4dd21ce473434390b703523f4a717c73525d65f1260bc3f9077a144437793ba8f37098c1fec5551ed1002e005854f0b09002e005818d2e3a4c1a005c67f26a24c4c9b281592c1645f415794af07f256cc005838125ba25e4a8a818307fa5cac859862b28d610ae8e390e687fb0f6c231842b07fa492a215ce2f07fb10ac3cd83fd19de17d4672479b99a217d4666442ba44a43cc0d590b687fb404c2a390c6801756cc9a8960b07f252bc1ed929d055e05648be867f26264d9423187491a021614228972b216618ac1fe863328d6607c9ad835d06ee23ec1bf820f1eaa406c0058183012e39b4b0186d703be1e6c2158fc5019a240a3cdcc170a9a451c949916f0e8a09042d5879b0b81002e93b90e70cfe41ec213854d252645bc0058f1f1fb94d6e19a8386a6a354549a89307a60e063a9a8c7110de24b749a7c37f0e694d367d7908d0352436a873cfc521ce06a4854534985424e0299ed33d1c4901d60738074a67f43ac26e81952286472434390b6a67b4274bd0933b846252fa99cd339219241a40d591169c5f38bc91e4f379e3a3cdc3438f2ca6734ce4872819f20a94ce60cc94a8a64f01bc0358516a5f34be4805531387f6540428b5307abd2443a97cd03f0d0e40ca97ac1971f754b763bc991b0c665caa7b4d3bd1ea7492c8d8868724b5227e44f8f69032e06547a952d1a362402c23b91a6a21f465c8878f75033a4152887c197032a3d8274bc0e100e9240e85490331e1603ea436d2dd1d2e240c43650f583563ec2875d2d121f942fe8758195215d3e1e83181b51f0d417e887905f035642fa7afd0f51ebd4bbe04a80b4a25b14c42aa50c78bea3302057d46b015e52fc24a41118da21b3c0885067a0ce44b40d690c6a5c301bc03585109eab011c7aa52dd9d2e413a962d7f5004d4ad6a5794ad30b20f440168208a563056c19a529d8106585a13fc6270c7209fa94bd5570d1d4a5613582730c7d4a4ec818ccaa523189c31c827ca4ef18aca8f526b8c4a6452868c45321a13f662fc85f519ad3f567ec8fd4a4c30fd41eb51f58c861b6cb379674a1a31bdccd1802e9f3b1bdcb15442ba1a210ac7ce51bb88462faa8a9cc0f08462fb280ecbd308462f2a13ac9530846250a136c27504d93c9e28586f111b2384c0f381e9092a5c5c1744487890e16d41db400b9e4e46f48fa832d001500c6c0f867f22de18648a3803131ea325a15dc13d0575404e2a38cc49ff73fec809901d05ee454a7fdd01305ea0bcc7fd4dbf8c8a191c56d4db79b7e60ec6db4e23827a388a8a4c6e53355404e8a4901305f246ea7cbc04b009201147cb51c185960e12781c035007200cc7814febaf6e5192106c22d04193f761ab8ada9eab012c7aa4fd59fba3f5409c8feaa1df43bc8258199211d43be0cf819521b942ce2c2905d2e553f3e2c081749dfb00d401b80331df9009e013984a9ebf3f3c0d08f5e9d07067c8574e7f8926062a72ece5d032a066c8594e5da0a606848774de5800609dc6f28e7f1d062bc472e517d87ea50f28b8c0830669420eb628958944b1af45125075a0ea4704847830f22f941d68b89083061241d28b8c30b062a45c2518c45508a263da342c6850a9a451c15c98f515b504460888a308b6b16d49fa525f8e8e01fc28b50b987f65842824c1ab21713d260238f489ed33da40ce90489ef3035c7bc5145a28a3de291bc195033e06848704fd9827a3f62919cf570d0e3d7a8a2c0db22894836002920d001548be01683d08177011405d400b80721e5c3d080ab0016528205dc08700661e5c05d87a1057202a2906c7a12c510286050802e91bf31640f885b70da91e9e74081748177237c3d380ba9e9301240228f48a393472486951cf8cfe41ee7928cd0a08741ec86781b5208547367cf90d3035241fa83dc1af035241ea8e4d0fd032a41fa5e4c4231335282e5058fbb222e067484c446f979211ba8e3c67f0c3245bc87992250672482a8dcc24f048e07aa8dbc13f028247728d0c0d501923f128bbd04d033e437a8b7c67f22de45dc6684f19804a00a40ba495992b2282c78c5057a5764e027eec13f027a04d482b40a581aa029279ecfdd033a3cf2747c04d1d1d46660288084a0fb3ef47d78fd315e23e527c1c15b071d028e2548e6d01460212785cf0b249e0f8c91a4f0b87da0f7c9204ef9839a6782215c1a920f9109e215842719193bd677c8f0b01aa033c77a4f0b9e1603247c14ef981a203640658ef8801f0f8c0075197a1923e340d49068a32b) (q (ReplayFast.packedGroup 6 0x1212018d51500621a1426a8181091e002c3cdce5d03a91a1600584d51cba1a1401880e7091e537433f96db09ce1e6c04a92ef203e3e74481479b891e06323bec1a503423d82342c00b00621c4487d956109aa123c1be800b28be1894c4c86330e221cd435f86f10a724ef448444d58d0a0fec26a82af2f111a160058031091e121ca2b96c489ab00c433f90b9001600c438890fb090e123e018800b091e0e043bd95610d721b1c0c394f709cd123e0059457091e5f1c01896c502f23c7a247c03100161c44a2f956106fe19fc85c81790c66061c29e879b08571bc439a441188226734ce54031aa2a00c426a842b0d0a19fcb6d800b1cba515ca6e84e724be123c5034685832610ae33f84d52db6002c72e803129ba05641c0877d262a1894342930309ce51ac0bd842a8d0b00c4273800b09aa0e043bd86c70d7200c4a7b44d58062139c26a8031253a305a26ac46300165374930945700620564be395b90a2e4a747aa83f925f21a140bd84dd041e4ac407b901b09a91a1679b94572b7225e43bb862524d651ac3424eab9ebe3e2a739d069225e06dc7c64e5da69251549c04a0791a6240a49fce5d20cd135679b92f91e16135443cc0d301aa46aa26ac0fb1e26421a1cec39d0ef50ff68f3868723ad0e763be86c92b3509ce22184d484d709cc8c3403180165584135970707fa001ca6e946124c221e433f84330702098c1ba837d0e921c44018839d1eaa24fc7bd8f4d1faa3bd46c692af05ae095c46f854d06ae0bd48a98f3d1e0a0c8c77f493f927e3d321cec3f9073a39cc80a86ef0b6924fe20482f51e7121e6005956107fa0e040c943fd8cfe002c219826b28c251ec1fe9707090d09b633f843304d90ff6005971304c609ac018945f0c665584388837f0e6a1afc0bd853907f91a160f9907c84d709ac0c5465b827a050c80c426b8016517c319826b0d7e00c42a0956107021216b89879a84d7062c00595610e224d3a0eaca070eca028e82a81a121e100c6005956101461bc4a2f862f0e221d240188375032612142a780af0da900c6005945f01461c44378863302f6516401840a383160644378800b28be18cc24285410e2200c67ef87348017028c27380a3001600c41579464806300c433f80a32626002c0aa970d0a2e52bc0bb81d50b62240a0eac1d50ee609aa0eac00b0062028c2c2817702aa145ca5784890a6e23dc9938499092e19fc989970d0e9207542e7890284d700c40aa80a300164a7419a81770711075624484990daa07540b640a3801600c40be800b0062028cb5841dbb34e4432051c1db0e2200c424c873506fa00c400580a30e22126439a8749092e122499e81db02fe4a3433f865b0062002c3ba8711093204043a4867f086616147558d01115a64247fa41db801600c438884990e6a1d2424b8489267a0c84051867f27521de4317867d0daa10ccbb781771d560e2c1598879249e48a48fe916315e23cb2051c0310912126424b87110e92234c39a80a30ef2076cb5e827e83b7122424c86d52ede0df413b40a3ac2618bc00c95f50da900c601895e9001600c40c080a309ce289499382af001600c404a970d0e9219fc98992ef02f2076c3b987750d0a161429b816904d624fa60bd2b1071d24fe48194af1f06145a135c09504d63b82481cc17223e45bc46f4685944a1bdcafc868483b700c4005817903b51a167ce81e721a114d688f91308063028c2739365228a00c405184e7253a19fc989800b2e1a0564b05817b070245f4a5783f906ee0dfcb4c820f2036118c2c285351cda1bdc79b91a1120645bc49f40318062028c157800b2e1a519450540318cfe028c9d484e70d0a4c4c005970d02b2582c0bd917d07f225e43bc92bb0c4a5a64a358031249648d481990a912aa48a260bd13122de44823d3d07f033e4692342ceab0015121e875911f22ba1a1c46f4461a8f6282a174c2a528f50aee06580d11df509ce18790a281475d0c051426d8d0a237a124c53508c102be08687a681470ba43ba80a3255e363497092c1232a5b14005809504c602bc388970d0e9244b460b92ef04ae161429a853702d22c3c95a926104da083c7aa83a11ff200bc12481dd0c7e1b0416c82730e6a43ac7b48f5311da0f6c2438fc525f246ac15d918a890f451c2ce8c8d17a632bc3e28ccc85d34b048ca96c5015e002c0edd70d1415028e38886f10e6a200496091952d8a002c04a8263015e5c343a4867f01461dd41ba837d1a0243acafc818102ea28c429b88ad09520ba424381db1d8e4614342c68522b9028e38886f10e6a0cc428692c10e92646c3bc85350a6218bc1c580e71d9e05bc79380a2a32b02bc8a2c00b0b0a14c40c947c586d61f12770c27325c5237e8c2912090f3451c2a69293048226e480e8ad506be21e2057c00b02b205e4131970d015e05ec1c088df1b1a4abc288909b0f3631b4a57816f25820dfcadc820f20363cdc7a992f923423b84914847712053b868a3854d05fa2f746548cb9024e3b8246fc7110de24d3a057c00b0e22646cbb187790cfa18d431285352752098c0ac970d0e9202bc6c68511213617247558179041e237c1c19074a1eb2f9405c8b26a0eb43d483a8fc5163a02e45e550f5a28e153494980150bda0bf467248df870e09f479b873111be41f647c8e2720f902be005871132361de431a86250a62) (ReplayFast.packedGroup 6 0x1db46684a97905a35e42bd8d1c8f2318cc315911b27821a5a3b6cb070f222c1c3b68a969aff5164319862b2fea0b4493b845f02fa35fc48684a29eb73d6c7c39112a52730c466a801117a531d60938f788f231e4463a476d86d21db24f2cd8b13ca35da583cb0706b64f52583cb0706aa31ca1dec3bd0776020cb7c476d8dfa1db2603d28b180d4a3623b9036a517351c1ab8c50a50f09bca1b525f844e581a921d253216212dc91e523fabd20752832d0c503564192918c69505a2424a8f1d71d14fd28c636384a0849b093451884a4a32f194c013890d094609360be810104fa09340ba4f699ed2465a8e3c451114522be4579970a3433cf46765197aa822f627b4c36f17b132067b48c8091130234045888888d3152c2345195b3fe33ca8c2c0e925dd45be12883732759371637e84f31b89459e1fb83f307414516326958ea273081c155512386d20dbc5e3511f85a20e3a88ecc3b331633ba87dc58b20f9367687d836906b6367287dc36906e22d0a394c6fd2c821ca26c1c6db0e5124369e0869a8b1f163c4864a278e8a289a19fc2dd067d359603e8081023e28e269acd831a6a13c42768d64a11f423cceb507da0fa43ea88dc6f129892436486911b0b2a165c921490da24644a42c9911c8b1f163c486511ba492167c92850fba256494c2ca9258a1d71144861c58b0a7542fe1129262a173486c2cd9116a11f674c89385992241243685c890d224941f683e908e8b1f16342c8858f223542e62cd859d2489424e0748096909f0ffc4279846a11f44bc2cd9254a0fb16342c89126a0eb3e240da90649b7b36f4778506780222f427b4c3691ed10d9e5ad83671879418e6538545198941562b58369209d3b762ae85451db9413eb2992872b553b762218edca087428c85b85d720ed404691f925d0bae464a050cf19004e041c0504fb5969a151c5ac4b0982c2362a3c8cdb50f222c2254bcc73157a6444621476d8eda232c9428789152e247cb298b06952f2a5c63947918db2193416e823d0f213d6e7ad819f033a3ed27add09303463d6a78dc0d701a23c6a7fac2250446478a7efc3fb0d3d3b2600183e907ba3b227ecc36512e13f5637e86df325652127cdd9db1a8d3e2e2a88b0e9f071604bdc4f7ba446445c2cb92148eaf157c2b48d0c8ea31d643a88756909b151442648bda4d222f27b5d4d110b522de05c88b69ed30dc459f4479918211e4af14c8199020d945d84f658a8a365a7afc5471a793d56d078a5a9e9b6604949429ba0ba0a6a74bc04d1d2d3d2e2a7868485470a8c9c04f3da936335279dc30b20313ce6cec8f39224216449264f398b1e16748974f278c8a4daa3bdc7190ef529fe8088a7f215e06747e54f1f8c8a5dec4784f1183623dfa58dc36106da2c6a145cf3b050e0a2c7cc4eff9dfe3c440d581af1ec13c467ba81b520a93bfe7dd90990352439260bd043182d29965328cd09dc30e4c1ee83c884e70584139484d8ab62132767cdc11d8f39747734e739ce61df63be993e9cef487c85881b51f99397658793bc800303540004a118cc22842204cf7b0811387e2a28e1e8ecb057c3b24b0d86c62c32684c56b1a112a262a38a888fc30d843f04aeb8ca22baa6c3c6471b0d2bf63228afc9c2704d489c439181920e426edc66530b9264633889909bb30dacc044dd58e365e9a311c6710c45208e334882291d303444744d8581b63752689c6e51bb52eb636f8bac95f71c6c57d4c258bda361260bcf9b1e9606ac7b24b93a1f241dc0ce8f98867f0da419f4b7386e20da458d4a7f834206947ad4a07940e630252bcf6b242928eec60856b1a250cfe73b833e923324645b98b7d0a8e2dc2507c71514fe1cd246dc8db141e295c2a48a3a96db1ae4c5a4909a07a24248f24a7f8e2a1afc93684e8940f281c2b3855d16bd281e5c9855b16d925e6918908f234d246648c85450a962e4248ccb890a922e62484c2f722cd21a692696092365170643485c09207014c0178453073212a2018cfd9006112d6995932f09690aa6312862d05511306383876926a613023cdc35b06aa30ea3b1c34906f51a1653f972a8a7b07a470944d5806a2462136c26d217e066c0d0904e84db430c83181ad2251028e05190c920d206b489740af81c65242051c0a3032a066c85a4031ad9a336a005c0af09ce00c4b8e84d50062125c33f800b29ba02bc1368c251cba281ca2b925e89ab002c136867f015e3974018971d02ee126478884972f8e03aca6e929d0706515c1c095b305ae083c4699074890f4a2c3b186b91bb110de0be81d484db02bc33f826d07f65f1c21b807b182d09b6005945700625c74057826d055e030c243426d8016515cadc80312e3a05dc78f40af801600c4b8e826d015e05f40c1879a815f002c13680312e3a02bc72e818502fe0752057c26d0016517c31786332ac21c44018874909aa0dd405796b1031d02be24c848928b21b54057818e89ab0e04ab0426d8016517c3a480310c5e09b40c1971d02aa19fc1c79747023e05f42859611267d12160be910e84db002ca2f862f0e2200c43a4826d092606141c787311ab909b6018971d0016055424284d50202047ca2f86350c4a1d24317871104fa5584a30947b3132126424486d5069209b226ac18f090b00c40bb800b28be18cc29e87111fbe1212247c8f92da5121638887350de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d42c450958d7242528fccf4106cd47d663684e28e571bf4b2e872a9f533ea492351f3843602628a6d04b229940ae01a80392055478e8e291bd862a45ca8cbc2bb1e263c323fbc44f07e60fdc26f86b90fed45de227917d264a13828abc6c1089e62749744fa98d0e495a588c13922ed2a6e337829285232ab45618a9b05222c42145c28b234a45b41478f9e940f480c7d48a06894313944a884a09a77166c69d4a4789c645f43698a4698331bf43848c188ee3481c8ab91f3162a1dc28b3d167086929162708053148945f635c86bf09c530663828c18a2ef0c2c70551538d0e10c289cca8504212fbe5f78c4ca01f142428380849ffb108c5524ff79ffa3fdc179900ea2375dbc9a35113950a5e5a888c22d25f9307e5be8b2f06222d0a5cec5f50bf22e7245ec3eb00b512ce22884a4895f12bc259485ba2a6307a2d2c4230b4a217442d934311793b5698e86111da939eea688e7a991332242118cb495d719cc5754afd8bea1fbc9988afc94bf297ca1950fb8866423a877c6f10e6543868c5979f230d3a46125991924ea05e4caa4b1799062c5c6748bb318463a446e444c38dbe130a86fc3df29dd37aea7988cc8b83190c2e0494f8e1e253a6c9c64f0d39363e6c78deb1b25436633d988297c7343c1888be2a193661456c4dcf992a00445e54d338bf247d22f5c3bf0bd52ff66c08bfd1a65093e12791389b6f36dc6e750c1ae3a58d484ac6c7094d08161029830a123665464d4d2d829a58d267fc41f2bcd2fbe6968bef19fd422e15997f8a0cb32dc0088bce8bd719ec10385ea90cb2194c2044c585b61312182d86f060a1c9a830c5f51615417e40386791bb5413646688cb319e27b2820c5f92b29208e1e188229fb733ec34f498d8d8a26327dbc67705925c8a7d9d41f283a19345694a778bea29da753c6e51d4d2bd60aa917c957f1c3c1718abe907b19dc57a41d983b220f27c3c62b0c661a5a7b6c6c90e693d9635f86c70e69295e52b91a49acb10ac6c64a7f9aca29fc88a4f5f980e42ec0dc90409c1b021c7064f13857603247c64d63844603347894d5f8d7a1b3cd00800294c7357c2a58f648f87298c29f42498f8613cccb9410f821e09223e1c7c31ac53c0601a80331e01263635e86d10d9e26327aec223044a46f278dc23103d5315e5848f1a989f315c2788c4e9eb343bc82f4f1b993613cc65b4d5f9ebe357a4f2c9e5218244440d590609d973c6c765909103523eca765c1ab035e3d62608cc111ed939467288d4903563d72749ce932191340e76582471a053e16111966c982311bc6084f6d88de449a19fc33f22220cfc86081af1f09023e044808f1df53c6e7b690df036a413277bd0bd0d2a1a4cbbf4e83a402477417a90369ca306bc6a44db5a07a48246bfc2f523c935e612f879f11dd359653f90649a933edc87081a92129268e4d189d49a8f034c0668ef69347152c4d14d43827605047ed4d2f87c20fbc9074d1d9a3a0664cdb4d1da1c2068c7b84a7f94fe48dc82881a7208d33de3228cce98b718b49f34c11a25e164c8904c07835a06cc82d4b0989e213b46534af3a1923e340d79116950f1a4c9184a7f8332065484a49e5aa6245da19fc33f21be065c7d9433f8332068c7b6426da446067c85a4169a1f605a41318cd12baa327cb84816982d209b453685e084db05a42c5826d069e06340c7971d2d8a0752136c1690b1643ec13692512252051419f817d2e3a3cc485780d103921ef436189e506e6067c90e49e5a2523cc4068971d215e480c4f28af323c6097cbc591ae93cb3cc412b80a9010e51ec7e547918496655219fd129067e0dcc90e952d1d050cfe0c996c526b229fa136c16904da5c74536858b21f60cfcbc08ad119a60d6c885908b033e47b41b997df169d1db67db9095033a445219fc16904da05f41a0971d02d60cfa1a0c74d06e60b04a6d838504ee49dc9358ecb2edd0cfe062858b1ce509b60b48a6d0b1609b40c99359277a10249b894db2d8909b60b48a6d0b1643ec136833f15d20d6c6bb8db506820dcca968c0f06de4d721a0d0fb15d20d6c6a38db51aee1c1c6c5815f12322a1cac6433f82d209b40c9858b26e2536cb62816725de01e40978e7284db064c0b48a6d0b1602cc9ac93bd26e2536c126d4911ce505a687d8a9702d206342c5824d21b2442cb8e8195211509360b4818d0b160934b8e826c849b43ec2c58169049a30c41ab8b090f2109360c7818d2e364bec91f4169a1f609340b4858b0bc22c1c901978118620b74618815f06d20d044f2424d82d217842c590fb049a4ef4901925125161db460398f72072041c23a90af245a12dcb9c923a849b05a42f0815f0b1643ec1268c112406333cbc0833f186130462f0815f0f224962603c101329a478a3c8d78118620b741b4835713c9093678c802705a2194c12686bf0dee465c98b926b03de05f404195088edb35dc1ab8c5a82d343ec2c5816908662a5c904924d077718641ab8cd282d343ec2c5815f0eda301c5838a970f2205a432787dd18220dec8f64169a3fe5fd40b49203077635948f983d108e224ac8fc8d2f19ee0f0c6a14c07b2325fec1bd479199a23524aea8d47180e31423b6c15f0b1643ec2288d7f152e2c1c8ff910b028a1db437b94c5094a52dc1d9817d2e3a04748fc8a331e36422c4228e508edb516454b97f50f22) (ReplayFast.packedGroup 6 0x56e040815a80eb141c03a46278aca5482127c67b049d081633d8204872301141c846178cd2281230ac5451d4916f611689228b6f1c3c511432b8e060caa2d9c033163116c61e398d08b230db4790456d806a40a21e3c6170c290e8e09d8e5a84ff3ed45a7415b81063f82088c56d1da501d68be8e0080271c2c47940038d7a189c03a800302b6004c037806b07461464512811102ee1d7413f43a38006189c35e875d00261b2c001898d0c6d004e0ad83c72e26004c31786270d2d004e0018dc100062c3c088815b0b6216dc9de8a2503065b7c0098dc303e21e6c4d1427b81a635e20adc5b302b60144029827b1c86270215fc5bd14b509ee0ad83a304f509fe9c289b284f7056c027804d1c560674702415b8b6216dc13f815b1c6639120adc11102b6164413f8ef104f6000c512811b161e0f1c2d886270b6e1af43ae8013031e5b7c6e18a7503e229243cd96fd1bfe0674710415b84fe004cb6f815a84ff0f1cb908ef10c5e189c15f415b8b6e16c40f886bd0006189c3ae8b0702b6332a13dc0750b6216cc6a08639000616c42d9827b0a8a1a6c587827e8d3701d47c590628c73000c72e43c78d96000c4c68ece874701d42d885b3139a27042f789ba857f1a5c03a85b30b6200c466c899519c109fe66085ef197d09ee03a85b10b665b02088cee70007000c02980510b6222ec76040038c4e1af493e86d10d7a1b3c00186c5022205fcc468185031201d413d8db900ea1b143178777057e5af413f92db149109ee088818503125b7c13d42bf9d3a0e8c668427b8da21af436780030d8a04440bf988d002615542498e53160e352c7234111857e044413d42bf8c72189c088827d1aaa386a088c187022209ec15f43a39dda395c2ca8ee28223044415fc0030c5e1b3c31386bd057e1a6470d8d55252203a485099e111b50afe31786270d3a01d46de8eed1dae165c72b427babc237e2088c5b10b6e348c70d4003800604440c28383136d044600195e10006044475989b683fb008cbc34111800644f41be8ebb0d8a18bc3bc80131c3667acaac91f880ef03bc1fd8a70800704440c2811100ea18e431385b7031209f400196d1010607ac13d4003871e04440c4817f00ee294c76181fd0c72189c13e8003007216c4b5e83c7074637947278de91bc210cc33f82bf27be1f7c0a286c31c6e23bc6f8407780ee189c317869b0c7209f42d896bd1bca268c6f086270c5e1a6caf98d0116090e8e31c862704f2000c1d185b11c8104466fa81109aab16c42db81f082230e3c313862f0d323554b138ec900ea0f1c70d92bb252202cc058818133c20444b6b8e4d2cf639bc2318e229aab357c31786270d32236a6a5ce3103363ab246dc00307465abc77880750b6216cc6a588da934701d42d885b302b63abc0188cd891b701d42d885b31aa901de03a862f0c4e1a746808e9d19d101d603a807700d221fc83640779c7a189cc4c807500ee268c6e38177270a236c2318df3136727549e489b29be701d40298e551c7a01340018ec51c063b446f983931ffd236e71e938500ea013402788da9b8f38f48368075003a006c03780770d8a18bc3678a2503223aa4ce087e528823f3a4d1ce3d00ea01340278077030605e45129385277a268a2efc3590bbd26deaf096e091b7236c4d1ce391c5206a470146379b8e014c02789ab136e268c31b40758d8a1af403a8734949329247564e3d8d8a1af471e8735070601da71ec0771beb061c6fa8627030a16dc0c3863904fa16c40f896e09beb18e43138e869493000c2d88eeb1bea2bc4733415b800639842de8eae80ef1b1435e87351c7a41b436286bd02b608ccb5e8a4901de5a9c03b8c6d1d83000c1d185b10b6668347aa4a49a5ba01d472b862f0c4e1a5c7788ed71dce16745244075a0da1b1435e8e3d0c4e49f476092dd1d8e142cb5e80751bf13b1e7508ec6a5bb3b0489ed6bd1d6706246fcc27f1bf139ae077887e9bf3000c2d88eb31de237e45788e6a9d8338f4af08e1b9d66386c17c8e6a9c7b41b436286bd0e6a38f41fd86270c5e1a6431c96111d0d378612d825f1bc13a1e13e92bb04f538f636286bd0e6a5af4680862f0c4e1a742d88e3d19b1395600183dd07ca3b02724d5151ce509ee31c862704f6000c1d185b11d0d38f600193e31cd5388e72b8e1b1c4638f2720ce411c9268145694e4584fe000c2d88e549bd3000c2d88de91cc244f47574ddf80de01a421a41fd83fa39140698ddea5b75ddc2f052cf89b204c295dc5b71e3539360fe8e4d01b63912761cec3000539567208e471bbe2bc472a4d4199a257546a052b59fbe145a957c4e702d14a2e1f797949d0f68347438ad2a4af42b47e481b524350976795915f04ba4692928c45129ee12ca86fc40f21bd2bf690a859f2435109e36c8afc8617109c18591bca47f04e40a190689b2719d46c9523baa262f62918c49309cd114e22984a495e71d2c96d419995e6068c0cc8f74a3c749ac13b9277264607ba844cb2d164613c4593505987d64f7a824c0ed25a92c4658891e31c154116844904520924162749ce9321d1227e8c1889f213148762788c88a1ff669487f5171a40a48042cc91fca1af02048b8449189221be2822c19f03324112844d1092112065486b4ec387ba0f9c761511da23a33ca0aec50502b9483e2c297830b11481e94e92b0a3ff)) (q (ReplayFast.packedGroup 6 0x195496988510a46187435b84bf12d636b4183995b106113be3809675097f22a441b95b0872b225c619412580761c042a98a65161215442a18bd113564a8c459852d191e1c0422086f30caa4b4c6d6885110be20c429285a3106e0654287400584c600ec383874109de15bc0028ca71396271c4e686f524ce516c668875f15b2336c2b18ce926fa2334988894f187211147b740058e0e0014442875f324e5544c6d86d70a86327416d84451c71001600284f1024a2994933964715a100163838005024a158c9be88cd10d6130a092ca6528b6332a002c6610e0e1e2c4be86430bf234cccc096750ac622c44548881106e147c34583e501b60874216882b102a00141d48125072a0e4c25f456f97b62f3437a945b17a61d7c5ea856309e266045ec44ef84c600ec383856f17b613bc2db8bd1289655445ea8bd92cea54cc5a545b78076098c2b78bdb09de1b7423187070e8229942738f931dba0bac900456f88c6098c01d8acd0d961ab42b784630e824adc6a78a6519b60b6c27685ab0b6d1b2e13186cb19d2554466246cb84c61d9c01d80110736554453284e70b0e1b2a1cdcc37138a0e6c6614b4bb2765752566c03b08c6098c5668b0914c92b3601d86611f4526ae27685451c6526a60af8e1e915722ac58549a58db21bf4c63499f86de5efcaa947d9a2de4dec85e8eb68c2b5534887403b8076098c65b86152b0a4d9470046158076098c6578cbb0ad6185465a955131b6161c2738c5724a918566578cbb0ad600ec1318cb7325a23343ec8cb12896185465647d9997626ac61683690076098c65b8caf0ad664b44659285119a21ac46788810dfa26a44d285f90fb259d46c197e92c9e267c1f284f70446036cbe692d6935732ec01d8263196e32bc2b5992d119a26ac1cd8cad0c2a32c45e78cb70ad664b4466886b2fb9185641986f30caa516c30a8c9a933f39046c38e448d5f0db438498d8869715ac1b483570d5e247c45c88cb250500ee65c8bcf00762d2c65d834b06c230b49c584c58b0a4dba1a5cbcf007632e45a58cbb258232dc381832705b61b941a58c2d06ae247c3f9831903ea267c566864d31c50d2e65c8caf258232dc19386e527160944656834b0a8e32d448a88bf10d61314c378cb296972f3c6578e4706de1c24616938b1c9e0d3a01dcbcf197232bc5a5836b007632ec2b58e47290a1c24bef8c2d11962b343c48e51195a161c2a3953f24b224540af8cb529061e44a0196c5030e1d92728c9ab02de162c5454e4f82be54fc656403b979e2d2c1b58cb9007632d432281e1185a0dd4a818b4b179e4ea465982112a5500ee65c8e4f179e2d2c1b58caf007632dc19391f1237e56ec1ba9207221a30b4900859b12e1393e1ab835b185a2b341ba8e9080772d2c65c89ab16fe35cc658803b1859218e2a388629c8b39145664e4d8886157473d4e47979e41941318d9b197139169338c9a90db063c0c696c52a9a21b2721c7150de2113c36a4e418dfa56ac71ed53327e138e62b785b09c6f090438581fb336138ce42a878d107e5a8c2d1819526fd38c609390ad12fe4d64096912721d238be0cb8fc89c57330c2118c8a97530e0c5054ba18e0e4fe42b784452721220e3318882973b2e744ca8ba70bf22ea25cecba1173a2e7a714c1971fa10aae62d82aa9c4708b48ec4e218712001c1c7424d849a028a70dc1fb19cd381691191170342426253fc64919b11d7611091588c7329fc3ae863882230f0c0884e038496520c0c0990c9c0342446164a758ca629d26ffcc2f20ce33126fccca700222f32479c791030223ca6facbcd002230aa22dc5710aea341a22cc45b07e65dd4a1084589be71c0cad1404182c21b8c16e83570eb6010445c862131f537c647a87369bd315dcc6a4de58aea32626f0c66131a91fe638787f89b9f43245594dc7824e410a6e0d8cb111d208e38588229b7b373c6144db9820e5044a4394669b6702bc7394af386fa49e2001c00315e5027e001809e9a5b000c6964d95800643026bcc0031ded2a1e0018a869abf000c94a4d5d8006424a050c003014135560018e2e9a97000cb1a40978006025a6a0c0031ab923d600188f4878b000c1e24d23800636ca68ec0033155340600198b2982b000cbf14c0780065df25b9c0032bf12c660019746961f000cb19449580061252456c00311592c1600192ea94eb000c96f463f800618fa36ac0030da927962ba89be887315cc21c94328ff316b43fc89e8867f0cfc09689e494e363f4aba8cfc9007200ccb84a5383f62e4a524c36b30e5289682692b2944718b431a8696940b62041a949c1824e07ec83949b786de5a4a4d9cd6d1a2236546028b9118d60b8c3e249a3842e087489a498da6b2282a491c2db0f8923cebf982d10496446c1c745db97b2004461b43058db21fbc45f886b0e7e197c2fa83050bb5236e330997d11e121862bb8f268fef5a04c7e429b8bda3052070d3810006038414d47df8ece2dca3e1d10f26924ce231cca7f0c723d7c91b90468f372fb41938d2a8ebb069c7af46d18da21d740d981a703763d8a3aec6d11a3a43140d78f888da31b443ae8f1121751d760cd81a51ecd1b4668e911483330d740cc46cf87da454a365c56328851b160af8e508d7b1f0c9ba459185b6164234ec3fb0fed1a6e190914c8c73066c6034637814e3c4a317c2e310c1) (q (ReplayFast.packedGroup 6 0x2cb412082b3111e1f4ca9a8bea83fb2f640fe823b164642240058701240247741798d32847717e458f856924ba160459292a326ca2c820fec5f905661994345888f0fa60acc12095351795000e1ba8bb706fa0ddc1ba838106ba000c13181fd04760cac3a382b327025854225829514ce11345488abd2ebe2ad2226c44d16762c1c64f8c430472421463285812b2236e4204444d86b6505c8fe910d0b2e482447d81da88972cfc5609373188d0cae001826306ea0ddc0fe823b18fe2d0c639874727025854baf8c4a847707f4001855906fa0dd416582cf04760c16807873a84771c4411d829580161cea11dc26318fe31c462f873f0e1e1cd421586ef18aa31dc31384410a4220e20fec2d10ab2000c5bf943706ea0e041bb837d03fa30d496387110aa60b4c16a823b0e7508fe9ac86548477098c8079515047608fc1ad8b4318f6318c0fd81e5024e41aa11fc2db0e1a16b45488ac515722adc4f4873f0882641c3f9423ba81608ec0f28a9113822ae211dcb3d18ba049c83941fd85a60b5433a983112561cecb5c83f5201e48ba001c37d06ee0dd41c081fd052a08ec61a98590e2e53749c081f52d72075c012802900063f3c88784d92ea9000e01494dd0e2e19d49c082d102661d3c2c2823f060a1f0c00185310d2a423c5408af52ea90c16583832721fd08fe5a08ac318c2312411c867101720b6c6ec423b852a0b441be837706ea0e0411d83050ba64b1c1be837706ea1874599423b8b5a0a5416881fd0e7e0ddc1ba83810e920acc1ae98e52cbe4e0428f855700ae121c36c8623120e2a4459a8b390c9a0ffc2a389bf0ea64c1446088bf11721ad4226844b30d23bcc4359369047e08ec19598fd0f02057c3d4910f0232553426c8f0720662a1c0c546238ba64b1c1be861d83f60c9c8b9448796822b0c624848718d1147e59d8abd18863194243c2390c9a188a182cb41158631840fd866b0472147c3eb8ef305b627a214ac1fd06fa0ddc1ba8381090e30d418282b3052a4e04739954d0c3a15a46da461f9afe40f214acc7119a20a5459d461d966a312462382958c8a0a52182c375090e30d4963838106ee0df43ba861f0e8e01fc18298a727020f4c47d84d9282218721e9c7c30a6a5ad45c980270bae0c3c1e990a2860b0dd40fe838106ee0df424392c70c3e1d1c03f8c3502624e04b0a83048c3f0e041ba837706fa15640fe835d090e4b1c3ba84330c3e4e0434846b783f64332348cc35060a23ec09893590266020401583d10c3b187498f43059726431c46f81fb16822cec59f8b370b3a0c1230fcc350e92629c9c0861f172607ec5a08b3b167e2cd459c86d9287d187e9c08c35056623ec26c931f0c3a028432b8619109a493c39291d68c3b509c53e85d703f647443928b40890f0e041ba837706fa53749c094ad30b25ae4014909f090e0fccb0a44878c32237a14ac865327107f61ba81fd0e2e30d438c86fb0d720df41bb838106ba0a54168875f158a320c5a18c63047207ec33581270a3e1f5c77995a2852b0dd40fe8717186a4b1c3b9837d06ee0e041ae8487052a4adc30e8995106e31da30ec93f1c423aaa14ac2b319062d0c63f8a530bea02dc14a448783fa1c6435c837706ea04c403f9597187507f62ac837706ea0e04159835d0c3a187c0fe94dd186a121c95b8c83168631fc62580b9307d121e1ba81fd29ba30d43bb86330c4a0d741c083770ab2187430f82b30d6e121c93e927f0a861afc3c594110262150436584eb109a1a44532484d968231e46748c49017265ba348c70d109a1a4459a9499188d1a4638685ad0d2215a463382db14bd21366298c551af630fa365c4590d951e2e0a795010d97304453246b7986a2d0c6258db72ab907f61c0837506ee0df42ac861d0c3e55343a487750d6e1b2c2a881fd0cb202840c58d5f04de1e2ca8086191ff520de2fa85ed18f11e2e9f4812a83fb553403f941103fa04aa365c88715011ade1ba8c3a8c3f553416882d50c3e30ea356d3590319195609981fd83fa062a30fc6750e92194404b95510142062a30ec37518720e041bb837d270216de19396b48adf0ddc9c0455986ee0dd41c0804f009a0144c2f8559186a242c529893a8ab30df41bb838106ba15642b785b704c60d5c4b445b7b0be15bc4ad804d009e25942db8969256e255c2f785348b6f25944ad804d009e0d64470911f12be17d429a456fb0be16dc1ab806900da187c2b78933125e0c4430e89168c3f01a40368a6f14e60c4450b861d8dea1d7cacb82d68adf0904171870d03f619ac28f87d70faa3bcc942831f27560144026856e8b6f0b8cc2f8051009a098c1ab8a7312661c340fd866b0482147c3eb87d51de64a1418f93ab0adf187c0d48f768ab3013c1c0804d03b5154e7c0948f146514b646b8d4a8a4b14941ad83571575149663583551601147e1c4838f06ba4ffa25cd487310112c625c84b12159143e71286ef0b9e236499d988089df2c3c09944bf993e575475e43c78e2a348a1cacc510a923192183c3c71449049601d81250aa629942a88c9d0ab2329c3808b090a864adc65096751c6622ca092c03b0aa62994584867f0aa20494662907b109a3252092c55314ca154401d81250ac2156464541258076154c5328b090aa2150c002812506220c1c6649585185d0c1e188870108821d0c27783950de6) (ReplayFast.packedGroup 6 0x2b9a050c0a106aa2bfa234c459070208fc00b801906fa000c9b28a6502424ddc2ab832b03fa0b8c159835d0866423c746854307a60c9c66243d384820584ac0880710124c0442a953508d1048638c87750cf219d40904019802e4d9411f8459002e000c1958241256e07f41bb837505660d74a7d900710fe0f4c0af8f19111a201c404930110aa54d473182d7110e07bc2a1818100324ddc2ab846917c633d2234d575190d0f4e1c083d32a9a1f0a1e9c23f08b2005ca7d838100061c6443f8a65256e0df40c5928707a623ec3e143d3a6f23a540b08e2b1ff50cae1bb8003002e07f49b28b4906222d5a090c32b1821005e1bb823f002e07f4001837d06ea0e041ae8cc702c211a45d981212d723c6419390d48243005c1ae838106ee0df400181fd047e11642348bb3198e2dac2ba9381097a2eac09087750cea39cc98c8baf2dee508a090c377002e0d741c0837506fa000c0fe823f08b211a466381611766307c25e8bab1732113c9c0871926ee0f4c24380ef0a3e0b4454e87e1100a3bcc6f9832706aa048487f451faa024b545d784e50bea504487943d397562ecc60f93810a0223ec1e9448786fa0e0424344bd8cf2551a243c3271d1911a61598cc704820b8cac08807260254d464b4459847e161422c445b86361c8c25e445987020dd41bb837d000607f400b823f08b2537453293651b162e6468d88b71b5511662c294dd27020b8c23489b308b2392422d931888d34d942738c1108660c4e1899378847f005c0fe800306ee0e0411f85570ee6160423484872926139caa8855121f5121e1bb800303fa005c11f85570ee616042348375090e139c5fe82491c61121e00181fd002e08fc2c0838106ba153c28f824105c60acc24387c302be4eac403880526023bcca9a8d071a5616de0938df28a3f0e041bb81fd002e153c2b7837d1766121c2db446985c62994a498b991a3635dc1208671017237643e28a0303ea36ac0af89b52e591066a8a96f72b2108fe2b7823f002e0e04219846931d656442a8854f1f36106460844699ce654542438c110aa2153c7cd423f86ee0b541c0823f049911665d98d2b1b921f146c0423fb1ca0b441c0954d047d0a6ec5e84590b02482200bc469002e000c0fe82e306fa0ddc1c082b306ba0a6c2a1835711e222e49548d21067a186c8a38f1e85370d5cc75851f0f86057c710829a8a3f63ac0998131004601e405e845888d3005c1c08469090e0e0400181fd002e11a41ab835d0a86553409082e30dca55fc3f98df319d20b44c72823e890f5534c7586ac88d3000c1bb838127020d5c0ed401780060d5c0fe80030ab20ddc1ba83812702005a050cb8f08d6343a00bc74906ba44347d798bd03b6065c904954d2a2e436c3ba93a1020e028446298f70c82005a22cd10d2ffa0a6e86d935903b50a462af854705c6090493286a70477157c2a3816124e64eac45c88090ea62154308938e83fb000c1bb835d03fa08ec148829b08b20b4423485470abe4a045514469964a2aa432698f488b32f6422c82fd1649116617e8b2d0db250fc58f429b847607f40018377056611641688bff164e2aac1ac829a88b307f4001837706ba2f6432297d1164d1136587930a852308ec0fe800306ee0a441598bff164e0d5c14dc9e117c90a46388823b06fa0a4414a8bd90b0a4de2148c23b03fa000c2ac837d06ee0e04533938105362f64322873b052214242838a37089a0d645548aa5154e157c4df444d9f5e4434225c19721b50a6e16a82d306090a461bb938106fa07f40018559070219fc39d85090a0e5bdc51b961503b6237c1ac8ffc84770df41c0823b05225ee4a2f8bd905461cec00595911b7239ca148c23b03fa000c1bb82910896639414d8bd888974e045fc8be521ea354a195d50108b10a461bb9381047607f4001837d06ea0e041ae82910656564420cd6f71ce50cae15784e710fe153c79c4291a9ba0acc83e8c110a865d0c5ec82d105ba1b941ab85df31d20a4211dc1fd00060df41bb858104762f64005873b06ae0bf4844920085370bf4593423b86ee4e043b981fd0e9e000c2ac837d06ea0acc1ae82d104762dfc2a99145286e0a6c1958a8f08d22a9a195c23d06b2594c4f388070a961f3c7f48bf085372aac87a8c09160e3e4211dc2d106ee4e040fe800304762aac87a83591f5d08ee1bb800303fa4e0416883810b0208ec5f58be1154a13c414d423b85a20ddc9c0858103fa000c1c0823b151e422414dc359240254540ed423b800607f416882b306ba0904a9a87d5250a1e243548aa283fb07f411d955117b908ee1bb800303fa0d7411d875f324e1ae437a854317a24de42ab832b10ae4e8414d8b1c86570584aba8bcc853709040b094508477000c1bb8b2f03fa0b445578c0505660d544f08bec83fb000c1be837705660d745ec81fd04c62cbc12086650e222fb405c95350fb61e3c4138899181e216c2b484190c221a3439a89910dde0a6c60d41fd83fa303c9b28a6483fb2f64001837d06ee0acc1ae81fd0c261834308864304762cbc5f6885b0ad202e4a9a95bf083108ee95b8bd483fb0acc0fe8bd904764adc5f38b290ce202e4211929684772f645978bed10b609043329535265a1a3a0fecbd9056607f45978c23048219942fc868b111e1f4ccc641fd97b207f45968665056608ec8dd868e8477)))) (q (q (ReplayFast.packedGroup 6 0x21e404687a11fc646d2194d44506ee5db42c4408d8136434c04590fd027a060c78e8089011904f6805808b21fa10b404d907f21a606ac20491a48137022c87e842d20fe026c8d981b70279026e04590fd013604f6bb18f9e8137022c87e813d011643f4216907f036a4b348cd81390136118c27c81190f5a05e43d1974b1e39026e04590fd234610b483f81772016026cbc98f9f036a4b3417a919a8137022c87e81cb065246b42ac81770ade4b441fc8553095a07340bc8f1d085a41fc8058135013646a48d583df2ec63e7c78781b507224b341099199203515be19491ad011643f40e681cb02f23c74216907f02ee402c09a84f9013646a408c87ad0f46205c2b791ab10f20f7cba5962101f63e7c8d38213009a5c922b7c08b21fa0ca4b8991ac8653022c87e81791e3a10b483f8177201604d42ac91b109f2026c8d483e1096e11cc96c95eb023216643d487ad23561ec4bc996011f3e06d46eb92cd0652466a27cc08b09f243f204dc08b21fa156427c809a8ab3022c4ee409b811643f404d91b1011643f4bb18f9f02ee402c2ac8473235a13242a94559811643f4216907f026a042a2a9c08b21fa118c84d92d08a3f0094b9a44f9885a41fc07e80f5027a434a25ec4df0dee2542243c7150e6e49b43fa442d885a55348058409838621cc204919a885b1064869814b0256008c8d281cd085911be11887ff0dde0cd2216c1af017e3e7a20cc14b28210ba613b926b24ee340a04cc227013104f60bb900a821757c4ba5409b82f23c72046c8790155022e0e1810b23924574243907f034246ccbc991ab08de026c20c80470f4e04f47448e8505d246c48b593cd097a072427c8f1d0f7a1f04361881d2af202ac21684310c8e0234045986b0cc6603a174c1c30216472417481811e390ba6085907f038647248ae81a1236605fc80580f50f4e468c29882e9090e5e4c8d5846f013610640cf8195008e04f47448e85236a1a7c27c93cd0f2e60343d0846305f24504118851f1e325c0c3ff451f8a8607dc3408683254e02ac444825706b6214c46781f32aea366495b83751b3d13e6110821b228242ac8b644bd8216070caf4915c85d3070c08591c9090e0ba48cd81c3021647248ae979322d646c40bf84092015121e01a8033201605f478e42e9821641fc0d091b3038645748e4809b083204f4bc991ab08de011c3d393cd05d2406a237c3eb07be0f948d691a9234e1324a5b410b821646cc0d2819b1f3e434c0e1846b820e521c710410b8216070c234d487071d11661fb978488130bd48d1410b820e434c0cb8f9f01fe402c085810901e6008c0158409235a3a2c05f807d00f2038c8d5859f07d604c425684db25b2118cc4a83b91c4a2992204c8fb0811106606380be8813053c8d9819b2822434a09ec137027a41fcaa6900a87a7025c32797a486573ef47e283e52c410c16b7b846e8597167c8ed429b8b2e16548e942958386237c2cf98ac847f0b9c0b39482847708e415c8dda83fb05bc7a541d388e613e20aed2c903a64bf4c4141218cf64bca050d0a723aa0c3c8c44019823a057200bcf99061e3d82001c1fd000615641be837707020d7400b87110032299c3788f81291e154c0988d611d2e28dc0058263056602842c2876508120d5409040a1856602843e1815f02420d6414d412195c208ec54c40a1856634a45d7823b02be1f0a00cc0a1002e00642b7826303fa000c2ac837d06ee0e04159835d02425374bdc945f0cba1cec20c8765081208fc5d7835500162a742838509146d08fe11d888d1a4e201c0fd931a8243005c00c837d0242106439d4121802e0df439d80190b02028400b826303fa000c3a2855906ee0acc1ae800b0242057c11f888d0476201467e8d1b1a0e20ec313423f970e2df45cc8baf0e1e189c2208b7f107214845d1423b84826154446412187021f0a050c381003215bc00183570535006600b8263000607f4171855906fa0ddc1ba82b306ba0064050812104825604403880926022154a9a8d1b02c2327c2d498890e1a155ca6e8d168243000c1ae837506ee0df42ac81fd002e00641318b99000602840b0835d06ea0ddc1be855903fa005c00c82e3193e2d841ab8de281430d741ba837706fa156400181fd002e00645c4800306ba0dd41bb837d0ab207f400b801904c6362c1ae8559000607f400b837506ee0df400c81fd00060acc1ae823f1a15006613180190142048414a823b05fa298a14ac2630e221d146cb8d3f052a35b4005870f2bae189c39b88390dde14846c8429584c60acc688846b0e76141c2848a370a4908ee00c80a1024208ec17e8d3c84771b8c11d829505c61d146b5844113ee1fe42d58d8e84770b8c37185df04820acc11d8d0d047f0d5c235423b8566659c39d88c10a0e14249808a372a6a2b7a090c26305c62e4448c8b71171a1b8ccb385df117e2a5441d82cf0596189c1828b808143098c15981610abe048448c80a104762df45388a9d10a20b3c165883b2a3a0c145c3423b8abe058417192bc8243157c0b082e304825604403880926022154a9a812124ca1a9c11d8a708243151c2a28cfc814308f4940926508862df200cc2d505a65ee41828584802f000c0fe82e306ee0e04159835d047e116400b92b7065600649b28a6502424ddc2ab846905a2649c2a183d301420c441938d391372) (q (ReplayFast.packedGroup 6 0x1448c1804f213209ac33f8043003e01b41469025006a04d421790df1052085c10a86c30116457cba581eb04de3caa146c021242a014c90883df009a0174027909904d619fc067842f10521b0c0d4974b21ca05f47954259809a0174029804f04b109ae0108053009a013c02e81ed036a0966ca390a283db48542079210804300842ab8053009a1042037c04d00ba014c0289187081e462a010c02100de2804026805d00a202e40358937070219dc155406f80061a7a035c04d00a6446402e804f11be067420790a280430ed40f6899b31b64adc45d806f00420ee400e806b023e013402e805300a2010c0278259019e103c78390a3230e489c8b0813501ea0f9410a879908ea146491c425984d6008403783b9117648a412c916284d7013402e806b00a601b4037867311ce0cd428a868d051a491a12cc053246a013402e8051249e1c8c15f41ed809a01741ae8051009e266c9b188cf119619ac35486ad03da096420790a923160c3c4b4425980a60144027826b12d107b63c493dd06ba07b412c428d80a6014402792352152462c25b894884b319b43a0805300a2013c785969d137a296c2d586491c2a0964854918b061e256a12cc04d00ba014c0288043009e033c207840b2146461c135927102720a344fc41ed8db24e643a0804d00ba014c028870d0d961c8c91a840b04b207b47d94259809a017441e80b9124907b60298051003e01b48a281ed15a661a412c8d668e47103c2eb918a8d971b2cab5470d8bde2294365c40f249d1ab61da89cc8d53013402e805333221a32335c04d00ba193c335937b017224ca335c64f076a013402e866b26f602e4497466b86ba4d8c4658789309219ac02686a781720172335c6d90c9e1d9c9bd88dd0cd6557a346d1d7081e47421dac053009a0ed4208c41113350ed61da968713a90ed6029892b06ba1a3446587890ece19ac3b394e90b160084037893d076a50bc4dd4691888a00ea346d38726c627c2345c051009a645a341c01d00364fda340d92d0dfa38f2335c5430fc912e62c087190e96140c37888ad05322c3c25c45af8cc616ba32ac55b286112f65769505097a128a31bc4570e961c547124623831e5ac40c9461db17a48222efc6fd2ce2127a2d4d08b15190de61bc8c4e8adf38cc4614559ac7e154ea4584c289f305a40bb91c689431a4c9354485a4c21cca226c4e122fa113cc5094aa887b050c06b8a1e8877153cb958177094510b688390d503364792212d09703523ee2204cafd222d0cae88b92f521c90c1e22784a085773f5467442818dd6110c38482db060d086e22684d12a29073e281800a827b155c51785e081374d9425f40698d7228c202ecfaf00ba3e3404d817900d23e9402780ad86fe3bfa04dc05d1f1a014c7df80511f32013c7b0801f00da015c77d8033027a05dc7ba808f01fa026c7de83dd07263a8423183a9102220543c087a1039e02b4afd8f948137013c7b0805d1f1a04f40bb8f751df601a47d280531f7e01447cc80571d42026c24b8fc902760e0c045825f0b6504f677d805d1f1a01a47d28f43043604f406983830115086e17c8f9511763ef40278f61026a03d402e8f8d00a63efc00f806d00de16e417c8f9503d604a423184751f92427414041299fe2046202ec0531f7e007c03681291f2a07ac45d82570b720cac77d82bb08123d0c09e8fbd072601740298fbf1f7a0f7412b804f1ec204dc02b92a6827b01447cc8fd3043604f2204c033117616e4036801f03d6095c0278f61026e014c7df80511f32015c750846308123ef424d84971fa63f347e4821b096e34ea204c0531f7e3a8404d84630066015c1c983ad102601743c943a382fe3f32195c1291f2a01b400f81eb00a23e640278f6104de022c10b80d707460cac7a143a3809e3d840e180531f7e04f47de83dd01f6443c23b81811f9904f60298fbf009e3d84010806f076a3f4c2319132825304a409e432b82fa0caa09ec13d1f7a01447cc8215006e013c7b0813700a63efc02b82bb05f23d0c750849b08c6026c24b8fcd1f9212dc2cd805a827b01447cc8215009e3d8409b80531f7e015c1ee81291df60aec13092a682530be47a1804f0386121204dc3dd07c23ef424b8fc880d30c8400f806d143a3e540f5806904de3ebc17a8f4303060e3a034c069027a3d0a034cefb0066014402780171f3208640298fbf1ec23a840348493030a05fc7e4863707463dd2034cefb0136014402780171ec204e40348f8d02ee3ebc7ba80fd02521ecc36188ef0356022c1c08fba80d301b400f8a1d1f2a07ac02783210386282c1c782d1000601a4037843d0fc90cae0ca8f748137013c7b080531f7e01ac03784ad096e3f2404d8511027a3d0c24b8a2d00d612b40278f6100a63efc25b8fc92e3201bc03488bb285e10ea09ec2f51f5d026e0278f6100a63efc25b8fc9095a014400b8f99043204e4035806f01361ff409e85150e3a0cba09ec09b0f5a013c7b08463027a57dc7a1413d88c63f140278f6100a63efc25b8fc900a23e6410c813900ae125c7de832b102600044718efb03063e3204dc0531f7e3f141ef8051009e005c46a8f611f32086409c805724c6254c2128942811b08641878e0a8117022c87e842d20fe011c04d90d3239a06ac0d680df234a46cc1bf905d233604e409e8183030a3c7401983292356) (ReplayFast.packedGroup 6 0x1b64256800b06ee19fc2118c570866484cc9b86b718560d845e64205840a329c36f86fd0b522d241e6820718560dcc128938b24f232745e682d90d9215dc193836f1116258446685f51de6328cbe08318840f37e4102c2631952081464f86b7069630aa102c2631952081465187050dca327c65483cd0d6a251a102c26319520f345e6820519421b843b042058b522d2433d87130bca081cc419739040a1bbcb9d982c8b530f342d48ca90c8a1dac61586e506e22f3435b99448b5316a41e68263194e17e495b8ca08b530f345e6898926aa329c46582630f1232a448a975b0d790f3623c8263194e32941e68ca30cce32ac246867518562f34193984f169216a44d383551595199e5e6847904c6329c6528651079a328c008836f05b60c9c61592b70fb232844c08b4888f311e46548667079a328c6528bcd0d960dcc5a481fb0e1a2b2c32982d12fe21e4464388fd2bd26592386cca5179a35cc65583cd1946571464346cb993e32946b98cab179a521446587891d224a245654667993e32a46158667193a15549de8a8902c232ac87686cb26b22f34ca78c9a8ccf30ac23c8c9f19520f34651866719360d2c65592c1179a2d244918c868ccf329423c8ca91f0632ac1e68ca30cce1c146894479993e32a465384790d9632ac6fa8c9f079a328c6548ca708f21b2c655856b270e232c3c488cd1de60f346518ca525122b2c3c88bcd2bd245bc2c88b488d97329433a9783314e51245e6835d06ea32745a48291185511e664f8ca7194a326c2738c5708f232ac5e686af824e25fc8569127026604c4b3e9359004601e49d890e9017a38ba23cc565079a328c9c388cd10d6130c5e643cd994a327c23c8ca7079a32ac37e86af0d962d246ea8c868d971b2c2b58479194e1b7c32086510ca632a4565835b2fc22f32365c479194e1f646fa46bd98561ade2a182cb27790f36357871b0ce626744d08c9f32ee65a41e68c2b314e2d246438ca1037e3272357c6b70d5e32ac38b8c9b08f2329c5e682db204e65dccb4835d18562d240938df30fe64a14ac4958119521aee5818c9c8d6f2b2c3578cab0e2e11e46538bcd204e65dc1ae8003185636c45048ca08d5f00146548c9b190e19cc99a88cb0f124a24b4a8aca88f31abc655940f06ba2bac654892b2e7250bc65086b7185619244d0963f2fa211e45a497fb15951ade3578d7319551abe35b8c2b15d632a44958673179a5ce4a178ca10c921b84b4a8acb06b61abc5a482c91fb645ba35bcaeb195219ccb4a8acb12565ce4a178ca10dc21d545e646b58ace321a356d58b0d6a0da4a9c46a98dbe1bf4cdc46a7876200ba19ec2e3067913e658297c48037006c27c468d803634120fec01b03f901de00d80768d17006c95744538036114a342c01b201d1a0e00d8a468cfb006c35e4169803605a2335c01b0d0919a600d90d08c77006c840451580362fda22fc01b121d104600d8a0c8817006c5bf43b980362a2a1dac01b08bd0d4600d97048597006c536416d803605b215fc01b14b10ac600d8a548557006c521429b80362902146c01b147909d600d8a3684d7006c35d4259803618ea10ac01b109107b600d8a328177006c1a8408d80364b9a017c01b005d021600d808480df006c476406d85360b2c8ea406b836a414202ec1a11efd014e83b9187096e4632028cf6b0b41013e371854b1b8901369528768804315acbef401f80065e0a00ec1390119006e6ef801f138a006c026804f0fca007473999fd221d007600d801d0fca013402e8051009e05ec0c281871dfe439c1bf838120363b7c045904b0042013402e80cf00a227ac4898429051202ec78b40218172108c490401d8fca013402e8053009e00740bd8eff21ce0dfc13a802100de0964187868c80432f244f5401d809a013c7398a0b221e0dcc341401b803e0144026985f004201ac00d945713e207b4489894300ba07ec0db9192803701b4010985f00a2007400d804d13e201740f681a91286049c4f194491f9e1adc48941ed9286617c4f88051009e426483b837703f6244a035c01f0042014c026805d00de01ac12c81ed01720dfc1bb93cb0d1901b61ba8215004209ac0368921266e244a036c26b06ea0084c2f804d00da29344f880b908463ec2036c37500da0084028952a84d70dd410a806d0042617c0288a6b2a5624b2036c37512be008410a8905009a250c05c82751f610086010804d06d61a9c4a1402186ba008410a806d125e24b4489826b1236264c49e891d122e2484375943f04c624ca135c35d00420854036892f0e2224b4489985f1252013402784ad001609ac43d891d02de3bfa135c5ed0e661bbc492406d86ba008410a892d1226617c49485f500da248210ac2b114563402010c021042a09ac1b0890484d700841b2821592160dac49d406d8846493a010c35d30be014c515995f0d721c64388927d004229ec53989ff146a08545414021b0be0d74caf8711056219f43a48a2b0c7e091c38c8053009a014415382b3004201b44c58c35131e25ec10ac5f5285501b61ae804d00a20a9ccaf87110566617c036836112c901b610a83570cd201b210ac95b00de0c5412c406d94ee0d844af402193ea27c44fd897511d6197c1ac8a76803f0084135801f0d16250c1b5891280873bfc0bd8e76803f008490a805324220f7c026805d019e))) (q (ReplayFast.packedGroup 6 0x6dc82341658de223d453341638e2610aa0a4cf091df60674786411786ca0ffc2ba81610f6e1ac435286ab0d66405a08ac74307fe220a020c205022e04540a480410b76052437482cd19e6511c17781498a920522020c041187a045c08a8163074e20c20b1c6e9059a33cc32481630b860e9c4334163859a33cc32484430dd2120423d85ab05f20bc43ad88bf13da1bec38f8cf106060b3467986490eb622e49b488bf047e13ac22185ab0e86606c291815f0aae12bca418cbb3102521c3414149859a33ca020c1170a3632ac1668cf30c92623c0204117822a1ba42dc85ab0e8610040a4844313b6275c56e8c3d0c96079416e8355047a0c141328fe92fee099c112816505c202ac08b87a1060225dc3e387ed0fce058c9ee92a90f3a170cb2983a50f06074418b8287040109961aa82dd03ca192c22186e90f9a1f3c40c87eb144e23042e1830105f611dc390949504ca33c20b2c23d06aa0b740f2864b08861ba43cb87a102ca0fa413387cd0f961fac51392a905f6594c390830d09a908062ea820087d30b840554165847a0d5416e81e50c961ba44bb8d5702ca02aa182c4430bfe0fbc1f485f10bf633c41828ce719da15245758cf285c30d54044840305c110066558add091a33cc2a4949511720e9e9b482efb0ee326208accab022a190c37482ef10ce22e4aca8add059a630c67942ef85de0c0e1ff8c9885df4da465582ef187a61b464c42ef8a36014467993691bca49ba16fc5490081078e2b8852a822b081467681151b76078c678426584c633ca0f1c26319aa151422186e90e8633cc3248e0700822b7461e865305a21f649fd8b5b17be347c67341159bca33542a289d713b6110c374811519e61924982990b27b216fc9ca84ab117e078c1d3885d1066168423f80d9022e53ba08ac54513ae276c22186e9059a2b7432581e52b2a0c14433886f10e20e9c1d293690f1a20d43e898910a4611fc3108403022e04542d185a101b210bca77882b10521e0c36182df03a25ccc10b826485c3110c11e82dd12ee0d0c403880927ba215493d84770a510a0627795152a9a2bb20ffc45505ce1b52028d365040a098cced8051091a561495b81ff050236ec1708a3b33010b867ea8c00850336ec36e86fd0cc21d04221830283ff4adc24680510cc24d943a082632b0a670c6a782ef0ed2233c46688cb27ba4c04440883326860a0422185451dba3564aba85231cf20b6417082df02be100420194db268e67144b18b2d1826092c3c28aad0f92361c44a896d0bfa07fa177c263091a01449b287091806123413192b70aba151422186611a9e39e45ed40518d7a026c21c84f305de01442468fd517a110e635e809b05de0144140c26319890146c938543091a15dc028848d04c60a045ed405188861d7c36b86fd09e63e4ca68843900a2393441888a901b2050c105847b27e20f94113899885df026c35e848d0e82098c67486bb0dfa1b742798cc308863b747c9854529a220c4177847e8d7b4d9410242818aee0a0235dc5770ad6362235ac25502d6144a252c4230e0a159cb1d4133ae3a545409981310d9a1294251802b0102541a340c5470ea119662b499368b53120c2c244bf888216b43858e98860b1b9ca26847a85db55340c542cd800a56141668887000a196494c86c12b2d0b364438005256e0b34a7a92752bea5dbc0bd91c0859b00149338887059a12fc125959706e6369c2c4867f0d824d1c2198a3b300205ec89783050ef9001600282ed0d0200141768c3d05da0014ccb85a88b83198c2e0468184c633c2176c88724ce081493388a1059a0bb42a88a65073630bc9518c2887370c445e8831125462f2a176c55124ce228453282cd198a04944e389cb1872512495b8b57192a06fc66d400584c60bb461c82ed000a33149338a6506d2058470f8204800b196493382cd05da154471d86bf0dda1bcc25f867f19b6190c3308741187200142b583690ede3c9446788cb115e220494280310d1e0acc1cd932132f651421cdc237048209e45ab92f130050bb6176839b1c761bcc61980111c761bcc5ea439b8b520b342fc9267097e15ac34042ed8b520e6c1669267097e36ec35a82ed059a32fca4f85431d46322a35ad2670ad612fa1cdc4430dba1bf416686610e82499c25f8dbb0607392c76e8545119a1acca7942cda4ce0b3425f406d80da440c880859322090b3618186590d6a1d9c1689597324e0b343608e0307351ad618186b50d6f19d4b4a46b58cb20b34246839b8fba0dea181c30324ce1aec1318ce906060e6cac28b030cce319a1cdc26319d20c0c676998907350c0e1318ce90b520c0cccf466786222f62181c5a90a8a110c131848d19d21bf47c9855d17b21b742d882d9060626a4a4145a9a4ce0812103cb05023d08161e6867f040e2d2464380b9040a32a464f843308463f14b62938129ce4a848d582b9159508161038b49040a32ac2d4803b190e0f3435a837518562f3464f86b506ba19fc211856908660a44333924c8d6b1d3c33f98b1193e10cc9de85550846492a333c581193916a61e68c9f095a081c5a48c870cfe02e421184330af73f14adc812d28f6450a103c57b040e326a2bdc205289232aa103c20519564b046538377079a081c2468c2b2752328c5e685f506c24892103cc870af6327c1e68c87040a32ac9608ca71952) (q (ReplayFast.packedGroup 6 0x47c4bc9800723fa022c00082252415024ebc98092827f52dc8fb40fd80aa076a079c055211a4434079809281f3480402a908d095a12dc07e40f381e6480402a908d221a011c080817f240a166c0be8f290066067c0ed91f12f26001c8fe808b07d610f4be291be81e7029c31180cd80aa4234886817d0125029e8868055211a05fc049c19521b50206902920123ee52ac2388c9e80c30c04886405580c2443402a9209317a066c23590da80c3553404092012042050404991fd07d60154904859300c212b427e88430d86029c86d81792ec63ca4ba58fae814f48048108141095a47f41f592090b2613f442186c302be03dc05392d9030e118cc5d99db1e52121c38a80d507065b4c47c965b077a17142e4409381f203cc06690db00c212b4040920100aa48240c2902101ee53fc015824523ee62ec04983e72bd646fc1938081240203e40c290210282061c7808f2900c212b48df821f05ee456409f8a7907b60fdc90598bb00b104fe8df9201045208bc8bd808b241663a402480d307de50e207cc0cd00c2020402a954d014d03ceaa6805501da018434e8434814f408486d92012412029c90240cd80c202049008055241205dc810817b240a163423982f1193d029e0af92ed0a3a044c23982f11939026610b917a8103052c75a8061099e134426391fb0096106486d808107f629e410994ff005600a4079810901fe029c81091f720560f7407c91bf027e035c1c0808b01320bdc08c915908c611dc1148519240a45ec712818703e23ca412b85b28133022c1ee804b0f5a498c04c80cd3281035e06b838681f3106486d80552412024e1bf809281af08cc1359406810301549048061099e47ec8fe840d07be106402584c709a212b40a58eb5261655340158109204200d404083810116036c05391f7082a207c1bf91bf045604fc03240a787f21254c1a8e250a3102060409208812706cc8f84081a3e206cc86d4061829604bc6e890db00aa4824011972703623eba02ac8fb00a9017e06a856d0f3247dc231909a80ab3ad406b80551e52032406a80d31f5e016e8fe82672345015606b805b00aa47ea02dc05b029657a4ba98faf0056033c053405580aa47dc02d8061237e02040c3818321b640849009205028e5c0202ac05b00c246fc04080d7030e060c86d902101ee4804902847300aa468cae687af1096031c75a805f22e25e34905405f950e3ae202ad02100aa017c6b18faf01265c9a06bd20100b603e4794818300b6061c902902108e6020486d902101ee01848df814701ae47ec02583e104561e6206bc08121b603dc03091bf028e57a406b8057043e1e6207cc061237e48040a3808121b6016c0a580f923f61364ba9971d00564084af691fd014a0f8ea5b98ba81f3020486d803300c246fc900814700960f8422580f90f2a1e8442c96d304ae0f8c231954d204262ec17b9159077a5a846dd920b0b7245ec2eb860687c701848df9201028e0f84019804b0896498c3d6808121b657bc810971d095a0f8a225c06104550f8e90083e1009600cc8df814731d256a2030c05b06fe01848f8430d91ea1ae41169487259e00a4b9e406180c23ebc04081af21b5074e1c191a28103106402d406180b65c9c011948680b7016c9ac805b2e3a443486d819731e23eba02dd10d060212b426684d9240247ec0a2804b07c255348108035061a074c794808108aa018402d4081a4020f84025910d028a505c1f18080860b1e8440a8304810344349009417237e40840a2808b0102088c72f84592f261eb4c5d95ef21b50f8e8df9021006a4804077920b31d2089c3ca95a910b2118cc5d989f1d7216e433f860a83a70c34aa684cd240213648fd910d0602074c2cd95e9240a3ebc0c0844a83a7408490083e1221a051425681d3240a0f8c22ac4630e7629921f1d2d901ee060486d430d861a522486d430db286553489f430181a2032cca08f2881af0fac18680a7abda47f2040cfaf221a46fc045819703b6187486d80a722f60a2408396fd240200cc02b8223221a050c06b9411213e020403c91fb07c20c04a3b9789282d029e08396fd240244340458087014e00cc11180d72822427c8fd80f906021e84a0b80a904ae23e4a8098e725c90eb609d84b723ee482c1f18033008e11548d1847f075a284c408880d10363b842e985d70bee45ec23d806488ff011c90591f7096e04ec22a91a309d60f8c019847f1036210427d98e90c021e1c0688383221911fe22a91a307c600cc77085d30bae17bc2f9917b2b5211eeb7780c91f5d11561f1803301a608943c987872b52204c40d83ad0bde3b8204cd1bf1e5200cc04580d30132482a21cc30f215645ea115d1bf043f089c90540fda96e47ea00ec139008e087c01b81df02ee060c86d8f2901fa10bc00e879322f61b0c115848e885f035406491fd081f5e147d74403826a011c0ef8259011605e410e8f2911f2034c953440182ee06b486d43e987ea132475443a988e2061490243a782f6436a1d2c40f062f5d8c7d7430d87c20f9c8fd839923ed029605295ee860b0e4c1ee83a8860719fca80430180960f8421e426b845e09aa17dc3fb1d510bc622784bc83a721140e9422b845609aa177c5850a7e18ccbf3858a85c304d401a804707c2211a133cd79086509960fb8c70840335240e8c1d1036206b47a841d19ece) (ReplayFast.packedGroup 6 0xf840db920900ca1e6407e80ed00c647dc02f920100aa423425b83e1003a408407a81352bd604a4300920a80cb107c02f9201003a408423198bb08e611d41fb8eb1240a10d473a80ed256e44b40c5406387ee020201ac05f2402051c01c805f00c647ec03291fd282e017c9008055211a12dc01a95b88103084c1158157010900d61418055211a007481080f5026a00d4023920b1b0a468c1c182a1053e08ac58891f080cb017c9008055211a0074af497851e520fdcc5d83ac80c700e402f8055211a018c8868093282d018e06f95e92ec65c9c82e8f292b72436c04e8cfb00aa423400e902101ea04d40238eb523fa018c090863f2e72254423185c501021e62031c05f00aa423400e9021026a62ec052403980be480405391fb003a408401c806300aa423404c910d032a436c0ed819f23e2001c04580651b760b8204cc05f24020074810803900c611cc90283a7014e47ec02f9201003a408401c806300aa42346dd82e103560262053c05f003a00e403190353175018e02f920100aa423400e902101ea4b641f7920a8073017c9008055211a007481080f5026a011c25684b723f6029c08c87ad00725bac09f403980aa423400e902101ea04d405381190f5e212c02f920100c613fc01c910d31d2482c11281d2814f017c9008055211a12dc8fd84ad003a0f8a01cc1c300aa42340ed8195033e436c8f8803928f5019610b821d22f642ac8ac405f80be0154846801d204203d409a8065014e02acb4c81791f5e042c79440ab814e019402a80cc814f015484690db014e065488640a7a1b6019402a908d035256e47d7406580be01948fe8055211a007481080f5026a011c05580cf21b606a40d58faf23e20e041bf82a50116406c06d879902320f6c05387ac819f02ac0bc8f2900aa423400e902101ea04d402f810b062d02ae02f806523fa01540ed8055211a0074810910d01b20a0c07a8135008e04643d687ab033e1f8c3de91f103920a84152808b22f6085cc0684290579017e0328055211a017c88681db032a067c86d91f101560154846910d032a436c066d47b03b502ae003808b23fa0154846801d204204d401a8047050603ca02fc15908c601948fe801d2042017c902847723ee0fe47548519019a02ac06a80db019e3ca48d18faf05365b12066c3f900aa629406f806f141d02ae231801d2042017c902847723ee0fe475484ad00ca47f402a908d01ea04d401a83e923f60f7c0668e131c161ed4055822a819b01948fe846307d247ec1ef801d2042017c902847723ee0fe475484ad02b2146402a908d019a0e940bc8f2901ae4564201940481af0f7c1fc8055211a00748108135006a011c135808b01ae47c41b580f39b0a482a06bc3f906fe0154846801d204204d48df822b08720e447d740cd82b2007402a908d21b606440d480e506a201bc06b8faf237e501421c915880bf118c03291fd00aa423400e902101ea04d401a804702f6061c86d8f29035a06a40d580d524123ebc8f883e907020dfc8fd808b237e0f7c111940524c6017c8ac87b5095a10e470940ab80aa423400e9021026a00d402382590116482c06d83ed217d029e02a908d003a408409a8035008e46fca03826b0116036c111926307da482a032c3fb00ca436c02a81b121190196b89979301f90076053821f014e00748fe80ed00aa42340af81ad035206ac9048faf23e2061482e8328803b019412290db003a029c0c18e111e5247dc04480d507ca5ccc01d86c3014e060c794803300aa4234023812303561e4c04cd1f107020dfc7ae808a80cb029c0c2806481031d749054065a4020fac02a908d0276091486d841f008e45c40798f2900660354b9887a10f4a261c3cb882f0862019423184ff0c0a482a032d20107d63ca406a9205083e45c412290db2e621e844c38055211a480409d8c9f09fa11c407c91f680734d24152809901150076053817700aa423486d82f700aa423486d801d00ca029c01c91fb09ae02040d4819b1f5e327c06f905d2b7210ec5634081803a480403291f70752029a01cd0db00aa00741df894100ca029c0c2819b0101007603291f7014e00742318501007213248fd81770306436c7948089085e0c140554039814e087c9048055035a423200ec06523ee00741fa91fb0726482c1fd91fd0a0e0f6c053817721b612b402a908d03063ca404497330f4206a440788151f5e0f241d589952b720b247ef401d814e05dc86d806523ee00e42568055211a011c75a81831e5206b490483c5019a10bc8df801d2e6204e48ac87a10f2e09ac111808a85ef06b4904406580ca125c17b802b30490bde24b901480cb01540329209014e1004846424582ee029a10fc17721b5066e0538055211a057c0d481ab1f5e47c40c280df20ba0ca48b8406580aa4234053817721b601940cd83f7036306a4207419b814e06148b84065814e05dc86d80f31e5201548469201095a06a40d58faf23e2029c0a380df030a41740198055211a04ec02384fd07020dfc425832910f208ac032414787b60facbc291fc828305e486d40f38306029a066c3e707ba480426491fa814f03340538f29240a03cc900818f221a166c068803300aa423409b8047033e076c8f89793000e47f404583eb241608949db86ce81e73ca4079849723ee118c0c78055211a443409b819f03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x434093880519ca335cb2a8649272d04e696080a731ca00ec0988101168e2f2c09c810d192104e60808263019a0d5c1aa8ae282634b0405398e50cea00dcc4194010d3e0fcc1e88435005a2972080cd732582029cc728037176e00ec0938b33185202e434f94452dfe04c47b040a78e224de4960803704c60e3c19980cd014e04e408085a90aa904064369185032604042d4811e827300dc34f40cd8cea00dcbfc40a784c64ef438885a926f100de01b8003281d012e0258049230d00de066803704c604ec2aa80a72cc605bc09c40a7814e020209fc35d010104ee16a82d3014e036439d41398b160ee2094c6c103b104863a28abe82330df45d4410d86d638da02dc6f700b50196041806482171b7c707410984520572082c45f30b503fe3a681fe81fb191453f40f980fa056a040c081070d03d613b877081e715cc2d240ed8e863b7200bc0171f49033601a82d505a600dc06680d90c4603b40c682c90b164d6412640ed85aa0b4c06c82d12276609206cc50b0a1a0212066c035006e05a2053c2d500de029c5118f8706fa0334a8192790a261b0436486d3021a1ccc47b80d782d600ba066c2d500de03342858037006a029c168826302d2153c2c18c11160e0072066c2d506660df401b82c905a200d406b80cd25de02d4aef8023025e256206bc3330c62047c58c8023017a035a066c2d5066600dc1648263006a02ac0c595a70499029e16a806f06660df401b863105a60b241688263006a104434a869307ee05a46038d5d014e033406b80ab0316504400e8b13105a36743b640d782d205fc85940cd82d21bc44008d95212a05fc4ac40a7814e200484a86c902fe0d32053c55502e205bcc3c40378c620b4c16882d504c600d438a8685014e01bc3998a4b090600dc34a869307e63574955894125f602ae0c5912d032500de38a82d505a61a1405387330d820b2403796772586292c1be900305a231f42568263006a288c93c81dd015600dc7498409282e2c4c02c833906da2cca01bc71d17362c1c8f4910923d645448ba91ef028a036401b82210092622a055d48909ca138c1e5816d0b11029e16a82d30d0a1cea04ec16f0b11020601a838880b303cc0534035813a016401a808107060e0405580ed01e656bccce817702f6033406b40f386b60d5c55040ed86b62aaa06bc35b155102ae02c8081070202aca878bdc8157027402c803501020e0c1c080a71ae25f6c0c280ab3026035ca9489f281af0d945db40a7955e0d545e3409d80b200d4040838307020b0416882cd17b2029c06b809d238a0bd4812954d02ee0352053c1cb04ea01641c095032b5e6674053816702d653d4bd8802f0d921b4c31988f7323603ae1e584e481af0d5c9d482b317822ccc61a86e50cca035c5e28af70de21bbc5dd8bc30a9665d206bc6e5275230d4322873f0dfe17d4c2093332cce224c2a382eb0e4e2efcc588bbc813b2f1c1b28b2e80b3016404e80519b4e014204ec059013a098c040809b17be2edc5ed90551545033e2a28bd0813b0b3402cc09d0702016407580cf058253d493a953d0d821b4c0bb81cb271205ec13a8e6d277a39da067c09d0702540c01a838301ae5e8c067803501020e0c1ad8aab15620dc4547834f271605dc0bd8aa9019b151c06640d787020274a81803501020e0c0e18c0f184e072c2b597a3019e0dc459794db069e4e2c14d86c10da602940af817702f630147368c2312022fd2067d1c505e6457a04ec059006a020407583813416072c04e818502ee033c16080d5a7023bfa067cb0701aa3bfc90f90e520ba0414292816120610276040803534160e0c1c0809d05820354055409db4161f7c055405b8766644a02cc05b019e00d404e80a701020e0c1c08b130ad6016406ac36922460d6c55040598296471491180ab01fe5c7497d8c1d2ea612b4231921b244a34bc1138058815703548e2405b819e106401a809d014e02041c1838105660b04168954d0156682c2a1819104de3d0402d40ab81ae03b464080ab190a191448a88c1110216bc62640cf806a02740538081019d03b63ef80d7a38a487c0c280d585ea4092067cc0f06ae2f02066d03b05ea4782055c36506ae2ed2053c38100c102761c1809d256e0b34a1b80a70aa228ec2c48908814f03ac166841929fe44ec0c8409d829603fc9b2811e81030204aa6817701d60e0c1c0809d1dfe0a7cb768fc0813b0c2c44f406188320182040c081013202741c183812389027607583830702027405380ab003a033420c94ff0046042405e834d22e643547d28339051e2cca066c3810706027405380ab237a421a055cfad2586540c9d48b1b06cd029e00e82c1013a02041c182f9229e024cbd1917300520c54a7f9086814b1b047b6409d8102026617a801c8103020404c838306124062040d0090702409401a808108323f9c19c838103ae144c1b581af16660a7c7a1409987024092049d65105825a82040c381204a3f941c18f3a80cb1bdc1d9973b2f41018e360897280c30d3417394fe80b73fdc6a640558da61b248fa89de803b00740308035803a015484680351f5e03240d481411e5100d6af4801d1d6a3ca406a80d300b5007602f8039003a45c4a0b80351f5e015484681a9074d007601a805503b600748fd83f32d59007601a8faf00be480402a908d003a408407a8135008e) (q (ReplayFast.packedGroup 6 0x42e3f5982702150446385811084db079c73286c12c55098e1b9847c84030804136912e840306e40d3906883ff09d4bc341e381b2228a035c2e306c201aa09dc91f0fe637ca035c445326a078c222992e80a31b14100806b1ee1010638985e8802305ec962400580a20014020876704c607fc9498b451b9e15acad588cf27ba004437a945b0ebe413c6199041186d00460ff804100a21d9c9498b450dfa098c1028dbb0dba004409d8dff028a39c4076413b808201443b381ff252615ac5a295ab11a21e341028dbb00221684aa8944b1e9a09aa008c205008215ac13181ff0a861514a4f99271bfe09accc08011027509ae7ea8bd8848b53fc234413b8082098c0ff944b186604ec6de4125826a361208bc6df0dfa1d042ae84431c96045c6f5401180222f5208bc6b10d6616c2020c48d00820b3495b82451865033e1b085b6808312340208c3d03fe0b3455981e5019e2edc3818967186e174400197ea819f0c9c5db409b8172311a020c09b019e16e4664811719da636c0204117859a026c0678add199207fc0b0829a819f033c0ff9365040a0c44166992706265fac2a1855706ba2f4455182dd06aa09ca067c1ff26ca081418882cd019e51240928ad71986324c5aa864b022d04969b2820503fe098c1cd8a64819f4d9410281ff1b76098c53284e717b2033c0929252813707fc13195510aa209ac9b298eb0136081401d8c5706221c045e58d7b17b109aeaa882cd04d607fa14dc2dd208208f41aa992484d71b6c56e8ced0bf2079464c8f3d0b81096687190dd0d0e433a123d4372d220e3a0ffc05104c630e413182cd03fe2b62122c1ff15a501d603a806e8457109c59542299722156c5b54221a29e45943929168843f605c2a0421d86b200720ffc3550039077620f831d0b2e164c7f741dba3b260f20ccc199065507660a6830c83a35534a8241b383a206e40dd81b31e89074ea8191e2836357a4153413dafce435a09bc07b1c450396123827d0c520ba2057c20925fa0ab2018c001049600c405781790a264d1c1bf9880815f00c4000824b00a208fc0bc8187030653fc289934707724dc41ba86c914ca4ef43418d6f24b102867d2805585ea3d0a018c00100620564072824b047e05e4058818703064c2cb1893470142401c02a84e681431b4c3608e6d1206277cb0540318002092c0188179268d00c600080a506fe05e493a4001849609dcaee889b036200c409e815d000202840ed855502f64d1c364842a8143226caee8277015e028409b976f070a0d2473f8554826f092c3a69347026e1b52050c731071d00060ae82772bba4bc409e80310362226c3a680a1068208fc0c9818f0c464c2c24484630de2140c24b85e10002047c13f837128f61db41a486d5015f1cbc1c74001a31e46bc79892031c1a085c7e580af0001028612582772bba076c040837306ba49ac13b95dd25e204f40ac803102ba0734c18824b321a678411f812b038606c4052934702be28ec4348ce117b202848d08e691bce4a3c46593431e2a140c6448d7482bb05bc1dc413d8496577413b815d2ede076412595dd04ee0574bb7934703a600c40d8990d113649aca44816f03ba4bc409e41dd91ca3afa09ec16f0de20a6409e816902fe122c2538951306221a48088ce082bb0e3c018824b1136577413b9881268e5de40b7817702f6228c1de93bd02b9076ebb781d986fe49e20ebd03905ea477a0e9c24b321a10ca09bc53309161552018c24b00621b249a381d332c6075a000d0af1e6248b48949249026e00020ebc24b00621b24a6d82772bba4bc49a381d303620e3cb4c801d0116075c0b78a3b05ea40f20ebc01d1e4645cc7068fa4806300c40eb954d03b2497485b81ad21e507660eb81d332c5075e0e98031003a479c17a903e806309dcaee926b049664340e992f10bca02041b98b9d00622f646f7957119c1074e12595dd04ee5dbc93c934729120dfca6d97b7049906c6935837531ae53d20a9c15330ad047e6e58cf2803f05540f68037003e066c08f858b0006067e86b8080823f0b5400f819b2e3a0b2401a824c803f05541698411023e00dc27380351f0e007c5328f3902aa1624c2b976c823f0554169841105aa31b401b9231023e1944aa68697327a47fc5b6875e823f05540f680372462124c1fc82d308220b442aa84570e9605fc24981551f0e1504265811f1a8200a424897a31c2d066e282850103d905c6001936082af055cc6940418082337a0aed8d30409056e2d585ad19ad055e23997ac829700ec64b8cf317ba2d6450d8ce4828f036c0698f2c828b386446592850d46215435641418db223344358930827737dc9978d448273049c856967d276238c2098c3f30d3d04363889002820319b41e18ba0819b0d5c00e40a78ad64aca033c067281e0dfc01b869f2e261cea033c71108164b0431882630cfe029cc728101026200ec09c806716b22c745a88b4f16a61b8409385ab078627dc23c86f10a5a12148514067827235cc05398e5007604c4080826300ce033402c835705c61f1467240678272040412080a731ca00ec098871126f2155ca07835d0816098c0868bdd17aa2f5c5e986e10c921c2c1e180671442486445f82d9107622b4956820480cf1c445e9840b17aa098c5ee8101281e0d7433a867f0a9611e4378969500ce2a8a086c2411a42) (ReplayFast.packedGroup 6 0xdb40348c372d26233c46588810f120c5c61c839f07660814cb38c3087671c4c0998c3d075a30dc3228c290de20d6c5598c31268a16bc61782b306821ccc281850b07a20104c419651262d0e7e8a483ac862f01a461b8133187a2ccc1b683ad2d26233443586d9328a269418b85430fd639c44a2835b064e130c6198ab309d6234c7ce86f70766077c17f811315da54141cf934a862f0eb4102854b186101a60998c3d16660db4614866d0e120eb43398c3126522334465886b0f1201a410286e30a964674aaf8c33156659fc189ca69187101a60998c3d16660db43848c290cda0eb4618932911961e24466886b00d213ac09c8c33321630bc3a584510626130c61c431392561c4c37885030b6a5c7a034c133187a2ccc1b68709185219b41d6932911961e244668ef3027230cca74854300d207d4738831906420c9c0b18c38827319cc32786f73226172cb2898452d2d01a63399845226e179ca5b8068826730c41d683131872101c01d8133185e04e418b8c3682730c4c61c840700760eb40998c2f0a8e1b6435b8bb715663e84a4b955e82670c4c61c8407007613c41d68c29026608142738413186e1abc5db413398520c4c61c8407007613c42b283ad0db22edc09384c7215a04ccade8543027264dc61b44c7880e00ec5db81270626002c1579515186e21fc854854f216216748348499ac1600d47ef4407880e30e4189c31300ce30da203c3ad1852101c3268ab309321adc61b4407880e30bc61883ad0a8e1b643a988c1104a101c6178499186e30c42af83ad0a8e1c64cb48b331db65464559841f2f1d12661d686d9080e30bc618943f1851101e1d698e5186e101cbb085430a9e30c410286e3093230e46dd865918511266c728c37062730c424c8c2f25822ccc1d686e5062630a224ccc31185219fc211843325822ccc05c8fc50af651ecac844079862101c1028499075a19fc21986190a964934297924a893318cc2b48565314e3102244cdbb0985101e33f8633080e2ccc61495770911101e24c84071851126633f86331886629c2444407880e0a0c062867f0866186424480b90ad216047e144898076002c219861909122ccc6188561258230e427892450a5e2edc0998127214912262198619080e0a0c062975c85df094c289834d0c6a09541738afa85231d5c6c485751a3102260e6808882a343c485a81a91fa10226044818502ee0a440a887492ac21c4404082ef0e62122427c4151852206140448151010201bc39787310a16081c3a58f330bc2131a180cccf1986151c1e442918112481c04040899c22054401a837f030606140bb808901760d3cad985e10b0e133c00084c7010a144424c84892c621d3405295ff268e08443168235253607c2044c03506ba0544044837706020a4403392b48523002c5ec800b19860f246678b55052230da180c08900161d240bb818503060dfc01a8151097a1dcc268851709ce3f7c18044d1830a002c3a48177030600d403384d1060312642448301036d13460c1800b00ce1d2401a8d8d1eca355429f86ef24ee07cc0db415b840a00ec6678c3702b627da044c177030a0dfc044858b097902261bd828302ee060c1bf80350bc2161c045801d23ca43c479a825f01123e12267c5870bc2054428b97c71fbe21a46f791e4898f142c23c9258897b35a429d8f6509cd06de13b88f915ad03a607483fb00dd01760db805c884b0944a73441182aa10420abc157193d09661f38b8d0dc219244fe41af9eae305c3438259035e3dcc0d59232835f06d40d7905284b3305c7ab8687084a09620a5c73f2aa90016002814a8453001411440ab800a02aa02cc00500b112be002879a8957001488e4243800a090a24bc005162d09260028248892b00146ce4493800a4652248c005160d123e0028918891b00146e1427f800a09fa08fc005023d122e002912c890f00146df4481800a2c4a23fc0051b9911f6002964488f70014c0f4479800a4ef223bc00515d111d6002892688e300146d2446b800a274a234c0051721117e0028baa88bb00145c34459800a312a22ac00519dd112e0028d2a887b00146d7443b800a36aa21cc005165d10c60028bec885f0014613442b800a31ca214c005184510660028bb2882b00146e9440f800a334a206c0051a35102e0028b98880700145b54401800a2ed21f5c0051a510f9e0028bae87cb001467943e3800a31fa1efc0051b2d0f760028c968793001467543c5800a2d621dec005198d0eee0028bdc875b001461d43ab800a33921d4c005139d0e9e0028ada874b001454e439b800a2be21c9c00517450e460028cdc870f001437c438181a64f420fec2e503f9085610a82530cfa0d4c202840706cf0b9c0174351800a0eea1a4c47d01ba03921a0c74b08ba16d2195c2250c110bb636895e905da18e2064c08701921e7c054432988c62994cb394970c4d0c5e2a385650db21c04278856f0fdd0c4e2a387ef1182220441286450ab6108c98282850d6225ba186c18502ee14fa185c0050aa90c260b59482860f48747924305a5fe2a6a180cb052e2a1b5217bc17724a10ba62208c9e85c3342454b42cda436488c2ca9116829f053c6a542bd859653240b7852f057d0ab6505947b26710a96281829f83a20c1a14dc6790bc901ae3a1806a82af055cc69928d245509ce3308dc10d11))) (q (ReplayFast.packedGroup 6 0x4a740b18d8c821f0dd408780890096049430f805e824b0dd42c5410f8aae05742f040f9af063be2025d713009502be2c385e110d1012e118920700be043c0578159006a022c118808906fe0c8438e8731066207340428c6d01b20f6c1fc902b0356010407c804b2d8a54f40a391f90626489452b90252596484409a85d7065503e6ade808b0d3e0c84145812501f23de4a12831516622c9c21c8b2311fe2c820d5d651041216f498b95030b1612044e884910ad6488a087c23100160dfc9d480af006a1a7cadc926101f356f4a888bd905162e9c6e38b84815f08c41bf80af32be1c4490340af8462481c02f828302b200d4045823101120dfc19080af054e0aa406f8331010a076c1fc902b03620494c08848106de0162057c2312b7a1cbc398828302b200d404580890d3e0dfc190822d015e07340428c6d01b203e4084820d07f23fe40878f69024902be1169503069e5d8c0574125862648549129025008e0492087ca571ef206e40d58869021e3ccc36a43af970a2e9c5b384bf16f10aee0bc96c51dfd08c615d80350d3e0dfc27581cd04fa08c41168331200e0ebc20a93a90ef61c643bc84cd2b7218942e58b9d244a42dc0da8fd2882b022c34f841514ae50948fc868d00c207847bc831516622c9459384390dfa1b7c05b441599d22f645d88fd5172d0ebe11695b905150aee0e69449006a1a7c1bf84eb04fa08c411683310552076c00e981100b21204248836f14ae0aea13ec685256106c615491b9036209f40f580252e4d0a267a79073051241e2124c24914c9006e2a7801b21850d566dc959084030804702433d8a9e43aa0e8c1d105310cee1d78876865b200ccb343298a96151c64e42fd83023a4a175c491003909ce352952e822b4da41ff86550ab6149c358833b0229036e322873f0dfe17d432f86df093e66d46ee84b504e625842ef82fd119a085c2cc80db065a0bac39388bc85fb1cfc2fa86df093e37744b085df119a11941759582843b20243dc8855100a20ec4d796a30b3608720f0c1e10a860b2c11dc455202633420f0c45503c2245445c9269047633146689951192908f65c7995116d108ee9c48cd106ba0dd46cc8cf0846f20843e98665017215a4987421d824e15940de41e195b2078415c841906b600720f0c257011608ec9a4867f04ae0784045823b003a0dec01a807f047a443c09582e7268e0d6c11b84290832087420a423d8cfe095c0f0808b04760dec01a807f28220274739423b810219fcbdb99bc843b267c22541e1843a08ec17e8329047a191c0f08bda86530d5411d42fd84760d5438b823b066e087412b867f05fa125a11ec23b066e087411c82b904ae19fc214849706be417c19e423b843a08f419482c308962fac94488c1260208ec5248d248653312411ec21d0572334432385af1122223c3c487d3251256841b58428843b2cb411e8b3316d2106410e8cd1065200ecca88a51171d0ca620c864706522dec34686e513fa2e3a11ecb2d06c22cb420c8359047a0cf49d088c522910876001837501160ae420c821d166508ee44086790c8e0ae411d836b19a216bc5f54407858665da1ead3430f121a020d5c4dd03563de21d9c03501150eb61b281611f7651ec872403d8d7211bc01e439fa912624ca4341d3ac26074a1b6d12b32ae487a18dcdb3014506664c68198862f0664ade8efe86274714b3e909885871c643648375069a05bc2c2956283c705bc185414ba2fe07dc8c0413380d22eda059c0b332a9046e01b9722816f15742a3894680d304cc61e8709075a30a40348c35063630cc6188567270e2334465886b0f1202dc10283172c7230dc3268ab3062650bc16898492e463ac425040b7826630f46148c310ace01a461a83ad270e232c3c488cd1de60c6c61987090dca4a245598657073e4b240f481e7016e150c2a78947185e30dccd082d1007664c461c8591166619dcc21883d2afa0194b7f9178816f04cc61e8c291862159c0348c35075a4e1c465878925122acc18d8c33073e079c0f481df0cae23340a5843f0dee233c440836d18724a6c1d880b7186e19142d79345056630bc0b6972d0cd649dc08d80b303c502de614831b186630c40998c3d0ace01a461a83ad270e233c465878925122acc1cf92c9104a64c401d8a1b166619dc1619843016e185a1cfc133187a30a4618856700d230d41d6938711961e249448ab306363e74619436d875a1b6443587eb1ce2052c19384c3087e4db417f431b986201a461a8c29026630f42b39387119a21ac18d98df18710c6e1d68649026630f40348c351852159c9c388cb0f1258e410287090dc20f541ad8ab3126a30dcbfd8b331436042e241803a80d330a418d83ad0dca0db461b8e7100d204cc61e866d0e121cfc1cf803b0af24cd4b4488cd1196190430786490c9a22746198ab30882081437b88d3021652dc4958c38873f0eb43728133187a19b43848c310ace0f543b486110c9a233c559882508ce33fc41e436d826630f41d68b4525710c6e18d8c3700d20eb41ad8ab30ca60b249fd431b80d204cc61e8c29075a19141b68e7118624d14617831b0e261bc486c87330682140cb8f431b826630f461c83270e1226dc1b788cd1de6272418d81f5024e600c01d436d826630f41d68c290e12081461883178dc6159c2a5894680d304cc61e83ad1666) (q (ReplayFast.packedGroup 6 0x38c2048287231a462c2cf90f8807b01f4061402d8d8218d49d4803515e6007461a811100fa1d1c87d80f9005a02f4012803c822300d413a961500b20d7c20440f9803a00d43a3802d007a00a40978118805b10cc204833905f900ae01187110ef21894a0793a9005a10ec6d4873f01f20f641eb84850676200401586d71b42327c2a184410fde22fc4a78c0a81f34ea40168043022203e4908411180464ea4a07802d1b52002c3888d170086657c05c80f924363eec25b812d213103e61b58c0a8097461c143828f011603847df402d8086008ca07804b087a103400583c3005a490408685ed08e100b6011940f087a002c38887790c4a657c9d496f507b20f5c016833b0e76608423885ed0029012e01187112752012c2a1802b01f250ac64640f98096150c01187110ef218cca0793a901f20f0c01581110016333a088c5430e221ccc525873b021a48e43788c9f0a9211cc81681530a7e30946c4402b87b2498498683d700561cec40097c502ad012e02180230e22657ca0793a90096487c92d80f9078648f4b7a83d924c23f34016873b051e60848c8404b8086503c67b81110322346402588750f1224520c8c8c910ea1e2408ac6e50ea504460118111001617b40868cca8223503c388802301f2010cab081150e66044437882e8822b0f0c9d4926124220d9413241118e16503c0868da30e7a0b6c60640f99a32002c2f6810d1a29012e2ee8be480871c44caf8b4f0046010c00587112ac2155ccaf93a9009603e407585ed021a1ccc1c986f108262dd207cc45f082643bc5bb40eb8846208c76a88c880971c44caf804b1666008c02187790cba4ea45b2800b01d61c2c2d684030c8a1c443a4975b1d4e2304220939916ba1764378852d0961012e01187110096646a075c5ed021a2d8a025c0430e22657c075914700861c44ab0802300161de4319863532be503c9d480f90a620d4ca01804a81f3492ca80979f09a6490a075c5430209012e18b95b90321010e388995f2ac2503c9d48b97174e2d9c0258043166607dc082404b87ce2e3412c8547173e0444377959880870cdc388995f281e2d9c9d48ba707862e5c01195610aae010c5bc86f1090a48ec908404387ce1cfc27686e305ba12fa011c71132be012c08a8b33004662c4a07804303b210ac22c82ad084602e4adc8fc501f203aa0ecc1150046012cc58871132be0ab4adc8eff02ee05ec4638e7706520e52021c3e318e2319c15685472b72010a08ac023009662c4388877932be4ea40409511066204540b2c38b20ae282a08ac01d2b720aec01a8eff051649ac0458f1906ae0e940f58a2881d71ccc8248940804703ac3a487112ac213346f886ef02ca012cc5887790cba657c9d4801d03b2008c599848f0726117c20184690816190c2f68423022a456a0ecc01d0e22012ccaf8203004755843a481652a9a62c4388995f010207641998db90256008c062828b006a0c2c0c6420386ae2cca075c7490e2255842668df10dde059402598b10aae657ca07801d01d60d5c0dbcc67188e31544ec8c7681d70f9c1f183eb07be02e41d6404baac2012c26687110ef218d46dc839f1409012e02587112b5e657c230404b8e221de431a87492b660734a869503010249e45b9816b00de012c36980ea83631c541a7816b2a0602040b382ab066209f403780eb81d600ba0d5d67d07190646a22947b1eb1058ebff80bc82b70dbc1b58a9e826b51ec1764125803a472c8f38f2315e2453a087c42307b9042634b83f73331034e01a8200815f2c540578277091902be8ef903905ea480a044c08900960202044c04b021e02bc02f87490016019c38880890a160294a578f650e6a389436b815b17b1022602f80af00960564b07851080bf034c02f8109030e0494044804b0b160bd425e85e120790496084818701a6012c09a410980be00d404580d30112012c0c881090a9e0bec09291d723ce435479182250d0e09ea092c08b04460bd4091c08b1fce4be413d8f048213161c2f08db4815f042401a80d309ce0564b8c80af093237ba084d29d2c16034c0258123024a042409ac58b097a17848f2412586ee52bc107410989ce153c0c3803501a60564b8c80af0096161c2f0808b1fea0492057c00b015e153c084412382b25c642738035024604d40058f530a9e02ba09ac123006a012c80d80d323c2061c092c05f01163c8c13d90d48247582c1fa83f90112012cade9087239647444aa90188213002c87580ae81a7022401a804b02b205e46e8810901a6582c273971909320f6c1fc84632036017c09a803b210e049c5ec8123024904d617a92f91bdd049679b89790116051c90640d38e3a04246e88179039a022401a804b0116017c0d5825f024a058c045805f035600cc80d804701a640648b981351c1a3e94a4882832f7a67848f38d8523ad034e12f80d30d360bd48048e0d061e3d0c19794910ffa0a0ccc341ab9e0a0bd479141258112017c087804b1ba204940b181271545058e7f282f5210d04961cd8357157104266e8817b02b205e408781cd006a04941bb8163035606c46c682fb18da1a7c084827700be06dc02c8c75007506c606c82030b160ed20d5c12506ee043c00e84ab06ae04ca0b1c12506ee17842c38089009636d2092c10f00960dec092802d2e3e52b4107929d2c1e3632092c2090422) (ReplayFast.packedGroup 6 0xb401340438d2a1a4c1f99998804f008c001800f2f06066c16882c9006a009c2a7920f004b30441f98024807b069c7d3403380060202011c003001e5e0c0114027803a120424a90b906d9008e0138022805b1a342c4402780060b5416980370102435c04640238046162429882d105aa00d451c4023801e066c22782d30006138426f81072f3a0202007c00305a600dc00792b10101003e16882d305aa000c01a800f0a9e008c3a490270cea101c00680810d721b1c04684a707a6062c0138f19076e5e8cba740258592000c01a813505a60b5404080710231008e00b800f0a9e0b4c16a8003006a161c1c4807101a5005e01b8003033d003e16882d5000600d451c811d03da05a4006c675027a0202004c3bb07ca356c01d4007859605bc0fb83b880074d240118007201a003400e8003006a015c00b800f005a00241bd802504365bdc13495c0801300d40038023001e000c004954d06f600ccb188fd7031500ce019803500060dec0b78a3b225d002600e800d05ea0022019c003013a0dea004c0070012553481b4009802e06940cb80cb001a050c003800300123f9c81e810726b2427c256902d07c200f40e48983064e00ca01ec59b33fa40ea019c7bf0ff65e6481f402d8e9a1d2c72c8e7d0286032c0cb81a5043238fc777810702ea5c3404a8ee51bf60bd40198e1d2e3a05fc26c8ee91d9a166c71a400f8046001c160800f004b0094985400f804608bc16080072a9a07cc2dc8283002e40340068035005a3fcc8049037032e069410c8fe7207a4d6426c84ad205a0f8481f85d70e4a003c43e8606805b0264006402580525e8a00bc00d003a0154004d54d000f008c117800d003a0df401a802504ae0b04167826f04e200b401e819d000e03848cb81490a6a59441138033008e48fc5c9801705ea432c0048fbf00863f241f799fa8087055463640098066497cb7d87a10011001e7048007147d00f601a8025005a008c138826f04ae003491f822f003a396478680e10066465c7c6808701521e8417a8ff32262011c1138fe3251644842089126805b00d4006923f20d2008c012826f1e12034412b82711c5a03847b0808701521b0c3de81c90f42015c01982d1003a00b43cb83db04ea0bd47f281552c2a0a52016c227216d00960219381001a009401690770432012401a9069007a3c240688033247e3d840298035004a01f402c804b11bd0166077805880fb42b41f790b680b3012c43f90a8805b008c0219650804b00940238043007a00d4006923f004608bc00e802d00fe1d1c16b8e8f018e03bc17a819d0292443c46f90cb006601640e4859d0745016691f87bf1fc614d2016c043006a003401182d5005a0c3cb2880c3172500b60128043003a000c1ae82b315460d6c21c842f033a0684ac3823906090096021803d006a003491f802306fa00949c080351e1a00cc8cb8059008e44c401a91211e1a3e348cb8033001a3f8c0164059808e008c117800d003a0df401a80ef05ae44c411382f51fe6007c893947907de4bda021c2c9086600d401e82a1232e015c14e800d247e010c7b08f0920ee42a401982190096014e3c986c32e95012e1f68534808700d4150829d06e6008c00e837d0086009402c4043833a005c02c403d807a5b14006801d008605f401a82f52195010e01a910e807b039c01a82a125de443a012d00d218d008e006801d006a008c006801d05e60092016c7a12e950096006801d005a0a840128f94805b4e047ca800d003a009617a90012a9a0674838402385e643da006c37d00463c8c01a9107001a3e940cb90d506fa008c791801d012a05f480c82f9203e453a011c37d1d3e00d48838003004a00b401188fb1d1a47742cd91e104ce3e940cb99fd21a9008e88391e5085a0694011402586fa00d4012802da10e441cb5a8195000e4352012c37d003a00d488380d1007a07243de86c3005a09848a782570f8200cc04997a322e6009401487391f4a010c0d291e48087427c8e891f323cd00f632d954d1fb900b6b6980a921aa021c011c0071f4900569d4940f0e22657c0118015005a002c5c28d7d17f601f4cb0402d8e22657c9d4802d143200540119561323606ac15695b905160c5c22e8b8302ee14c48e38e770a962dba016c711006a008c3bc82a3033100ae05c857a802b014c01680430e22657c9d48a1932c200b400a83c30e22008c00e843106b60d5c5518bb92712646a00ac0530e22657c9d48a19007a00b4015804300461de431295610e9202f400a804b24210056029871132be4ea450c803d005a00ac02180230ef218d43a4979f2dea5aac98684850516143c39d80150d8200d457985ed08122f9c1af8c44817b155c21180eb0bda04345ea81fb21c100f6029802d0056010c011871132be503c9d48a19007a13b490d918d03f60a3c5f48fc907865bd491c403d80a61c44caf93a9143200b40218023281e1d2406f80bd07862fa467c81fb0de200f4cac40df80a61c44caf93a9143200ac02180230ef218d4a07979f2dea0f5c242828b0e762004360803517e62bcc204835f18a902f68c381fb17b101f6a888d65041d014e011871101021cc43a4814f01120592016c023005a4ea4a07800b19c100f66968a1900a500b639d87110e664ea4015804300461de4caf940f06660cc450c802d01160a2c01e808501be)))) (q (q (ReplayFast.packedGroup 6 0x9600380532a16016402e802506ea16140348039078a191436c807116ca2d7c2fa85470ea61e244558b1e80e31b64038943f171501c613f842680bb00941ba840b16c229946688b270c8a1b64331868d0b0a0c9c01c8b950bea61bc4588881228e1a2202cc375004a0b0c3bf85152c3e0e740af827f00b201742058b6119a22e2436c87f680bb587c034805d0806117c23482290bea1b7cc7e922118de214202ec6d90fde22fc45c886b26d2017421398fd171501a611e841880bb4184bb84059964e10e458f822b16590156172836680a70b0c1ba8779050656cc0409503291251ec88881190515012e2b9884e808f08cc09b404386d2051201fc1b900b900de00793fa8047003c6c94011801e677a003c01d07920d5c00880070a360c02008c03f002204cc003851b004613141ba8023000e146cc8080428047011c1e4802519d21b64003834f02be008c01b875311724da4a91404786ea00e4021cb552a06010c6704039aa0652b417783cf0071010e5ec836b0ba607ec108814a80230044676403f800e146c1484011802200fa01ed50307324bcc177803982ce035a008cccf0792001c2bb8bd92b262a244658789321604cc01c81f70e120dbca9f815f069e33645aa83d52c62004422782db06b62b5c11f948324ea1b244ef80033052577467080b1150900e65ec83c9000e15dcac988cb0f12642c384836f2a7e057c544813319b21bdc1a783d50a8e23443c6801110da070c01a835b0b462b5c27595dd03065412008cbd90e12001c1e48691199e1b943504007808e001c63880431aea2f6401c8ce907920d84093813a800f00e41e48047000e33a40218bd9007601a42788558800f0f24021803b007233a45ec8127000e012c034400787920044676800701fa1bdc66184510e960b0c07f81fd0da9004601e803919d2010c01d84f104d5001e01c83c90022010c6988ce917b2049c0038c5500970d8409d40078022001c64e40398072011e0038cc2807300e41e492c1008e03345994047808e03341e4404780722f6466192c10e22010c0088c5f18aa311c456892302520a6c61a4039807201a45ec403999da2f647b482e3198600fc021833d02be0b849d388cb250a0d1430d8bd90e1200e2011c3770045010e6618011079a1a34241804319d2176c6764043807e153cc75403f80220f3201eccf7079100e61e48d13186d007e39f878904e62272008c011003e0f241a58cce806f55241e4401f97b2007c01b8011802233b201bc3c9199e1c24a708cc2803f001c09940118792333c231873f003e33a4960801506ea2f6401b801100722ccc62f8c470882189c3878923107230d4bf2852118ed004600a83752582000c388835531d6115c2c0959112965374274947b174a00440c0838f086603c403a40398792333c00a835d00724b042a58971170900e62a586e30c4e27dc41c860f0f122bba01bc01f19d200545ec83752582333c3ab80371666026c1e4801506ea319c623987b10a64c049608b330ce20d7423181b713ca5f94309929f19c100de96083c9199e152c01b8fd9171900de01b83c8803f199c0998dbb0e3a118c19b801f17b200e4273803d03ee0b2c2c2403d85860dd41e486e308c61cfca7e961f242e0dac16d83ae80730b0c19b801f17b200f4a7e8375000e00e49af403d8b02330c01cc3c91842333a01bc16105be0d5c16e86130c220d0c405981a806700cc1c74027802a2992012c3750029008e01f82c12bd2039200fca4f0521006600c803d1f56068c8f64019a2123df40dd910a802f0c740ee902f0b2a3fb2007c0030032008c01b800f14ca005c3b382d1006a00945408105003e16242c7402580320b2416a80032a7a003c16880350616078c0b99787004e062a00cc2c9004a008c01b800f14ca005c001803500321f7c2458f7a804b000c01a802505d9009eaa68958804b008c01b800f14ca005c1648003006a1f7c204803909cd008e01b82d3000600d41c496ff0669005e00780370006005c2ab817100461454532856917dd008e00b855702e2003c01b803500460c2c3454017802e00dc0078a6500065e0c1648035004600940138e6b1f0e010c0f1848b2f1647e4b7b876c8087115c00182c90a8200e626680d4804f009c01b800f14ca008c00180812f060b4416482d305aa00d42048c1123f205cc86b9787011a02aa013c037001e299401180250e96000cbc182c9006a2a1c01380ab059a14548fc402782fe000c164954d01a900963a58003001e5e0c24982d1006a2a0400c8d792a9a3d6a011c0030102003cbc1803714ca00d4185801900ee162483e4019806a0b44540801f211d005e00e800f05a20b2401b8003006a299427380170e9205c42038019004a423c5438022804b122c19f4023806a003c0b880ab0006020416982d5001a023200cca6515ca09241ac8378802f003c01b803514ca34d427382c905aa000c2c580c3059a3f1c0d19124801f005c16982d50006003c0388080801f07b416982d5001e02340118003059200d4841818a801f003c01a801880470b2416a94910006003cbc182d1004a008c01682ea804700d400182d505a60b44007819b2f06008c0198043004a009ca44844c804f05fc0c0854f1dea1624013950302ce05ac01783cb00e245da013c4910071009601a800f0336008c0019783004a) (q (ReplayFast.packedGroup 6 0xe0c06b4049809203c400786c7026d012604a810c807f00fc0244095800e003404d8a65012a02a41bb817b06363042054c0f1001e1b1c0708538812b4d6404998a6801b001c04998a700ce139a003c00d001e001c3b9854f01c25162006c0070e321c4435c84510126153c00680650112654c17b809480cb003c1c5400d801a008c8cf8434800f001c03e8093001e01da003c54f000e019405480b1026a3ac40c940b180ca001c2a78a3900ce5edc01940a9801e03c4032854f0946160422884a90de20abc43f8074812b5cb43158405006a03e2003c0650a9e03c42c080930112128c04a972d0c56001a04ac0f10b0214dc032854f0112128c22881cd012a459c9e04095801e01d2032c065001e019c01997b721ae023621a807480cb05dcb96803501c1016e1b98162807f051401f8f51034a416a028c1af0209013e0d98050809717842c3804982961db2022c86909ba06b47bc402f849a39cc06e8000803f01a402d802f0096007c12b8a650ad601949c482cb057a0d742a1812f0cba02343b78c19119e2334980886b008a02a402484550dca285414b8ce303f62f6a024cc1914ca15ac3b788cd10d602a40228ef300920eec2c883aa80931b7c532856b0ede233441988cf260228541498297040a012410b820b2c7a013c04a81c508410116466886b14ca15ac0228095017202a65ab820514d22c7204acc95119a21ac4198a65190e082cb1e8dbb12d601340a084ae80cb007c02d8a650ad600bc06f804b2ca2092c05980c301fa003c11f830b08f216245038031029201940eb405b805e1a3402d858900c71d3412580b30096030c07e80b1001e00c40a480950252060436086c900aa018c0ea83991f1e13ba04ac2f102d10196a43824c80b71a34125802f0166012c007823f26161624018824c803f007c1f2404b810e016a01cc5430596047a00fc02f19e200e408f802f19e200e466486e5010e335406f8bdf0abe1c0c16d83271842081400f87f310723e8401d804b00b702541b9966880972f7c5ad965106d6032c70d8318803f2f7c16d824b01fa02c406f81df001e3324059823f0f121fa400f94e905fe111466f8113007602fc0f381e900b619a404281290b1204e4282915680731d34a64938905960af416c835d0a9e02a40978bdf040a2d6c0468703064e339c4b581fb0fe100be012802f0072019405b82cb0a86153c48a88bf10d6012c5ef40b7804a00e46648039004a00bc66a9951193101960128cf0807300bc372803900ca0dbc5ed4065807a4e2493a815f047665144308c02807b0dcc0f04039817e00bc3728f41093e232c3c487ef0a860b2c01e402f805e00941f2402f80ca115411f8661007a103c1de846b1c9600e446688cb11a2081443593430f1a02dc301860501a21bdc469962d076200bc1ee974301625ed408d986301e63cb427b88e8816f2c2c1dd4065804a4e24165835d0a9e11541f2849f119a21ac1dd804b8912081201ec6df0096054c032832707762f442bb814f175a00f45ea40658dfa081419383bb316e2f42025c153047e012c4d883bd135a2f441b789b705b64ae44ae88cd01b632fc7798cc10cae01944e485b702ae07d401d830904da444a025c1530dfa05542fa80b7278e081406883ab0886195c0ab94f529060d740af804b07b9055e36086c90e5902de0a981550bf219842a1806501a22f541b789b70aee1cac466814f09d63bcc36086c9053e16dc01d4065847e1bdc01e88d32c5a0c24353403d8dee054c33086c9007a0ef41dd832702aa17d41d5840f269611d472583dd077e233c1ff811b2cad00f60a985430dfa00f41938bd1016e2f4a01ec6d305b21bdc32b8661007a2f441b789b70e56233427587eb1a6d00f617286c90dee1bf401280b702aa17d44698065199a0ec49a585772e8616241e8803d000621a20aac6610aee1ca20a9c025023d053e012811f29ea0d7437285432b565f4c46687eb10d6000c0a793c7040a2f4465f84c305b60c9c32b847330725fc20a7d4f506ba5f4c37e814f197e02dc665414fa9ea000ca418309047e195caee97f102fa079c334414b922241d20a4d54d086d051601f81a703763d1a0a1c58b2e86019a084c64d072d02fe1b982c104c649d40b58349017d006e228801a804b19fc01240078212001a006c00d000d003e0078006827304e400340b38166001a01bc037000d04f633f8350827719fc1834137843e001a09ad78f000d019e033800680b7016c00341318262001a097ca75000d04b67db80068253380c003411d91e6001a011c023000d046e33f8242822f643400341118cfe3222086d361000d041e08d8006820b316c00340ff8f22001a07ed955000d03e6486800681e34de400340ef9fbe001a075c67f28c5039e33f8ef881cb19fc75c407f8cfe01fa008c011000d038e25d800681c3605c00340dfafe6001a039c073000d035ecef800681ab5fec00340d3932e001a068c67f08f9032ec228006818f119c00340bd9b62001a054cc15000d026ebdc8006813350bc00340958cee001a049c675000d02363398006810f194c003407d8c9e001a03bc699000d01d634f800680e31bc40e84069880e009202ec15b15450166378817b02ee231c044845280a71624522403989e6045a012c025000e014ca85805906ea1ad4062858102de451c219952d1ead) (ReplayFast.packedGroup 6 0x103c3a0993b0882232cc8383ba807f0ae43478027821e103a012c37300310056003901d002a00fc0038027239e00942a683110a9e0812013c007002a108c1ee80250a9a01141ab8026808b40740034027800e005421183dd007e19142a1875911724aa4012854d1a42011200ac007004a153420783570c8a005405188bf1de663d48a38cd1004e153c1bb991f0076033c5e94015804e001c012854f0a9a103c1ab84510e961bc438884b9039e1b5401d84b302065c7400a92c10006171c8a38bd31d02049c0628288804f001c2078645004a153464f8a65004e1b8c2a1813d0eb622e495488a7008b4b048a3403f800e108c1ee80250a9a1914c7a9147007e4b0421183dd004a153432291cf0276156480e403f800e108c1ee8645004e081422880250a9a647c2c0835d0a761b940af94b8804f001c012854d08c6009c02284570b0214ec375815f007e108c1ee8645297101162318007004a15340228a65081e191496098f5228d009e1ae991f004e011600380250a9a002c2118111040a0f74276844132ce152c3718ed9117e048480e403f85ba327c207813d0dd6354201ec56b317100d6016801906e600cc01a9489009100d6897818b21e25b14714402d80320dfc0168035007a05dc484803d02de01a451d403d807a00b400c803506fe24240168069077228ea01ec02d039a0ee400c837300d255340618a3b02a100d600c803d02ee58c4aa6802d006a007c00181eb010600fc0758044807f006401e81772c6200d400f81eb01060734001808c807b00b40ae801906fe01a40168a3b1b6900b6034809d039a00641b9802d2ca258c401a801f06fe000c00e901b008e02ec0c2818703d6020c21a8075011603ac09182f507f900b6025801906fe00d4001837300d2013c0e6802d14ca00fc04182132b72162405d852f05620c340c3843500ea4be404584dd236e03dc02b8e83007a051c27a80c0807f0144016801906fe072c0e6804f00060dcc3a68085007e4d1c36086d305ce081ca7f84e507e601d47bc95b9003a13740d480a0807f00d400c837f0396073404283db00060dccb188209203601440168a65009e007c3a6862d0c6a095406b803f013e0aac1f883f71f2e022c27284dd1f5200f405a954d011e13dc77e8f3714520e02028c03500320dfc0e6804f00061b2426d934700b6035c00e914b007a0bcc110402d80d200b2027c03500d223ec265804f005a401a027c15900320dfc01a801f00060dcc3a6863b01de14041fc83fb003a00fc9a386c10b9e081c97c82f522965b14092403f8c5a0d1c14685cd070d00d600c837f00060dcc034874d006a58c439d80a51eca017c2838503268e1c5431a824b1c4a07c401f83e90bc65f2c11a863a807f006401a837f014a4d1c034800301ae0ee401f404b80d2162a023c0690b1100d600c837f000601a40b781cd006a162401fca3b0e76039c434403580ea21fc39d4019803200d4027804700621ad40b7817b02f2540c02c80810662074c0f5825d08ee487a00cc38b0096011c018806902de162451d803f00325224aa691c305ea408a027c047009e0204a4493410231013e0188047003e0e2c0bc8f2b0116007412f816f02f6123490f404ba682011e034834f0d6a012cbd58061009e011c10a8588808f0d3c35a804b2f5600d40308c17039a144c316834d05ce1b0402a825324ea00c40348185030e351c02383991e064a6c62c825d009e162c89c84c907963d244d18ecb086a350c7ab915520b1011e0258061069e1ad4bd580350a260144289863d0d6a012c1a686d300aa0e840e680e5008d012e28986350c5a0d34173834f24ea1d34025818b2d8a25640958079012d012e289954d084a2562023c081001e02541c5403180960d74032835d0096014c93a834d05ce00c4034835d012601741ad90450256521c0234053806251ec1ae805329120202029c06906ba012c04e803e809704fc01a803106ba01a403082bb0766007435a81d32f56017412f809a808f01fc1c2403184a20d74018839f010100c601882c5006a0d74034808129b60d3ca8186c902de05ac02392b100a602c2023c34f02de00d4163806903624d040254031816e0d74023838b2a060d3c12880bf006207340ed96a1069e05e40bd817702de01a41988a3b015d011e1ae8047039a076c064822d01010326a81834f04a202febb18dfc808f540c1a78251008d02de034938b0b11011e1c28feb008d02c62c38200808f011c1c24093812610bc1b58400815b108ca4288cf110220942b58661050a02e4802841b03ea1eea023c0471bf902a6127837a81471b94a0e409b9df606d4784409386e20dbc21c407daa323a6cac0406b8ae20584222870105c601ac0938361129a1fcc41c845a80ef108c3318825299a105a033d74324250126739947b014500360b0821d0c5d001e00e807d00ee01241bb947b000e019c532858126b2003462b98af001e019c62b837f02f2022c7e48f2f23ba097c11180c880fb001c0338a65009201dc2c09359001e00341c5976318ae495a03bc007001e01242c0800d012602a404d807d00ed02a605480808137019c1c38a650e921dcc1bb84ef18ae026a054c0490b0259f405480ad221d02a600780a92b720dfc04a851f2e4d02a60248067001e5edc2c097290715026ec6490ad21d256e40d48fc8812b))) (q (ReplayFast.packedGroup 6 0x41f280690266103ca2483c507ba009cba180b90ad201f41de95910b0266fa000c001019a04ca000c025000200140348cd48003003c002800100d200b40188cc917be05bc34683b9040a155c001866532ce230445c9301104a326479e95a1017208dc20d8add03ea07ec1df801f0082339a001c16f0d1a0814b18800500d200e45ef800315ba002467884f30aa64a22004c00515ba00cc78d832105b601cc4e18cde80070b2c00f824b2992021c05986c9006604742e4806e8003003c004800500d22b7403480050032000c2af851b1932162405c80012d8a3f42007c00500d22d6a004c069000a157c2a38edb1931001600980110ece0094016800f000a007c125823f01fe02ccb628033048a01bc0778131149624e42c5816903aa018c0f1400580360044016801d00660c843b38019004a005c3b1816f00621d340028b4f17a62b4465e870906b60b6c2bb89ef26ce08144668e431de6002200ec01100620094002801b169e2b44668866f0d51006e008801702de057c01280050ad600744318005169a5f7c5674017800a004400b85430062009400d8b4f15262c742b586e50211006e002801b17a60084551401b8cde0044016801b0316001400980170a8600c40129355119e23344659301104a20ec3c494e9005e15ac01a80d315a61b943a98a150c2200dc0148204806f126c24e929a806b150ca4a8004805f4a24568401b800a004c00880170a8600c4012801b0d1a0ee410285570dc6285400e88cf119a232c980882510761e24aaf875315262a8c568860d0c2200a6313803b1c4e2b2414b841d03f60efc0638ad4803b004401295872b262c7200dc01d002e06240088767003600f42c4803480370d6c0024017802200b40c7818d2bbe1852009c0170036001400986e5002200c4cb888cb0f121fbc2a18a11002e0064001802d004a1d343b3847900521bc41ad848d006e161c140802e806f1bc438a82a4802f004401880050dca05bc165868d0772150c1028557328a0cb45e94013802200c4009820500221a343b38589002e001400d997111961e2400982050052245400280110ece150c944848d005a00640b4824b0cae14f400193bf01b100a600286450cc200dc0084017800a006ccb888cb0f12004c10286f70c8a19840088029002e00de00f811504761aa424640178e9a390c14c850305ce553468e94ff029a01c4181854300da005c17a88da8053001400889152512150c568801f0a0601c200dc5773325004e00286610022004c2ab856b1bd215f42bf803b191605bc15f863733b5004e00880050dc665c446587890fde150c6f082cb065a32f2008c133000a366c099800506962f4a002c005081d0026ace803a800b0eec0088767000a1154255801f074e00941e2866f26aa233c46688810fd63bcc4358009001e00941e2801d01160ad415b825b05b61b7c6f984c3064e0bfc6dd84f501f5002624383a7007e0f12002c3bb00221c24009800526560ef44668ded05b63bcc10286f10012006c01283c50e661c4c38a83ab13d200ea00dc3bb00220ef46f682050e124cac46582db02661bc41de855d077600443b3847f161a010c4a6803b0a8610fca82954d0b1260da009c40f000a0ef41dd80111bda081408580111bda081437886a3107e1574384844501c60eac00983dc802300c41b18132800b1d9c00d800f002204b408380990dde02f403980751d620fdc002926b086a0f1c03d94be8023003c03a800f0ece004402280fd010e02cc06a8a61006e09e443f808307e600140f7873b149624e40149486808b0e441d381e5081e0eec3b383dd0ace011401d80472b7a5c4c2c58c7d024e41ba023c00f01c200cc02380e9230a292c0a18540808f003c1238143162901161ee866d081e159c00883910e3a11ac1d480450d82029c98894c70265011624180110e2a003c3a583c70e661cd46a098972e265dbc0748117015603d44c283a68037103c1dd801b008a0eac01383dd0e2a0b6c0568047078a4e2c099404786c6159c9ab88cf119a3bcc41286610e1202b41e2867b2a4a600c03b83bf03ea188420d831f035222d2022c40f008a1bbc23d83910bda12941ee404580361c54023401b8ece00ec02483ab008a081437880090035012638980490dde011a024c40f327623341dd87410722253c22082050de2011e399800989d6011c286850b0a060224207803b327623443dc88cb250a233477985630ece11ac1d4866107760b6c02483ab00960ef4346813306c60cf4004959d024e52ec0af844708920c8c19284c1037a07040fc88b50782071c04892be809704041ee4049877600ec3a08049077a11145d0894f077e537c1c840498e260eec207803b0ac61d9c346813306820d8cb2983a704ea0cf41c5812702da0dec2f584c0808f13ac2078741040a011c1d580490076158c383993b0882233441d9309077e0eeca6f894f0721012610286eb081e19840248479077a110c2ae8e790775012620783dd0ace009c389874b1a82552c283850909d61d9c33083bb0e125d9402681c30a860b2c311818d06823a040ff95e902da02a41c54047840a011401d8715081e0814375870507760b6c07683bd0e963504275821b0ad65214aa188d10f1a011c10284eb081e0f74ba1802730c6150c23686232bd23cfa023c1c3004e169a022c7050b5a) (q (ReplayFast.packedGroup 2 0x103c23583a928920f741e2807d037e107c01183908007001400083e500d204cc1dd8361000600ec0058009077a005400683c507ba5d0c015400d800a00041f28015081e4b041bb845509e2019a004c00500020f94034813306c2103c006806b0482115496083c48007001400083e500d204cc1dd82e3000a) (ReplayFast.packedGroup 1 0x200141f28003000e0ef41dd800b001200ea005c00500020f94034813300060eec1718007077a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38828 : (runProg 6 (evenMask 217) (s38828,get4 s38828 0) p38828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h38 h64 h78 h91 h94 h96 h102 h103 h112 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38828 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R (R Z7094 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z942,(R Z4552 u103 103),(R (R (R Z7762 u64 64) u94 94) u128 128),Z942⟩,⟨(R u53 Z1888 53),(R Z5482 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z172 68),Z3799,(R Z7238 u94 94),(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),Z4722,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2161,Z5583,Z2161,Z2161⟩,⟨Z2865,Z6470,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),Z4188,Z7438,(R u65 Z418 65)⟩,⟨(R u26 Z1313 26),Z5170,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2270,(R Z5717 u103 103),Z2270,Z2270⟩,⟨(R u57 Z3002 57),(R Z6738 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4398,Z7602,(R u78 Z687 78)⟩,⟨(R u96 Z1640 96),Z5277,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,Z5814,Z2439,Z2439⟩,⟨Z3317,Z6938,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R (R (R Z7136 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4584,(R Z7794 u116 116),(R u4 Z986 4)⟩,⟨Z2035,(R Z5505 u91 91),Z2035,Z2035⟩,⟨(R u53 Z2735 53),(R Z6194 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,Z7273,(R u65 Z218 65)⟩,⟨Z1163,(R Z5088 u91 91),Z1163,Z1163⟩,⟨Z2183,(R (R Z5666 u38 38) u102 102),Z2183,Z2183⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z6533 u94 94),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4228 u112 112),(R (R Z7478 u64 64) u128 128),Z493⟩,⟨Z1394,(R Z5212 u91 91),Z1394,Z1394⟩,⟨Z2313,(R Z5742 u103 103),Z2313,Z2313⟩,⟨Z3061,Z6831,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4475 u38 38) u102 102),(R (R Z7650 u94 94) u116 116),(R u15 Z712 15)⟩,⟨Z1706,Z5300,Z1706,Z1706⟩,⟨(R Z2475 u64 64),(R Z5838 u112 112),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,(R Z6982 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,Z7173,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4634,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u53 Z1038 53)⟩,⟨(R u57 Z2086 57),(R Z5533 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2753,Z6294,Z2753,Z2753⟩⟩,⟨⟨(R Z330 u103 103),Z3877,Z7302,(R Z330 u103 103)⟩,⟨(R u96 Z1210 96),Z5111,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2214,(R (R Z5682 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z6630,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4326 u91 91) u103 103),(R (R Z7511 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1471,Z5232,Z1471,Z1471⟩,⟨Z2347,(R Z5768 u112 112),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6899 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4496 u38 38) u102 102),Z7699,(R u15 Z731 15)⟩,⟨Z1773,(R (R Z5424 u91 91) u112 112),Z1773,Z1773⟩,⟨Z2582,Z5861,Z2582,Z2582⟩,⟨Z3472,Z7023,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,Z7197,(R u4 Z155 4)⟩,⟨Z1093,Z4683,Z1093,Z1093⟩,⟨Z2131,Z5556,Z2131,Z2131⟩,⟨(R u53 Z2808 53),(R Z6362 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4132 u91 91),Z7367,(R u68 Z366 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5144 u103 103),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2237,(R (R Z5698 u38 38) u102 102),Z2237,Z2237⟩,⟨(R u57 Z2951 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4358 u91 91),(R (R Z7551 u64 64) u128 128),(R u15 Z615 15)⟩,⟨(R u15 Z1565 15),(R (R Z5261 u103 103) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2406,Z5785,Z2406,Z2406⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u26 Z869 26),(R Z4518 u103 103),(R (R Z7729 u64 64) u128 128),(R u26 Z869 26)⟩,⟨(R u4 Z1827 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z5974,Z2659,Z2659⟩,⟨Z3547,Z7048,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R (R Z7106 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z4559,(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z964 u91 91)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5488 u91 91) u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2691,(R (R Z6100 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z180 1),Z3806,(R Z7248 u94 94),(R u1 Z180 1)⟩,⟨Z1135,Z4728,Z1135,Z1135⟩,⟨Z2166,(R (R (R Z5654 u38 38) u102 102) u103 103),Z2166,Z2166⟩,⟨(R Z2880 u64 64),(R (R Z6491 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4198,(R Z7444 u94 94),(R u65 Z427 65)⟩,⟨Z1346,(R Z5177 u112 112),Z1346,Z1346⟩,⟨Z2278,(R Z5724 u103 103),Z2278,Z2278⟩,⟨(R u57 Z3012 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4406,Z7620,(R u78 Z696 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5285 u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z5819 u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3331,Z6943,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7150 u116 116),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4594 u112 112),(R (R Z7807 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z2047,(R (R (R Z5521 u38 38) u102 102) u103 103),Z2047,Z2047⟩,⟨(R u117 Z2739 117),Z6218,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R (R Z7282 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1177,(R Z5094 u91 91),Z1177,Z1177⟩,⟨Z2187,(R (R Z5670 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u57 Z2918 57),(R Z6550 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,Z4236,Z7483,Z517⟩,⟨Z1403,(R Z5216 u91 91),Z1403,Z1403⟩,⟨Z2320,(R Z5748 u103 103),Z2320,Z2320⟩,⟨(R Z3074 u64 64),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4479 u38 38) u102 102),(R (R Z7672 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R Z1734 u38 38),Z5304,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2480 u64 64),(R Z5843 u112 112),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3412,(R Z6997 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,Z7180,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4652 u112 112),Z7837,(R u117 Z1056 117)⟩,⟨(R u57 Z2099 57),(R Z5539 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2758 53),Z6318,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R (R Z7306 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,(R (R Z5686 u38 38) u102 102),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z6646 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4336 u91 91),Z7516,(R u68 Z574 68)⟩,⟨Z1485,(R (R Z5248 u38 38) u102 102),Z1485,Z1485⟩,⟨Z2354,(R Z5773 u112 112),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6904,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4502 u38 38) u102 102),Z7708,(R (R Z784 u14 14) u32 32)⟩,⟨Z1789,(R Z5430 u91 91),Z1789,Z1789⟩,⟨(R Z2607 u116 116),Z5866,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3505,(R (R Z7030 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R (R Z7201 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1103,Z4692,Z1103,Z1103⟩,⟨Z2140,Z5563,Z2140,Z2140⟩,⟨(R u53 Z2818 53),(R Z6394 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4146 u103 103),(R (R Z7391 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5150 u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2241,(R (R Z5702 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R Z6700 u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4364 u91 91),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u78 Z632 78)⟩,⟨(R u15 Z1569 15),(R Z5265 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2410 15),(R Z5789 u112 112),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3232 u64 64),Z6924,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z903,(R (R Z4526 u103 103) u112 112),(R Z7735 u94 94),Z903⟩,⟨(R u4 Z1834 4),(R (R Z5460 u91 91) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2663 u116 116),(R Z5990 u94 94),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3564,Z7069,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7120,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4566,(R (R Z7781 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1986,(R (R Z5493 u91 91) u112 112),Z1986,Z1986⟩,⟨(R u53 Z2724 53),(R Z6130 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3827,Z7260,(R u1 Z187 1)⟩,⟨Z1151,Z5059,Z1151,Z1151⟩,⟨Z2174,(R (R (R Z5658 u38 38) u102 102) u103 103),Z2174,Z2174⟩,⟨(R Z2884 u64 64),Z6501,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z436,(R Z4210 u103 103),Z7456,Z436⟩,⟨Z1352,Z5184,Z1352,Z1352⟩,⟨(R Z2290 u112 112),(R Z5730 u103 103),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 Z3026 121),Z6803,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4414,(R (R Z7629 u64 64) u128 128),(R (R u78 Z703 78) u94 94)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨Z2458,Z5826,Z2458,Z2458⟩,⟨Z3341,(R Z6949 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7160,Z35⟩,⟨(R u68 Z1010 68),Z4606,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u68 Z1010 68)⟩,⟨(R Z2056 u38 38),(R (R (R Z5525 u38 38) u102 102) u112 112),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2743 117),(R Z6254 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3862,(R (R Z7289 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1181,(R Z5101 u91 91),Z1181,Z1181⟩,⟨Z2191,(R (R Z5674 u38 38) u102 102),Z2191,Z2191⟩,⟨(R u57 Z2926 57),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4246,(R (R (R Z7488 u64 64) u116 116) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),(R Z5221 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2325,Z5757,Z2325,Z2325⟩,⟨Z3094,Z6878,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4483 u38 38) u102 102),(R (R Z7684 u64 64) u128 128),(R u15 Z720 15)⟩,⟨Z1746,Z5309,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5849 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7003,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,Z7185,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4660 u112 112),Z7843,(R u117 Z1064 117)⟩,⟨(R u121 Z2115 121),(R Z5544 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2781 117),Z6334,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,Z7337,(R u4 Z345 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z5131 u38 38) u102 102) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,(R (R (R Z5690 u38 38) u102 102) u112 112),Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z6658,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4343 u91 91) u112 112),(R Z7522 u94 94),(R u68 Z583 68)⟩,⟨(R Z1498 u94 94),(R (R Z5252 u38 38) u102 102),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u78 Z2384 78),Z5777,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3175,Z6908,Z3175,Z3175⟩⟩,⟨⟨Z833,(R (R Z4506 u38 38) u102 102),(R (R Z7717 u64 64) u128 128),Z833⟩,⟨(R Z1813 u103 103),(R (R (R Z5446 u38 38) u91 91) u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2611,Z5871,Z2611,Z2611⟩,⟨Z3534,(R (R Z7035 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R (R Z7214 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨Z2147,(R Z5568 u112 112),Z2147,Z2147⟩,⟨(R u53 Z2822 53),Z6406,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,(R Z4162 u112 112),(R (R Z7396 u64 64) u128 128),Z384⟩,⟨(R u26 Z1296 26),Z5156,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2248,(R (R Z5706 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u121 Z2975 121),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z644,(R (R Z4376 u38 38) u102 102),Z7582,Z644⟩,⟨(R u15 Z1573 15),Z5269,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2414 15),(R Z5796 u112 112),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3237,Z6929,Z3237,Z3237⟩⟩,⟨⟨(R Z915 u90 90),(R Z4536 u103 103),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z915 u90 90)⟩,⟨(R u68 Z1848 68),(R Z5467 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6010,Z2669,Z2669⟩,⟨Z3572,Z7079,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7127 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4574,(R Z7789 u116 116),(R u4 Z978 4)⟩,⟨Z2001,(R Z5500 u91 91),Z2001,Z2001⟩,⟨(R u53 Z2728 53),(R Z6162 u116 116),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3832,(R (R Z7264 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1156,Z5069,Z1156,Z1156⟩,⟨Z2178,(R (R (R Z5662 u38 38) u102 102) u103 103),Z2178,Z2178⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z6526 u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z4218,(R (R Z7473 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨(R Z2294 u112 112),(R (R Z5734 u103 103) u112 112),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u121 Z3037 121),Z6818,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4471 u38 38) u102 102) u103 103),Z7635,(R u15 Z708 15)⟩,⟨(R u65 Z1689 65),(R Z5296 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z5834,Z2465,Z2465⟩,⟨Z3355,(R (R Z6970 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,Z7167,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4622 u112 112),(R (R Z7826 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5529 u38 38) u102 102),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2748 117),Z6278,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3873,(R Z7297 u94 94),(R u15 Z301 15)⟩,⟨Z1186,Z5106,Z1186,Z1186⟩,⟨Z2204,(R (R Z5678 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u121 Z2930 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4314 u91 91),(R (R Z7500 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1450,Z5227,Z1450,Z1450⟩,⟨Z2342,Z5762,Z2342,Z2342⟩,⟨(R Z3102 u116 116),Z6886,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4490 u38 38) u102 102),(R Z7689 u94 94),(R u15 Z724 15)⟩,⟨Z1762,(R (R Z5420 u91 91) u103 103),Z1762,Z1762⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨Z3465,(R Z7007 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3756,(R Z7192 u94 94),(R u4 Z146 4)⟩,⟨Z1081,Z4674,(R (R Z7850 u64 64) u128 128),Z1081⟩,⟨(R u121 Z2123 121),Z5550,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2788 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3935,(R Z7359 u94 94),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5135 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2233,(R (R Z5694 u38 38) u102 102),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6673,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4350 u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 Z590 68)⟩,⟨Z1509,(R (R Z5256 u38 38) u102 102),Z1509,Z1509⟩,⟨Z2402,Z5781,Z2402,Z2402⟩,⟨(R Z3182 u64 64),Z6912,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4510 u38 38) u102 102),Z7723,(R u65 Z851 65)⟩,⟨(R Z1817 u103 103),(R (R (R Z5450 u38 38) u91 91) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2634,Z5958,Z2634,Z2634⟩,⟨Z3540,Z7042,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R Z7228 u94 94),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),Z4714,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2156,Z5574,Z2156,Z2156⟩,⟨(R u117 Z2843 117),(R Z6442 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4174,(R (R Z7422 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u26 Z1305 26),Z5163,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2264,(R Z5713 u103 103),Z2264,Z2264⟩,⟨(R Z2998 u90 90),Z6725,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u78 Z680 78),Z4386,(R Z7593 u94 94),(R u78 Z680 78)⟩,⟨Z1594,Z5273,Z1594,Z1594⟩,⟨Z2418,(R Z5801 u112 112),Z2418,Z2418⟩,⟨(R Z3259 u128 128),Z6934,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z932,(R Z4543 u103 103),(R Z7751 u94 94),Z932⟩,⟨(R u68 Z1859 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R (R Z6026 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3579,Z7087,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7096,(R u1 Z9 1)⟩,⟨Z944,Z4554,(R Z7763 u94 94),Z944⟩,⟨(R u53 Z1891 53),(R Z5485 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2683,Z6086,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3801,Z7242,(R u68 Z173 68)⟩,⟨Z1129,Z4724,Z1129,Z1129⟩,⟨Z2162,Z5584,Z2162,Z2162⟩,⟨Z2871,(R Z6486 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z421 65),(R Z4194 u91 91),Z7439,(R u65 Z421 65)⟩,⟨Z1342,(R Z5172 u112 112),Z1342,Z1342⟩,⟨Z2271,(R (R Z5718 u103 103) u112 112),Z2271,Z2271⟩,⟨(R u57 Z3003 57),Z6740,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4400,(R (R Z7604 u64 64) u128 128),(R u78 Z689 78)⟩,⟨(R u96 Z1649 96),(R Z5278 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z5815,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z7142,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4586,(R (R Z7795 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z2038,(R Z5506 u91 91),Z2038,Z2038⟩,⟨(R u53 Z2736 53),Z6210,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R (R Z7277 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1165,(R (R (R Z5090 u38 38) u91 91) u102 102),Z1165,Z1165⟩,⟨Z2184,(R (R Z5667 u38 38) u102 102),Z2184,Z2184⟩,⟨(R u57 Z2914 57),(R Z6534 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4230,Z7479,(R u15 Z500 15)⟩,⟨(R u26 Z1396 26),(R Z5213 u91 91),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2316,(R Z5743 u103 103),Z2316,Z2316⟩,⟨Z3068,(R (R Z6838 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4476 u38 38) u102 102),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u15 Z713 15)⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨(R Z2477 u64 64),(R Z5839 u112 112),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3376,Z6989,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3726,Z7176,Z88⟩,⟨(R u53 Z1041 53),Z4638,Z7833,(R u53 Z1041 53)⟩,⟨(R u57 Z2089 57),(R (R Z5535 u103 103) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2754 53),Z6298,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3878,Z7303,(R (R Z332 u79 79) u103 103)⟩,⟨Z1212,Z5112,Z1212,Z1212⟩,⟨Z2215,(R (R Z5683 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u121 Z2935 121),Z6634,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4328 u91 91) u103 103),(R Z7512 u94 94),(R u4 Z563 4)⟩,⟨Z1472,Z5233,Z1472,Z1472⟩,⟨Z2348,(R Z5769 u112 112),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4498 u38 38) u102 102),Z7702,Z758⟩,⟨Z1782,(R Z5425 u91 91),Z1782,Z1782⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3477,Z7024,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,Z7198,(R u4 Z157 4)⟩,⟨Z1098,Z4686,Z1098,Z1098⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨(R u53 Z2809 53),Z6374,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4134,(R Z7368 u116 116),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5146 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R (R Z5699 u38 38) u102 102),Z2238,Z2238⟩,⟨(R u57 Z2952 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,(R Z4359 u91 91),(R (R Z7556 u64 64) u128 128),Z618⟩,⟨Z1566,(R Z5262 u103 103),Z1566,Z1566⟩,⟨Z2407,Z5786,Z2407,Z2407⟩,⟨(R (R Z3208 u94 94) u128 128),Z6917,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u26 Z879 26),(R Z4520 u103 103),(R Z7730 u116 116),(R u26 Z879 26)⟩,⟨(R u4 Z1828 4),(R (R Z5456 u91 91) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2660 u116 116),Z5978,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3548,Z7050,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R (R Z7117 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z966,Z4560,(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),Z966⟩,⟨Z1981,(R (R Z5489 u91 91) u112 112),Z1981,Z1981⟩,⟨Z2692,Z6110,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z181 1),Z3809,(R Z7254 u94 94),(R u1 Z181 1)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z2167,(R (R (R Z5655 u38 38) u102 102) u103 103),Z2167,Z2167⟩,⟨(R Z2881 u64 64),(R (R Z6492 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R Z7450 u94 94),(R u65 Z428 65)⟩,⟨Z1347,Z5179,Z1347,Z1347⟩,⟨Z2282,(R (R Z5725 u103 103) u112 112),Z2282,Z2282⟩,⟨(R u57 Z3013 57),Z6787,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4408,(R (R Z7622 u64 64) u128 128),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5287,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z5821 u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3335,(R Z6944 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R (R Z7151 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4598,(R (R Z7811 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z2050,(R (R Z5522 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u117 Z2740 117),(R Z6226 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3859,Z7284,(R (R Z250 u14 14) u38 38)⟩,⟨Z1178,(R (R Z5095 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2188,(R (R Z5671 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u57 Z2920 57),(R Z6553 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4238,(R (R Z7485 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1404,(R Z5217 u91 91),Z1404,Z1404⟩,⟨Z2321,(R Z5750 u103 103),Z2321,Z2321⟩,⟨(R Z3075 u64 64),(R (R Z6855 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4480 u38 38) u102 102),(R (R Z7677 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R Z1735 u38 38),Z5305,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5845 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z6998 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,Z7182,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4654 u112 112),(R (R Z7839 u64 64) u128 128),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),(R Z5540 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z6322,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R (R Z7319 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R (R Z5128 u38 38) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,(R (R (R Z5687 u38 38) u102 102) u112 112),Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4338 u91 91),Z7517,(R u68 Z577 68)⟩,⟨(R Z1495 u94 94),(R (R Z5249 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2360,Z5774,Z2360,Z2360⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6905,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4503 u38 38) u102 102),(R (R Z7711 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1793,(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),Z1793,Z1793⟩,⟨(R Z2608 u116 116),Z5867,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3527,Z7031,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,Z7202,(R u68 Z161 68)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z2141,Z5564,Z2141,Z2141⟩,⟨(R u53 Z2819 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4148 u103 103),Z7392,(R u68 Z377 68)⟩,⟨(R u26 Z1289 26),Z5153,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2242,(R (R Z5703 u38 38) u102 102),Z2242,Z2242⟩,⟨(R u57 (R u26 Z2956 26) 57),(R Z6702 u116 116),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4366 u91 91),(R Z7576 u116 116),(R u78 Z633 78)⟩,⟨(R u15 Z1570 15),(R Z5266 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2411 15),Z5792,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3233 u64 64),Z6926,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4528 u103 103) u112 112),(R Z7736 u94 94),(R Z911 u90 90)⟩,⟨(R u4 Z1836 4),(R (R Z5461 u91 91) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩,⟨Z3566,Z7071,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7122,(R u65 Z20 65)⟩,⟨Z970,Z4567,Z7782,Z970⟩,⟨Z1990,(R Z5496 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2725 53),Z6142,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,Z7261,(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5061 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2175,(R (R (R Z5659 u38 38) u102 102) u103 103),Z2175,Z2175⟩,⟨Z2895,Z6506,Z2895,Z2895⟩⟩,⟨⟨Z440,(R Z4212 u103 103),Z7457,Z440⟩,⟨Z1353,Z5186,Z1353,Z1353⟩,⟨(R Z2291 u112 112),(R Z5731 u103 103),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u121 Z3027 121),(R (R Z6805 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4418,(R (R Z7631 u64 64) u128 128),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5291,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z5828,Z2459,Z2459⟩,⟨Z3351,(R Z6957 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4610,Z7820,(R u68 Z1013 68)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5526 u38 38) u102 102),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2744 117),Z6266,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3863,(R Z7290 u116 116),(R u78 Z268 78)⟩,⟨Z1182,(R (R Z5103 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2195,(R (R Z5675 u38 38) u102 102),Z2195,Z2195⟩,⟨(R u57 Z2927 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4248,(R Z7491 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R (R Z5223 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2328,Z5759,Z2328,Z2328⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z6880 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4484 u38 38) u102 102),(R (R Z7686 u64 64) u128 128),(R u15 Z721 15)⟩,⟨Z1752,Z5310,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5851 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z7004,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7186 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4665 u112 112),(R (R Z7845 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),Z5545,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2783 117),Z6338,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R (R Z7342 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R (R Z5132 u38 38) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,(R (R (R Z5691 u38 38) u102 102) u112 112),Z2228,Z2228⟩,⟨(R u121 Z2944 121),Z6662,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4344 u91 91) u112 112),(R Z7525 u94 94),(R u68 Z586 68)⟩,⟨Z1499,(R (R Z5253 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u78 Z2393 78),Z5778,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R Z3179 u64 64),Z6909,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4507 u38 38) u102 102),Z7718,(R u65 Z840 65)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2613,Z5872,Z2613,Z2613⟩,⟨Z3536,(R (R (R Z7036 u64 64) u116 116) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R Z7217 u94 94),(R u68 Z165 68)⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z2149,(R Z5570 u112 112),Z2149,Z2149⟩,⟨(R u117 Z2833 117),(R Z6410 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z4166,(R (R (R Z7397 u64 64) u116 116) u128 128),Z387⟩,⟨(R u26 Z1299 26),(R Z5158 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2254,(R (R Z5707 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u121 Z2977 121),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,(R Z4378 u103 103),(R (R Z7587 u64 64) u128 128),Z645⟩,⟨(R u96 Z1581 96),(R Z5270 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2415,(R Z5797 u112 112),Z2415,Z2415⟩,⟨Z3256,(R Z6930 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z916 u90 90),(R Z4538 u103 103),(R Z7745 u94 94),(R Z916 u90 90)⟩,⟨(R u68 Z1851 68),(R Z5469 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6014,Z2670,Z2670⟩,⟨Z3574,(R (R Z7081 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7128 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4578,(R (R Z7790 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z2002,(R Z5501 u91 91),Z2002,Z2002⟩,⟨(R u53 Z2729 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3833,Z7267,(R u65 Z212 65)⟩,⟨Z1158,Z5070,Z1158,Z1158⟩,⟨Z2180,(R (R Z5663 u38 38) u102 102),Z2180,Z2180⟩,⟨(R Z2908 u116 116),(R (R Z6529 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z473 78),Z4220,Z7474,(R u78 Z473 78)⟩,⟨Z1364,(R Z5208 u91 91),Z1364,Z1364⟩,⟨Z2295,(R (R Z5736 u103 103) u112 112),Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z6826,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4472 u38 38) u102 102) u103 103),(R (R Z7642 u64 64) u128 128),(R u15 Z709 15)⟩,⟨(R u65 Z1692 65),(R Z5297 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z5835,Z2467,Z2467⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R (R Z7169 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4624 u112 112),Z7827,(R u53 Z1030 53)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z5530 u38 38) u102 102),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2750 117),(R Z6286 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z3874,Z7298,Z304⟩,⟨(R Z1203 u32 32),Z5107,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,(R (R Z5679 u38 38) u102 102),Z2210,Z2210⟩,⟨(R u121 Z2931 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4316 u91 91),Z7501,(R u4 Z555 4)⟩,⟨Z1455,(R Z5228 u112 112),Z1455,Z1455⟩,⟨Z2344,Z5763,Z2344,Z2344⟩,⟨(R (R Z3103 u116 116) u128 128),Z6888,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4492 u38 38) u102 102),(R Z7691 u94 94),(R u15 Z725 15)⟩,⟨(R Z1763 u102 102),(R Z5421 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2572,Z5858,Z2572,Z2572⟩,⟨Z3467,(R (R Z7008 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3758,Z7193,(R u4 Z147 4)⟩,⟨Z1087,Z4676,(R (R (R Z7851 u64 64) u116 116) u128 128),Z1087⟩,⟨(R u121 Z2125 121),(R Z5552 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2805 u102 102),Z6350,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z353 4),Z4122,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z353 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5136 u38 38) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2234,(R (R Z5695 u38 38) u102 102),Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z6674,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4352 u91 91),Z7531,(R u68 Z592 68)⟩,⟨(R u26 Z1518 26),(R (R Z5257 u38 38) u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2403,Z5782,Z2403,Z2403⟩,⟨Z3183,Z6913,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4511 u38 38) u102 102),Z7724,(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1818,Z1818⟩,⟨Z2635,Z5962,Z2635,Z2635⟩,⟨Z3542,Z7044,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,Z7229,(R u68 Z169 68)⟩,⟨Z1125,Z4716,Z1125,Z1125⟩,⟨Z2157,Z5575,Z2157,Z2157⟩,⟨(R u117 Z2845 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4178,Z7428,(R u1 Z396 1)⟩,⟨(R u26 Z1310 26),(R Z5165 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2266,(R Z5714 u103 103),Z2266,Z2266⟩,⟨Z2999,(R (R Z6730 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z682 78),Z4388,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u78 Z682 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5274,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u15 Z2419 15),Z5805,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3260 u128 128),Z6935,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z935,(R Z4544 u103 103),(R (R (R Z7753 u64 64) u94 94) u128 128),Z935⟩,⟨(R u68 Z1862 68),(R Z5477 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,(R (R Z6028 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3583,Z7089,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3593,Z7098,(R u1 Z11 1)⟩,⟨Z950,Z4557,(R (R (R Z7765 u64 64) u94 94) u128 128),Z950⟩,⟨(R u117 Z1914 117),(R Z5486 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z6094 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z174 68),Z3803,Z7245,(R u68 Z174 68)⟩,⟨Z1132,Z4726,Z1132,Z1132⟩,⟨Z2163,Z5586,Z2163,Z2163⟩,⟨Z2875,(R (R Z6489 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z422 65),(R Z4196 u91 91),Z7441,(R u65 Z422 65)⟩,⟨Z1343,(R Z5174 u112 112),Z1343,Z1343⟩,⟨Z2272,(R Z5721 u103 103),Z2272,Z2272⟩,⟨(R u57 Z3010 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4402,Z7613,(R u78 Z691 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5281,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z5817 u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3325,Z6941,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7144 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4587,(R (R (R Z7796 u64 64) u116 116) u128 128),(R u4 Z989 4)⟩,⟨Z2039,(R Z5507 u91 91),Z2039,Z2039⟩,⟨(R u117 Z2737 117),Z6213,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z3841,Z7278,Z225⟩,⟨Z1172,(R (R Z5091 u91 91) u103 103),Z1172,Z1172⟩,⟨Z2185,(R (R Z5668 u38 38) u102 102),Z2185,Z2185⟩,⟨(R u57 Z2916 57),(R Z6542 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,Z4232,Z7480,Z503⟩,⟨(R u26 Z1397 26),(R Z5214 u91 91),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2318,(R Z5744 u103 103),Z2318,Z2318⟩,⟨Z3072,(R Z6845 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4477 u38 38) u102 102),(R (R Z7659 u64 64) u128 128),(R u15 Z714 15)⟩,⟨Z1720,Z5302,Z1720,Z1720⟩,⟨(R Z2478 u64 64),(R Z5841 u112 112),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3380,(R (R Z6991 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R Z7178 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4642,Z7834,(R u53 Z1043 53)⟩,⟨(R u57 Z2095 57),(R Z5536 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2755 53),Z6302,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3879,Z7304,(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),Z5113,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,(R (R Z5684 u38 38) u102 102),Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z6638,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4330 u91 91),Z7513,(R u4 Z564 4)⟩,⟨Z1473,Z5234,Z1473,Z1473⟩,⟨Z2349,(R Z5770 u112 112),Z2349,Z2349⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6901,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4500 u38 38) u102 102),(R (R Z7704 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1787,(R Z5428 u91 91),Z1787,Z1787⟩,⟨Z2605,Z5864,Z2605,Z2605⟩,⟨Z3498,(R (R Z7026 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,Z7199,(R u4 Z158 4)⟩,⟨Z1099,Z4688,Z1099,Z1099⟩,⟨Z2137,(R Z5559 u112 112),Z2137,Z2137⟩,⟨(R u53 Z2810 53),Z6382,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4142 u38 38) u102 102),(R (R Z7369 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5148,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R (R Z5700 u38 38) u102 102),Z2239,Z2239⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z6688 u64 64) u128 128),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z619,(R Z4360 u91 91),(R (R Z7560 u64 64) u128 128),Z619⟩,⟨(R u15 Z1567 15),(R Z5263 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2408 15),Z5787,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3209 u94 94),Z6920,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4522 u103 103),(R (R Z7731 u64 64) u128 128),(R u26 Z882 26)⟩,⟨(R u4 Z1831 4),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2661 u116 116),Z5982,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3550,(R (R Z7052 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R Z7118 u94 94),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z4562 u112 112),Z7777,(R Z967 u91 91)⟩,⟨Z1982,(R (R Z5490 u91 91) u112 112),Z1982,Z1982⟩,⟨(R u53 Z2721 53),Z6114,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3823,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u1 Z182 1)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨Z2169,(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),Z2169,Z2169⟩,⟨Z2882,(R Z6493 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4206 u38 38) u102 102),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z430 65)⟩,⟨Z1348,Z5182,Z1348,Z1348⟩,⟨Z2284,(R Z5728 u103 103),Z2284,Z2284⟩,⟨(R u57 Z3014 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4410,(R (R Z7626 u64 64) u128 128),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5288,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2455,(R Z5822 u112 112),Z2455,Z2455⟩,⟨Z3337,(R (R Z6945 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R (R Z7157 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4599,Z7812,(R u68 Z1004 68)⟩,⟨(R Z2052 u38 38),(R (R Z5523 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2741 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3860,(R (R Z7286 u64 64) u128 128),(R (R Z253 u14 14) u38 38)⟩,⟨Z1179,(R Z5099 u91 91),Z1179,Z1179⟩,⟨Z2189,(R (R Z5672 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z6558 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4240,(R Z7486 u116 116),(R Z541 u79 79)⟩,⟨(R u26 Z1410 26),(R Z5219 u91 91),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2322,(R Z5751 u103 103),Z2322,Z2322⟩,⟨Z3076,(R (R Z6873 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4481 u38 38) u102 102),(R (R Z7681 u64 64) u128 128),(R u15 Z718 15)⟩,⟨Z1736,Z5306,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5846 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R (R Z6999 u94 94) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3733,Z7183,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4656 u112 112),(R (R Z7841 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨(R u57 Z2102 57),(R Z5541 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2762 53),Z6326,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R (R Z7331 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5129 u38 38) u102 102),Z1221,Z1221⟩,⟨Z2222,(R (R (R Z5688 u38 38) u102 102) u112 112),Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4341 u91 91) u112 112),(R Z7520 u116 116),(R u68 Z580 68)⟩,⟨(R Z1496 u94 94),(R (R Z5250 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2380,Z5775,Z2380,Z2380⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6906,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4504 u38 38) u102 102),Z7712,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1799,(R (R (R Z5444 u38 38) u91 91) u102 102),Z1799,Z1799⟩,⟨(R Z2609 u116 116),Z5868,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3530,(R (R Z7033 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R Z7205 u94 94),(R u68 Z162 68)⟩,⟨Z1108,Z4698,Z1108,Z1108⟩,⟨Z2143,(R Z5566 u112 112),Z2143,Z2143⟩,⟨(R u53 Z2820 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4150,(R (R Z7394 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u26 Z1290 26),Z5154,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2243,(R (R Z5704 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u121 Z2973 121),(R (R Z6706 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4368 u91 91),(R (R Z7577 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1571,(R Z5267 u103 103),Z1571,Z1571⟩,⟨Z2412,Z5794,Z2412,Z2412⟩,⟨(R Z3234 u64 64),Z6927,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z913,(R Z4530 u103 103),(R Z7738 u94 94),Z913⟩,⟨(R u4 Z1837 4),(R (R Z5462 u91 91) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,Z6002,Z2667,Z2667⟩,⟨Z3568,Z7076,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7123,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4570,(R (R Z7786 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1995,(R Z5497 u91 91),Z1995,Z1995⟩,⟨(R u53 Z2726 53),Z6146,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,Z7262,(R u65 Z206 65)⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨Z2176,(R (R (R Z5660 u38 38) u102 102) u103 103),Z2176,Z2176⟩,⟨Z2901,Z6510,Z2901,Z2901⟩⟩,⟨⟨(R u26 Z450 26),Z4214,Z7458,(R u26 Z450 26)⟩,⟨Z1358,Z5189,Z1358,Z1358⟩,⟨Z2292,(R (R Z5732 u103 103) u112 112),Z2292,Z2292⟩,⟨(R u121 Z3028 121),(R Z6808 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4420,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u15 Z706 15)⟩,⟨(R u1 Z1668 1),(R Z5293 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,Z5830,Z2461,Z2461⟩,⟨Z3352,(R (R Z6958 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,Z7164,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1018 u116 116),Z4616,(R (R Z7822 u64 64) u128 128),(R Z1018 u116 116)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5527 u38 38) u102 102),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2745 117),Z6270,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3866,(R (R Z7291 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1183,(R Z5104 u103 103),Z1183,Z1183⟩,⟨Z2196,(R (R Z5676 u38 38) u102 102),Z2196,Z2196⟩,⟨(R u57 Z2928 57),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,Z7492,(R u4 Z548 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5224 u103 103),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2334,Z5760,Z2334,Z2334⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z6882 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4486 u38 38) u102 102) u112 112),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u15 Z722 15)⟩,⟨(R Z1760 u102 102),Z5312,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5852 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7005,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3739,(R (R Z7187 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z4666 u112 112),(R (R Z7847 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u121 Z2119 121),Z5547,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2784 117),(R Z6342 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3914 u91 91),(R (R Z7352 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R (R Z5133 u38 38) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,(R (R (R Z5692 u38 38) u102 102) u112 112),Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R Z6666 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4346 u91 91),(R Z7526 u94 94),(R u68 Z587 68)⟩,⟨(R u26 Z1505 26),(R (R Z5254 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2395 u102 102) u112 112),Z5779,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3180 u64 64),Z6910,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4508 u38 38) u102 102),Z7720,(R u65 Z845 65)⟩,⟨Z1815,(R (R (R Z5448 u38 38) u91 91) u102 102),Z1815,Z1815⟩,⟨Z2622,Z5895,Z2622,Z2622⟩,⟨Z3538,Z7038,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,Z7221,(R u68 Z166 68)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨Z2151,(R Z5571 u112 112),Z2151,Z2151⟩,⟨(R u117 Z2834 117),Z6422,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,Z7400,(R u1 Z389 1)⟩,⟨(R u26 Z1300 26),Z5161,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2259,(R Z5709 u103 103),Z2259,Z2259⟩,⟨(R u121 Z2978 121),Z6716,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4380 u103 103),(R Z7588 u94 94),(R Z651 u79 79)⟩,⟨(R u96 Z1583 96),Z5271,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2416 15),(R Z5798 u112 112),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3257,(R (R Z6931 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z917,(R Z4540 u103 103),(R (R Z7746 u94 94) u116 116),Z917⟩,⟨(R u68 Z1853 68),(R Z5471 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z6018,Z2671,Z2671⟩,⟨Z3575,(R Z7085 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7131 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4579,Z7791,(R u4 Z982 4)⟩,⟨Z2003,(R Z5502 u91 91),Z2003,Z2003⟩,⟨(R u53 Z2731 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3835,Z7269,(R u65 Z213 65)⟩,⟨Z1160,Z5071,Z1160,Z1160⟩,⟨Z2181,(R (R Z5664 u38 38) u102 102),Z2181,Z2181⟩,⟨(R Z2909 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z479 78),Z4224,Z7475,(R u78 Z479 78)⟩,⟨Z1365,(R (R (R Z5210 u38 38) u91 91) u102 102),Z1365,Z1365⟩,⟨Z2299,(R (R Z5737 u103 103) u112 112),Z2299,Z2299⟩,⟨Z3052,(R (R Z6828 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4473 u38 38) u102 102),(R Z7648 u94 94),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),Z5298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2469,Z5836,Z2469,Z2469⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R (R Z7171 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4626,(R (R Z7829 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5531 u38 38) u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2751 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,Z7299,(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z5108 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,(R (R (R Z5680 u38 38) u102 102) u112 112),Z2212,Z2212⟩,⟨(R u121 Z2932 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4322 u38 38) u91 91) u102 102),Z7509,(R u4 Z557 4)⟩,⟨Z1469,Z5229,Z1469,Z1469⟩,⟨Z2345,Z5764,Z2345,Z2345⟩,⟨(R (R Z3104 u116 116) u128 128),Z6893,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4493 u38 38) u102 102),(R (R Z7695 u94 94) u116 116),(R u15 Z728 15)⟩,⟨(R Z1764 u102 102),(R Z5422 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2576,Z5859,Z2576,Z2576⟩,⟨Z3470,(R (R Z7015 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,Z7194,(R u4 Z153 4)⟩,⟨Z1088,Z4678,(R (R (R Z7852 u64 64) u116 116) u128 128),Z1088⟩,⟨(R u121 Z2126 121),Z5553,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,Z6354,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),Z4124,Z7364,(R u68 Z361 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5137 u38 38) u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2235,(R (R Z5696 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u57 Z2949 57),Z6678,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z595,(R Z4354 u91 91),Z7536,Z595⟩,⟨Z1553,(R Z5258 u103 103),Z1553,Z1553⟩,⟨Z2404,Z5783,Z2404,Z2404⟩,⟨(R Z3205 u128 128),Z6914,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z859,(R (R Z4512 u38 38) u102 102),(R (R Z7726 u64 64) u128 128),Z859⟩,⟨(R u4 Z1822 4),(R (R (R Z5452 u38 38) u91 91) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z5966,Z2639,Z2639⟩,⟨Z3543,Z7045,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3793,Z7232,(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),Z4718,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2158,Z5576,Z2158,Z2158⟩,⟨(R u117 Z2847 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R (R Z7433 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u26 Z1311 26),Z5168,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2267,(R Z5715 u103 103),Z2267,Z2267⟩,⟨(R u57 Z3000 57),Z6734,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4393 u112 112),Z7599,(R u78 Z683 78)⟩,⟨(R u96 Z1637 96),Z5275,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2420 15),Z5807,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3261 u128 128),(R Z6936 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z940,(R Z4546 u103 103),(R (R (R Z7758 u64 64) u94 94) u128 128),Z940⟩,⟨Z1871,(R Z5479 u91 91),Z1871,Z1871⟩,⟨Z2679,Z6054,Z2679,Z2679⟩,⟨Z3585,Z7090,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7099,(R u1 Z12 1)⟩,⟨Z956,Z4558,(R (R Z7766 u94 94) u116 116),Z956⟩,⟨(R u117 Z1917 117),(R Z5487 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2690,(R (R Z6098 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z176 1),Z3805,(R (R Z7247 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1134,Z4727,Z1134,Z1134⟩,⟨Z2164,(R (R (R Z5653 u38 38) u102 102) u103 103),Z2164,Z2164⟩,⟨Z2878,(R (R Z6490 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4197,(R (R Z7443 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1344,(R Z5176 u112 112),Z1344,Z1344⟩,⟨Z2276,(R Z5723 u103 103),Z2276,Z2276⟩,⟨(R u57 Z3011 57),Z6761,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4404,(R (R Z7617 u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5283,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z5818 u112 112),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3327,Z6942,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7145,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4590,(R (R Z7802 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z2040,(R Z5508 u91 91),Z2040,Z2040⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z3854,Z7280,Z228⟩,⟨Z1176,(R Z5092 u91 91),Z1176,Z1176⟩,⟨Z2186,(R (R Z5669 u38 38) u102 102),Z2186,Z2186⟩,⟨(R u57 Z2917 57),(R Z6546 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4234,(R (R Z7482 u64 64) u128 128),(R u15 Z512 15)⟩,⟨(R u26 Z1398 26),(R (R Z5215 u91 91) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2319,(R Z5745 u103 103),Z2319,Z2319⟩,⟨(R Z3073 u64 64),(R (R Z6846 u94 94) u116 116),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4478 u38 38) u102 102),(R (R Z7666 u64 64) u128 128),(R u15 Z715 15)⟩,⟨Z1726,Z5303,Z1726,Z1726⟩,⟨(R Z2479 u64 64),(R Z5842 u112 112),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3382,(R Z6992 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7179,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z4644,(R (R Z7836 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨(R u57 Z2097 57),(R Z5538 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2757 53),(R Z6310 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z3880,(R Z7305 u116 116),Z334⟩,⟨(R u96 Z1216 96),Z5114,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,(R (R Z5685 u38 38) u102 102),Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z6642,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4334 u91 91),Z7514,(R u4 Z566 4)⟩,⟨Z1484,(R (R (R Z5247 u38 38) u102 102) u103 103),Z1484,Z1484⟩,⟨Z2351,(R Z5772 u112 112),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6902,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4501 u38 38) u102 102),Z7707,(R u15 Z767 15)⟩,⟨Z1788,(R Z5429 u91 91),Z1788,Z1788⟩,⟨Z2606,Z5865,Z2606,Z2606⟩,⟨Z3501,Z7028,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3775,(R Z7200 u116 116),(R u68 Z159 68)⟩,⟨Z1101,Z4690,Z1101,Z1101⟩,⟨Z2138,Z5562,Z2138,Z2138⟩,⟨(R u53 Z2817 53),Z6390,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4144 u38 38) u102 102),(R (R Z7387 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5149,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,(R (R Z5701 u38 38) u102 102),Z2240,Z2240⟩,⟨(R u57 Z2954 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4362 u91 91),(R (R Z7565 u64 64) u128 128),(R u78 Z631 78)⟩,⟨Z1568,(R Z5264 u103 103),Z1568,Z1568⟩,⟨Z2409,Z5788,Z2409,Z2409⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩,⟨⟨Z897,(R Z4524 u103 103),(R (R (R Z7732 u64 64) u116 116) u128 128),Z897⟩,⟨(R u4 Z1833 4),(R (R Z5458 u91 91) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2662 u116 116),Z5986,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3563,(R (R Z7067 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7119,(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4564 u112 112),(R Z7780 u116 116),(R Z968 u91 91)⟩,⟨Z1984,(R (R Z5492 u91 91) u112 112),Z1984,Z1984⟩,⟨(R u53 Z2722 53),Z6126,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3826,Z7259,(R u1 Z186 1)⟩,⟨Z1146,(R Z5058 u91 91),Z1146,Z1146⟩,⟨Z2173,(R (R (R Z5657 u38 38) u102 102) u103 103),Z2173,Z2173⟩,⟨(R Z2883 u64 64),(R Z6494 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4208 u38 38) u102 102),Z7455,(R u65 Z431 65)⟩,⟨Z1349,Z5183,Z1349,Z1349⟩,⟨(R Z2289 u112 112),(R Z5729 u103 103),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u57 Z3015 57),Z6795,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4412,Z7627,(R (R u78 Z702 78) u94 94)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5289,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2456,Z5824,Z2456,Z2456⟩,⟨Z3339,Z6946,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7158,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4602,(R (R Z7814 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R Z2053 u38 38),(R (R Z5524 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2742 117),Z6250,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3861,Z7287,(R (R Z254 u14 14) u38 38)⟩,⟨Z1180,(R Z5100 u91 91),Z1180,Z1180⟩,⟨Z2190,(R (R (R Z5673 u38 38) u102 102) u112 112),Z2190,Z2190⟩,⟨(R u57 Z2922 57),(R (R Z6562 u94 94) u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4244,(R (R Z7487 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1419 u32 32),(R Z5220 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2323,(R Z5754 u112 112),Z2323,Z2323⟩,⟨Z3088,(R (R Z6877 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4482 u38 38) u102 102),Z7682,(R u15 Z719 15)⟩,⟨Z1741,Z5308,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5848 u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,Z7184,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4658 u112 112),(R (R (R Z7842 u64 64) u116 116) u128 128),(R u117 Z1062 117)⟩,⟨(R u121 Z2112 121),Z5542,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2780 117),Z6330,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,Z7334,(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z5130 u38 38) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R (R (R Z5689 u38 38) u102 102) u112 112),Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6654,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4342 u91 91) u112 112),(R (R Z7521 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1497 u94 94),(R (R (R Z5251 u38 38) u102 102) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2381 78),Z5776,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3158,(R Z6907 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4505 u38 38) u102 102),Z7714,(R u1 Z814 1)⟩,⟨Z1805,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1805,Z1805⟩,⟨(R Z2610 u116 116),Z5869,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3531,(R Z7034 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,Z7212,(R u68 Z163 68)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨Z2145,(R Z5567 u112 112),Z2145,Z2145⟩,⟨(R u53 Z2821 53),Z6402,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4158,(R Z7395 u116 116),(R u68 Z379 68)⟩,⟨(R u26 Z1291 26),Z5155,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R (R Z5705 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u121 Z2974 121),(R (R Z6708 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4374 u38 38) u102 102),(R Z7578 u94 94),(R u78 Z635 78)⟩,⟨(R u15 Z1572 15),Z5268,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2413,Z5795,Z2413,Z2413⟩,⟨(R Z3235 u64 64),Z6928,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4534 u103 103),(R (R Z7739 u94 94) u116 116),(R Z914 u90 90)⟩,⟨(R u4 Z1838 4),(R (R Z5463 u91 91) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6006,Z2668,Z2668⟩,⟨Z3570,Z7077,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7124,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4572,Z7788,(R u4 Z976 4)⟩,⟨Z1998,(R Z5498 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2727 53),Z6150,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R Z7263 u116 116),(R u65 Z207 65)⟩,⟨Z1155,(R Z5066 u112 112),Z1155,Z1155⟩,⟨Z2177,(R (R (R Z5661 u38 38) u102 102) u103 103),Z2177,Z2177⟩,⟨(R (R Z2906 u116 116) u128 128),Z6514,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),Z4216,(R (R Z7460 u64 64) u128 128),(R u26 Z456 26)⟩,⟨Z1359,Z5190,Z1359,Z1359⟩,⟨(R Z2293 u112 112),(R (R Z5733 u103 103) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z3036 121),(R (R Z6817 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4470 u38 38) u102 102) u103 103),(R Z7633 u94 94),(R u15 Z707 15)⟩,⟨(R u1 Z1674 1),(R Z5294 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z5833,Z2463,Z2463⟩,⟨Z3353,Z6964,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R (R Z7166 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z4618,Z7824,Z1023⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5528 u38 38) u102 102),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2747 117),Z6274,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3868,(R (R (R Z7292 u64 64) u116 116) u128 128),Z281⟩,⟨Z1185,Z5105,Z1185,Z1185⟩,⟨Z2198,(R (R Z5677 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u57 Z2929 57),Z6581,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4252,Z7494,(R u4 Z551 4)⟩,⟨Z1447,Z5226,Z1447,Z1447⟩,⟨Z2336,(R Z5761 u112 112),Z2336,Z2336⟩,⟨(R Z3101 u128 128),(R (R (R Z6883 u64 64) u116 116) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R Z4488 u38 38) u102 102) u112 112),(R Z7688 u94 94),(R u15 Z723 15)⟩,⟨(R Z1761 u102 102),(R (R (R Z5419 u38 38) u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,Z7006,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3741,Z7191,(R u4 Z145 4)⟩,⟨Z1076,(R Z4668 u112 112),(R (R (R Z7848 u64 64) u116 116) u128 128),Z1076⟩,⟨(R u121 Z2121 121),Z5548,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3915 u91 91),(R Z7353 u94 94),(R u4 Z351 4)⟩,⟨Z1231,(R (R Z5134 u38 38) u102 102),Z1231,Z1231⟩,⟨Z2232,(R (R Z5693 u38 38) u102 102),Z2232,Z2232⟩,⟨Z2946,(R (R Z6670 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4348 u91 91),(R Z7528 u94 94),(R u68 Z589 68)⟩,⟨(R u26 Z1507 26),(R (R Z5255 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨(R Z3181 u64 64),Z6911,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4509 u38 38) u102 102),(R (R Z7722 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R Z1816 u103 103),(R (R (R Z5449 u38 38) u91 91) u102 102),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2623,Z5954,Z2623,Z2623⟩,⟨Z3539,Z7040,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R (R Z7226 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),Z4708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2154,Z5573,Z2154,Z2154⟩,⟨(R u117 Z2836 117),Z6426,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4172,(R (R Z7410 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u26 Z1302 26),Z5162,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2261,(R (R Z5710 u103 103) u112 112),Z2261,Z2261⟩,⟨(R u121 Z2980 121),Z6722,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4382,(R Z7589 u94 94),(R u78 Z679 78)⟩,⟨(R u96 Z1588 96),Z5272,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u15 Z2417 15),(R Z5800 u112 112),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3258 u128 128),Z6933,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z922,(R Z4542 u103 103),(R (R (R Z7747 u64 64) u94 94) u128 128),Z922⟩,⟨(R u68 Z1857 68),(R Z5472 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R Z6022 u116 116),Z2675,Z2675⟩,⟨Z3577,Z7086,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7135 u94 94) u116 116),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4582,(R (R Z7793 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z2030,(R Z5504 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2732 53),Z6190,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R (R Z7271 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1161,Z5072,Z1161,Z1161⟩,⟨Z2182,(R (R (R Z5665 u38 38) u102 102) u112 112),Z2182,Z2182⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z6532 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4226 u112 112),Z7476,(R Z490 u90 90)⟩,⟨Z1367,(R (R Z5211 u91 91) u103 103),Z1367,Z1367⟩,⟨Z2302,(R Z5738 u103 103),Z2302,Z2302⟩,⟨Z3060,(R Z6829 u94 94),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4474 u38 38) u102 102),(R Z7649 u94 94),(R u15 Z711 15)⟩,⟨(R u65 Z1700 65),Z5299,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z5837,Z2472,Z2472⟩,⟨Z3373,(R (R Z6981 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R (R (R Z7172 u64 64) u116 116) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z4628,(R (R Z7831 u64 64) u128 128),(R u53 Z1033 53)⟩,⟨Z2083,(R Z5532 u103 103),Z2083,Z2083⟩,⟨(R u117 Z2752 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3876,Z7301,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),Z5109,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2213,(R (R Z5681 u38 38) u102 102),Z2213,Z2213⟩,⟨(R u121 Z2933 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4324 u38 38) u91 91) u102 102),(R Z7510 u116 116),(R u4 Z560 4)⟩,⟨Z1470,Z5231,Z1470,Z1470⟩,⟨Z2346,Z5766,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6895,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4494 u38 38) u102 102),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u15 Z729 15)⟩,⟨Z1765,(R Z5423 u91 91),Z1765,Z1765⟩,⟨Z2581,Z5860,Z2581,Z2581⟩,⟨Z3471,(R (R Z7021 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,Z7196,(R u4 Z154 4)⟩,⟨Z1090,Z4682,Z1090,Z1090⟩,⟨(R u121 Z2128 121),Z5555,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2807 53),Z6358,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4130 u91 91),Z7365,(R u68 Z365 68)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5140 u103 103),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2236,(R (R Z5697 u38 38) u102 102),Z2236,Z2236⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6682 u116 116),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z599,(R Z4356 u91 91),(R (R Z7538 u64 64) u128 128),Z599⟩,⟨Z1564,(R Z5260 u103 103),Z1564,Z1564⟩,⟨(R u15 Z2405 15),Z5784,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6915 u116 116),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z864,(R Z4514 u103 103),Z7727,Z864⟩,⟨(R u4 Z1825 4),(R (R (R Z5453 u38 38) u91 91) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z5970,Z2658,Z2658⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3797,(R (R Z7237 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),Z4720,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z5582,Z2159,Z2159⟩,⟨Z2859,(R Z6454 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R Z7434 u94 94),(R u65 Z415 65)⟩,⟨(R u26 Z1312 26),Z5169,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2268,(R Z5716 u103 103),Z2268,Z2268⟩,⟨(R u57 Z3001 57),Z6736,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4394 u112 112),Z7601,(R u78 Z685 78)⟩,⟨(R u96 Z1638 96),Z5276,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2421 15),Z5812,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3263,Z6937,Z3263,Z3263⟩⟩,⟨⟨Z941,(R Z4548 u103 103),(R Z7760 u94 94),Z941⟩,⟨(R u53 Z1885 53),(R (R Z5481 u91 91) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,(R Z6062 u94 94),Z2680,Z2680⟩,⟨Z3586,(R Z7093 u116 116),Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38828 ok38828)
