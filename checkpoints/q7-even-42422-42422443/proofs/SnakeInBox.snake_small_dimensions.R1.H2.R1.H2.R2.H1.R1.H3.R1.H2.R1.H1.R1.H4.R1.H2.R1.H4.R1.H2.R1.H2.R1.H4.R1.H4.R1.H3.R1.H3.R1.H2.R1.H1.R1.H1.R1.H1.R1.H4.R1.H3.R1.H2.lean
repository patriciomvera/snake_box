import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s40422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114718399) (lf 8191201127926667378710) (lf 90117)) (node (lf 88859811120685952352403462) (lf 688135) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021037) (lf 15435874382) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564335777) (lf 15571116124) (lf 14564335777) (lf 14564335777))) (node (node (lf 1646725) (lf 3244337) (lf 8191237162221244547104) (lf 1646725)) (node (lf 95119232770189) (lf 1117010364392734806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 9372081008709192351820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 972854491500707852) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3277149) (lf 8191183127821809025072) (lf 1543675923)) (node (lf 132503030849681) (lf 125356003328046) (lf 132503030849681) (lf 132503030849681)) (node (lf 100949364644899552838074382) (lf 846754801915494414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171696) (lf 846754801445732366) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1548437) (lf 981879285692973100) (lf 8191237178713918963774) (lf 1548437)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1022420480646676518) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 7674692292762348781588) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1138823) (lf 3383707) (lf 7969930271034297679894) (lf 1138823)) (node (lf 3825541159) (lf 16107217008) (lf 3825541159) (lf 3825541159)) (node (lf 8523341879) (lf 131955757547606) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 7969660049559096819724) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624270987) (lf 3440955) (lf 1044926384021225508) (lf 13624270987)) (node (lf 1433647) (lf 1117019160485757030) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 1026938369496236116) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 6124994650483552600078) (lf 1958059) (lf 1958059))) (node (node (lf 12147925139) (lf 3457387) (lf 7305757431078695960632) (lf 12147925139)) (node (lf 12550840499) (lf 963865983540953134) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823225868432) (lf 846758100450377748) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16174948529) (lf 1044943974731137038) (lf 16174948529) (lf 16174948529))) (node (node (lf 6375858191) (lf 981880385204600878) (lf 8191291225207982391364) (lf 6375858191)) (node (lf 9076653869361651826838) (lf 9298140897932261146678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601361141784) (lf 1022420481854636088) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16577650871) (lf 1044943975133790228) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1155205) (lf 3277077) (lf 1044925284241145888) (lf 1155205)) (node (lf 3020251171) (lf 112155823800327) (lf 3020251171) (lf 3020251171)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 720652912367501324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3227975) (lf 855774095328395300) (lf 1171471)) (node (lf 131403519221927) (lf 8412535047308448284716) (lf 131403519221927) (lf 131403519221927)) (node (lf 981896882577490058) (lf 9150612001129799385178) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389500973) (lf 6936696425724523053070) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 3408249) (lf 7674737348549831868472) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 119858847760436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 1022425977131155478) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 8191029990041315360788) (lf 2007251) (lf 2007251))) (node (node (lf 11476983971) (lf 12214255621) (lf 1044953874765119568) (lf 11476983971)) (node (lf 136901614297257) (lf 8412634134196832010298) (lf 136901614297257) (lf 136901614297257)) (node (lf 14967070923) (lf 1022435875286089788) (lf 14967070923) (lf 14967070923)) (node (lf 16712016057) (lf 8191075027137100775446) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 335879) (lf 3227941) (lf 828750298540867616) (lf 335879)) (node (lf 6862972516324592599178) (lf 131950455947342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 125907840344261) (lf 963882476215369804) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 7010591487311040937996) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435957261) (lf 3490133) (lf 7010609516003201613862) (lf 5435957261)) (node (lf 1450033) (lf 1026915279751987244) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1022413881831981068) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 6936768483318561112078) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 3441023) (lf 8191210156016643063868) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 1116991671688134708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1022431475360464928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 1044925283435839508) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413531813) (lf 12482723847) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341499) (lf 9371972912422530613306) (lf 12819341499) (lf 12819341499)) (node (lf 69825364418639) (lf 127558584139844) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347516) (lf 1044931880639922198) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286727) (lf 2089213) (lf 7969849206241004863510) (lf 286727)) (node (lf 100617059360931) (lf 14362402902) (lf 100617059360931) (lf 100617059360931)) (node (lf 16980091061) (lf 17046683726) (lf 16980091061) (lf 16980091061)) (node (lf 1859683) (lf 5903597691702104670220) (lf 1859683) (lf 1859683))) (node (node (lf 1384601) (lf 3522869) (lf 8191246169420499304480) (lf 1384601)) (node (lf 103915728511117) (lf 1026940570868416602) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1080981565829988430) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 127552744816652) (lf 909355) (lf 909355))) (node (node (lf 1220755) (lf 3375461) (lf 8191201142220318539824) (lf 1220755)) (node (lf 1080961229026328744) (lf 138550143057966) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843434569) (lf 1022425976594284558) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194345) (lf 7674701296663068655630) (lf 16175194345) (lf 16175194345))) (node (node (lf 12684894349) (lf 1080958477495304236) (lf 8191291221909447508030) (lf 12684894349)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 1022431475763118118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 1044938477575569428) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8191327228716233981974) (lf 1204363)) (node (lf 11342766245) (lf 16644087928) (lf 11342766245) (lf 11342766245)) (node (lf 140200551866543) (lf 125358956118106) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 5903633720499123699724) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9887652990688889487364) (lf 3195197) (lf 7674638258362913259556) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 1135039056553410672) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 1117018059967332436) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 7010438366023221690382) (lf 2056363) (lf 2056363))) (node (node (lf 5838659603) (lf 3408241) (lf 8191201146618365050936) (lf 5838659603)) (node (lf 12282388643) (lf 1116988373153251374) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 1022425976996937748) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 972855591012335630) (lf 958547) (lf 958547))) (node (node (lf 10551960982613844475918) (lf 12080021509) (lf 1044953873959813188) (lf 10551960982613844475918)) (node (lf 66524279136309) (lf 12482887738) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 101161714286648) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 999880487445692436) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1105927) (lf 3211543) (lf 6789194540624220913696) (lf 1105927)) (node (lf 3154468875) (lf 1026932874152804428) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7010501415318493364236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 999889283538714660) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 11543412780) (lf 105015105904807) (lf 105015105904807)) (node (lf 59929625501773) (lf 9372081016405773746266) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175177933) (lf 7969714093854136991758) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797333) (lf 3187075) (lf 936849883737489464) (lf 2214797333)) (node (lf 101716973740181) (lf 136351522422836) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 124804636835862) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6936696429023057936404) (lf 2023603) (lf 2023603))) (node (node (lf 1351717) (lf 918834388602028086) (lf 999917870841036888) (lf 1351717)) (node (lf 833265998702641304) (lf 981886979388588090) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725718605909) (lf 127555966099516) (lf 68725718605909) (lf 68725718605909)) (node (lf 1024123) (lf 738672808435154966) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3211559) (lf 7231970441589584003104) (lf 598033)) (node (lf 24741897609229) (lf 119855827861588) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803273) (lf 8191183108030599725068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956877) (lf 3178841) (lf 1044939578295173158) (lf 9731956877)) (node (lf 62125695688745) (lf 9371927868729675431980) (lf 62125695688745) (lf 62125695688745)) (node (lf 1062963875027697804) (lf 1022424876948422668) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735119) (lf 8191147080333092323342) (lf 8523735119) (lf 8523735119))) (node (node (lf 1532051) (lf 100064484048903) (lf 1044942878306500668) (lf 1532051)) (node (lf 1499191) (lf 9150611980239078457396) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1130525562998865952) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 7010555462912068419604) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412490009117514285188) (lf 102263641767994) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227824150620029098) (lf 117661435084876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070935) (lf 1022439174492110918) (lf 14967070935) (lf 14967070935)) (node (lf 16980549821) (lf 7305739397988488773654) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 548875) (lf 2072825) (lf 7305793441184017317910) (lf 548875)) (node (lf 6715398561535624495238) (lf 14630838362) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148527) (lf 15435874388) (lf 34638576148527) (lf 34638576148527)) (node (lf 811043) (lf 7305550241306580729868) (lf 811043) (lf 811043))) (node (node (lf 1138699) (lf 3522871) (lf 8191291205416773091360) (lf 1138699)) (node (lf 130303739076749) (lf 1117012563281772634) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 1144034160575987790) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 6789068429939049660430) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3506533) (lf 8191210149419573297200) (lf 12013723795)) (node (lf 1080961228892078224) (lf 8412634127599762243630) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716465226540187664) (lf 124804099964942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 1044939576684560398) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4228128791) (lf 819750798618968110) (lf 1044953873557159998) (lf 4228128791)) (node (lf 100617327796375) (lf 918834384776822838) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 846773493613166640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8191210134026410508308) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1044957169407737878) (lf 1597587)) (node (lf 11879653541) (lf 16912449543) (lf 11879653541) (lf 11879653541)) (node (lf 139650796044470) (lf 138553095848026) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003074085041039229092) (lf 7010438364923710062604) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112709673787531) (lf 3547567) (lf 7231952429390097743908) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 1144052852877934716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107537483) (lf 1144052852273938516) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 7969669057857863204878) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782161559) (lf 3359091) (lf 7674701319752812838968) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 8855473078959908634670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 127558583746580) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1044957168870866958) (lf 974899) (lf 974899))) (node (node (lf 1319065) (lf 981883683739484212) (lf 8191291226307494019142) (lf 1319065)) (node (lf 66524279119897) (lf 125356808634426) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 855787289937690684) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 6789122477532624715798) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 581639) (lf 3522847) (lf 8191147090228696973344) (lf 581639)) (node (lf 11611234467) (lf 1117004866834595916) (lf 11611234467) (lf 11611234467)) (node (lf 55531042086981) (lf 139654889193596) (lf 55531042086981) (lf 55531042086981)) (node (lf 8781695141208057757862) (lf 8191102043237306908684) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95667109314694) (lf 3457359) (lf 792724800056721446) (lf 95667109314694)) (node (lf 131403384938639) (lf 126455380754476) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 138001326563388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 6493992582353198022670) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 3416479) (lf 1044953873154506808) (lf 5972959257)) (node (lf 103916265447573) (lf 9298077846437966217268) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 1022407286104293408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 720657310414012436) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 981884783251111990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1116994424628641944) (lf 963872580610719802) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1567320846287716428) (lf 1022435875420307518) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2072827) (lf 8191102048734865047574) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3326247) (lf 7231979448788838760480) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 136348502523988) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687899719) (lf 8412679180088710447180) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855486620552901755048) (lf 855760901188861964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 3293529) (lf 8191327237512327004198) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 810743596075876398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784587) (lf 124803965747212) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175194287) (lf 7305739393590442262542) (lf 16175194287) (lf 16175194287))) (node (node (lf 1794235) (lf 810742499986800684) (lf 972880879779774524) (lf 1794235)) (node (lf 31339772698647) (lf 9372062981116543303732) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1022420480512458788) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114357) (lf 7010591491709087449108) (lf 16712114357) (lf 16712114357))) (node (node (lf 1368103) (lf 13690830853) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 131955086458956) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790294) (lf 999913473130086480) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902529118) (lf 8191183113528157863958) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 7674737329858134196246) (lf 1138821)) (node (lf 8486322024707295297670) (lf 15435874309) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705583) (lf 17046683732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 5903624713299868942348) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3277113) (lf 1044953871543894048) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1080989263955099748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 1144046255204073550) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 8191020979543525720078) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 3457383) (lf 1044949474571059248) (lf 1220629)) (node (lf 3557187603) (lf 981880382318821422) (lf 3557187603) (lf 3557187603)) (node (lf 16174948557) (lf 1022405086275698708) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 8191237152325639897102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375858209) (lf 11677319175) (lf 7674737355146901635140) (lf 6375858209)) (node (lf 7010591510958326464662) (lf 1135007169977630774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 936845487771353136) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 882786896999645204) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 106501) (lf 3211535) (lf 7010501426313609642016) (lf 106501)) (node (lf 15637815465) (lf 17046683655) (lf 15637815465) (lf 15637815465)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1044917586317459468) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 3260741) (lf 7010609514903689986084) (lf 13758505101)) (node (lf 105015240155307) (lf 810742496161595436) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698520779) (lf 9298239994716249522262) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 6051252710184853962766) (lf 8389501029) (lf 8389501029))) (node (node (lf 7896026202252887867526) (lf 3506547) (lf 1044939579503132728) (lf 7896026202252887867526)) (node (lf 33538930286613) (lf 112162266251316) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 1022420479572934678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 7010438369321756573716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2885984291) (lf 1135006071204577332) (lf 999907975236386886) (lf 2885984291)) (node (lf 11511308765289616048152) (lf 138550948364346) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844770185290) (lf 891816086956720188) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 16712114361) (lf 7305631311597431685142) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1630343) (lf 3277089) (lf 7231952427191074488352) (lf 1630343)) (node (lf 12550791339) (lf 117656804573262) (lf 12550791339) (lf 12550791339)) (node (lf 97926681115943860034904068) (lf 1035940071326990412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835916005) (lf 7674638245168773726220) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473615) (lf 3342673) (lf 7231952430489609371686) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 139649520484396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 1022399588180606988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7231871352502177021966) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 3539325) (lf 7231979464182001549372) (lf 12416393367)) (node (lf 134702591025301) (lf 1135006070466002996) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 1022420480244023328) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 7010501419716539875348) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905424130211) (lf 1080963975053443126) (lf 125905424130211) (lf 125905424130211)) (node (lf 11585104751533025091634) (lf 9371909862027747311674) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087639) (lf 1022431477776384068) (lf 6376087639) (lf 6376087639)) (node (lf 2072701) (lf 7010555464011580047382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3440943) (lf 8191210140623480274976) (lf 1646727)) (node (lf 97318390292645) (lf 1026938371845161046) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 9371927886321861476428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909421) (lf 1044942875085275148) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3440987) (lf 6936804530807277813808) (lf 14027071633)) (node (lf 97318524526761) (lf 11677581358) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232104501263) (lf 720654012348891150) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144046262788341934) (lf 8191183109130111352846) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1319061) (lf 11543830572) (lf 1044957171957874748) (lf 1319061)) (node (lf 93696104730989123407855654) (lf 9297996782744185028662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 1022435873675477028) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135043461982748852) (lf 828743701471100948) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88858040197222780681601030) (lf 638983) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103916399665325) (lf 688206) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827025) (lf 124809066020952) (lf 1827025) (lf 1827025)) (node (lf 115457101795695841518534718) (lf 7305757412386998288406) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 286725) (lf 17114587327) (lf 1044938477709787158) (lf 286725)) (node (lf 96218610196643) (lf 1106004) (lf 96218610196643) (lf 96218610196643)) (node (lf 16980091067) (lf 16107044942) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 16846225500) (lf 1777825) (lf 1777825))) (node (node (lf 1253521) (lf 3260721) (lf 1044942876427452448) (lf 1253521)) (node (lf 103915728511141) (lf 1135024762902249558) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 117653516222542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 8191327223218675843084) (lf 909411) (lf 909411))) (node (node (lf 3422724115) (lf 3342685) (lf 1044936280431329328) (lf 3422724115)) (node (lf 132503030833321) (lf 126455514972206) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 1022420479036063758) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 8191201123528620867598) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1548429) (lf 1026915281966759980) (lf 7674737351848366751806) (lf 1548429)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1022421580158320678) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 7969840197942238478356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3178761) (lf 936831192039817238) (lf 1204359)) (node (lf 3288670245) (lf 16107044871) (lf 3288670245) (lf 3288670245)) (node (lf 8523341871) (lf 136353804124246) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 666609716838957068) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 3473723) (lf 6789194542823244169252) (lf 1400971)) (node (lf 26941189349415) (lf 1135033558861054054) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012101) (lf 1035945568885194836) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 6493929531958414721038) (lf 1859787) (lf 1859787))) (node (node (lf 12147957909) (lf 3539307) (lf 7674692312553558081592) (lf 12147957909)) (node (lf 12148170915) (lf 981880382318870574) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022420479438716948) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 936826793993306126) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288063580436086798) (lf 1080959577141149742) (lf 1044949475913236548) (lf 1288063580436086798)) (node (lf 9076653868811560468630) (lf 9371972910223507357750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 855785090914435128) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 936830092528189460) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 3293461) (lf 7231871362397781671968) (lf 1220741)) (node (lf 3959791659) (lf 112159246417996) (lf 3959791659) (lf 3959791659)) (node (lf 14161600707) (lf 138553901154406) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8191075021639542636556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3154255887) (lf 3293511) (lf 7674728330355460833316) (lf 3154255887)) (node (lf 105015240155279) (lf 102266124582956) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7010483402019495477262) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 3424633) (lf 7969885253729721565240) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 125356405981236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 1022431474689376278) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 6051252713483388846100) (lf 2007219) (lf 2007219))) (node (node (lf 12013854883) (lf 12214902838) (lf 999913472794525776) (lf 12013854883)) (node (lf 136901614297241) (lf 9298077849736501100602) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569931) (lf 103360737542204) (lf 14698569931) (lf 14698569931)) (node (lf 16711884985) (lf 1044923084546768918) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 598023) (lf 3260709) (lf 8191183119025716002848) (lf 598023)) (node (lf 1417261) (lf 138547525812302) (lf 1417261) (lf 1417261)) (node (lf 918844288368394372) (lf 981896874993287244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388489) (lf 7231952416195958210572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288604689) (lf 3408215) (lf 846767995585265702) (lf 3288604689)) (node (lf 26941189365801) (lf 1135001672419491884) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027697860) (lf 846753702403866636) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735143) (lf 7010555459613533536270) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 3473791) (lf 1044939579771568188) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 1135006070466052148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1022435873407041568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 747678908178284564) (lf 8389566549) (lf 8389566549))) (node (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107371) (lf 9372026955618059157562) (lf 12685107371) (lf 12685107371)) (node (lf 6376054863) (lf 1022431477910601798) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675216444) (lf 6936804516513626652694) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 548871) (lf 17114800369) (lf 855766398747000854) (lf 548871)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (node (lf 16980091053) (lf 14362001492) (lf 16980091053) (lf 16980091053)) (node (lf 827491) (lf 6493893502061884063756) (lf 827491) (lf 827491))) (node (node (lf 1646745) (lf 3359031) (lf 1044943975939096608) (lf 1646745)) (node (lf 130304812916909) (lf 1035947770123173978) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899528773) (lf 1135024762163740750) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 5534689832924518449166) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3391845) (lf 7674701315354766327856) (lf 12013707411)) (node (lf 8855234388183685070992) (lf 139649654702126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843434513) (lf 936826794463068174) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194321) (lf 7969849201842958352398) (lf 16175194321) (lf 16175194321))) (node (node (lf 12684796045) (lf 1116987274514333740) (lf 1044949475510583358) (lf 12684796045)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 7231979442191768993812) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3293449) (lf 1044953870872805398) (lf 1335435)) (node (lf 11879653543) (lf 16644104312) (lf 11879653543) (lf 11879653543)) (node (lf 140200551833775) (lf 126458467762266) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474179749) (lf 6124994649384040972300) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887797105876965343236) (lf 3277117) (lf 792723700545093668) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1144046255808168048) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 1117024657037197396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 7231799294908138962958) (lf 1663147) (lf 1663147))) (node (node (lf 5838921751) (lf 3441009) (lf 1044938479991488568) (lf 5838921751)) (node (lf 12282388627) (lf 9371909855430677545006) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 1022431474555158548) (lf 5704933395) (lf 5704933395)) (node (lf 958515) (lf 8191327224318187470862) (lf 958515) (lf 958515))) (node (node (lf 1288081174635397134) (lf 12080685108) (lf 999906875724759108) (lf 1288081174635397134)) (node (lf 66524279136297) (lf 12482936890) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 124806918537272) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988130136120) (lf 127553281687572) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 122887) (lf 3359007) (lf 7010555469509138186272) (lf 122887)) (node (lf 3959775267) (lf 1026932874287022156) (lf 3959775267) (lf 3959775267)) (node (lf 55531042021443) (lf 139654083887216) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 7674584201973245181964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 783705509597364358) (lf 3490125) (lf 127554355429412) (lf 783705509597364358)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132727140365) (lf 9372081023002843512934) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 720654011879129102) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410069) (lf 3219847) (lf 8191291218610912624696) (lf 3825410069)) (node (lf 103915996995749) (lf 138550545711156) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995510293) (lf 1022439171270885398) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 7010483405318030360596) (lf 2056419) (lf 2056419))) (node (node (lf 55528894308389) (lf 100064484245558) (lf 127557845090392) (lf 55528894308389)) (node (lf 1116994424628740264) (lf 1026922976333381690) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605901) (lf 127558584074300) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040507) (lf 8191093041535610290198) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3227943) (lf 846764697050382368) (lf 335897)) (node (lf 33538393350181) (lf 125353251864660) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026932878649892996) (lf 1117004865827668044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803241) (lf 7010609501709550452748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715087) (lf 3211609) (lf 882796792604295206) (lf 10805715087)) (node (lf 62125695688721) (lf 8855464070661142249516) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 1022425976460066828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 1044931880103051278) (lf 8523735087) (lf 8523735087))) (node (node (lf 1794195) (lf 1105925) (lf 7969885255928744820796) (lf 1794195)) (node (lf 31339772796967) (lf 9298185932829023305780) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 127558583844896) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 7674638249566820237332) (lf 7852433461) (lf 7852433461))) (node (node (lf 8412526037914533249156) (lf 1026922978548154426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548349) (lf 119860458373196) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 127558584156230) (lf 17114587355) (lf 17114587355)) (node (lf 16980484285) (lf 7674674279463350894614) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 286739) (lf 2072817) (lf 7674728322658879438870) (lf 286739)) (node (lf 8486285992611741450374) (lf 15301640197) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228341815) (lf 16107044948) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 7674485122781442850828) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3178809) (lf 1044949473497317408) (lf 1006739467)) (node (lf 130304812884109) (lf 1135026961925505114) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286981) (lf 1035953265466703950) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7010429358823966933006) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3359079) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 1466419) (lf 9298077843139431333934) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 999877189246369806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 7305793436785970806798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375612439) (lf 837765197128482862) (lf 999903577189875774) (lf 6375612439)) (node (lf 105015642742935) (lf 8412634131997808754742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1022420481317765168) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 7305793440084505690132) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3260685) (lf 6493992592248802672672) (lf 1597603)) (node (lf 12416524453) (lf 16912539772) (lf 12416524453) (lf 12416524453)) (node (lf 139650796044462) (lf 139652607492186) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 7231799293808627335180) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11610988683) (lf 3178821) (lf 7674674287159932289060) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 95669054717996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107553867) (lf 8855419057754612645974) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 675618015605342222) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782145171) (lf 3391859) (lf 7969849224932702535736) (lf 118209782145171)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 1026919680013271092) (lf 1044949476047454278) (lf 1319057)) (node (lf 11511025036863824265240) (lf 126456320278586) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398278219) (lf 1022421581634715708) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 6936696430122569564182) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1171591) (lf 3178785) (lf 1044931881311010848) (lf 1171591)) (node (lf 12550774955) (lf 1144026464464650316) (lf 12550774955) (lf 12550774955)) (node (lf 97926090784102505085681668) (lf 112155823816780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 6789194529629104635916) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3490127) (lf 8191147093527231856678) (lf 1187857)) (node (lf 131404458745999) (lf 131952938975276) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 124807724097604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 7674584203072756809742) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 3441021) (lf 999900278654992440) (lf 5973155865)) (node (lf 134702859493557) (lf 98961684283444) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726246480931749908) (lf 1022408385615937568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414891845003001860) (lf 1026920777309929477) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1116994424494424216) (lf 1144016568389894202) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1826911) (lf 138001460723774) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 1044926383081701398) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3457325) (lf 7674701306558673305632) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 138547525812308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687948871) (lf 9371909871923351961676) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150634525732254580904) (lf 8191210129628363997196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456909) (lf 3342681) (lf 1044953871946547238) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 100067235512366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784583) (lf 1022439170599796748) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 7674674275065304383502) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373267) (lf 837764097616855084) (lf 8191327249606954909756) (lf 14698373267)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1022421580024102948) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 7231952420594004721684) (lf 16980549861) (lf 16980549861))) (node (node (lf 56628003282983) (lf 13691297868) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570810925) (lf 136353133035596) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967054545) (lf 1022439175163199568) (lf 14967054545) (lf 14967054545)) (node (lf 14093884496544902529086) (lf 1044936278686498838) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 7969885235038023893014) (lf 1204357)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (node (lf 8523341883) (lf 119861129461846) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3309881) (lf 999887084515459104) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1117018060839911524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270279) (lf 1135043453861691470) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1044916486940033038) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 3539303) (lf 999895880608481328) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 1035923578652573742) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 1022407285298987028) (lf 14027432081) (lf 14027432081)) (node (lf 16175145169) (lf 1044942875219492878) (lf 16175145169) (lf 16175145169))) (node (node (lf 4228046863) (lf 11678048302) (lf 8191246189211708604484) (lf 4228046863)) (node (lf 9076653869361651925158) (lf 963870381587464246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 124806381666352) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783927) (lf 8191237155624174780436) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 172037) (lf 3178773) (lf 7231862355198526914592) (lf 172037)) (node (lf 15637881001) (lf 17046757502) (lf 15637881001) (lf 15637881001)) (node (lf 13356277955) (lf 138553766936676) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 6493974566855176880140) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552868493) (lf 3293509) (lf 7674692301558441803812) (lf 112711552868493)) (node (lf 97318524510351) (lf 810742496564248620) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 9372026971011221946454) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 6125039686479826386958) (lf 7315693645) (lf 7315693645))) (node (node (lf 963870386017198214) (lf 3539315) (lf 7674728341350577111096) (lf 963870386017198214)) (node (lf 31339638464533) (lf 12080234548) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076883) (lf 1130506870629826582) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023669) (lf 7231799298206673846292) (lf 2023669) (lf 2023669))) (node (node (lf 11208532131) (lf 1144013270325116980) (lf 1044957172628963398) (lf 11208532131)) (node (lf 101717107974313) (lf 139650460008506) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696388745191374922) (lf 936852083230507068) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905641238745) (lf 7674566193072293806102) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 57349) (lf 3293473) (lf 7305739403486046912544) (lf 57349)) (node (lf 11745452171) (lf 119855827861582) (lf 11745452171) (lf 11745452171)) (node (lf 112713432342723) (lf 1117004865827618892) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608659625) (lf 792710506405560332) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3375445) (lf 828753597075750950) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 918828887218683948) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 7305658328797149446158) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877015) (lf 3359103) (lf 7674701321951836094524) (lf 14563877015)) (node (lf 103915996881045) (lf 963869282075836468) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 1022421579755667488) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 7231862348601457147924) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413499043) (lf 1135007170716205110) (lf 99517413499043) (lf 99517413499043)) (node (lf 11585104751533025091626) (lf 8412697184591615311930) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 69825364451407) (lf 1022435875822960708) (lf 69825364451407) (lf 69825364451407)) (node (lf 68727329235005) (lf 7674638250666331865110) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1187973) (lf 3457327) (lf 1044939577892519968) (lf 1187973)) (node (lf 103915728511147) (lf 1035945571099918422) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023060679) (lf 9150611993433217990732) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 8191246158425383026700) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3473755) (lf 7010591507102250238000) (lf 14027202705)) (node (lf 97318524526737) (lf 11677630510) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 1022405085873045518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 1044936278149627918) (lf 1974385) (lf 1974385))) (node (node (lf 1319053) (lf 918828890909671468) (lf 7674728344649111994430) (lf 1319053)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 124805576359972) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 1044936278552281108) (lf 2023543) (lf 2023543))) (node (node (lf 88859811084653856798556166) (lf 1105998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685107381) (lf 14362001486) (lf 12685107381) (lf 12685107381)) (node (lf 14966988961) (lf 1022439175700070488) (lf 14966988961) (lf 14966988961)) (node (lf 17114783967) (lf 7674692293861860409366) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 7231979443291280621590) (lf 90119)) (node (lf 100616656707747) (lf 14362001413) (lf 100616656707747) (lf 100616656707747)) (node (lf 12685058221) (lf 16643981390) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 127558584352862) (lf 1712289) (lf 1712289))) (node (node (lf 1384593) (lf 3309873) (lf 7674737335355692335136) (lf 1384593)) (node (lf 97318390243469) (lf 1144031962157006934) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789254) (lf 139646433132622) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1007727) (lf 1044953870201716748) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 3318163) (lf 7010609521500759752752) (lf 5570207763)) (node (lf 132503030833297) (lf 131953073193006) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 855762001170251790) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 7231979438893234110478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805747853) (lf 1035922481221517356) (lf 8191246185913173721150) (lf 10805747853)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1022424878693253158) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 846758099980615700) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3211529) (lf 8191291199919214952470) (lf 1335431)) (node (lf 3825541157) (lf 16107233392) (lf 3825541157) (lf 3825541157)) (node (lf 105015911309487) (lf 138552827412566) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 8191020978444014092300) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 3506491) (lf 6936768495413189017636) (lf 1663115)) (node (lf 34637904994347) (lf 1135033558995271782) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564335817) (lf 1080981565829988436) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 3285391) (lf 7969840217733447778360) (lf 810731505810817156)) (node (lf 12148170899) (lf 1035923578652622894) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1022421578950361108) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 8191291195521168441358) (lf 974965) (lf 974965))) (node (node (lf 1288081174635479062) (lf 819754097153851444) (lf 972885277826285636) (lf 1288081174635479062)) (node (lf 1515577) (lf 9150620988537844842550) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1022421581366280248) (lf 16711885015) (lf 16711885015)) (node (lf 1693419988264583256) (lf 8191291198819703324692) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1351813) (lf 3326229) (lf 7969741125347505913888) (lf 1351813)) (node (lf 3154468899) (lf 963882479503720524) (lf 3154468899) (lf 3154468899)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1044923083875680268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5301739535) (lf 3342663) (lf 936838888621211684) (lf 5301739535)) (node (lf 131404458762415) (lf 112161729380396) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132727140421) (lf 9371981937213971415130) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 7231844330904412749838) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410071) (lf 3449251) (lf 8191246182614638837816) (lf 3825410071)) (node (lf 103916265447603) (lf 126455917625396) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076869) (lf 1022435872735952918) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 6493974571253223391252) (lf 2023651) (lf 2023651))) (node (node (lf 12013887651) (lf 12214919222) (lf 127557308219472) (lf 12013887651)) (node (lf 136901614280873) (lf 9371864826031473524794) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126021967331868874) (lf 124807186972732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136904835801273) (lf 6789140491931134230550) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204817) (lf 3309861) (lf 1044936279357587488) (lf 204817)) (node (lf 26941055131685) (lf 139647037456462) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 7674674273965792755724) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436088337) (lf 3424599) (lf 855775194840023078) (lf 5436088337)) (node (lf 26941189365777) (lf 9371909854331165917228) (lf 26941189365777) (lf 26941189365777)) (node (lf 936861435992506508) (lf 1022420478901846028) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927759) (lf 7674638246268285353998) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 3506559) (lf 7969876248729490063420) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 1144013269855010868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 124805307924512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 6789194534027151147028) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229502117) (lf 918836587491065914) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325107) (lf 13690847308) (lf 12819325107) (lf 12819325107)) (node (lf 8523604055) (lf 1022435875957178438) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 7010591492808599076886) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 155659) (lf 2089209) (lf 8191210135125922136086) (lf 155659)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (node (lf 1135011022429913260) (lf 14630469716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 6789041407241773760524) (lf 843875) (lf 843875))) (node (node (lf 1646761) (lf 3424567) (lf 7969930276531855818784) (lf 1646761)) (node (lf 103915460010125) (lf 1080983766262743130) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 1144031961552699470) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 5903624714399380570126) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3424613) (lf 7969849220534656024624) (lf 14161191059)) (node (lf 1080961229026328720) (lf 918829986730311726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1022431474152505358) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194289) (lf 855762000700489742) (lf 16175194289) (lf 16175194289))) (node (node (lf 103364831641740) (lf 1135001673023848492) (lf 972881979291402302) (lf 103364831641740)) (node (lf 135802102669463) (lf 138550679928886) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 124805710577702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 7969849205141493235732) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3326217) (lf 999881586957320214) (lf 1597579)) (node (lf 12416524455) (lf 16912449541) (lf 12416524455) (lf 12416524455)) (node (lf 105015844192430) (lf 131956025983066) (lf 105015844192430) (lf 105015844192430)) (node (lf 134705543946405) (lf 6789077436038792790028) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000834017446539126980612) (lf 3326269) (lf 1044931881579446308) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 1135043454599921784) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 1144046255204073556) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 7305586271203111387150) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546404981246148614) (lf 3457393) (lf 7231979461982978293816) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 9150566940944269787182) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1022435872601735188) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 999877188910809102) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 12080021511) (lf 127556502913092) (lf 1318945)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 101163324899384) (lf 16711884953) (lf 16711884953)) (node (lf 16712130793) (lf 1044957169273520148) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 188423) (lf 3473695) (lf 7674638256163890004000) (lf 188423)) (node (lf 3959775243) (lf 1080976069815566412) (lf 3959775243) (lf 3959775243)) (node (lf 55530505183301) (lf 138555109113976) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 738667310877016076) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 79174434898054) (lf 3408207) (lf 1044957170347261988) (lf 79174434898054)) (node (lf 105015105904783) (lf 119858310889516) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458639373) (lf 9372081028500401651824) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 8191075022739054264334) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 3375485) (lf 972878680756518968) (lf 5972893717)) (node (lf 99517816152213) (lf 139650057355316) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1130525562327777302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 7674566191972782178324) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 100064484294710) (lf 55528894341157) (lf 55528894341157)) (node (lf 1116994424628740248) (lf 1080966172667134010) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718556749) (lf 1022424880303865918) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007707) (lf 6936723451720333836310) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3260711) (lf 8191201133424225517600) (lf 598041)) (node (lf 26941055082509) (lf 126452897726548) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 1135019264605585484) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1044938477038698508) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456911) (lf 3227993) (lf 8191246172719034187814) (lf 11879456911)) (node (lf 62125695672361) (lf 9371972904725949218860) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062963875027648652) (lf 1022431474018287628) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 6936804512115580141582) (lf 7449731119) (lf 7449731119))) (node (node (lf 1532043) (lf 783720902088310828) (lf 8191246184813662093372) (lf 1532043)) (node (lf 31339772796951) (lf 9298239976024551850036) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1022418281489170468) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 792714904452071444) (lf 16980582645) (lf 16980582645))) (node (node (lf 8412526040113556504708) (lf 1080966174076698682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504365) (lf 125358016593996) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 1022435876628267088) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703804) (lf 7969822184643240591382) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548883) (lf 2040049) (lf 882787996511272982) (lf 548883)) (node (lf 8486322021408760414342) (lf 15301910628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705591) (lf 16643981396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 8190993956846249820172) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3211577) (lf 972865486616985632) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1144034161180262490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973352521) (lf 1135033558256894030) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 7674512145478718750734) (lf 1941731) (lf 1941731))) (node (node (lf 1466515) (lf 3408231) (lf 882802290162434096) (lf 1466515)) (node (lf 3691421747) (lf 95663149400110) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1022439170734014478) (lf 14027432137) (lf 14027432137)) (node (lf 16175177937) (lf 7674728318260832927758) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228128783) (lf 11677319173) (lf 127556100259902) (lf 4228128783)) (node (lf 135802505322647) (lf 963870381587415094) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1022424879364341808) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 7674728321559367811092) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 6789140497428692369440) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 17046683653) (lf 15637749925) (lf 15637749925)) (node (lf 139650796011694) (lf 126459138850916) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003056068993060733092) (lf 7969669056758351577100) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758472331) (lf 3195205) (lf 828752497564123172) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 98967589650476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107521091) (lf 9371927891819419615318) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 8191029986742780477454) (lf 7584194637) (lf 7584194637))) (node (node (lf 819738705199775878) (lf 3424627) (lf 855785090444673080) (lf 819738705199775878)) (node (lf 31339638579237) (lf 102266661453876) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 1022408384944848918) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 6789077440436839301140) (lf 811059) (lf 811059))) (node (node (lf 1335331) (lf 1035926879268028468) (lf 8191327255104513048646) (lf 1335331)) (node (lf 94300641405253634983526424) (lf 131953878499386) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 882808887701962812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114409) (lf 7010483406417541988374) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1237127) (lf 3211553) (lf 6936804522011184791584) (lf 1237127)) (node (lf 11611234443) (lf 1144026464598868044) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 963882476215320652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 7010555458514021908492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3211601) (lf 1044931881713664038) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 136350985551916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 1022395190134030348) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484269) (lf 1044925283033186318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 3473789) (lf 127555697606712) (lf 10268893333)) (node (lf 101716973625493) (lf 963869282075787316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1044923084412551188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95119098552483) (lf 1026920779524898870) (lf 95119098552483) (lf 95119098552483)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 127558584090686) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056411) (lf 6789194535126662774806) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3359023) (lf 7969849211738563002400) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 139646903238740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 8412697194487219961932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579047833768) (lf 7969876222341210996748) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14026940557) (lf 3359067) (lf 999890383050342438) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 102266258800686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523106831) (lf 127558583681036) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 7969822180245194080270) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373259) (lf 11543085061) (lf 999902477678247996) (lf 14698373259)) (node (lf 34638307581975) (lf 7527109351664846848054) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1022424878559035428) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 7674674278363839266836) (lf 16980549813) (lf 16980549813))) (node (node (lf 56628540153895) (lf 13691314252) (lf 56628540153895) (lf 56628540153895)) (node (lf 1423171021246464044) (lf 138552156323916) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1827033) (lf 127558584238160) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902398014) (lf 7010609507207108591638) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8191246163922941165590) (lf 1335429)) (node (lf 2751782949) (lf 15436144742) (lf 2751782949) (lf 2751782949)) (node (lf 4228309039) (lf 125358687682646) (lf 4228309039) (lf 4228309039)) (node (lf 13134604257418382426180) (lf 7231790286609372577804) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1171595) (lf 3359035) (lf 127554086993952) (lf 1171595)) (node (lf 8707709974640019669132) (lf 1144039658604183652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 1144052852273938510) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 5903633721598635327502) (lf 2056431) (lf 2056431))) (node (node (lf 10182981044251920580612) (lf 3359083) (lf 127555160735792) (lf 10182981044251920580612)) (node (lf 3691405331) (lf 1135002771931119662) (lf 3691405331) (lf 3691405331)) (node (lf 16174948553) (lf 1022408384810631188) (lf 16174948553) (lf 16174948553)) (node (lf 16175145137) (lf 891790797719519246) (lf 16175145137) (lf 16175145137))) (node (node (lf 6375530511) (lf 95666437783598) (lf 1044943978355015748) (lf 6375530511)) (node (lf 9076653869361651925142) (lf 8486466144289054965814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048106303450790821912) (lf 127558583975984) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 1044942875622146068) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3195157) (lf 738678305993293856) (lf 303109)) (node (lf 1400875) (lf 112159112151116) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 6789122472035066576908) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 13758734477) (lf 3342661) (lf 846766896073637924) (lf 13758734477)) (node (lf 105015240155303) (lf 8043591158634331406380) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504387) (lf 9372081014206750490710) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 6493974567954688507918) (lf 7315693613) (lf 7315693613))) (node (node (lf 963870385950048390) (lf 3252619) (lf 7969876246530466807864) (lf 963870385950048390)) (node (lf 33538661720085) (lf 12080283700) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 855766399216762902) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056437) (lf 7674521155976508391444) (lf 2056437) (lf 2056437))) (node (node (lf 11476967587) (lf 1144013270459334708) (lf 972891874896052304) (lf 11476967587)) (node (lf 101717107974297) (lf 918836583800078394) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696389844703002698) (lf 1022431477239513148) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905641107641) (lf 7969714098252183502870) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 139271) (lf 3178789) (lf 7674674284960909033504) (lf 139271)) (node (lf 12550758563) (lf 125353251864654) (lf 12550758563) (lf 12550758563)) (node (lf 125907571876035) (lf 1135019264605536332) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404873) (lf 1044931879968833548) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 3424597) (lf 8191183122324250886182) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 8412634126500250615852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 747675609643401230) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 3383707) (lf 7969849227131725791292) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 1026919677798547508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1022424878290599968) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131093) (lf 7674584206371291693076) (lf 8121131093) (lf 8121131093))) (node (node (lf 125905692565667) (lf 12482723845) (lf 125905692565667) (lf 125905692565667)) (node (lf 11585104750433446281258) (lf 9298140900131284402234) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6376087631) (lf 124807723843652) (lf 6376087631) (lf 6376087631)) (node (lf 68726792364093) (lf 792716003963699222) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1253509) (lf 3522863) (lf 7305793446681575456800) (lf 1253509)) (node (lf 97318390292621) (lf 1080981567239487574) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023044291) (lf 9298194953222417596492) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007725) (lf 8191291194421656813580) (lf 1007725) (lf 1007725))) (node (node (lf 7674638256168252850316) (lf 3490139) (lf 7231952435987167510576) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 117659421818926) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364581849158054887438) (lf 1022408384407977998) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722499121) (lf 7010609502809062080526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1548449) (lf 918828887084204039) (lf 7969876249829001691198) (lf 1548449)) (node (lf 93696104730988573316399126) (lf 12214452278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 127558583877668) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 7010609506107596963860) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 688133) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139100906021045) (lf 14630469710) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826977) (lf 127558584303704) (lf 1826977) (lf 1826977)) (node (lf 17114783935) (lf 7969840199041750106134) (lf 17114783935) (lf 17114783935)))))) (node (node (node (node (node (lf 155655) (lf 17114833137) (lf 7674701301061115166742) (lf 155655)) (node (lf 127005875314855) (lf 14362386518) (lf 127005875314855) (lf 127005875314855)) (node (lf 139100905971885) (lf 16912449614) (lf 139100905971885) (lf 139100905971885)) (node (lf 122060287901856) (lf 5534662810227242549260) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 1646737) (lf 3424565) (lf 7969885240535582031904) (lf 1646737)) (node (lf 130304007577765) (lf 1026940570734198874) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 1035945568885194830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909387) (lf 999876089399181324) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3514795) (lf 846773493143404592) (lf 10134659219)) (node (lf 797232803100295312) (lf 136351119769646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523155985) (lf 1022424877082640398) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657386792527724592) (lf 7305766415188206534670) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12684894357) (lf 1035922479140667399) (lf 936853182272372798) (lf 12684894357)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 8191201126827155750932) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3227913) (lf 1044949472826228758) (lf 1597575)) (node (lf 3825606697) (lf 16643981317) (lf 3825606697) (lf 3825606697)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (node (lf 134705812644037) (lf 1044916486805815308) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155085) (lf 3522875) (lf 7010555471708161441828) (lf 1155085)) (node (lf 34637904994343) (lf 1135039056419192944) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638077641) (lf 1135024762163740756) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 6936651389728249266190) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3375473) (lf 846777891189915704) (lf 1237015)) (node (lf 12550856883) (lf 1080959575597416494) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1022424877485293588) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1044949472289357838) (lf 958563) (lf 958563))) (node (node (lf 1288081174635479054) (lf 837768495663366196) (lf 8191327254005001420868) (lf 1288081174635479054)) (node (lf 31339772813353) (lf 112162668904506) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 1022424879901212728) (lf 14564384921) (lf 14564384921)) (node (lf 1693419988264583224) (lf 1044949472692011028) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1613957) (lf 3162391) (lf 1044926383752790048) (lf 1613957)) (node (lf 3959808043) (lf 981896877879017548) (lf 3959808043) (lf 3959808043)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 6789140486433576091660) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5301985295) (lf 3375437) (lf 8191291207615796346916) (lf 5301985295)) (node (lf 131403519221903) (lf 11543363628) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 9372026973210245202010) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 7674566188674247294990) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972893719) (lf 3473785) (lf 1044943977549709368) (lf 5972893719)) (node (lf 101716973740197) (lf 131953475846196) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076821) (lf 82470016614422) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 6789122476433113088020) (lf 2023635) (lf 2023635))) (node (node (lf 8338730055520019054755) (lf 918834388467810358) (lf 1044957173300052048) (lf 8338730055520019054755)) (node (lf 136901614280857) (lf 102260219166778) (lf 136901614280857) (lf 136901614280857)) (node (lf 51133398294605) (lf 999902478013808700) (lf 51133398294605) (lf 51133398294605)) (node (lf 9187586568371679461560) (lf 6936714444521079078934) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335889) (lf 3162407) (lf 7010609512704666730528) (lf 335889)) (node (lf 33538124898341) (lf 117656804573268) (lf 33538124898341) (lf 33538124898341)) (node (lf 1026930679425286276) (lf 1035940071327039564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899561) (lf 828739303424589836) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219409) (lf 3473751) (lf 8191210143922015158310) (lf 5436219409)) (node (lf 62125695688749) (lf 9298140892434703007788) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 1022421578413490188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 792711605917188110) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 3539327) (lf 882808887232200764) (lf 7969822190145161576596)) (node (lf 9002857885867424645268) (lf 8855401024664405458996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110882003) (lf 1022439171941974048) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564565) (lf 6936768486617095995412) (lf 7852564565) (lf 7852564565))) (node (node (lf 6641602578041397330052) (lf 102263507501114) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325099) (lf 13690896460) (lf 12819325099) (lf 12819325099)) (node (lf 8523604047) (lf 124807858061382) (lf 8523604047) (lf 8523604047)) (node (lf 114852565098911132447113276) (lf 7231952421693516349462) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286731) (lf 2089201) (lf 1044939577221431318) (lf 286731)) (node (lf 127005875364007) (lf 14630469639) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 15301640276) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 7010402336126691033100) (lf 811075) (lf 811075))) (node (node (lf 7379454317793767374980) (lf 3473719) (lf 936836689597956128) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 1080983766396960858) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286983) (lf 1080983764853276750) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 6493920524759159963662) (lf 614443) (lf 614443))) (node (node (lf 1237139) (lf 3457381) (lf 855780692398161968) (lf 1237139)) (node (lf 1080961229026295952) (lf 918829987132964910) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12396576851988690042896) (lf 1022435872199081998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507191877809) (lf 8191210130727875624974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214780943) (lf 1144008871808172039) (lf 8191327250706466537534) (lf 2214780943)) (node (lf 105015642841239) (lf 139650191573046) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 127558583894054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 855765299235373076) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3195149) (lf 127553415905302) (lf 1335443)) (node (lf 15637749927) (lf 16912523388) (lf 15637749927) (lf 15637749927)) (node (lf 1144019321196298414) (lf 136354072559706) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003074085041039229124) (lf 6936651388628737638412) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887797121270329483268) (lf 3350935) (lf 7010591500505180471332) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 1144052852743716988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 1144050653250650196) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 3482023) (lf 7305766438277950718008) (lf 118207768879251)) (node (lf 12550824083) (lf 9371927869829187059758) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 124804502618132) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 127552879034382) (lf 974931) (lf 974931))) (node (node (lf 158331889188880) (lf 12080701492) (lf 936857580318883910) (lf 158331889188880)) (node (lf 66524279119913) (lf 119859250413626) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018962432152) (lf 127558584041528) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130777) (lf 6493974572352735019030) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 319495) (lf 3490079) (lf 792721501521838112) (lf 319495)) (node (lf 11745468587) (lf 1117004866700378188) (lf 11745468587) (lf 11745468587)) (node (lf 55531042054213) (lf 139654620758136) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 7674593209172499939340) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95667176464518) (lf 3440975) (lf 6936768496512700645414) (lf 95667176464518)) (node (lf 105015105872015) (lf 125355869110316) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 124805576613924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 1044923084009897998) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 3391869) (lf 8191327247407931654200) (lf 3825475609)) (node (lf 103916265447589) (lf 918833285265195060) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 127558583762966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 100064618512438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9150418326558640242840) (lf 1135009369000886330) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1567303803656110156) (lf 1022431477373730878) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1007675) (lf 7305658333195195957270) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3309863) (lf 1044938478380875808) (lf 598057)) (node (lf 33538393350157) (lf 131950455947348) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834058006599) (lf 1144026463994544204) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063144) (lf 7674701295563557027852) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940559) (lf 3277145) (lf 8191291208715307974694) (lf 14026940559)) (node (lf 62125695672337) (lf 98967723868206) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523139655) (lf 1022435872064864268) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 7010591488410552565774) (lf 16175194343) (lf 16175194343))) (node (node (lf 1794187) (lf 810742499852582956) (lf 1044949475376365628) (lf 1794187)) (node (lf 34638441930791) (lf 9372026952319524274228) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 846766896543399972) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114405) (lf 6936804515414115024916) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412526040113757855876) (lf 1135009369739460666) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570860085) (lf 126457528238156) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 124808529150032) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 828744800982728726) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139654890193136) (lf 8191237156723686408214) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 15301927012) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4228341807) (lf 16912449620) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 1044913188270882828) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 3227961) (lf 8191327234213792120864) (lf 1155211)) (node (lf 8707709976289488486564) (lf 1035953267681312868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 1144040757645852750) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 666610816350584846) (lf 1941707) (lf 1941707))) (node (node (lf 1728659) (lf 3424615) (lf 936845485690978352) (lf 1728659)) (node (lf 3959857203) (lf 963865983540903982) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 127558583697422) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177905) (lf 882783598464761870) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375612431) (lf 11678031918) (lf 1044957172092092478) (lf 6375612431)) (node (lf 135801968320663) (lf 1026920777310126134) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 936845486160740400) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 7969876226739257507860) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3326221) (lf 6936714450018637217824) (lf 1089541)) (node (lf 12416589993) (lf 17046741118) (lf 12416589993) (lf 12416589993)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 8191029985643268849676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11611021453) (lf 3227973) (lf 1044936279626022948) (lf 11611021453)) (node (lf 97318524510375) (lf 7527082324569524437036) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980291) (lf 9371981935014948159574) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 1044917586451677198) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 3473779) (lf 8191210153817619808312) (lf 963853893275631750)) (node (lf 33538930286629) (lf 837768491972378676) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 846759199962005526) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 6936651393026784149524) (lf 679987) (lf 679987))) (node (node (lf 2617548835) (lf 1116991672560844852) (lf 1044953874094030918) (lf 2617548835)) (node (lf 11511308765289750265880) (lf 136351925076026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696389844770185298) (lf 1022424880169648188) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16712114393) (lf 7231844335302459260950) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1368199) (lf 3244321) (lf 7010591498306157215776) (lf 1368199)) (node (lf 11745452195) (lf 117656670355534) (lf 11745452195) (lf 11745452195)) (node (lf 97926681115941660810297348) (lf 1026932871938031692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 7231916387398939181068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731791) (lf 3244369) (lf 7010591501604692099110) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 138550008840236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 1022398488668962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 6936723447322287325198) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780631) (lf 3506557) (lf 1044957171689439288) (lf 10805780631)) (node (lf 134702591025317) (lf 981883680853704756) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 846764697520144416) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 99517145063587) (lf 1026920779659116598) (lf 99517145063587) (lf 99517145063587)) (node (lf 94905178124558541550665770) (lf 9298122885732774887482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 1022425980218163268) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056379) (lf 6936768487716607623190) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3408175) (lf 855771896305139744) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 139647037456468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 8486484170782192386124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 8191237151226128269324) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879587985) (lf 3391835) (lf 127554489647142) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 112161863598126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784527) (lf 1022398488803180558) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 828740402936217614) (lf 17114718383) (lf 17114718383))) (node (node (lf 119859250872458) (lf 11543814188) (lf 127555966042172) (lf 119859250872458)) (node (lf 65424633159703) (lf 8412553067204515938358) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1022431475628900388) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 56628540203047) (lf 1089614) (lf 56628540203047) (lf 56628540203047)) (node (lf 1423205656064065580) (lf 139651667968076) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 14967054497) (lf 118753900331096) (lf 14967054497) (lf 14967054497)) (node (lf 14093884496544365527102) (lf 7231970436092025864214) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1044943975268007958) (lf 1597573)) (node (lf 3288670247) (lf 16107044869) (lf 3288670247) (lf 3288670247)) (node (lf 69823216672815) (lf 126458199326806) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134604257418382426148) (lf 7674512144379207122956) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 11476787339) (lf 3391803) (lf 1044957170078826528) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1080990363466727526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 981902372551442516) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 6051207674188580175886) (lf 1958091) (lf 1958091))) (node (node (lf 10182981059645284720644) (lf 3391851) (lf 7010609525898806263864) (lf 10182981059645284720644)) (node (lf 12282405043) (lf 1144009971320078382) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 1022418280415428628) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 8191246159524894654478) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375858199) (lf 95666572001326) (lf 7969930296323065118788) (lf 6375858199)) (node (lf 9076626847213796245654) (lf 9150548930943806783542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 846777891659677752) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781943) (lf 8191246162823429537812) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 565253) (lf 3227925) (lf 8191093047033168429088) (lf 565253)) (node (lf 3154485291) (lf 112159246368844) (lf 3154485291) (lf 3154485291)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 7674566187574735667212) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 1044938478649311268) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 100067101294636) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504331) (lf 8486529214475047567450) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 6789122473134578204686) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 3375481) (lf 882806688208945208) (lf 1253401)) (node (lf 64324987297813) (lf 117659824472116) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 1022424877619511318) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267))) (node (node (lf 12013838499) (lf 837769595174993974) (lf 8191327260602071187536) (lf 12013838499)) (node (lf 136901614297269) (lf 918836584202731578) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070931) (lf 972880880249536572) (lf 14967070931) (lf 14967070931)) (node (lf 16712016089) (lf 720658409925640214) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 204807) (lf 3195173) (lf 7969822190140798730272) (lf 204807)) (node (lf 12550758539) (lf 131950321729614) (lf 12550758539) (lf 12550758539)) (node (lf 125907840311491) (lf 1144026463994495052) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 6936804511016068513804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 3473749) (lf 1044936279760240678) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1022408384273760268) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 8191102044336818536462) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 3408255) (lf 855787289467928636) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1022425977802244128) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 738671708923527188) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229436579) (lf 12483338298) (lf 125906229436579) (lf 125906229436579)) (node (lf 11585104751532957909034) (lf 8486529196882861523002) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604059) (lf 1022439174357893188) (lf 8523604059) (lf 8523604059)) (node (lf 14020088513050675347548) (lf 8191147084731138834454) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1384581) (lf 3211569) (lf 7674728328156437577760) (lf 1384581)) (node (lf 103915460059301) (lf 1080981567373705302) (lf 103915460059301) (lf 103915460059301)) (node (lf 963880284776317062) (lf 9371981929517390020684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 1044949472155140108) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 3539291) (lf 828759094633889840) (lf 1204243)) (node (lf 132503030849705) (lf 119858445107246) (lf 132503030849705) (lf 132503030849705)) (node (lf 100949364644900102929465358) (lf 1022413881966198798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 7674692289463813898254) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1220749) (lf 94567060373548) (lf 882809986743828542) (lf 1220749)) (node (lf 105015777091763) (lf 12214501430) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068487) (lf 846767996055027750) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 7231970434992514236436) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811120685952419553286) (lf 1089620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12685107373) (lf 15301640270) (lf 12685107373) (lf 12685107373)) (node (lf 1777873) (lf 124809468690524) (lf 1777873) (lf 1777873)) (node (lf 17114718431) (lf 846759199492243478) (lf 17114718431) (lf 17114718431)))))))
set_option maxRecDepth 524288 in
private def p40422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8e42f8824905320a408e892510814986038926111dd4c7e98f8826a64323b498fc93d11ad4c76182808e90c324f4430531b8d822b3a98cc24307e20f6a98bc2fd262b1bc416d5313a3b21d8c33f87de914f0f6c45385bca62314bc221847ea61f0e8c1cd810f02b204da986c25100694c2e0be9076a6130cbc19692b0914f229c45888fea60f1f3c20a92c8a5e71e3c97948e5928a2392982c8b1114d4c0e4478919925e246293bc7cf082a49da980c7cf0636104c1eb495b92b622743f9c7cb0fe61cc41eb458f8a06163a97fc195230d4bf6900894ca5f71c0417082d6a503183494052f98f0a1b8c3f852f7841e0b6297ac0ed01994bce095837ca5e311cc31d52a78e524a9a977c66f25db08dc1e952eb8946023a974d26100e14b9e42b8897927a225a44dc905113523d636e88f4a5cb1b743f8492192421a42971c6f105ad4b862398f1ea5bf151c8c7494f8ec62d8240dc81b129d4b762828704a5b71b2c28c84e8a5271f3425886bf25252086410894d0fc14b6612c86aca5af4ac435648f58f9a1ca447a92a6a5874b0c47252d58fae096421486f707d21d2440252d18dae4b42969c25307fe4b4605e829a91eb23d43f888210e4a25343ef52cf92ba23d2953c7cd0b7216dc34392a68fef1f2c3fb52cd8dd21fda965c12b20194b263c487f48e531f244ad895f1042206c4a688f70b7216dc33f87290fbd4b1e0638f2c861b043c09e4309861a0214184458f85c21c122c4c58f0e8e1622962c6eb0f961e2420f87f2a58725144b052c18f961f7c95fc87d257b1f2c3c286e30fe518fe306863ea57708bc1148630a573185430c8212a56f247c3f8491d9042247434848fd8d2225344ae891c903b207447e52b58d7e172c8fac5db0f964ad43ef894d104223d44ad91f4a56b176c25986e90f961c9439487f122b616d2959c95111ed4ac625d84b700694abe3f8915ba2b623da956c0a5088a045c01a52ab88021b5414b52a9a50a2582953c72f0fe14a9630b861900694a8e3c385e10fe14a864aa88c9925e232294fc701253b253c4a88928a537474c49352838d6e4a0c94cc70110ea257449352978dae490294ac5270b8e16d2949c95f103623dc4ad8821129a172c3ef87290b694a4636e928f8f961fca946c6cf0d594a2e12c82daa513184c3689240a50f02f414c487da4da256a40fc81f10f94a164a28916a50708fc17382ae879b0f34348528188e618fa93fc919125e239a93ec0f3061d49ee34888fb125e248293cc0bd053949de18d83d6a4eb14942b047f18f961fc2463c5b509a223d44ae88c6a4e705941e952718a5e1642937c8f524db25744a6487b925e21ea935c7cb048e106415a87f910f624bc4b1526981a2033c0148083026d499e0838124a4cb015c10886f5242d498e038889924c32494414525f86561d54089839c8c8710ec24042c180ae190c1608212a4bb011411481bb03d50d9e1c383c886bb0d743a18366a4b7015c11582bd042104364a58854821704340858754a4b30c841f45257826a1e8409b51cf863e0e72846c79f239d421e24c85208adf159c2b78754a10b4214843848d21194956829822720c9494e08b85bf0a714216247849521094946021815d011d15fe324849d0afd192e30a864b0d59493e0dd81e903ce1ddc1b0524d837607a2921c0592485492e1f8889ea493490435687d502ed491e1158229052d41fe8418491212541f683e848d091641fa83ed085092241f2922d08b0916420a921c44108fd0b2616483e703820982920c7d704a61ab2916c24f2459000600880010a92114a91fc0110002152c229523da08e0874820523b843e411a2bfc0570afd48e602b822d011d48de11383b2a46b05fc0c18f48a46717043565231849e1b5c917c4b90d59486690c82f08aff085401984828af315fc2bc8754a45b1bd416c522b80b21274047522985120c42913c6150fa61e5c3aa522587a20f243b88364a44705e40be8364a4431b5c14b521f830a06241b2521d8f821c741e8808b0ce9486e25387c10e3619d290cc87f10bf252c42f521580ae485290bc22900ae06ec10a5213857a484a90ac215003a023a909c0570456085a45fc949117d484628a808ea41f1f2444e88a5104220744a688fd0b6e16e4394867f0fcd483620b80c7034d482e3e5878908421fe2904c4a7011d481e90287e7129a208444e893107ae1a3439c52058cf61a0439c83d7240724d44a288a0a403257444e51ff8f960c6c3c483df23da1fca8adc81b12bd45668ac8e6b098e456a8fec7cb08321bac12387f723da0f6a8fdc32106c947e6309862ea3ef1e843aa427585c209d28fac7cb0dd212cc3f8872f0b6947ce09581a4a3e3117c01a51ef8eca1b041f987e0a3d312e427551e58f9647ba44fc7cb23d220844a691e5113e206c4af91ef8fea1fdc39286790fc147961ec872b23c947b64af91eb92a2227a8f4c7cb113a256c1ec87310fe9479e18b83d6a3cb0f6c34087e0a3c7128c33a51e18f9623d447b8821103625344af87df0cf21fc28efc2470b6e1cdc1ef51dd8f961bac11f87f3123f1a444af83cd92a2247a1e5c3cd01120f2a8edc7590d7e1f828ecc7cd0a4e17242da51d78876125c3b78466a3ab1f341ed51d392ba256a8e8c81d12c9473e30a86f5041e19528e6c79b100919be0418089062119b6336808d0cdd) (q (ReplayFast.packedGroup 6 0x24e63e7931886cf05641b3493780aa49a2497c6d724f124b63e592c8924b1f3494a400189260002489c17b2469159e2b39252921703cc914461d8c16187208dc03b023518ee306863a83a300f40e841d3807a074a0e7c03d039d115601f845488a700fc2294457807e115a056c039015902a601c80a8815700e405540af807202ba096c04d0259032602580c883f7013c0fd41fd809e07f20fcc04f03f108060278200823f00ec08f4459807e11620ffc04f03fd047601d811c88ef014423b447580a211d223cc05108f11fd63e587f4920f2544485482d92ba20b2460c95d1225222e4ae888a9097257442548b9924a22e2436c92510d9218e4928862906724944194883924a220a45bc93d116d21ae49e886a907f24f441f48b1927a2302448c8b111212226458888890a322c442848e1920e2382465c9071195213e483884e924324bc490490d925e24b2482c9451285221e4a2888691bb251446e4903928a2432457c8af120522f645788bc91e722bc47948d9915e2362462c8af11892216482888490df24144374865920a219245ac94b116922a64a588a8802f252400b48679292219a39cc93b0e7124c649c8738924724dc39c482d92621ce2348c9230d2101c64168070905720ac0384825904a01c2411c82300e14ede22886bb0ece134c053829d276b072431053b392ce1fe29d8c6db0c7b183431e43db8bbe106c1ec87370f960f6c34787310d121fe49cfc95f11ef254447b85bca59b1f2c96643d78f9e0f5a1efc7cf07bd0f663e783d887bb1f3c1ee47df8f921f7a3f3c7c90fcd1f963e487e4a3b71f248ed47f98f961fe22dcc7cd0b7116f63e685bc8b6b1f342da45b78f9a16da2ddc7cd0b75187e305861e8c43182c310539d80b24e729cdc053273520be02a882ea5eb014c97a53558c2a4d52969c6d725a54dde3649376a62301649885317849e4c5a92bc05524ad0b0611582c0a4cb08a493252bb8c264aea933c04324cd190e02c8642a557094c955430d80aa0c32951c6e9254549663eb9258a49b08a492642c981460b222bfc22f0afd486e11d921a8423015c108421380ae084a10ac0570429086602b821889070164241448780b2121a240c059090111fe02c847e890b016424248058fa620128e6c7d32399085e02b821683d301140f445c58faa17120e3c619038d111e30b844681a3014c06846558c2a195209bc055026d04e602a8138827b015409e413b80aa04ea067c053019d032e02980ca819b014c06640bf808202fa092c043024904d602a81348c63184c31846358c2618d2329c6150ca5194630a86508c9f1854327464d8c2a19320f3c04503cd07be02281ee83d701140f541ed808a07b2232c04708c9118e023846288d3011c2344467808e119a235c04708d50fa63eb83e8a3df1f248f746338c2618ca31bc6130c6d1fb63e887eca713014c9cf4cc98f9233229b1c045271118be362862ea5731b2c9b1520f80ae4ae28ebc04723ad20661f8920f23a9005e40c8016a75f032c04f93ad81421ab29d5c071023620f441253a998922c241738ad6a74f120c30b84430ea9097e352825f04ba1d549d2c5310a6600d29a2c14d007e4d129d1c445098200a429c53a1831a025c05f51d18dc618f2469c7cb0dd213fc3fc91d111a54e7e077939aa73b1104240539b8142033215bc2b9056e0e6a9ccc259084a0b6a9cbc05300ae0b62645c5e70bca322a9cac6bd039a09ca664c7cd0f9633229c9c0590b114e4630c86a503d60a629c6c3c327194e3e12983ff02f60a6a9c6c3c1011d4e2e6218473184940fe81f8f530676418a9c4c077004a07aa9c3cfa51d3213d47cf53859e1e462427a9184a707015402b83a290431f244105381a3a624229bec60d0dce1e349be537f848e4dee20c937aa6fb07dc31e537b8dd6256e3e4895aa6f31d8435c87e18f921f82439c92f10e54dde02080470a3213b29bac4b323b14dce1fd9371808601143b891faa1af07dc86b47e38f921f8a8f3c24723cd4dbe13d86aca6db07c417082aea6d7179c4fb526d8a5a175c2db495b8fc249b44ad48d1925e234244ec5d70fe12086410889ca57f1f2495f87e0a68b15249a2536986621d529aec77126b94d9e3e7824708220f5a9b2c043008a0c841fd8364a6c7010402282fd049e0a629b0c87b11454d7e75f833b1d1924d64a285231269480e9018738a6bb010c022831f26b921d64ae8874a6bb0efc1b1535b839a35c29acc21d1b1d4d060389341015d4d5e3788259084a0b7a9aac6ef0c9d18be309862e922f245c4a288ce8cc30c9c1cd462f8ede1984317490f925e243a9a9c42116e54c7e371863a904f24f441380708a23144498f8070a64701c499181cea6a31d8435c860b06c60d840e483eb0c3e1f849a7c90d128a254a9a6c159011d4d2e15e8212908f2524423493392a224cc39c534989ea157452c5347a68e2b0c1f78ab4a68f0fc41f98b34905320a403853458b4204749a1c8eb107b252c41e45a1892616829a0d32f104923b6476893d267f215c0d7482f82b604d2086c10d105d4cf628f808ea677314420c8b08911b251444653398ed24cde4a28935926a1ce299ac93d11d94cce21882d6a4ff1e2c2b0927f0c754cc646a932f929620ba996c16301ee023a995c3f107de25ba994c0f9011d4c9e05b829aa64b22140d7890510b5) (ReplayFast.packedGroup 6 0x3405455638aea04daab0c46708c6186c26181d110c220c4057555f871a0e0c3aa54fba9f60472aaec62b08cd556e41e811caab3074caabc1fd10ce2172aaac371036e07f2aa9d32f1071554615080ca8193024c064554f8c4e119a27ec48b092213f2aa6c09501d20332aa5c7510e8a0e7a3f9c7cf2a92248445189630fe5552639687352a8f4a3caa2d1ed07ad550e11881eaaa834a7c3ef553f846607a2a9ec79507354bae02392eaaa771f5c3e89539a68e2d2c56b83ed177154de04a80beaa6b14bc2c55533920a1e9a5b0c7670ed21d6c5b0553195aa0fc45db552f8cf24a3aa96c82d127d481e18d9206aa574d3c30e55298e620f5aa93c389070a4d52a92c0d901ae4132a91c15d06a20f4aa90c0e501b63af27adc03b007e00f47ad41ff843e07faa8fc4951be954760ae8364aa370e1c09d4caf870e05641e84b718d821d8c3f04b6596ca2dc43b58cae96cb1d743af8b64aa334fd43f15517a74a162a4a1c785257a4aa44a155158e921d4c2c55513848e0ac2a88c08b07a149b624b926caa1f24144b0550d836e073aa85c28503d1542616180ed060d51ee1c282bd28f5541e3eb832723ed541607580ceaa070c9c1ce550184b252baa7fc7590fc552662929498a7a71d8c9e954fd8d7652caa7dc833108153e6041830ea9ef1df43fa54f5841e0e8aa79c0e10a264cc405654f18d7e1f92a77c10f026d53b618a837aa9d708fca4353cf877e4f3aa74c25307fe0fa2a73c41b176953961938754a9c71df4a5454d191fe2074982896529a153860e4861ea9bf1df4a6954dd895219daa6dc1cd0ed2187aa6cc4211259535e18a9336a9ab1a3c1ef54d388461fd2a68c41b0fee1fd4344873107bd533e21194c8a99b1cc43fc54cb87de2512a64c6eb0fed4f3e18f93cea98f1d8c3f154c58efe4cdaa61c4172505530618f83bf06bd52fe127829aa97b093c16d54bb849e1ab2a5cc0dd015d2bae35c86c115d552de29385b6a96b1bdc2148804a967114431054b183ca0d92a57c3fb24b152b6190825f24b152ae118830e903f12cc37685008d23207c34853db8eee4f6aa54c7df10fa1fd2a53c615294b1e743aa54a38eee47e2a12c76f2849528634585b4a93f025401a549d8d821f7aa4dc7910ca92cc63758b30a93304aca4bc5950ac5525609584730ac9524e0aa8134a9230794318548f8f1223e440e933712ca1a0c905548d8f3a193a981d30306f1522e306878d266d49e63769278a913090c1f89300a90f031c37682b099571d643b18caaa90b20b44a6548386364bcaa40c6ab053551fe25980c70dda13faa3ec15b027522264448738a8f708b410b54798d061fc2a3bc5210c0d51d693785b8a8e705841e8547186420d82814c5ff28e240a40c78f2aa8e318142ff9096a8df0a3c356546d82ae04d2a04c525281151ae0f294698da218daa33c67f0fbd51961fe87eca8c712e4a1b54618486517e18b83dca8bb1b54a2dc40b0fd95166292854ca8af0f84218545584a60fa2a29c3210ea9514640e89650fe947863be875923c1513e4af944d90361f7aa25c6b90ec21f7aa24c0bd09d5511e04f80d0a88b094c92c544383b60a5aa20c527285d50fe25c85c4a87b11b42c354258f225092a1dc557266d50e621f8462a86f1b5c05e84e8a3c347842da867f0d0e1f7c43e87f0a86b1dac99b542f8ec6172490291e10b6a257ca1752c3a586158aa19c8b111ad50c63ef86790fe150be34387f0a84b196432686530d261bd495d9425042150b62c987a4a85721f43f05429837e079aa13c8e112ad50960dd8630a84710ec23f54218fc24bf41ec51d98eb21e042ca91d9280223e2a0fc6f30f2e126ca0ec4a90c99506e37987970caa19341178676a8331724a0bc6b923e950561178210a827255c3ef5411821e495aa07c81d12ca4be2a06d2b30b69502e22988bd00e150262ca8560a80f1d6c30e5405a3a21e94a01c8c1127d500648287a4a7ff1b3c23091f8a7fb1f2c20d83170ff24fee499895ea7f30e941af53f7903a24c29e5c6cd27954fd640d8940a7e7043c9f8c15902694fbe11d8670a7db1d6c3d353eb847619d29f4c237079123de259852d11ee24529f3c82b10de07e29f2c2db05ba095c10a53e3910a20aa9f0c25907d146469ea85b8a1334264815819123214f7e04e80d0a7bb20ac44282f4a52b1aec94a53db83ca0d7a9ecc95f256624929ebc8b508a54f5693787e6a7a71b043f35205a566206c90253d1880610b29e7c77106c14f36096884710454f2e3b991f8a793027497a53c7813a03329e2c31707bd4f0e35f87dea7831d649dfc6bf0b964ebc9ded26f0fbd4eee07780cea773234447d53af8a5a172c25885b4a72311b431d5351846207ba9a5c2390ce14d06293931f896616d298cc10f02694c4e25885b8a61f06b40d452f18b12161c2998134a59317a429785c4a52b114430e5283848e0f7a93fc0ed019d49e611f8920a4db10ec241526b8b2a1e92492c4b1124949a601c9340a4a71f249a848a78f9e229a463c7cd118d477e20b91dea40f1f24903481984862062927c053275d48d63099390a453183493f521da7064c3a902c7c9262547fe1739282a3cf0114927467d8cfa48128e8c78b25e12576375926a92a308dc90e494b882a47fa4a4c60d23a125163e791e69287183498f493d80ae4d2a49dc7cb24d9))) (q (ReplayFast.packedGroup 6 0x502ab71c66f049e53e21acc34703d50d2611d8672813704941a483590ea9026604c809b0d595b862b896d8adbf00ec0d7885510ae20f4413800702395b763158464aabb128caae5637845258da414c03b10515b6e04984c701595b660ad94ee89bf101c26f42c7887e11a215dc2bb058e1ab2b6bc0890116192433a56d5893a19249ce5569894655a2b69c62924b95b4602796cf9056226c1d956cd806600bc233808b02495b2e01981eaa68704749a1859aad9315ec0898136ad8f043c41756c5843a06dc0e956c3847608cc31856c18d9213aab5fc09f0576032ab5ec4972845482607d9208ad7700fc24992e8ad731dd43b981eaad6f15746a75247a48e24f41ce8214ad6b027495256ad8d4a5ab2b59c3bf2cf15ac602a80572a954d4e6b68bbb08262e3a6b6c41b26a5347e68d8d6d1b420cf468f56af81ae3432b56c29d2d320a6ab55cd19029a358aa2dc6d50e7e516ab54c0e1015d5a9e15382f0ad4b37842488df4a6b34d646be56a3867a5432b50c71d0cd95a7e0a881491a595a760749688ad370114020829cad2f1a943a886130c321cfc14d82972cb25a5ab4cc6130c32550ab4bc36103d5346eb4b8d23066e346ab4bc339067635c2a19c437286554761e5951d07a15a5601f803d1ae94c8e0db9322ad235a44412569381ba03946765565907a5592b48c83d023d5a3e01d803f1a4d5a36161830ead170d54b3c4cfd809e012c67e5689812a032ab43cd9d043e363ab42c08501060f4ab41c08b011a0f4aad0c6b12b415a0627985591905595603d9654a8671564a19567f967a2d0c2288b38acfb1234412567b8c26185411d867301160f4ab3cc6130c325972b3bc051009a3502b3ac7450e9e185430b84810b1959ce2548672ace31d143a886150c320854109842b073959be34785baacdb184c30c823503d559ae6ae85491ac559a6309861708cd48d603d808501ea03ec91a565980865962b33c95f23d60f62b32c6130c2a01e403b8670a7c74f8c178566182ca023c11b9660acc7497416b566184660a62b2fc213073d597611981ea9bf737a46fd855d1a95596e1158212acb3042404b92a4acaf184c30a808b011219c2b2ac08501ee03c491a5653881659463b987ecac9f05bc0b58034ac9b1b743be928ea9231ddca485261a4c2166aa19c49509e611d4a19850eac9720ac44d9236ac931a4c34c82daac8f070c1985645a4ba58dcb21c6d123f159060ad85752c7f126c2d7563d8876119a45cc8b911dd16162be85850ea958ee41e811aac7308b410a526782aa499ab1bc1bb03cd433e15690ceac6b08ac11c8652ac670cb412e83e8ac631954a0a864cac5f18dc11a91f8ac5b1b3c22f8636ac571b5c14e56298f621ee43aa47198e321c3c35656278a5a16f2b12c427239950be29385db285d588e3c4928eab5356a449f5621846607bab0fc02f03d5587635c93f8ac3724fc3d45619a8561fc28e8c60d23a1585e0ab8136ac2b49bc2dd56138fbe49bc98f56118fbe583e9fa87a4a9cb1e6ca725413903a1acca09560d8c761e9423685930b0d582e2f78804abbf577c37f560989321212a02c6df0c1a5012b03c15902755816460894cac072554b00c90d0dfd57fe0418134abfb14bc2c3489d8f0e227299fc827267d57ee368829aabf30cdc30f55f78b9247d2afac4490c3953963eb94e4abe750044b055f1a60a259c94755efab72187aaf6c231060d57ae2f4943eabd3037c17880a9265e21faaf3d5b90f49500e3d294030c755796192810b06c9578e947868907ad14fe4438905266e0d0429f87a8abc31e9caefc9051255577619383e89247248449155dba872118c21d85869223243c47d48cb89a6232c48855d9846a07baaebc3151059575632c87c6aba711cc95185e112c6234427d55d18fa61e6cae7c31f0ea9573612183d6ab970b8438055c983760842ad0c6dd0efa568494751f3884247ca9fcc96312c2243c482861f0f4e07249fc55c78e920d7aae2d5af12c5570e2f48586ab8307943688296ab7f241c49455bdaa662582addc61f0f4e56e64838940a9c3243ca7055b7a3a64a3aadac32502420d82ad9c32306bd56c614f829b03b6095401a55af921a1c02ad6c7470f8d56ae3ca83bf239d56a68e987f0ab4f1d941f787e0ab4b4a6c3f855a388924ed2a48c6d1292152b63eb94acab434a6c37f559f8ec61f7a3ddc11102261eec3d98754ab3b00bc014812f2a2d566e15681f8ab3304e4acbc11302221d52acac25704161bd416b556382b6558aa4dc671293619da276c4ed0d2e1392ac9c32306520f22ac8c11b0766226c421558f8da218c2ac6c00501555546433955103f1562e01c80e11045562631184db08c9191632084808ae719142b98482ab0f1a6435584e8800300040554459a65e22d4056845904c6186c0f7558586aa0492ac1c7770c6d5606028804d203955fe379880483f707ec42e557d88a622f441b54f9811253e2abdc6930d3e13a2aa0c6b32a8155e6046830eaa7b0c7ca9e55778f3e1bd4107864eaaeb1a5c355829689bf1b5426bc7750fd90e8626b84df0d590e661d0874907310f3e1958325079d55ce1918329079d07ee43381faaa6f03a4a9b5571822a1d52ab7c101023955b60df81eaaad718a40f555698c5619daab0c06900de1224ab0556780da01a403781cf10ca210c41a95658236) (q (ReplayFast.packedGroup 6 0x5a8a08ec149023948162e49204af131dfc9f656538d9e594ab91c0f32e4515de0ad8576aac308d4ab04f37846a3cdaac4c4a72b11135e20484d6aeaf0ff4bab556b846a55aa1acc23306b15bee0aa96faaad308d4ab456dd89465b72b90c22f2e41543610e950cacab1a54b2a52358d2a48d2a03c6b1280d5e1e3669652ad5b1a54b56558582ba5612322c49d0c8954f61df953ca3a31b948e840c981aa0322a85c2312a15549606d9524aa43039ca90551b82b2546a575c6b315d525263c28948927b08ac49e4567887e159a485c2371215572611495c8ac7b125cb1e557f8f2e55faa35c77728d55e1624c939ca4cb06ec9324643892e190a926c045249957c620a95f124ed5e0e121841507ad5e063cb9630aeff55c40528176aefb063c0c98ef8aef3109caee544fa89e588a192c3252ef15dee0b492b0aeef50acb115343829a4d0a986c0bd0c2612e427586ad02d605bc22f930caeeb0bf4a5f547f8bba51fabb9d30512b21f8ab16d20107ad04863bb81e5125e58b412a8251006a0c940908364aee319e43409546ae6f1e7c32a572384620a1418856c58462079ab5fc2390ced15de2bb8138a4b70e1492d55b388c65cc42335573892a039c41155678da61fb2ab0c4a32e45553e3ce8652a947079ca5181e8a84706dc0e852098ede18c2801c25b05a24eb27fbc057006a083409a4fd781de4f1a7e6c5a50b113cde31581ea9c5f1b2c391400b807e22dc413800b08a5026604c8ff709263ff424885ff1ff5220e19d811e821b04340d745738df6148204cc0990ae63fe2320c1e9006655722b9c48d1ff6123c2ff8ffc8adb220c42c41c58f26164204cc489087602640e2846309ba38bc7ff85731e6e151c7fe856d2002146c30086411f653f1e07a9736879f08e490441c5838a38bc1e78f370ae65c4269dc0a501461ab22b9c4890876026469c8d3b2ee6400cac4864502123f1c02c804709aa1ab40518035036a094412b85731fae09b421d97732ac23f1a1e7c3cf200519060cb93c71d4d15a60cb8ea6879f071408c85691c5e0264bb98fc70876016402384891a7634e432283cf2b121ab40518035036a094412b85731fae09b4ab3833b1fc65dd411d92eb02c206322b9c0fb04721c7c185456981321354b8843cf891210ec04c8645038a38bcbb98fc7008e34ec69c802f2e22130c1e784d509b61ab21e7c05900da01a4bb8884110665ccc0578ea704da03bcb5f8fd6838b0264058c4dd2e210266b88942309c210ec2448ffb092a3ff4801954f0ae65dcc02c80471a7634e4b1e80991e6e057c0858125017202d497580352d8656ca04ccffb092a3ff404c86031f650266244963d1ff612547fe843b2846138426c90032a9e15ccbb98fc700b2011c69d8d392eee15a43aa809906763f8cb6187c502ca55cc1e7922b016200d204cc61b200601b4244848100b234ec69c86490c823f3404c86ad2d8a07144318035108203fc08d5777891258f430d9003092a3ff4bb98fc700da01a4b8a926d1fc6192419d8fcd2d8a217cb805423887612247fd84951ffa400caa785732ee63f1c02c80471a7634e4272963d284612ec9ce96d50ad2196c7e68755036e5ddc0af810b024a5de61918034aeef12547fe84891c5e5dcc7e3843b00b2011cab0826d1fae4cb40c6577581f20632bb9c43b2aba400abb8c11d01fe028c01a576f81ea06320b9c17300694ca60ab9328aedb12442a284c5117322e422954538fae514abb5d2412ed305b40b492a4aecf0aecbb2c0ed249d51662e69458899f12bc2675763a53a1c12bb0c6170c2a1d3c3a28587196b126424042dd85ba32342ee8cb485bb178c2ec8c9085ab0b7435082d4aebf1b84158575d8c1a1b6c48e575b8cb255dab28c6cd2ca15d66a7486d50e861fb2babd2590eea1a643f6575592ce1fda8f9ceb51e56157478f4851a3e621444b3920aaea707740e344e589ca13a4367963cae9b0c9c9f041a7ae9a069aba8c0eb278d5d3e29785ef0b895d364278964ae971d0c1ce467d8cfa5082a02c78b0b2a5012ba4c6b32b4d5d1e3ac9618a5bf4b7c7c85745848e252aba1cf2b237e13d48da57418dde1932914c47324515bf6248843709e65bf2ab7c1412add5bb62c0813691635bb427988b0ae7f05641c38134ae7b4ba4477859eae77039499f57398d8a18c2b9bc4dd017d55c608b9570ae6b132cb99c09301aa02aab98c6cf0c615cbe14086acae5b13cc23a572b836e07e2b94c03f09224ba2b93c49b011d5c9601480cc908703bc066429f8236210c44d83b8852b0a5434c829eaab706c40b3459d8b3a556c47557238c5619ca45cc8b90b355c863248214ae3f126423f571d82ca0f42b8dc4a308cd5c6624e8482ae2f079cb2181eaae2b05943e284a90b5d5c4e24e847eae2310ec24b8462ae1f038426380aaade7132c05548b191ae2354458932f2de611d62468474ae1b08ec047570b845a0f22b84c0eb01995bd6b7a9700ae0f565c09b570582b604dab81c49b08fd5c0642a81aeadff131422956fd8abe11d2b7dc107026d5be61c4837f0ea95bde11a922aadeb4cbc45a84cd08a65bce00880aaade3006c011808eaddf06fc198435780320084047434786ae0d1c3aa56ed891a13cc2875565a65e5592b75c015001a1334abe80aaadd3133405556e7887a11922b6c4a50ada11fab72c051086e) (ReplayFast.packedGroup 6 0x131c740526b8f0249aac49ce65098a398ac48c08b011219dac47c5050dfd623636f86b108a21414a03988bab7e1bfa2ddc8a10b7662263459336ac3719bc1bb4dad9b5a586abe8c64f2fa219529c8c919272158c6a3590eb02420944b889630b10f07c41d2839ab0eb02f489e9874b10b18343bf97d8af570c8cbd55883879a24a438058818de61e5c327587f847a2482c3ec109024923fe3e788f911fe4cdc982868d07bd14fe3ae853eb0f71284231587983ba0a5ac0fc5c7303d23de47b91d0a1d70484875514d8bd65eea89ec4050362048cc174f73a27a3dcc8a65877896616ea93dc5c7096249eac3ac6d70d4255ecb15969b30e707849085871a13e3b3c0ce8fc2af570944bd5586f8d2e1aac14e586db03a61ae22484ecb0d310fcc2b50eb8c261b44a3590eb30ad619e12b98658416071a272c4ed092e1392bedd7db02ed618e0228041052961860bb81090319617e37b842b23996156ac198550c6161760cb8ee2b0b710fcc2a54978f02525ac2cc51508cd615ea35949130ab128c2315853806205dac28d57102ed52c63bb94b0b09f1144c0e584d84166132733d149098e399a917c6c9245d605e2e39816a9af1e0ca6b584d8f3a4d52c25c0c70bba3be2c24d04f1dce063c7ee58478112020c183584581e602fa93dd27b303d610e0bf829c90ef521cc1592b310ed61063618920b07f08dc183583d83b60a72c1dc17f06aa0a52762cec5033a3eda7d9cec11f6606748365839821e5cfac1bc43d098144f68a685470a9644f2c1acecb1f7e067484d4569b06615a480058338326063c7815831aefa60c27b9cf730a8a3ddac18d0631f62067475f577daefa3fc40cb8ea4b05f02f40c6582d9e663d4c0ce8e8c9c53390c704819d1c5151161fc9444b057149c2ee9829896616f296ec6df25b9609e2ee8924b04b065c7515823810a020c1e85821a202064c7ea51f18eee47c27c6c54b1f19136626c84e10d59605e3b38451302e607e293981eab771ac4add581f896216eaaa9d5530191222e1bd888b127d6076358981b280d60562e39814b03756fc3805819905a2422c0bc9110c410dce29387670c1611442e38372a7ef5cfc09a812306c143ae21e86aca02b1a4c34f84e286ef08dc1e843738962405487585bb06ee0dcc9fb58158ece1ac429384510962187448885bab0271b8438058118cb2603e3c8864ea0d7063407993a09fff3c04835818f1ffd47c636791f923e218c2c06c1df00695d36212974cb01710f4231580980e223642875807a21e3da42a3910cb00b1e042ca87a8b007057c092580180b211f401a57ff845a084abfec08d0b5d50762d7963f28395feeadf94daaff3140c27657f79182249abfad3c705a95fce11c8310a9eb1e7ca7a4dad9b5a36a44165143a29e3fb42af9142afe3029404b84e8a29b45347bc8549227d5fbe29385ba998f03ec1884cbb888a14e264ccc99198e175465d57ed85ae4bd416f57eb905e1642bf4c20905b15f9e33a8630afcb58bc04684a32fc94aee95d8212afcb079c31857e3abba1a848e657e189da13a402392b0afbf5f644a057dd8dca11cc47b863eafb700b429c57d98f9a149c49957d7a57618c48f18636afab0f441b154058eba50128f8c1df23e158be31b962f03cd503644e852d0bae50344af54e18eb61ac4ae2964d05c2258ca708296afa708ecbe8c49d0ced5f3e43d888ea6db1bbc391936d26a9571e39d95c6a8870944a2157cd921e243430f826b0e015f2e18f81db2f815f26107979507460e6c01897c782b204dabe2c20f0f3e0e6c1d287a6a5f71bd497d57c384b24962be0c2570412071abdfc689251d5ef635c87610c3d5e8e3658519017a24bc27481db25615476bdd82510646076c0e3842b057a080caba97a30b8a1d04a8e57bbaf6a593abdcc4bf00695ede10681c6af6b14d425e85c4af6712e405e86d709d55ec6022807f008601f4912835ca8eb12c42e5947528955ebea8e835eaf0300d402c9780af5b00cc2219780af57076c0e355a38a3202f4ac384ed2b4624ba908c51b24215ea6358890f121a501c26286feaf4f12f4b2757a3af461d4c2e257a586ba05fc14a57a38b8a1d0429a835f03b6593a980c7e125fa4c02348c4b30d22521abd0c253052d5e7eade964caf3b08ec33b55c58dba1ac4ae2964caf371bd410792faaf3350acb16c94d0d1258b2bcbc24f0d961ab2453c5df0fee1fd434486870e5e229abcad08d2e2655dabc9c7e110fa5362bc8d1ef10fa533abc7c7692f15069e37585e7018e069c3fc55eb8a5e57aaaa1c6d72c56550c14d51918962172c8c855e1abc21c02adcc6bd0ed25e2cadc94daa85750ac947533d8a3a4cf2981c78d03ee4c0c9be578dab4e4bf4a6555cd862e0fb4ae6578b87521e0c3d356df82925b7abbfc6a72efd513e359944eaeef1accbbb48b9892622e2458c0e1116116760a6859cadcb122cb72409b82ba026ab4bc6952d2d56460a5959091ef177447b548f8f96523a814c5f92051097e3eb825ea74f01649d348c78962231a8efc7cf23bd57c63c495f08243101409054598ec65162ba3c77d2e8d21462f28850ab3b01f4ace55d38dd2574aaa4c6832a9152663c79498a3ff1b848ff51e78452479abc1c31b2f055e063799780ac471b74b1148838296220a994c05526515d662059758adb7036cb6d56a3843a)))) (q (q (ReplayFast.packedGroup 6 0x13aacf5c41f32c5648e3ae9922b0336064c4e59abb3565932a52c52f294967a625c956733cf1d042e255498752105418d877d0f9e657caa498cab3ab105418d85c50ba667543fa59b1b3625932cf2c2432be111d645f8474a9331794a4c59258c1a6492cf1d3c310fa4a8a97dc25725f55136a268940b3c314ec99b544f8dba513acd4c2473351677e90b82d6acdf59bc1ef58dd8eba6372ceec54133b1676e12183f1331e4bf41eb59d9abce501ac20c4af3081675e3ae9294b3ab47b41ef59d38bbe6746209831b0f9e149ca0785bd24071a3c345920307bd54be3e48933266e257c4a9952ea81f104c18d88fe9277175ca07893ab39f1ba43f859cd8efa4b92ce5d15b1139672636e889ca9431f343f889612942257ace3c40f2c9964963ae852532496716926839eb3870c5c1a159c1927e49aacdfc0e3267d66f6211928eb377106cae659b9862e1df4aa3c4190dd6091caa359b78a5e541acdac6b10efa1d744b189613362243c48283358c3e0cd43d359b38dd6177c95745b5a66e23e42da59b18c161df43e5875d12c625844878905335f637499b57fb8dc25fec38058898f9e530c47f88a1311216f2b05d60b0d3e5d3acd6c1971df966ae4af91eb2b9966a637684af123947561f8997927a525662e491d5114a4c1440e89593351637e25998deb3531f9c33f97eeb34f1a8414d59a58dd65d1acd1c6cb053154bea9787de87631d742cc83b10f515ee6bda97b90b89578e8e992012bc5668610497ecb33f1ba42f387f0b33b1b2c14d58ab8c1a62aaccdc6a125a118fe371863ea6f70fc412186c126f5519e959881b28ce5fbabccc3172ee25e64ad359998832658accbd74d2c66084ac6dd8db0c75665618b824707b9664e113964ab32324143ae877f298a14ec3d2598f87e22dc2bb9c3ef2ee5663618b94852b4d662e3588920b31311a42555987a4020f72bf3c18d012e05dabf2c1e72fca5f9acc2c4172f19660e37986acb30317349e158a38652628a496c961125965fe12782fd262e553414d597d8d5612f425f969b006965ee3cc8754b2f34bf449c580db0aa60321a5c34b0ea965de2e994a8b2eb011402183648fe71ba425787f2b2e71fb434b974eb2e31bdcb05c7992c1565be9ec87f49fb3412c7ec818f1dc565b63a48804b2d7255c9e1587f9192243c30586bb30fe4eda957d2af124965a6b269381313916de2ef94d10b6d659e2ed9340a9434cdc95994a08e731f2c39c58f58f9e47acc7a59658bae5102cb1c6eb251d4d563cf9354b2c3501c2a287a4ab6f56dc4a6595f9142657a39cd5490e724cdc982995f92c2578ac42d2bd310a257aaa4c68d2a9165761fd974cb2b75344c155773aee62512cacc6f125b1655eb1e8586b2ab177ca2040ad8126035405657978de25e5aca9c58b0b1214c4240595184560c1aca7c7d30dee4b62ca6c90524d5652e25c974eaaf3021cabc59498fa61bdc918453f8a7e254a9dec5c9277a634ac7ad8f51265651e32b8722b28b031c2f18f2ab2871014c9f594186420fecc9550779e1a402c0c79076b27f0bf4c9ec24f25a164e60939938b2771014129976b125e076cbbd5939874a473ac9bc40128a964d6201974cb26761bc275593184a65de2c97c2e103920a52c96c24f125d64ae21493e0abaf1e0caeb5929863e048c1de8360b24f1bcc32659258f02648ea96926aa9771b54a2d94bab2431284235591f8ee664763668636b0ab011c0228636b01b6034c2a591b8f32161ac8cc0b70319645eb639830b22b01cc01a59138a32518abe0c1dd2f81525e2929496b2231464c87c6c9321b12e427454b3a69e52cac84d90912a5642e0ae8124b2132414c0259078f4a151430e59058c1a1b942598920b207195cabb54c58c1a531212fc7a104bd20fe41f88d6b203056497658a7a9221c74c5358ff8b9a172463c58fd89d26166c2c84eab1f710149ed58f9864a1d52c7bc5f9286d63d6346873507ad63ce2818606b1e316943c99534a5f7082c97d58ef8f2a1dc41df87c6b1db015c01a58eb8b9252dabf7c5c92fdd56b63a095ac8cdf19bca7758e989265cf22a7c14b0a9d639e3a187490f8d63962578920b1c721ac0fe58e18a761ea2c6fc6ed124163763d2853d280d636e3d2846d0b26630ac6cc05700b21952c6bc6ab0531635636d8700a40f1e0c90358d38b9261dac68c08d0425633ec6589530fc563363cc85ed296961de2939876b1971e0cc6544d189621342c65c3150a7d4cc6998850eb19306ec1cf58c78376084ac62c6db0efe18f2c61c7992bf9630622497f8b17f1b4431958bd841610b21a0c315068162ee01d803f0aa562e646b88b708a962de3bf87a6afc7109cbf158b58dbe1c02c59c5f90a2a5ed423358b186525f029b4c03100664da2267c505099d606e3b386b530364a52a60c77129814db63cf936cafbf1af430e4931880a02f4ac392d091c3182cbef454d8a9a238449843418eba221c482853f06821ea42a38da8b15f14bc3aa58ad8bd257f2c55c6e5123962a609885a702cd629e202877728d652440f294b127b65b0c2518295016e4942c52c03308be58bac51c32b006949ae3ae926ab1431e7c32958058eba6012c42c75d3109627e36f988eb13b1144a03589b88ce13b2c4cc20f0735625e3cf820f073d5f4eabb97d32119625636984d6a37b131c7d14e81a37a) (q (ReplayFast.packedGroup 6 0x204c56995cd168d2d9e56795cd16851c6656495cd167915062f4852f33fa1fb21d5c37909be0de436a87f307561d5c3f643ab86f2258448287f3082a1e0c18d87cf2ca20eac40985410e32182ccd8933731c22d1a38cc3690fde0f5421887a3079610543c18b43186e2ffc1d486dd0bce1ea46d1853b27f9150659e978f181d0eae1bc87f32ca21e8c1b483cb082a1fbc18d83d5102610c489a83a9167a2d0ccd88b4686f3257c40d84150f060c6cba2875934620de456495b733022b3456295eb125a2b2a1bcd7450eb20c6c3c1841512c222344808963121e1fcc5b3930d06f25efcadb89fd17ce303c35c9a3d2b46304a1bcd30d0eb2257c40d8963121e1fcc20a831b06f230a460686b93362660461695a317d50de698695f10eb2258c486890f0fe61e0c3ea837909725ecca31952f0892140c24f87dd2cd2119c29a99d5047a1a2449792d103920b8438c86210e0a30da1bcc379074a4c343ac895f1036258c48789610fe61e0c18d87cf07562fb45f3860b0d72512c99b85410a4a18845f481c934860d721d5c75906361e0c20a8961111a24044af881b12c61fcc3f787cf07aa0da435f9981181e182c1d593371826148c3659a33086265fc57d4379a61a1d644af881b12c2241444684150f060c6c3e7837b06f21ea40f897ab27b62fb45f3860b33c2512a9edd981140627fcbdd85e90256302a986c75912be206c4b08905082a1e0c18d87770da261543d383a5261a4f6cbdf95b7140604845f3530d8fe61e0c98653db8eee1b44c2a8c0d142266040908beaa61b07941ae812327b61d4ca48946b09461ddc36898552f4a08e498698570972513c497530d804e12f404799d5016e08f414e4b67ae8a57c41f7875912be206c4b1890d0fe610543c1831b135626bc59e95b733022d0459c87d50972518c36b95cb2a5e140c98687dd0d421b6496895eb0a320b843828b66b4874b240bf986eb47710ec23254d5a3d64acca6a5745ae8a1e0c60b875d33a55d16ba28c25125a305aba2cc312e8a14bc4af91eb12c222343f984150fde1e0c3d1831b07aa0da42f4816f0b8a5ed4218816b0d2e1aac34f83df2fda090c0f8805706f20ea45178ad71696205c17e9a3aae8b5d145845a418dba1bfad1fc6e9308165de3ea86150dea48c2ca3c6ef328d54be20a831b2a5d57d6afa84e2aa5f54bc29199d50b8a1a04cbb55cb817a12e4a3197b3093e119c019843f2a86513e11e99d49203013c026837c8b9f572cae043ab8eb2513cb268961120a258c48786dd0f065714bcf95a1280e657cbd480e7075a0eacb5d89010b9d68f620a964d12c224144b1890f0f060c6c3e7860b0eb65714bcf95a1280e657c99b80e7075a0eac249852d24c168ee14b829b03b668e604b8034a9ab53542de5a378d721882c72c6bf31c968d630586bb34395efe2e593c3129a474c90097beb467091cd0e84ad33a968c61f895f0af071d6c20a964d12be47ac4b186dd0d6e5e0ad12c69f09d568763e786eb048e24824a5c7cf04861adc4904935882a0c6c3e783df12966754450868312695e0ebe69782b2bf1d6c3d253d9a7b21fe23f9c3eb0fe657c4d0e995f344a2d2acafc3eb082a0c6c3c1995f345f2414d16c75f2f15229e1ed91ed114d68761f595f10fe66872d15c24f0de20bf416b5a29a60a259c452881d0a5a175c3fc86870b79689e6039a1f186168962028ad6b4471bc416c55f18f061d6493b41fb836e07ec0e947f3881257c43f9875f344557c63f9875f07d6090caf886e908122cead11c40b15691fced1184090fe62cf2d11c3eb0f06105418d995f120a5e2ad0ec2432be255263748c068fe7688c1f5875d343a1e0c18d84150e72149c61885252a922d2c2028c252bd62fd41f5831b082a5dc456b82430fe6301ad11c40907d6552420583eb156a090caf886e9167568862f08c1ab43f1ba42ed87f8b43b1e0c93b5a1b8dd217843fc5a1981ce209258ec6eb163949de18d84152ee21f8493b9a00a5bf4b7c8c94287849e0b6213cc279050e1ab258ec6e91639685e1aa818caf7f5efc1ef5a158e021bfcab987a4b3eb0424c014cb98dde19425b6c65d0f3a1bbc23d864c96cf105418d87cb0f061d745b38b6d19720ea42929805128224fc49991d30d064a3a5b3c41533ea2d9a2a6c60b08a21532c70c3a931c1684e44082f0ae8b1bacba2492d884224b2adfc75d32c256fcc79c7a50dfe164cc7954eb85ce53aad06c6cf2562683401a488b8f060ea418a888aabf7094cafd5a118f3a162a5b3c92d16cd683e06385e71e1d683622f84e2b417031c40f54ed875253b2c0cc75d0c166062d04d52d2f1d681e3629a058eee6032cd7c9050eba182ccd75a03879657341a088a0b4035dc4a1555b78a4e56da93bc94d0d12480493b59ff8c2a5292cfec73b0b1567be43e944ab2c31d74cb0566f804667ba2ddc31b0f9a503c2dd966eb3f70fc4a4499f9a5fa1f9acecd40f305567462ec99d0ab6f1724a97d52f0cf61a0cadb87de9117222cc0258cb8eba1144cec54998d3e0b62496d4990bca2394496468d8f921d741d483ef2b4e4c044a9868d3195637635987c90eba1f7ca42895512a6243c48298dcb337666c98659f78dba5ddacfac3ef2a9167cec00865486831e0c1d48340b3e31acc3ef59ef80ea049222dc51708b6138aa42c60b290a512acf6c0470082) (ReplayFast.packedGroup 6 0x648c6fb941f0b5e056c0958d46912316542a6c24d03ea0df64048c24849b0de40fa824d0a4a309a126c37d03ea1d741bc878306361f3c6138bf70b2a1534448824d18a122461bc81f5184e0dee3ae837b33010df6448837903ea14ac18d837d09861d743c187cf18a252149b3930711c30deccc7489186f207d4613452b8b2a309a1bec75d0f061e8c1b49895184e0f2c5a6859515d90deeca68952849b0de40fa8c270a4a1e0c3d1831b0f9e0da4366992309ae0f2c5a6824b875236a20fac8e1101e0dec47083d506d20934470837b03ea17bcba784b90d461d7418d87cf1012092c1be8c0717ea28bc5198c490dbe141435a988d2f7630eca528b4b2bbe5e2a125c8e106f607d4b0587a30bde5d3c25c840f0eba0c6c2e699db049627d44f98ac50d661a34a108b390a530faca8e437d980e2fd46248c430dbe141435a952c83eb2384407837b11c20f541b4824d11c20c6c6d1837b0bde07d4abf840f33b61e8c379879931b21d743c1824b31ba1acc3ef894d2402255448695eb081e17bc0b7974f0d2e05aca1083df07d60fbc344837d1672623c59d437daf6a68145678a152a3907d6470837b07aa0da40fa824d885a582a0fac31b1b460dec4709971081e676c3ae878304961accc6e87df12aa254c4a68919111a24149008901049a1acc3ae8783063650841f789a9168a07d43d2424db2e2103c37b85ef0faa1d74ba786ab07be1a24c6d8a1b143a2b448758c3484970c6c1bd88e132e2103cced95eb0bde1e8c5128a2117e22b4c35f868d168e1014a8e41f58db618341bd88e10bde1e64297875d0f060c6c3e785930b32630c2c5846d024e18ec48a891b250a47ac499889112560f7c295852906fa1bfc380824d0496005c0fa9572ab971b34c2a53b780fe0114021807d07a20d726d1c8e1101e1e8c6d1836907960dec47085ef0a5e4edc6248b4b287e0ea45fa974f22a6301c28291490c0a4e2483081971ded4ede40488e09b470dec4708da3101e23826d1c5ef0f3214bc3ea8da3145e28cc624943f2f762fd430c83230eaa301c3bb988d1875368e3ba840932e523869db837906f6238462895eb1b4554be20999daaa33618c3ea999aa76f23841bd87d50eba0de418d8a371476314420995eb2592676c5fb8697095a1aac34f8ad933021afca1089550d1a0fac48788c9169a4edc8758c3c91c3204c47043abaca2104c1d554a58faa1ddc19194a4a0eb020c29048e18f46238440b4da38b9a2fda470c37918960dec60484130756594461e988d2bd62fda1d5c3eb1b450dee470880f11c20deca8c85ed0b9a0eac3cc831b07aa0da45088c2d17d61acc83a8aff08225e34ced8b41159a1014c3a842d100941d6a8c88e1075630b4359837b0b9a2fac5068a110bda1e643c1831b0f9e1bdc402840f0d1a676c5a08acd049e101409092d117fa30a417086df126a1514c0e4f0ba0ea063c78549358eba677449a552db32224ac37f551991c20eac618880911c14df6a25960526f9481e05e829486f7481c29188e1075630b43ae8783063617b44048c3131ba52cc4aa895311922464446890506f630ac36d863b0f4a11b42c9991a86f723841d587830636637461486b30f321d74abf840f33b62b343d28523141a28443c185930a7a162c5fe8127099e0dec5f583a902422d02903c8e1075630b45068a110f321f4c3ae878306361f3c1b485ed101230c4a4286b3185252cc4aa8953121a4cdca45868318561bccabf840f33b6481c56683eb07de2d042ddc5cf049e58c21d5c75d0f06149c1d585c90b7552ce3ef87e32786527435983ef144a288461b8b4715a604845f843ab8eba1e0c40483ab180d513e5a38aef05ce2ad29edc3a915dd4d9e3c183a907de54643d448e186f2238461983791b5a149c3ae87830b754c1e51b8a3b187a2fdc5a6812115b116ee20985baa5bb0c6c9b34dad8b9231422a6cc3d0a9a2fda576c3a91b5924d6305952d32bd238640984130eba1e0c18d88e11b462bb429398f5128224d26d1c3790f461f3c1b4840b08122d34d018ad8926b1d741bc878306361f3c5b383a90f4d23861f5893511c22bb61bc8c3291c30facb28875d06f21e0c18d87cf0a4e2d9c1d483ed0f4e23845764b67969a5944c4a8c3d189660645fb4935aca21d741bc878306361f3c26f8c3d18662d34305852734111fce12383d68cf31ad496e43ab8a4e67621bcc3ab102610543c18379251e1ba4b268c02875710543c18379251e19e4cf5964d0fe60c6c5b3875d0756368caf89a3107de56dc5668aff185a2d0412799430d960bf45f582972b8266040e494b318510eae5b3875d06f210543c1928f0d1224d46d19a3106f24c1c2e984150f064a3c37499eb2c9a1fcc34b8ac7180627ec4fb8af907560bf4a2197ba9b471e0c1bc84152a924a3a5b3c379082a1e0c94786e917f11c6617e8e2e875710543c18379251e1ba46038b3b07de57c21bcc7190eb61c9c3ab83ab06f2258c3f987cf2ace59445678bed048668fc5ff471996ce1c641d5837912be25843f984150f060c6cb2884d70d2e1b1c6d1824327b6513c30599b12fb230b2a27d9d318514f6e3c1831b0f9e4b24cea8523266e182c986d94d1839368e56999b1159d2d9e1bc871907561fccb2884d70d8e2b24607978318251c661d5837912be47ac3f9841506361c64b288b673362))) (q (ReplayFast.packedGroup 6 0x1724616520d97f2642440787770ee21dd46098c0f182a305c60686b30dbe182c3e484b3241a2eaca2294af32822b2411e8afb05ce620a906c5dd096628044fe873b0eae1d0c27e8afb0dee20142f68c0b0a5a1e042de88f7281e3044be48b7e89fb1774259860b0dbe091c063841731be24741e68691109a242446682eb05d248340d5861d09fa050c99f59098e821cec2f585c50d3e2012c7ac90d0dfe140c6148beb2f9a24c456649d38d661d5c3ef960513a563c640b8b7b31c30eac5c149d38efe1b6c31d98c50eee18e43b886fb0cda1acc3ab87df2a8225544a9890f121a241437f87a70f4a039c246859913a60dbc8ca49d3843e013c3bb833312365ef44e9999284d309a426958ddb36a6732c6dc77d32c124464928911252962cea3197b3024262cac67d8752461630e36e85e50f0e1fc2c5ec49b09051c1e35997bd325e1c1ac52d3dd044e1e9a993c6cb264d614669d9850b03303dc188580d813a05dabdfc5e725995ede28c84ecae1b129cb8657a38f0e4b929dfc5d5277d5e2e2eb93beaf071df43f857818fee48144af574f83820e7aba4c87d21d551363ae86b30b9251349355745a4d6543c44e56d191a21402991c21d2645535e09d81350f26565a3dec7bd0ad61d5296dc0f306212ba636485190e452b9657295eb15d11b1e0fb8c448b7730643468bbb25b631443c1840302e230ccb288c3d0eb6182c3e685270b761f8c5a695d71026242449f9961189516ee3468bbb25b631440b88c330a4e100cb288c3d0eb6182c3e686c70b762d34a6b88f930ee3022363c68d17764b6c62881711866149c2019651187a1d6c30587cd303e605447c8c4b29ae1b1c26b8b4cac63204c62552db8d1a2eec96d9630abe31e8c40b52dba5b62fdc2e58c09095e1d642ee95f10b714b6e3468bbb25b658c60b88c32a5b74b6c2e48c18a5b7306460492db15b21d64a4e96311866253496798d2ac631a340b88bbaa5b728ec51b868d17760ffc0b88c3304a624bc05e8c090fb21e8c1b48c190b9258c40ee977b25b6205ab18c3ff04a64b441708759147628dcb188c4b0dbe5502b18c16907fe094c968892f04625e8cc9f956d2c3b10d4a7455f1903a65aaaefd7bd269e512aae0c2fd053109d60538274ab3b0404414552f849e0bf420295c0aa5b12c4490551d987a53f62049650a9b70fbc5a653f5a7ea4de2453c41b114d07ee10e81fa88b712dc22d54bb8fae6562918c7d5246152ce36798a4a45f1f5491754a580ea56729fcc6c5328d4d9e3c39a1aa60f1f54cff52958ece53f231fc7850c7d43ae3b19980a0eb17a4c784df78fa252ea6d1c7672529351e19497b696cf1af4a6d4359837e0d62576c7612c3924d63ad93f8923700f4b684901810a19da445c6c90de202f417e824f053213b4ab08e2e8d1b0de40fa8c188cf71e5cc9343ab8bd650fa125c67b2b4d07d60fa824b0d1a0eac445867d101e24d42e68b3912022fc2445cbe90b9a0df2346c3ab0fa619f418d87cf15da12e42f585c50e9e246c34684131116676c4d789ab156a4534c9286d704a2660c5a2468d923619f40fa88910d1a2cfa576c3ab101e19f412581f5126a17245a08c1b120230b249ac3ab1237202433e81f506fa222c5a5468d8d661a32480c3a932125d22445c4130256222a1d5c67d03ea1d741bc878306361f3c6138b4d0a4a0ea4c028941103624cc305867b187a569c1d58c5091c30df4613467d84962d9c2e685c9120207d43c1831b0f9e203c33e89f313ea2fac5f48bf1229a17ac2ca9925126a00cc5f78bed30ae55fc562840f33b519f6480880f04962d9c0fa875d0f060c6c47085eb287e148c48d83eb082619f248dc75d03ea24045b3831b0f06092c40788e1097217acbda816f02d650fc3a78d470b2a1d4c3e783d506d25ec420999db1b46649449a891b004a25e450e99492f01246e2f5943f0ea65ec43a7816b02de12e48a6891b159e2bb45684da38bd650fc3a7816b02de12e44078a2515a6246c8a64aed8de62bb4abf4d47863622445038a090d6600d420999db28422b2c1f5891a91c317243e78a0d1422306c6168595126a30a409088e115992d9e480824b03ea1d743c1831b0f9e0f541b4837d101e20242ca8a2f14663124c928935188630ec30a86f30eee674461885eb229a55fcbda802b005e0c8c0ef8aed301a1a64c5e81c695db1f4c25c86cf0d5a095c216491bb0ea1b5c128924892030de40fa8c270a4a240412587830f460c6c3e7891b18a2205c2e68bf70a3212e4a1b952f15b1246e199840910262d9a480c37904961f8e61985c90b8e16ee628989517ed09360459074849716ec125852503ea093459f45bb8b76092c399875d0f9e0ea41f798ce849b092c292852703ea306c2dd8523049a1e0c18d8a09140e22442f598dd287e05bcbdd97b50b8a30740178697340916ee0fa824d049614941be454d9012203c624424b8eba15343c187cf06365214126824b12a6203ca59424b8eba092c3c1940084970934407875d0a9a0c6c3c181f5049a16543f1867b0fbe255448686830c1a1f3ca4287d30f460da46108c1d140e282460f86f30f2e67ec56585bb0796092c59f45bb880a16ea3f1c7cf290a4cdc4a993c30fc652741f78c1d140e282459f8be902422b2a448c80f18411536126889110121f3c18d87830a9a649462181f50f46) (q (ReplayFast.packedGroup 6 0x2fcc0b895a3176e663c56a5979895a5fbaa94c7f70fea1a24a945973848e637acb8c77118ae65962e48c14b2b3203c5705957a6ea17249ea48ff91fe16f2c9cc4af0bce68d4c97c963299d64262ed92cca99b1f2c37484af1242228c4b194cd07ad5fae3a0873b2fd6161ac67c771185d133e35885cd08a2133c8754ae195c21fbcc4cc7710eea205ac13d4cf160d5d7e3c399649297182c1f8894b12aa4de29d7c77118094e462ed995aa6031b743fb4ae18ee22b8460252a185ce5d7a63ac5270b92584a5e0c74107552e5e12183f126012b8625a8c570d722f045cb87710eae2f549de874115c131c62ee961298af1dc43ba8c4c97831dd43b88bc118992f7ec97982697832f045ea4bdb8bd652d25eac77118292f2e2ec93ae978312d43b8875717821ae45f98c050b9a11449e184cfa542133a5e0c771188d2e5e3b88c4e972717346d1934f0fcd2c463e4860b0b92637c4aa944a95c30eac61744b58ee21ddc25a8c3895bb257ca674ac18f126552544c78924ed2a1e967920123bd12d625a8777181d292e4a9890512aa24643bf87570e861cec31e98870f4d23e6378922e896b12d44a691d3158223e43be87771602292637599bc896b642447c90eb158212d43bb873b150e2a2452584051491292e5448a8711f264243bb8a4b2bd62f2cc8487773131292e8758bc1331e2b72524c77d15c22c4462b80c70bce533c4b0890514924e445e04a499492292cbd597bb0bd249ac6384ae1a8c65ecc89e85150a36011cb1e8467004e61d40478655045e1932544d90911f21df43bb8bdf0eee30a2543d90911f243ac3be877707f62b840b88bdf150e2a2463a84758dae11d2570c7570eee642447c877d15c22dde0b88c2895c31724a17949d15c12b0647c877d32121ddc5bb8ac093a71094ba6835386a6274a560c4b511f21df43bb87570e862e4c2e98ac112a6253448291d30fe21fd4374840f2f8a2e5a560c8f90efa64245c985d328821ddc8758ac117822f6caf58bcb97aa5f4c5e54ac1b21223e4875877d1726174ca208777331e2b02be9d2a32fa365344b04b9391f21df4c8484b50eee1dc43ab874317622e4c10797d12f8a274c4a097d3103668acc4cd98f159d5f463be87570e82103ccaa8c29287e2fb435f85cd2952179c5ff48f9b2121d5ccab8777101e30dc35988f9185217243ef894d259e634c5ff48f9b2ae12d447c8777101e285439d86f331b21dc43a1874102e22e4cbdd85c5041a1aac32a864f038e4c3624e82350ced23e6cab85eb0bda174c3bb88f932ae17acc8487770b9230a247ccc29296e4c3447c4b97979607d45cb544dab920784be8543db03e324e93790ea93a71d0c39d98988ac365e4cc744b58ac212d4375877d13a625348e999bc93a71ddc25a877d13a6158415099090e861d0439d90eb17da324c6148171287e57ac5d88b93086648742e98bff018e4e460f8895c99271df45efd42f17fd12d64e9995688eb61d4c9d41f38dce1dfc30685c90a4e1f2435996052c221f7caa0944d009e07cc2cc895512a60a8c48c890d31be248446e89050c761bfc25a98bb08ea68525d1d2cf31d5274e2b099090eee30d4373877f0eae1d0439d89d3185217244078ba3186e164c2ca86b3183a1f7c2f68587272225525d1c80f2c2230da4e9c77f0eae1d0439d85eb07562fb440785cd21d630dc4aa96111232164c2ca863b287a30722b0c77716021ddc4e9856130be203c2f68bff186a30dca028c1c8ac31584cab49d78d9252ea4e9c9d70ac21ddc4e995011745274ec848777101e0df461a89d3186d275e2b0877713ae2e4c3bb842b18792e4ec9c8bb093af10a461e4561b2121ddc3be995913ae15845bbc17132aa30a22b0c40f0efa64243bb8741186a4af44b0895f11ca206c8758b7717822e4c5ed95eb287e2f542e985250b2a15842398bca972751042ed8bca96ef206cc84875728ce6424cc790eb0eee2b0639f8bed142e2b3cc678c2893af6564cb889d732e61df4c8487770e8254045ef8bdb257a25844af881b21d62f04af5943f17aa174c2928595125a649c5bb49d78eee65cc6498777185264244af881b331e43ac0fa87770e7e65fc5c989d7319e2b02cbfd90912be206ccc790eb0eee1d0c39d938332fe57ac2f48a4915ba5f2cbdd597f8e761d0c9c1990912be206ccc787770e7e65fcc678aceb2ff64244af881b21d625843be877718e214942ca85e5324d633e20298ce99271df495e928f0dd2324aa33c5c928cd65ce3be9955321165c6cac95010eee65ae20d8bb0b2b31ddc58059578eee30f2ca3c1f5176564e60fa8b84ac231dfc3599610ac0b1accc6296050fbd64be9dc947eb24f1d5c39d88e5120a158cc9c87a8b24b1ba42ed87f0b2131ddc3ba8c3ab1eb258c4b0890f120a636aadec6b109f92f863be95bd33992e8e5d181f517c156fe94d928ea41b1bec40b44fd8e0260744958545120a657a1bec7770ee21d5c3a0873b32124834c41837d0b9a17243598bfd185e30a45f586df09fa49ac60d85ed2afe201461586930d3e1dfcadf86050c06655c27144fd8d66251c4a0890d10361c043f082e131e90df63ba87710eee64249069883187631346038c3109fa17b41be9923a4d62504959982a89fb64243ba8c310f9a1cec60386b1146228b43ab88050d421bdca578b0909fa2ee2c41c80f0a9a) (ReplayFast.packedGroup 6 0xfdc13384b50eea05c45d08b75a30e5362457c267115e149c13483f70efa1dd45ba8b99324a12cc9cf4b75896a09a43ab877d04ce536433fc963121e2584482895f2566149cc83867f0b79247e1fb81290eea2ee2457c26904ce0fdc0948775115e2f745bc8bc32bd624b45eb48cbb1ea6732457c3f7115b1dd40b88c308ba31ae43be92f912c625844af890f120a206c2a8d90728950fde1fb84b504d21df43fa875704ce1ae445694a887ef0fdc134877d0aa225843f886e908422df22a8c3f704ce09a43be9441025215444af881b21d617442108b832bd605c45ba45d1884265345c0455187ee09a43be87f10dd253645be43f78252099c1fb85d1115e09a425a86b90efa1d5c97c855112c62584207890f120a641ca5448af82e22eca2e8c26704d21df425a86b90eae1744a5487f5115b258c4b0890f120a641a2e8c3f704ce09a43be9441081e30ac2a8d2f90aa225821fbc26704d21df4a2084b50d7204a4305875707ee103ca5487f50b9a63d44b1896112be243c40d937907d622b46168beb0ba21b2428c95a3159a477425695f4915b09a40b88ba72bd665345d643f784d21df409484b50e860fdc4a9896126f21fc41f586e90dd62be49f08ba88ba32ebc4e98afe87ef1d0c13382690efa510425a86b902521d5c48189050ba25f141fb96190fe20fac4af881b21d6512cc7a88ad175e30b45f583e90d92146435595f4915b05c45d695eb174d0fde37486eb15f104a6134877d096a04a4a0b83f691572fd4af58c2487ef1dd4134826702520fdc482890308361df425a87f512be47acceb926b17ea30941ed95eb186120ce3a0873b2b851546482928504d212d43a1873b1292621cbc443f788362584a7b4353829e06bc97383b2825309a41bc82670efa12d4199875707ee0d4c35c944107e22b3420d94a90fea17344b1896131ea2b1448788dd11ca241456986c90a3212e4af584e3159611242ca94970a4a6014310855102520894ac8435388361d5c1998775096a09a413383f706a61df43e5860b15ae1af412188331212368cbef8bf508921b2428c84e3095a12e46039a270dd2247a419d1d32a921fe221cc5270b790fde1348267096a1dd4199875708720fdc1a9c3790efa28b45188c490836441cae2979f2b42165c2cc83528ba309a42ca8525324d0fde21c826307d609a4133877d096a1dd4199841b07ee22ac4568833115e232c2e88bf5180e1ba43fc918792c639c64878da28ba3130c9c885d091971dd420d826307aa1fbc4658bf50a3264fc05e8433230e5aa473848cb896a1dd44658b093272301a465c4510d761b2c39f873d2f2e0bf412784ad2aea0a6c0e480a711964a529c8d391180d10e61f5826904ce1df425a87570d7210e420d94a90fea17344b1890f04ce09a43be9441096a1ae41bc83d50fde182c3ab87430e76568c5bd89f513e62fac5f293d708662bdcd0e80c7095a257496481f124394f5e39f873d2f2e5f2cbd3443987d6106c13382690efa510425a86b906f20f543f787570e861cfc39d94a90fea1734c7a8bf1171230b45108a25227a61d4a3192312bd6484421994ef07760e72133c2690efa12d4199875718ae543c133941727ae304c20d86dd0efa1fd44b1890f0d7252a41bc860b220e5714bcf95a12f52501c0a9822701ce1254005843934254f5e3ab84b504d2315c13395c127ae243ca8786b90efa1f2c305873f0e7a0fac56489ff14061b2cad1841b28862f9c3fa9293181a2fe437498e5048e2becbd39796a7af1df49eb55c184ce09a43be95c127af258c9eb55c1aa1e2b24170826705fa21ec57d841b048e521c5fc550f84ce09a462b84b50efa0fc4a0bd379129a474c9ebc41b0fe9099e1338baaa75f4a4ca6c527785de0bb4b674353844e039cb2542678eea305c93b84b50d721d5c1fd835312c6257c40d937913fe280c0b88c0d0b962f9c23a8ac9275e099c60986dd2f99099e5f3890f096a1ae43e5860b0e7e1b24a5d84ad17f21ba449082672f794ebe25a86b90f96182c57d823f31be2fe21a9c2690efa4be43fa94cf29b2103c1a95375881e108ca808afaa4ef09a43be84b50eae1ae4a2594a9129a103c211842123a64be41a9cafb0e864f845bf83531821441e3be99cd2a1e657a871d193032a3cb221cda1d076610e49eb889498af1dd460b4bd590fa1fda134d9590ee209a46274ae18bba655a134cbd504d2438c5704c4187e249da570d3af096a315c35c87c90c161dc43ab8ae126ce305456a8c232bd630bc25985db343e655c9ba87890f0a0fc447d8b8b18822edc93c89d3160d2b8662b877115c2633ccb2910695c32b8436487710e7e12e420d8423176e52ec5835107896a505c62b50e384d22f54570877121c6103ca228bb70832650c58350e38ee2301460a84b518ae1ae49b38c232bd657dc6174f01a20e3c0415490e289a712c4374996730fe23ea134c771182a09a44aa877118ae43ac5f942698ee22fcc62b8ae1096a1dc4134890f252a072422885cd11921ae43e4860b180a2b5437484af0d966394269997f047a029cae08b06b2ff1bac305997f30fd09a625a8c570d721734228890f252a182c3e48269275d65fe1fc9a1d176d09a646484af04d268facb8c23f07992f5662b84b512be206ca258ae10ee21d5ccb88bd512be206c875937907d6258c48786b9185e))))) (q (q (q (ReplayFast.packedGroup 6 0x292c4708c070a9a17b436f86b1311a617cabf88ab1612310c618877f0f9a2f1448c890d31be4ec41518700978b14a447d9876949714ac134852906fa203c25a874128962f142f691cd2afe1b645258c3f18022e845f78bd9075630aa5ecc4b52896253496798770a51292e525826897972ecc1238b02978b14ac134852906fa12d4a258953120a255448787570e8222445fd86df1496503460f83ab2afe306c2e98c909647113c30e4b0f9d8a42024a5c6c909c524e62598bf88e0f101490345b38dae4a1a294cbf9096a315c35c87c90b6609a43058757175614a460684b312722bec3769973048e255448e8909124e512c9bc85cb07d60fc45f38ac9017a568c609940731821c1a49cc529181a2fe429585dd0b662eac25984b518ae1ae41348757127217b460587810a5a16f4b09940f16fe10ac1be49398b662eac2948c0d0e7614ac25a8c5717f21774a3a8be70dee280c4ff86b904d21d5cc2f880516fe203c207831b182624e4a1086df15920fac05e913d049e64b496881e105c24844c364529940627fc2d98bab17f212d462b86b90a561dc43a0873b075617ac4078be71826141425786df161e252c37f8afb159224a437b881b100a14a49bc493987e224e4590d2fd26f11cde2ee8736961f182c31e8b0d924e627a39bc4b332e6228c47d94c30e6e16f256fc78108e61b94a0145b382e214ac3a183fb161e109cbd8840f04d212d45868adf18ae1ae43e499410c161d5c6068afb16fe1b843c18b210b962f9c5728ac9047e0b9c8ff87012bc224ac494836b079a16cc99b4b2184d214ac587842716fe1e0c586994115f61b8440084b515be315c1fd87770ee21d5c39d944b15b64df4aa08953159230441708905289a1e9c1d297a4961f2c342958c57328209a425a87570e765114a57837d0d321a84355944b100a25544a685ed0bf2243c96794070892138c5878adb15912c3e5918b2117962c3a586cadf18252b961fd847525a601dc039830e95bf203c295c1290a56306252ac3f115b1099e305826690671b2cbba463d8f9e66a20dcc22304ca06e40e745518d721c0437f80e72f7a088c30e844f007a39c4c04454f8b32153c3d5452bb13212d462a8e71096a315435c852b025209a43ab8a3d18fe1dfc31e8909127e25342a8463d918209a4094852b147a31fc3bf8ae5096a315435c875717b231cc31e944b12a624143d28593106611b431d86e518bd18f62f488c114aa294c3e48b0d2f764b245e28c5f095a1b94c55863d048607c4bd58ade97b3474462f4ae598aa14ac09484b531fe512c4aa894d121e4b3c6d18c7931a6317a39ec7772c7a6484419452b8a561cf42248c588e7b14ac09487750a323144af585b1025209a425a87570d721874481890f12a6251c9bc926b02e2518c5ec83f115c914ae0948c330a561aac36484b50eae146439e4c978d7254ac64a473d98aa1ae439e8c9499231ae463a473d92aa243cafa452b8d9204a413484b50eae1d0439f873d0e7614ac62a8cb71922172464a895512a6253448c8905259e49ac64697ef31d612b434385d30d5a1bbc64b877f2c1932de25a8c550d721d5c094852b277a30ca457d897086514ae39f922f0db21bbc0948269096a1dd43ab87412bd650fc62c85d3089222bc35c861d121e251c9358cb70efe14ac3d248af993a332c4578cbc992f325cc3b8cc4a82f12e427154099ce22fda94bc6ab09c548a6cbc929698df1e04a044c5989721b2428c84e298ab04a43ba8c5096f3178c60444fd8d721b8456d82e709f928f60948bf713a712d45bc873b0de6636451e82690ee21dd43a08be713a62fac2f5880f17e22e9c4f981f531e2617c57b86e12f76171410684ad2f56252c56249d397ce274c5bcc77517e928f63ba8a3d17e92c36637817131fd2b6e37082e72a8128f64a18be713a712d435c8757277a2f924a1c17117d504a63a081290ba648a42f3943f282e250c20d942c9287274ca0b81290ba648a43a0943f0bce179462a894318b1274ea0b8b0d13a604a42e992290e822de4a1f85e70e861cec37a98d9147a05c4bdd8bbd04ae61940ed856115b5505e5bc89d3096a39c68758e7112a92c3613489d316f204a42f3877d161a43ac4a691d314922be2586d229282e12b413489d3096a1ae409485d30e8250fc2f3877d0c162c345248963343a50b60b88bbc93a704a42f389d2a82f04a491485d333cd50366d1926b17d14f5e5fd918717c94e4620c841f16e54d061f59378928704a42e982690efa1d5c3a0873b12854b9e20d83f128554af62f38bfca50b10845c152298252179c2ef8bfca30f16545ee4c958b92512a5eec45121d6509ca2c4bd797d22e846104bc38eea30925d0d89d269e43aa5ccc5db17f12de609485e717f1250e4a192bd08da25842c38905285909de2ef85e5193d09ce13b80df04e52dd611297bc923f2f3c1bc8b9887ef5ea4a0642678d7a49e2094c12916ea099c48f895f25664d041fb89d38eea301a48fc9d3123d2dd61fb877516ea30c24e9c3f704d21df43ba92f90fe21bac6218b0929b2274c5c64b7582e2247a457c5950a4a48a233fc8ab186104a609483f704d21df448f867f25f21fc43748775163a274c64a467f87ee247c0b887751862099c3ab84b504d21df433f4129896a099c1fb81290eea22bc5d08b7516f12e8613388af0b8e) (q (ReplayFast.packedGroup 6 0x8cca3945bb9dda063c7f145518dca4a022a7c41d21ad14aea2885b88a531f54c5745098836179c3fc44fdaee26804b1687e089e304a4022804306c512d62dd8b8e889704a403f8045008601f4bea43ab83be09a21bec4bf09726812134d24d048b1954986864e8347651c5c341298eae12d413481290a521e042ca81a3048a583c64a4245834609a429481290eea1d5c2ca87810f4a2504959982b180d068e0d1824506fa09a429481290b2a15543c084b50eea1d5c9eb8c5d2bce675a1becbc10a5509165fe81a384d214a409485950f021d5ca0084b504d214a40948595048a1d5c5ee8adf0a561d040d183ab13a62fba0d1c5290eae09a4094859515be30ac25a82450d721d5c13485290252254c3ef852b06fa1f841f585e30b2a2f742aa87430e82068c213830d32562e0c52593df0256031c75a85f51d61068e25a82450d721d5c13485290252254c3ef852b06fa103c39d86f331b2165456f8bdd034621e43a08a0d175e19f4cc78b83159a10ac89e8a4b0dda031ca8982e1126261cc383431d9f06152c8b242499d92066c7de42458a56203c3ab84b504d214a4094859515be14ac3ba8741189262342848775147a31f20f9c1f51751068e29589d318ed04a627881290a5209a43ba81b9048a13c4295880f034604a42948269096a1d5c3a083f5174209240fa8bb3174e07cc62a4249896a09a4294812909e214ac40783f5174209140d187570e822e1c5bd81f331c10916278852b101e068c094852904d212d43b887750eae1d041fa86b10dc206e45d084fd147a0ba41d5824516e663c44708b7c848b1f2437086b10f0607d44f089dd175e2ea429385c9192a2c4464b948512aa254c122824908960c7448688dd120a005c2a79a1489fb1ac438089291036613ca258c952b7a1e0cc7844f18a56203c29484b509fa13c4a25894d259e154460198d302e230b22a8c4fd09e21d5c25a82690a521ae4a258955121e2c8c4a692cf034614ac19987410dc22e8456d95412f7a0b8417581c90aa21cf451e83ab0cfe2b34c3b8ac68e7b2fbc568867f84a60fe49104551807a5814b08859917b114261d58c3089e313f429584f10bda203c0d1852904d212d43ba8c490aa2142461845519156623460345098eea0a8460393df0bba4b1a27ec52b101e068c15081290a5209a425a877509fa14242d885c7310628bc5c68bf50dc21e0c57293a92b79142645684fd8a56203c0d181290a5209a425a87710eea1d5c3a085cd0b9263c43c181710b9217341509883141a2fac27e8ae5159913c6295880f09e204a429482b304d113c65e181a3025214a42958269096a1d5c3a0873f18422e842788be90756306c64a81f3129a307c96786f3245113c65c08c2115961e0c27e43f587ea2e22159c2b31759068e0d181290a5214ac134880f11222e2458298cd07eb07d45da42b383ea2e020d1c1290a5214ac134877503462c240dc98cd184906e65dc81f51719068e0d184b504d214a45d086fb025214a42958269096a1dc43ba874131e22f140fa81b9183663345d741b98a561d0439d83ab17b62e9a0d1c4b50d6214a430583330eae172464a8955121e187c0dc852b034604a42948269056607d45be42b38a561cec57c94b51751002611182f1110221844138009039d06e648687c90dbe12ccaa086ff12420994111850b243206e20d1c5ed17f504a62a8867f0a5604a421582690a5212d43ab874113f22f140d18c1b0756203c5eb41a38a5610ac0d1852b101e12d42948741185a031c1d5873d17e205bc22885cd01a23c5a0d1c4b50dda1ae420781a329d60b9c94c41a384d214a4207852b084e10ac37680c718ae12d435c87c906d20ccc3ab81a305660fd462f84f10e0224ac48189050c3e1eac1128c7089e3013c37686b90f92182c17482eb054631c4bde89091206243c48e892b128e12b437f87ab2592142491b8a0b24c50fd60638269096a14ac2f686ed0a52182c3a0873b0b2615142c59407303a049c48489030546212c495891d0dfe140c278930f0c0d0ace2948269081e14ac213842b18ae17b41b484b50eee0ccc3a0873b1796228c4a3895526f20acc2c985450b16646cc0e8393070e58f417482eb1db243641a980cf01d6410a159c4b504d21d5ccaf87ab0e620fd45ba82e9121221d415943f586660ecc44a88a925060fd20d1c52904d21bb40638c57096a0ccc3ab806b00ca16646398bcb109a251c3d58353028a068a639c59900ca01ac06386ed0d721f243058c5f18e25ef44848903121e212c49589470dfe1c043d582a306a6051448e84f1035131c60db95572a19317e376860b0efe657ca0195bd128e0a8c486892109de1bfa62bc269096a1ae429483330eae512c56d954112aa254c175890f11ba241459194070c3e00fc5e58bd90b32153c397995e9797246443d84b504d214a45d0852b0e82631415a8bcb048e274c62ac3ab175d2f660279322978b292c4078ba1160927e62e485270d7231c2470c2471621154633f852b025210ac134852b0a5212d43ab874111c22e844fc8af917ca1b841d58bfd0a4e172464a895512a6243c48688dd120a153c2a84a4b95ee0eac57f48e18a56203c601467f8a5604a4215842704d214a425a860b0eea2ee4584880f1892301c358988d0cfe1cde3e78736825309a4294852b025212d4305877506fa) (ReplayFast.packedGroup 6 0x1d9435c8b9314e9369660c9409187936766cd8d7b04da33c251ccd731b4a0cec692444d889e28e4b4c966d089928e602296b1089e1d1434d86a30ea2184c34a8619147208c40f482fd241e48a41cd48a9896622a251cd2532d62113c3098619089a1dc411a9696889b1a6c30986950c2e36bc3918d9d15d21474113846526fa17fc61e8a39146a2fdc6f08d6b1bfa11340a899bea4a70d6c929537d8d361a543028722a4a71d44309873f187a494c62853618e8a1cfc38d87c685ef089c07182f6a69f1a9434a8297169a4d3c56c531d8c2618640228231263a07a29adc6150c2e15d424153418e8a1d4417e83030512483c9a0839aa69f0fcc9ad493d8e8a1d4430a8619073a24f4aa553418d4a1a5414c82fd086549b6352869505320bf4181920ea46b00f4112933ea2cf186430b964e9183038c1a9444f889e0e9462586130c2a186446083bf077619b440b8c4f28b607a46be945b15b21854622877f0c2630f43ad86db0d62578413584091b9523066258a35147228ec51b8613187a113cb3c8b4d2532516c628881707821f043e18d7d1bfa072c936916711824e3491a951f2681459e3a2874f250616346b5836722cd23063098c3d0d62125c460526d8c2a184c61e86b1269e37ac93688c0a69f309c30a8c4508e630229a0c0d32caa35ac0a8933ea5332d34b3c8613187a185456c81cd1afa4a563e0866ca43348645a652478d2a1cfc0c487eca43307346be4c95839a2b622d5c6130c2a021c0428670889f113c30985ab0c2a204433645ab8c26113c62587510c321cfc2d5877118a22bac61e8ad90ec22304224861d1206254c8f79379169a0fac1af48c18c2a311436d8613187a1a8c3a78695183239c45fb84e30a0617e437f85c5125230cc40d8c948b573144625844f0b56184c35186950d6630f44608c191ce251245fb48c18ec21a9430986950c2a230248dc6151889230622484a30c3a19c4481823512a64d0414b45ab8c2a184c2278c4b0d461a5411c934b010e129c251831128b6491a227cc4b089e48641b486150b564a5494c8daf1afa37f49a78d9d1c0230640a982250d621d9c2a28c4515b2313c30e877f05de07342cb8909123623049d8534f85c2185462585ab253238046228c4f0db61dfcade8c18a52b486422783690c0617fc2fa934f252a37d47028d1709ee30229a7cd6b253236bc6be8df51b3a089c0728ad9039a0d4a2d5cc4b102216aa987c4a12cd14b1e58582e715b14a663098c3ca52b4a1c18445ab902e1d1435186130d2a1cfc3e385ab0bfe59a4923c4e3187a31446048bf7099e306290cc7450e7e491ca2d8816889f1d143a88613089e49741cf810f0c32184c22781ed28b61d143a8925d073e07ac04481372432205a914d76b086548663a2873f240f16943e3444f808a5ac43a886130c321cfc914920706c2113c11881e928b648640aa929505f6023c3a2873f2df6205c2d187c6a52b1d143a886150c32084c219839aa4331d1435287510d2a185430c9218a50f1d143a882c3057e0e6a227c7510e7e481c1b08333008a0da435286130d2a186430b95b5250e07a414d92d1030a02cc2348035089e015cb4352878ea21cfc90395b532520ccc1b48745011a086c1149669073e4a1c227c613187a28e451a8c191b5e36746b58de1029e038c227964aa50f185430b813709024a0e3a2874f0bfa180c2c352818c2618641419263846207a2903d2070e8a1cfc923c7c70d461d3c2d285f50b8a0b74702522987f61cfca388109008a1d1430c861724521f1c2d296fb02da63b4aa552298d2a1cfc3f68816a4431a6c35186952ed54866923954aa40f102440b51f78d46184c34a8617093e47b62748468823b003408e5171ab6a02cc95251679baa065468b9165821e5ad285ec339067642f286cc4a710c1435e094997529593f8e37893989f0712c42598be49e2f1eaca9989529db31acc8fa463fa5f24aa431f4e41a07a413c1368e409cdf2bfc1738acc9ccb00cc106848093ff27fc517943d13e5393e36886592411332ec5191f68cd71afc3ac9603278519a6334866b011d33168e18f2d09ea46e265bc7592c21325e297943e98ff1ba4bc14c798de61e5cc6c4c778d8265c2639c0452ded31c67278e6f1cca0e14116821094c3015402c859094bf298452f803498bf1e84194875498af05c45da4c558836534c8f69282834f108c0d34bdd93fe280c0474bdb86e207f25ebc10729252f2e02c9726978b1aac34c99ec97871b543f64bc1a5e65f3c15a4b9782b253ba5bad1671f0a15248b843ab83b60eaa157c6e7055d2c46375872495cb172c9e14adf9a8e18a432747f98826520a344c5d70a5a68a4a6a83df12be1a243fc4adb8932120a525c7870bca1fe2395c72b0fc115463c58550947b030428049f982521f5435184bf31f11ce629287870e71274e3c287f892b71b045cb49318de62386106973686fb14d429b869706f922b6ae691ed26cd22ae2939434915317742dc48758c16662a410c82107b9218630a86130ce5134635f85cb09a12136875934f25291c964ad87250e565512392d28f0e4a256a425c4152c451eae35987e08eef1cac1ee47758caa193c2209712855f104496e81f726c20aba3b8c23503d11cf625b89d68dcb3bf4833818f1fe919fe362963329764f8421e87432c5d19f6094836506c2))) (q (ReplayFast.packedGroup 6 0xa7e14f8d5d074a34e4449836f1b9a349c6ba833b0ea21cfc1b1814b2d1e013c57782c31a0e035c9918263074e3782681c6130c2a12245298de099ff4d6c6eb429f874a34e44498d271aea0cec0a5822119fe03fc681829e9a731d4439f928106c25a62449cd27029608846ba81b7067607e443388930765333e11096991aea06dc0fc8867112634e46ae8ccf1ae2349c0a583b29ae35a646ba8d391aba333c11081b703f2219c44992671a7e051468183b49a733764072814f1aea06dcb4a8221009e184c30a81f910ce208c2448a532d49346e08093aa999f0cccb4c8d750676333a681cde1089b1e8c22640039bb2088402783b51126226443381f9000606dc9748d752d4a123402282312456375a67fc36906e251b469f4ccf866e349c0c38db697271a8c34a8aaf89c654da529c2390e3a19c251cd3a71bad26f6110837103f1246e30a861905420ab410c8d848f1b36bc6be83371b951b1e06b80e319fd0d4650a8b6712ed0d0e1a1840f0d8e2c2c3c68351146e104c529478d8d361a94029805705bd1b1e1a8841d068514ee380929d0f550d461a88b8e86870d441a18b8e874f1c743c643438d8e2c2c1a1853b074e184c61e8c510d720d442a1928105c20fac9bc8955121a26f4625871d05fa2abc1a887510c261cfc6d78d7d1b1e246c1b8836317ae353a4dec61531aa31122a1c6150c3208ac10a434386a226f45c9843106860e9c1fd8b4c868714ec6288a3906661d943e48315074e0fac3098615188a30f45dd86b926f20ffc4aa89531236243c443948b0c420d0c2a18c18992b010c30c8617013a042401a4b938d361a9416b87711ba928e61ea83330d4a26f429d83a7155e0d4434a840d17260a640c5843114712e4e34d86a50c2a485c99949bd8d8e2c2a29dc3a7081214ea3c6c5ab2fe514ee30a8c450f1a2d3430c945b0c2607b41a88609062a30f425a8ad912361da46678d7b1afa2d9c3df89091af220b429d8c188ee3185430c822f04290e9e3638771074e36ca48dcb4d192a30f21d3caaf06a21d4439f891b1a720e9c5eb8360874f0e9c5a6491b955e36841a886150c320dc46c08215045e372a1d3caaf1b42246c1a886150c320e9c4de8d8104320b3c90992171a06364c6b88d1f2cb2339413680932bd126f65578da106660d44309861906e234e44de8135011205540f58d1a937b0ccc5578da1020e346cb368dca9237015402b92288ee32abc30987711236008c03a9363137a049468f491b8ee2246ca2d8a37169a2b641f68a53aed22eea48dca5318a11dc648d86c7155e1a943a886130d2a186439f835f06c207245858c3d26fa1dc4a2d8c510d722e4cbde829b1066240c1708c4b125663529bec351096a2abc39f87450d2a1f1c98787ed155e1d4439f83611832184c61e835f03921a8c34a8c51109a2e4c2758bf6a2e31d44278873f22e1360e21882de8d8f0a841a886150d8e185430c83510542086421a8d82a45334e41b88d80991b022c04683d0955f0d4494c8aaf26fa4d6491487450e9e184c98796692c7a122424f8d8f1afa37f46f58df5009e00f49fa85871c0a15642798c8ca7eb17f46b581512e754f5e045808d07914b1e9638c4aa77b127cb3453b184da49a29bec2330c32184c0f492290d46184c30b966908d2127ca1b534f82ca1f0c1e853418c2a185c24052998c2a1864b1c52638902375a66bcce919de152466b5229a4520d4440a84b4a45348a434a873f0fda2abc9315229955e48a4931c8170f8637846fe8e010a8a3062914c40928b64a62910c237198d4866b358d18896b12d462746c78d8e2c2a557c7c1155d1b1e3638b8e9b4b0564b78973e9b3b2eec2088b8e955f18541a8823b0c2654443394a758c261864931444f99d2132c6ec435186a2204c227444d8c261854b504351889a29d43e0835094eb3144309844d06a208ec351869521b22abc2718da486a3314453a844d0c2630f456c83512cf248621a8c615188a184c61e8a7506a211341d287510c321cfc1df83bb189e07a41b2978907d64fd253ac69b0d461a5451d8a372ed60d4422683a50ea2184c30a873f187a311453a83bf189e5e244a38941121e206cbde937903920fac1b24a759776113ca6d8dcb030629d21a8d229089a36741a896791afa184c61e8b4d039a2b6451d8043244148a62268d9d06a2113c0c58a75902a29d26ced22902fe3672936cc5124a7536c5dd4d9d889a59e46be8dcb0d4a1a546ce52299b961134352869506aa35f45c98d9d99ea0a741388ad8972728ecb2c4aaf8c26185411d84a30ce529d6226844f0e8a1a943a886952cf259ec53a829924da4bb417e815908660e8a53ac40d18a24d1c6e549bb823206323f1c6190c2e01ecc8a444d889a26ec53a96b10ea21cfc51b8aaf06c610140c58ad91832459c3f18d9c955f28dc22689bb14ea5ac4557976908192abe352869503060a6254ecb671206254c8f74a758ea2184c39f835f187a4d3c62849bb889a5ac435287510c261a5439f893d13760d7c61e8c51146e2d3468f8107254a294c6b881cd15b202cc14e4a53969a28dc34d86a30d2a536c1f98bbb2ed62b624ddc9bb07fe113c4dd844d268126ee22687510e7e26ec206818106c526ee4dd96b10e8a1d441f09769073601ecca849bb87d65ac422786a50c261094a57976926ee2abc4dd8a9d14a6) (q (ReplayFast.packedGroup 6 0x3246ec83b90186369c0a592e9009e361400380c31b4e184c238925d1aea0cec4d6447182321d4430a873f06660d8cac88369242d0ee62448495091a33fc6ed41ff81c606ba081c33b020a35d2064c0c31b4e03246ae8103067205f46db41038186046435187510d2a186430b873f020633a41dc8d7506c607fc6db96ad04e225c44b7964f1bba13ac55e8abb0b8e2ada1dcc0c91aba040c06181190d4a184c34a86191a720ee40f6817d05350ee6061875102321cfc1b081ff819207fa081c0c902f63572064c10301ae0322081c0c31b4e052c0d780c31b4e334c30484711aea04141998102820b59b46f041038186369c08c860919a611c46ba8d391b2a089c42b889710aa20f40a5803b0236047c1dc83b3000e041408187830eba209c499859712821e92238c857112e215442f883d029600ec112833b1106046c1dc83b3000e004c08281030f061d7441381cf03a620b435e89091645030e44980c28153024c054429f853210320ffc17d1ab903267eb8d0681870a7c6ca80c91b0a00ec02780c310be16a410f84711aba05240ff82a91a0e0a849ef41ff9ae207fc9ee45ab899602ba238c29f1b2a030c42f80c91b0a16a4997847102f633a2238c0a708e21f1405744718c261864131826d2a7e35d214fc0c310be03246c285a9265e0a7c683847119d2024c3348d5d0152098c53a85ab1ae919a614f8d07032a373466798391a7d11c60c186190c26542c6ba80c91b0a030c42f8db72d46098c04b86a30d2a138cc22429f8186217c0648d850b5220f402986691aea11c46ae8149053e010404a92a501fe0a246db880b867a046a144c6a30d2a0a24557429f81923614061885f0b5219a40ff84711aba05249978ce9053e098ca5c87c5889e377214fcd75043a03b411b83072a120c441508dcd053e0da41ba8d3f02b20ddc4058421068519a602982370186184c30c80452cf207a4a85833304c633a4ab2814122ca34fa238c0c310be03246c28d7508e233a42d5c17d1b6e09c4b51447183122e4c2388db68b533764309861901ce036c07080e51b2a341c6748d5d0312542c5c98db71aea11c613196a283ff12240ff40c9a5320e146e6838b1a7e08b4907869b0d4a254406440c38d361a940619299045a0e2c1c28951241e34fc6e680c985b60644ba88d5c818721fc6c280c91a7e0504238803b009e16a441282a101a6030c0678d068b5312240ff85a91bc208ec3e290d88b5312243a287510e96185439f8ddb091e59d451c41ff8c2618546be8dd8819307fc41c8159123637342d58d811b2a03243348ce90b52341c16180cb005204d2334c839123637342d58d811b2a363c04080c9046e05640ff837700aa04643a886130c32542c912890b0cd237822d4c839123637342d58d811b2a363c244815903fe0ddc6c2804f0076035409d85a91bb605344244d8f819208dc6d240c98c2a185c04380ed01f603cc6838dd919d2032427a92629b0305640ff8d85009e00ec34d86a50c2a185c170821f1b020b6409a80291b1e364c04380eb01de12046ae8dd91bae0524b3e4d9382b207fc352869b05c2360416c97250269363e06980cc9b03360406980df01b233a4b448d069b03361410f8d810f8237826c0c1ff1b0a013c01d86130c2a36044128489069237826c0c14d2d8e376a2d5c15903fe3614027803b0c26185415085ab1b2a087c1548d07026a00a4065808701a603ac0778d5d1bb205244128d7d892a5a946ed87c50691246e0ac81ff1b0a21fc150891b054e341c6ca80ed1afa0d0c11b82a1081e60fc1e49445272135f611b837710160c3a43fcd8510fe16ac6ca821f1126376407382f51ae3184c30a86fb252a3782449c61524363782424c471104916ae0ff85aa86df185430b8cb483ff36140ff838706de37846ef8dcd0e8a1a6c6c2874f0d4a184c30a87c124360d24b508dd9093a12a46ca82d71bae161c6ed82a70ab213cc58b436f86de05240a68d5d0bee376a1b7c03b08e20dbc6f0444d8b02121a1b7c36f070e37340ac805506d2013c434823b109235d40db959b03f2341c15082a70196365400c809506ae33a4244844d1049212611d86130c320114b59808f21b212246ec882501c2039c674950b1b2911c610f8d95112637821b7c15900aa184c30a808706de087410f8d751b2a378498e93ee86df034c04383871b9a0da402788690c2618544128de106925acc3e28d751bb606dc24a959b1bb203bc68341ff86d236140278869109200ec3a287510e96185439f8d3f07460504080812d0aaa333c6ca821f1afa377c6b8808701a60dbc9d388251a0e375c154847103fd35c69e38d711a0e063c6ae436f8e8a1d443a586150e7e021c06980ef274e0dbc4124d7d8aaa185430b855b0abe376cc5e8dd69ae317dc2fd8ddb1bb21254d0c4ccf999e341c681c2c324fd333e0c7819d1aba17f46ef4951846e185430c821528f6483c1c582bf1b9a34fc0cd8d069127184c30a87c12d4116ae30a89511bc1000e6f080f700060a8411c871d061d113607080d51bb2341c02983ce8007000c6f0429f809e35d4b4a81b727cd000e14f86130c2a5a8411c844d0e3a1efc33896570b56376c253815300060da41b88bd71a7d000e6ec83a50ea2184c30c873f199e0ccc00180e501c23574674950b03120d7a14fcd03053d0dbe6ec848d1bad) (ReplayFast.packedGroup 6 0x217607081030c063582144c1b701c2040c3a2874f051216342c5836f0bfa3582144c1b710ba0a2243fc6a30d2a13aa42ec0df02061814363cd550bf71e346b542898d8e06dc070800308921a8c34a84e71a86378c6f6855d1bda000c6f784cd0a8a31820dbc1b719d60a240818cdb0c061d143a786150c2e162cb8c8cf48513040c66d80d30bf633b406d828890171264b3a46c78c2a185c2434375893612020dbccd9036e034c0ce8289a78e33520dbc1b7000610dc66c810319b601942248cf3051233b42fb8cf119ae33bc262855d11710a2667981030bf6336a0dbc10302f2336a081c0dd02061b1cb49878d19e9040e36380e501a6000c224887f11260a2402980950c1236f46c481030c32184ca858d770006112435186952cb234acb51826309c602fa081c0e510fe000c30c86c70c26542c6bb88930c1236240db80530082025495280ff08920a2403280d310ba218c42081031a860dd449e41039b7a0104081880b1a550dd603380d306ea554243fc0d710fe1b1c3c68d1690ff025497a86c68f1b129c43f46c78f1a5534363496fae020476997883d023a02aa4a8c48d25d124f606582c31b9d041608f883d2e01000e001930f0209246e30986192d0e542c9ac47718ee2211cb3b490b898620e241fc6130c2a20fc430486d84764baa41fd3610ce1040e02a81029073125428793210b35041600186130c2e5c6c08242f1835e15b4178410580064ef4082478d81c60374670446582a2050c6a243b78aba4982082c105076e119468b818f032a353cc1c8dd48ee301440278d868a8721b46f3446580061dc42a183b708c91dc604696688a871a8c30986190c2e07a4a1b846888cb345c3b8846503021e32232c7710006011c35186a50c261a5430b818102fe0a742a184e908ca01e424b91672ed2220c34a873f0fda2d3c41c8b5916ae172c6e24771820a000c35186130d2a18643b8969f09d250dcb34963d00f202340f4890b0ea21cfc1b1869500061dc4bf88047254a03fc351943709d20414449976903061fb4b80963b107d242e0c18d1e91270394b57483f99ee34a46918d2b09ea20e21dbc3b700051f166fe96b71bd5041600183b70209150e3a886130c321cfc1af9669011a07a2241c4cb24d10ede1db9668820b20fc08280031a221f1467b87450e9e181430185fd1a1a150c6878d150b0e120c68447c5a77a1f1241fc0030c26185cb8d8d6a9077184c30a8a5281d3356c6a886091aa606dc07f809501d234646998375030655446ac883b1015113e11d9250876f55348fb4105800618541db8643107e59a424f81050bfa113a441cdf509ea37aa41fc6150c86357c27a8882876f000c30a83b7107e190c6af483f80064ef441f8002876f000c1db88928f8b06143e2489391264ef46fa489782825672449c6130c2e5c6a43fc6130c2a21fa441d3bd1ac121fe38f934a908f0e2c94c43b7876e3594423800290db37e42ae8d4890930fc43f345538a4a154a423c503107d0ede2368503091a000c1db883f82f61f1241ccb3716b20fc455c47c58d46184c34a861723d90ede1db80db19b6024c265933101550ede02386950c32185c39f83b9030634cc3f683b714c6593c0ce819b1ace356c339c7450e9e200c2f885f50b190ede1dc8d3302fe346428180db0c32185c1db964f17fa17242e5956f107e143a1dbc6130c2a01e403b83b71ad61efc33947718c26185c23445a98d721d8495f45438c2a190a241c5472d0111c6082844f9be613d46f4444d9bf611342ac855b1a8111366f2855f1a890ee602a810f0cd10ede6b08d6300aa01640e78d332692357a082c4f709f2378a001c0031a4e04140bc8d5c820b04146ef83b7032e341a082c3b71a0e04142fb96e11aba063c69f43b780a6000c64a8d26820b04141db8d5d0006349c0618d07032e17e46ef41059bb60edc6ae8ddd0006349c30a86171bb2181c24a80e5018605fc6838ce9089e5ccc41b88d90a1e13d40828dd7089a34fa1dbc00302f2349a0e7c7450e9e04b602a80590b190466029949e820b000c693818f0186341a081c107254903260a28371137a0edc43688988187014c64a40138c2a185c56d40038006030c6d38119044e08946ca8d391ae9000e0648dd90186369c0a580031a7e04040818ce9020a046c420801310c6039c2d48d951b0a24f42a141058186369c309861906660cec19c8d751b6e0a340f64103800634fc08080c91bb2030c6d3814b01c2004c08d83330205004e080804d1bb2030c6d3814b0076185430b883b1082211c97484892d4a12346eb84830aaa04b41b483710ee23612001c0c91bb2030c6d3814b007601541dc84711082000c0098d070096209499781051aea0cec08d80ff039e19a630c8617008268e2082c0c91bb2000c01d83b90186369c0a580131a0e012c412932f08e2210402a86190c2e01140828333023603fc01a8097039f33a43e29732802701540098d75008a4592009c471108219a46ca80c91bb2000c1dc80550186369c0a5803b0676046c003801322ca2094020885f19d209b40e7466980aa030c6d3814b023234e46ba833b023603fc8b2807d24fe4a1c09a40038186369c06980e701b603840728d951a0e33a46ae8003012a361415f80ca88e303246ec886308e2039c06d85a91b2a341c6c2860984560afc90744718076)))) (q (q (ReplayFast.packedGroup 6 0x56e44e144e194a6277a04fc09f149e62544db444b8da6010402391e8813f027c4de89aa813f27cc04f98950806269a04fc07d00f601fc04089ab17ba0d04270844b09e20e9404f44e186f20c7c4e1409f8eb60d043be807d00f601fc040805b013e1ea449f91d318fe27da04fc041008e13b42fc8a94803728bc2bf8a1514521004228807f00fa006c1e8807b09c2270c0fa809f04c60c4448883a91356262e4da89de9223010402280472162398c13690fc813f0d042288041008a07d404f86dd303a25dc170824f0daa0a6204fc9ed013e2622270d2b912ee100403f807d00360f44021804509c210241ae44e188a201fc03e83d11356011402381cd216201761d489c28037100403f807d00f6020402d857f0036138402e8a0d142a01fc03e807b0102016c49288fb121e675a02ec57f153626dc5488911039a0b444c5401b89c201fc03e807b0102016c2bf801b003e26cc2f481370b5e5e5402e8813098601ec040852114e90176040857f00fa16bc261807b10261484551807f010201ec5148a5b0a92165402e4aa3808601040238e23237a3e6253ac043008229d455184cd0a8a3882551c081003e11fc03d8043008e01fc7cb8f931e76157402e4a758082011c2a585471cea132c8cf49b38afe2a5403e807f07a629d40218045008e43247d491ab22a6114419d89b294eb01040238aa30a9639dc8d384cb14e92a8e0218041008e3e6c2668e24952b010c0238a950a8a151c7cd4a958086011c7d48549235529d62ff85f52341296e0208047239246942fc8e8094b347bc3f083f1134d295e02693cc936b0c842254985954626144da81cd2bbd294e2018a2e94731ba4b0c4a078c164ce23f2c6b30fc927fe35f9190937b062c9db49b1a06a0cf482a43418682203451b498f8ede51a24c3c14f1eed0d061a08a3693031e64a9a4341868228a24bed1a3238215247d3493d88e649d21a0c80f14420d04200801f13be07d44e1985f0bda281cbca89f7280a286a403c57f14290d061a08401810201f403f807b17b9027e200809e8683201c2018a2f100e28dc1ff83eb0852540449e817100fe01f41e886f70852096403d801901020d042e494c7129a4b3ca5b85d32afe4854bf643418f9227444d88a9113020d044a98b70900f28dc214825907d24b543a18171100e1f644c3880f12f9260e35c86c1130525f63b185d312fa27dc63a8a0c930f0114c9689ff1419201e403809f145d201e51786f700f601fc4038311278e0b6a4bec045008e1abc31b8aea92e3485416b493d8f360c9cba6842900fa006c03f83fb07a60e74c6681368e270fe49b8405d94ae130c02385210ce229f428291a280b7016c047936b00b90f6618b876b0b9a1afc1ec47118f4204a418f852887b30fbccfc83d88c7f1acc960457f8ee6572a270c40903150b46205809e8527106c18b83ef3401062e094831f32e9027e12786d52d3501762e9985f146d016e2e9985f00ba29942e9985f00ba016a031c05700a61aac34f82de80bb0174030c5e50bce296202ec05900aa174c3d085910a5e177c2f38a5a80b7016402a85d30bba178c54a8a850f4249c2004d73309ea4cc2003c04f2b023f4404f80070d921b3c0044007813e560400386c505a20184812804f1fa2017404f80070d8a49347e5805b1c6e131c4be826d1fbe1c4c8184061813e001c3889030800f012c75a9581000e409402fc0ef210d001e818805f00ba016c71b8007013e012c75a804f1fa208bc3118625202e3f2c263897d04da3f7c076830a80bf013c7e880092b01017604f804f1fa2560436586d100130024818405b800e012cb4e8eb4801308bc24e86490ce1001e003805d1c6d001e02d826300be00241b4804b1d6a013c7e882bf1fbe001c030826d1f9658dc199834f06b63fc4ac88f4080bb016c131805f00963ad404f805d00c60184a9b8189031613848168fc11e82405c2a596de80bf40040278fd100963ad415f8fdf00b6027c0258eb5009e3f44131826b04de3f2c71b924d0d9e54da02dc04b1d6a013c7e882bf1fbe0a8400280612bd2553471b400980963ad40278fd1057e3f7c150805b00ba017c0318971242e3f2c2bf82630526400414a8009067a05fc7a042938afe027c1498e3704c6012c75a804f1fa20afc7ef82a1000a0184af4457f809e3f444b892171f96012c75a82bf1fbe15fc136893d1c6d15fe4b8804b1d6a013c7e882cf013e1a4cac089870c7e263c40287990afe40c231fc04f00a218fa4b8c04f1fa225c4ac042d1a02e0b2e24b9a3a813f012c75a804f1fa256046a68d4b013e0b2c16886ad2daa40c204fc09f010a013c7e89581137a25c410b49bd813e0214043804f1fa25604732821312e31924818409f80963ad40278fd12b0235344b880cb005a00ac04f80a10c966344240497180963ad40278fd11a9a352c80180cc927b09ac0c1900091832c2c449c41b15e9217636092e69017089c46045fb86763e220dbc5db1921046636e86b90efa4b944b1974717c2243cafc40e981d2468427a919a81d313e427b919880cb06dc0bf81b7020605ec0328d5501b2553467d40658206019467d80db0bf63582032c619036e184ca85810300ca019c069811902f6033c16180e88233010430c861702311b1e080934285131d143a7880b0b1906de0db80df02060a2442e86010d8d) (q (ReplayFast.packedGroup 6 0x100400c801b019601f4021807f12e6031c74a8d0b12da0cec9e18ef312aa2534c72863d061e0f244f68ee5084e0a9478449738e2601ec04084c30a42006400d80cb008a031c7694971880e25a628286b500f6020438984c30a4226ac0218045008e1d944b487e10fbe25c426690c3067a3e524b8c0430082011470f833d1c9525b602080471e2a133470949698a0a1ad4376960292471acccc24911832a066c7d74807867640ca389c18b101e28da330c01b082e265a2bfc79b084e1982203c351145d0abe00d899712ee0b9c00d89971436277c4e18247055d06de0db912b067a3dea200c18b146d03a60748f151e3213cc78943518316202451b418b88022044514877d0e26258c486801b00f601fc0c5830f080215fc31b86eb008a288450a86b10e020b9c4bb835130c64aac4d589df07d6101a389ca490c6d18fe85182711ca518be19c8f608bf72434c2a86af0e0114fe26591128a7b04a48fd418b8316204c5174407862e551a200c18b145d0d4600d807b00fe101c1879862836f0cdc2fd418b8c6e14f41a881b707f6062a0dbc71308021b7429f82e70d66010402384ed0a061c140db89288a7f100437d871306a2201c4bb43518a7a1c4c1a884010d6614fc31b863f122218bc4b9491188021acc31b8911112e277a488c7130dae14f431b863f08021acc0208045008e269c2e883eb3265225e1f785d08a7f100435986dd003614fc4c983f10486106c392453f8a7a1c4c1a884010d661b74173863f253e296229ec71306a2100444b89110a7e4dec173853d137d14fe48888970e260d4400d89930a7e2642488c8970e260d4400d8047122226744c9899112da0c6c3c484152b6e5ecc4d0491193861c4c1a884010dba0104022841f0a7a5ddc17083eb052a25da44bc71308021bec403889712ed0d463ab87630ec20d445354897880218dc17389c30a7b1c4c20086b30dba010402392c50a7a258a403c01b00f60104022807f0dae094c18782988e2718dc21189f300fa01ec03f80810e26257c40d90eb17b91c4e200936b260118fe20086b303160fac4ef85d188321742317d32b26fd17461238b1089c30fc439244018802288431789c300361384389935d0ba22534900899713be18fc4d547138ec6006c514899713be1df49bd841912ee658c4af91eb299626ac202818a89c32054270818b07f20fac3b1801b1452265c4bb877d0dd61b04211942a89c328a44d5880721d647bc4bb84e104a65a6c1f58712900f1df400d8997129a474c5244713a1d6531c2e4937702e2291a31fc419299518be510801b0c5e265a31bc01b132d18be962895f10361746875937713e5138636486cb12f5112e1ff9862868304a49b2405d862a281a02dcc931249006e225801b00b6017438992b9049e4d742008341138628844ef8a2f109621f42708041008a1eac87583eb2c5627ca02ec01b00b64d74200834112ee270c270844b145e017429fc789188113863b38763142a15fc5174351808a011c367863685a31b74380405b8802006c1a0807d00f60114023807f010226ac3b582d112ee0d4450a857f0c5e1dbc31a86370d9e19645178a2106221a4c34c86af13e6286c1f985cd0dba1e1431f9619081e016c4b8435186a2112c517435192ee186c1f9937912aa243c1a8444b9022006a168c01b0682010400e8045049e4ae451084e1142a112c4f986d72a860a641f582e105a21ac436e8041008e4de44aa853d921a5fe438244e1808a011c4c7444ba572288422582d185a228ba225c401099e27da139c24f2f3506de40d891080bb4dcc4ef4037809a225a00dc4010682006c514807f00fa01ec040803700b61df4403894d23a61fd42078953120a2554487805d0eb21744305844b04c61f643e597df0f4e1e941d2853d0a8a4cdc18997c509e2261201bc05d0036112c360834114521d643be82a1006e13844b4853f137e0fc4121998f12aa254c4878873120a2c8c1398923138e06dc4ec86dd31b6657c3d3954102a649da491c60b0f9668fc4e541b78eb2011c4e581b718b22742139cb23120a090c3be87cb062e07349ca83b1335e09ccc52453f89c20174225801b136a2a744d244e1868228a41bc898b003628a41a0877d00ba182c3e5844b135647bc1f983a9062a14fa02ec92312a6241400d8a290eb20d043be87a709c201744d5892312a624144aa890d09c2006c22586c1068228a43ac877d008a011c19989b51366560c36286cf0f4e1e944db89ed13ca1b7437f850513cd26de0a9803706f227344b489d90b2e1b7493b8700936729ac4ea81f513d5248e00d844b0d8228a43ac87e107d626f400d844b122347bc4d544e1868201f403d807f0102016c403894d23a64be4403894d23a61384488990314352446514834100fe01f403d808100b6201c4a691d318fe2972403c01b08961b0451487590fc20facba6818b14b1138603f807d00f6020402d834114526734510444b92ee4ae4510824f0682006c51487590082011436e86b308960a64b4d82e107d614ea225c401003628a436b86d1142a2e844f9409f8dba1accb0c401b945e006c1688976803728bc00d89f30896283436983410036201c514877d013e1da435e860b0082011c2708243062e13ac25687cb00fa01ec03f808117ba27dc29386e91245138600d88071452027c27089df2e9a) (ReplayFast.packedGroup 6 0x2222677ca2d1022289a675d1d125524a8a670c5e502564b0c6704ce98f2662b2670c5e5241533662e48cd299ab00f401d83ef3385334e29398ba8c431d843104ccf974e0fbc59c4863ad460cf443188410155006600c916499970064bb44cc38032459a4fcc01913f12f2e00c8bca992b00646654c93803262ca23ac01908e9324600c99f298ef0064d064c758032628a638c0192f71097e00c825e98bf0064c9d4c41803245325eec01930012f6600c91f097ab00648354bc5803248425c9c0192f752dc600c933c969f00649944b3780325dea090c01902412c8e00c8ff6864b00641924173803205ca590c0192c9d0f3e00c83ce96230064b304aed803256c2575c0192a2d2b8600c93a495b700649d04abd80324ab255cc01927192ade00c92b0955f006491c4035803200d2047c019011d0ede0a383b68a7f2abc29f9117098e445229fc4cd0a7d2abe72d8e59098a395a553ca931506298c47b8aa4954702942604a9db45a26de4db893e95371f4ccbd45518aa24aa49b34a9587f60d7a3b4c60b0ed20c544994a9197aa1eaa41cc1470aba13d441c47bd8f261ef24a8c05112a122ae3e688aa8eef1b043bb411d81ba0472064c22101912a3619090d694fb10148b84a758f9231da344c7870d1129ae01e8bd894bb1ac4c4f4a5b8ec62b8252cc6dd2e89294e3e69972949f1d8c63a45fb81c217ea0c5c5050315224e2118892907f129c41f48498d8221223bac69f0ee9291e30c8c5e8a131ba42844a378eb25812517c76328cd1aee35d9816945304a491140ab828202aa4c0c21d2e5517be2f789808e7b185c39e445b8d92116a510c1293251286e0949470942b04a4a294a0d825256d24fbc1292ba10d7e094835e86cb04a41b2436182520d823bcc1290ef1001e026800686e71f341b946918f9a1a424f9c12915d924d6094893493db105cc4449eb82524fda4f3c6b12f992796367951892b31d8c4ac49df8d8a629a4ecc7cd24f527563cf97c893a304a490f49cd8f9263924e5c7cb347d271e2119a0e93871d94bb949bf8d2e65f24dec7cd31bd26de3af95d6936b1014c1d49b38eb656ea4d5c40530e9269e3be979e934b1a8cbbf49a1807e5b924cec1292bc9046e00c84a904724cb2055c1010235006e263800b106202ac00280110035265e4c889938c924e9a4c8c1292da5263e1c593f092a303944a848e7903647ac18b95a70d020f5a40fc52d0aca207c46888e6931b0e8c1cd81132f8d262e1fe974c8fdb1db43f649898f3a63624c2d9cd2702501a4c1c2a91e5d25ee201965092ef06540cd8fba92e71cec3a0858c8a0f0ff4b2840c5895e141c06284fe92e338cc2659012838b016402a852f038925b680e84f5204925a60ca81911d69253e02c805321223b3427a9088922f50fcaf596bd2622126424d84ed02f6181a3bbc24307e21ddc3f0474d871e1d52398c10f2bfe033a1b1c12906c5160e0ac96c92abe04d409d85832b2d1c4e00c925f25ad198600c970c8767052c19d83b28c7b088c153972a8c6f08cc3aa83472ad618a433b83490dde238231ac23306aa587cac245fb899609c4057453b886e152cb7f44f18f2a1f1a225c087010a19d2208c7810dbe11cc31d891709f5101eac3957b09da0a643158e2e88031df43c28cc2879b1d643b2894e86a31ec43dc9570868312448ce433f8bc2441a157d75b28490a9636f890d311d062e25786df09f502060a980e724c101fe15582a921c901f67738edd054e3c3203dc0190e9a4c2496c4047884a1bc412c82d6808b006490894368087006402a934c80831d8c2e493d52fdd007ea3f93b93055007601684bb30b25fc200dc03f098e1244a054019803e006400d899713be00742788313063e010c20889c2803b007c4ef801d0e621984021401d874a007400c89bd07d628a420380410ec21c4c78b8a208087007400c89bd07d6007c4ef801b132e091c203804116420f5a00ec0190316006c00e807f26ba08440238a37132e270c18d841100860e949818a1b0f826202021c0470036265c00c935d1386101c0208043008a0d741f58b2125b9011e00f89de8083007c4ef8019008e0104a358a148083006402280470082560c50a404192ee010420383f100f6101c1f88637080e00640948a1514521b143ac8a210fc21b8417385fb12a901ee00c935d003e04a40228047142a18d43628659055e2882020c4070032011402386af2b06260a00fc34100331c4c5108637003226ac1a886e1145e27cc3b286b3003e25dc1f982e70a75007e00d807b00fe1c4c1878041008a1b5c5e28298803327dc31b82a50e2600642828a20803301ec389801b00fe007c18580810986148400c80cb1356010419f897304da01f4709433f8d8608fc03d8713003601fc00f830b0dda12bc04084c30a4226ac1a88043008a36647b590a91b2e0cfc19e83cd308224a44aa87050fc22a9a152c01f0e260d444c48969131901f600d8043008200740228e1f1c96396419d82ab055231c200fc40113561c4c1a88971154e1d9403e82a5081e031c00f85ed0bd629f49df8a8c803f01ec04087130986148420080190036032c020801f008e55fc24080e9098e38542798e10854b25c43898351154e1afc4d5978d13da01ec00d871300fe0c3c225407d8e260d444b88aa70d7e26ac3b287c90dda01ec04084c30a42))) (q (ReplayFast.packedGroup 6 0x3f3a848c04f00963a82839d07320c9422642f81d2a0e708948204f9d80ae08ac0474e53892212347298f9ca06f140c83f848d2d7a422a4d8c9b106720cec81b506b92263d1c19b8f42a08f3bbc0c88ea4a073200c1f0977d081a08941418e111da93b8e7518f950322200c7714dd9885a37640bb500380765a424c3cd5d130d3fde0a5814902823ec27e8c49108ad34fe0298d3e9cb3038472c4e9582520f143e34e5981aa3a5271dce3b01ba039472c4e3b9c7603848264e0b9c163af406a8e3a9f973f2c7048fd09f2f3e5c7634e0981c2036c7044fd19c7e03547634fcb81ba039406b8e129f5f075c1b14fa19f7606748484f999d1660b27cbc97720e53e560c781931dd13e4e75781931e493a2e6fb8e8b03263a6279ac14f02863cd2772d5252a423b926f0ce071d5e5bcc7594ddb9bc2376c7454357893e0d5a7c4cebd1f5e06748284e0b81ba035c7054f7797662ea48e88bac9ed706c40d9808e9ec34a743f04f4d95fe2bf458188f715f12e7636e9a41173a56fa1abc0f506ad3cfe78a8f169e7b4de43b0952a99a7334c5624f3b85ce2c1a79ccf4d1e7a063c74a4f1793360b9c4bc4f158dea636277fc603031937a60a48de89dbb096c9d682d89d27036476346878d0e2b142828ac68d0f1bec173868719a53a0633a8c79011d39d626e96dc9cc72fd4aef8bec9cb712348db4e5780b2125c0474e53ad7a3e826fdc0571bf5392e13680ae9c43012c7564e1f81b2037c70443b7809a0eda70ccacf05ce2c02708c197031e40c26fdc325006a06ec1b24df7832e063c7a04df3831e38da6f4c14d02823ef26f1c14302a23cfa6f0c18f032a3ce26efc18f032a403a1abc3571f8d04160a481049bbb13744434ddb83223a4a6ecc0a305b1375e2c0813c9bab33645854dcd9eaa00dc7e14db78da236be3b791f8802b499c09480149b4f04a41a687549b4b36946d3821f21bd369e8818da58442089c86a4da18e3a0af4a7c4d99a08e08848324cd5812633526cbc339067a42ba1d0c3a1017d36560a7923484bf0c9c12f4ce18f0e33823a6c79d0b1900562b5874c801b4d142a4800d002a335248ec4910035223e123891c83ef07dc2f18473111d21f643e949c8e57035c77f43d787e2090c360872b07ad364e09486150f3e573a6c7c16101f219826c3c24f1b0b184c36886ac80f71d4403d4d818bbe1724a63894d259e4a9a6bec5c931d649bc9e944e1848613821a5c12906952f0637a8df6911f031c37692f31782223c34796d09aeb08c414183109ae3131424880e10a1e235c46a88b7265e48fcb744d678502357e0de81e69abb05340a881531e8d356e24898b90a1d35660dd82c100ae128c315924d04f22adcb734d55ab2e585a2cec55d020216726a9c7c93319354609494649a9b1bd4c084af190f653aa55dcabb05ce2bc26a5d0c1226a0cec7c74d438a4a1e3ca4a48e388e624cc4719274866300ac19841c3838608526a0d0c70676452a5cec7890f0a1e1c5ce4d3f81da023a69ccd391c3e039470c4d3981c203747a64d2ba2a6132c8a54d2980aa015c1cc433180520cc2693c057045e023a68cc6e10dbe1b6c58d43df8636090c1ef4d0fa0ae40e419d8f4a806300c40198330859b0b349c486ac95131d941f78a889a1b42e488f833b1ef9342e19181e89a1314145ef4d07844e4cfa4fcc4bd13f133fe04183c899f71d6c48189050c3e1e9c0e483a506bd33de1d487830f512476370891c8e731dac18b873899e71bd412c8425041e5fb404e82de99df08d411d836296d30c5c5034b6196c22da43b58ca896632cc460685cb17cd2cc62e485cd17d5266613583371569265637186dd1661239e12897528c3b128c21f84668a1708dc1198294867f0fbc47342658d621d6c3058999132a2be436f880916161f2c3be833f15fe12ccc9285db12c6441c5f0890f121a24840a9861d0c3e690416884930446099428593e2867f2bec4048b0b15f2623457b95eb15fa165419f46878a0a2be21fbc4b10dba22741fb89628b6b1a1c34185b499b34e44579841515e93356b8784c72af9334e5f882e715ed2bb602b81bb172528d6309876f0ea9289e18f835e943300ec0a480e31045274e37189d285970b2c16399210b0d284e4ac85db188925662ee8959180128160a996ce93e312c457285cb2c2925664ac85dd1012301a4acc5d30de65894abf89f1081e31e430a985f0bb217745fd8af9101a203c1238c0518061d6437086b32f1a2cec4fb8bf90a6614c42e489590ac250f4cf883eb158e2f944aa86d7017a56bc1708aec93e317745d449c18452631a103c2070cbe4d524d4c3f904a60c84a5886d103ca610a4bac2e7302525ae3e6952c91bf02f4c37943691bb137405a8c768aa733bc513855313fa1d8c2e48cd911ba254c40a99f1143d188635c862091b71b8c44e48898ec61724669942733e1221e24f852090bb0934303484984660f222a9ca2719de286442e89fd1416154c4d4884902e22772424c76307de33544438953298d154e4b5817113ba154c50287930a5e17a496497b513f1154e3b187c90c1a00f401f803b0f1614942a988df11b62374487882d12a60c4c18d8849138225d41df98fb346e284a42eca190c1a25ac4fe8a0b0ec617344f895eb140a1e2c292817113ba22244d4880d192628d44ba86e310b922263e48cd5062e) (q (ReplayFast.packedGroup 6 0x6e37b830f234d001637d80050c2a09ec0c1801a84f71efc908401b830200142fa86150c2e62f400185ff1a62381467a8e011bea37ac2798d70800b06040c1880d2446486c2fa86030bfe1bec002919b09da12842d7815b003647e413d92110f2e55fc15e877484f717d437d880d0bfe180c90d9223000a13b425095870dae2c442d7813f02b6006c8fc985f0506386c8cd84b708ce5af4abd84c31012098c32594912b1e1cec4028d0324263f2c7e78e45207209ec0d78855265e3844a5c8e1284f73f2c99f8e1121b1006e276919b096e119c36b96bd2fe2561c40687d30df60a64ab4862d03ba2adcab887fd233a032c8078e44800b2034907921b0bea1f4c37d801b09524844a6e8e810f2e1bccabf86d1000a09ec6d087750d590a2ec1a8e29305a3b1c6b88b0e800b20242fa86fb101a006c908957f241e537425483e104fe387490d8e8102b604fc36886f30f2e18e4b8a92230c0617fc1f582630fa637848fb828b1eea51a414c8741049e1714927842d06d25c0cc1884831dc6089c0d7835305e2215442c86e1265e001499f89a51e72350475c89591861269624690112e52063c78944839bc241f47dc8f89306a38a4763822709050a2e314919f03ba2c844d2427fa3ee118a00dc80d0bea1bec13f91f90036620415e957e803717d41ff880d241e1014939827f0df647e4c2f947d05161f4c13d86f70d5a48ac8fb86031e6a34ec90d85ff317a39149e38fcb068220249e3801b057a403a00dce9b0dee5fb470890391e5e3c6c70b8f270a96006a13fc80d241e101493983ff243620242fa86030bfe378490f827f1c3a47dcc5f87791c4348d4b6c8f351b9a40fc7105235ae0619ea710d6d9234a4f1c1a0933f051f0134710427fadb248d490f8405101a488c90d85f50c0617fc3e9828f04fe467c37b8801019e48e46f0900f1b9948d6202880d2446486c34b86ab246a48e6b418b10a46b17fc3018de1243e10141ff8f752db23734406920f2446486c40485f50fa648d42e18b93278e07743bc8e3b0ffa403a91ac0a50981420ec2f965e9b9b3d5484e8dcd0a96420a915c4a1301548a60c98f30a41f0234907522380f201d42d7521f8bea1284a1c8463301617141ff9112a3d3619c8f44fb980a201347dc521b810e020c2d752159b4a3f3c4134e79807e00e473c5211895219d4907c0890b5d47ee0b297fd269d47e6abc94f90b5d47debda9112a3e3507c33d988108fe00cc10850c9a48a49a2856c28b26dd40fe86490ad220518be0db862f207d47b634986a10d360d2c14c4d3f847234fa8f4cd47085901fe03f807c86b70d6c14c51bd8456070a8dbc6950d4a0a728b2d25d073d3a6e7d681971d35422e34b94809c8b427c7229093213a459484551a78d26669a7fbd41f0c953cd679a8ff6a34b126c242519f84fe51ba8ced57f0dee617ccef464b8fa6620433d92430c95466e36b84e88143028406850f9a1f22b528c8c6b10eb657bccaf4b0184ca2c028a4c6f50c8e082c5c99850a1f32afc3468ac29e773cec56a50bf980a14145f950bb87e62b12852d0b3073e617c0bb802b04253d9e85290f906763d9a859c4272a053e0659983f3157d3dee148972e9eeb1a5cc6b4f498292053c7bd4f43a716301a4d8c9b11e863d1c19b8f489ebb3d747ba8f81067642ea7a2c33b2291201e7a2880720913d767ba8339066e3d72317c62f216d40fe0db90be9d731accb0190b29a1f343c81f81a126be3ae2859c7650f553dd68598f75067a448a76dc051009e012c76d5171ad3208c414194290ea93e860158fa0a2cb3f0c2659164a1874f2c25490069c3b00ec01f80391c3938eeb8b956d2185378671d8de086830d048d9848b2345459e0c8818f1e1138860288e20a023123424890109fef3fdc79981451e8d403e7088f310332403a8b2c55f116145361788ba716725e345fa50c9a15a43228a0c143029e3fca4d6c2f1267e27844d6978d1461445e37d86150cda35aa005c4cd001538ee0718e3a9c7f02149e34de19c76039c06f8e3e800b013402580051bc1130688984c09c3700ec01e80391c3544560c88f90a22700b4c2951079c22345a7fdd8331ff5403e0c9900ea1bf3b8c7c44ecf9d9e437c7e150fda04e06448c550df833641ea1a0c48d068143662468f20a1973ccc7a5819b1d1942c60c88feaa0d7455411290ca9f4300bc0bb4f939d8e3e4c0c7819720493b1e7d08ec69da71a6494b4e538c2e4da208fc18302fe41aa04ccf3530620264772811e81335c8c96d823904560c247ad821b20fe4b547698099267e394c79c4ed381ca035c39590b11da53a2e17782eb1565047e77182271d1602660d78855107a55bc04c811ea1235ca47088f1aa0ff01348484dcda0fe49546e650078cea19b411a991c92ef3abc4bb9006a07700fc072903a9f9f01347e750d789f24502772c0e31dc91cae072872a80230044772506b936241aa04cc33901325b7a86ac0e501ae3bca81ac3e5172605da178c0e305e13cd60a48f349dc73b8c7ca81971fbd3a4e1118227206900460738e928017002c86a8010a15b088c11390ad216d004601f882710621334b74801128154356418958ca19342b483450c79a7600d2861c6190ea942b610d96451b4941a611290aca077124499f4999a076266483450b1866e4d1c5a550a982da00d27e7c051009e) (ReplayFast.packedGroup 6 0x39dc2628e7c98a7132c26691a0983f58dca14839a85f30bec17c808e9663036c06a8e7c96230c8c1af4b0f87ca10c24d8cf851ef20cdc7af49ad82923de24d2d5a50e09266635886b7159d09fe13f81ee8c5f18bc8d74859898e22c21d7c3af30e10b36166924e90af45a42638e6c8c97192c7c4426184c2382a325cf95304a3f7a317c4f91e4518b6113903a8a1b129427644d9a0a63f840c78eea85170a2c7b344c1864a0d9220ec5bf2fb50dce3508693053247b4b7742c9af5a14e20fbc41d03ed0a3e21f853884230704108428b90ae3d9419b8f5684c3038c70f42138dae0a6a0e1c693344900467728010823f2cc460b8bf50b8e30c203fcc6318a6318447b8c6680fb43147a28fa2803701fc03e801b221d02667df819b1d95001600286fb0bea17fc301880d2446483c90d83110132057c047963f091212a425096fb02fe4f1c6f08e7909da0a3c86f8e45023e47ecc2f86870425047e86f9831044e450499f4099adb2203490d93c7000a203490d86fb241e0c4491186030bfe17d43e981c309525c5474092110cee2184abf86f30f2e0a2c1488183012e02641b4985f216628848fb82612e0631d426c865523ce60c486f811f044e3a2c1a983728133203490786fb038612a433b8005243617d4188921105160a4436787970de655fc43097152446180c2ff87d3013252d48fb97030caa0b248a484d9025218a41ae811f9eb6437cc188227051e060c79a8f5d023e54840d7933f134a216204cc6cf012e060c3cb86f32afe3cd440487d30df610b40b883e702d2286c26c86ad18ee60c486f8775248606ec1138e8b275239bc1478f5b06e606bc99f809910b226942864373851e60c41138f35305a60d483e89b11332152c801428b8f2e1bccabf880d241e12a443097152446202430185ff0fa606341f0840d23ee0ccc09497032ae219541458d93041a310429c428b8f2e1bcc32a828f2afe06341f08de11e6a1f4c216983121be452411386250c46386c145933f03fe0a3c42c89a51f250a2e147982d306a41f414590030a9603a21aecb35167a2ccc0fa8b488387203490785f5038619eca0f957f0de61e5ca0e847f02ca5ed488990b3085247c20e1c005101a486c37d920f0622488c30185f509820a440c181c3074a47ec939816530be04a418f808f06ca4ffc0e490df1e76386460f89b28387130404b8183000a203490d8291234a1bec90783112446180c2ff85f50fa60d744da81c31002617c859837323ee09847728c7506c20e7c841967123ce00bc26c8f5b214a50fc3a08e2083870a3c4da8f350fa6060c40083731dca06bc42c880d3062437c113862d296a070c588862f2ce20b2490b84d921223d72317c18305b2359c317462db062089c79a8183035e216440088090fa61bec10b842d275241fc0b88ccb07ce286c73784d901324244286c5c90c9513068d286030bfe17d472283af9c2248a475b435d8ffa26d20e1c129038610b41ae82d904ae2e4a1b9cd6b0022373426c82c90c590d7621682d91bb21a94ab84291812e02fa130c42d04c20ca4ba741c3a42e070c1b142818d2a1a8c271427f86c2342c1ae401b855a4342002c01b017a00120dcc1b9182d09ee19283608347068c6084005803605fc00242139c223c9a002c80d0bea180c9079223003600143e9827b10021ff4aa682132e2a32bc8fd927306fe64c41c2812929225eac1b28c410522614488391168427006c406921b0bea09ec3fe954d1002103c30186fb0bfe483c91180050fa6084c254921129ba21842d7813f02b60a0413f827d09061dd46c2427f86ba1b4440482632aea0a5c944825104fe3104a348f5b0eae0dcc59c8b3b16962cfc9df8b4086e70d74c188f5d1362548485f8ee3075e1bf48a6850d13590a0604b87d30c523dec0ee9571157a0dca109c01b101a025c13d87fd101217d491180050fa6164c10987790502185433d95712e0600cc2218373a06a1d52140c373161e07240db835d1621084e13d8801101a17d400d80050fa61bec3689491098235041408ff704262c42260d72304fa62fc9158d8484274694b6c86130036025c2fa954d244600143e98d411ef607741098c4125aa13026a0c6d1317e0a5cc3d825323ed084e2fa860330623cd430985ff241e006c00287d31ef6077491582131b4a3b6c3168ee5035e21648488f3906723fea588cb4516762c445a44b0f961e307e3c0877f183d09ee00d954d04f5346e59d8b11967e501459e427b8bea55fc37d827b0c065b644da462d9b4a60c479a8f550022424c81b8fb300760ce431649b5a01e3b3a42bcf67067a0ce4851464ba386064c811401b800a17fc301880d003613b425085af02be063200dc6fb101a17d4325801b02be042409291fb136a617c8fc401b8df600142fa880d2436483c325815f2c7e17fc00d87fd0b5e507c30196d9095204240928e45094212248a088572d1a3f2c0d788531c2222fc7938f211e363cc4b7e8eb690af0a5473c8de1069a076c0d79083042a485442b4373989a30545f98e711871006e406864b02be16bca0f84a9000a17d44048109024a524437d921b241e006cb6c84a12446164c40291cd0e921dec8fd835f0392076c90b8b93161e30bc5c58c1517e60dcc61c4b0fa32230ec60e8c0f06f62fb2325c0051dfd18b67aa8fc3009a346a241c2bd061d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x417c0a5814f1e9d466624891a89eb3123c24991989daf124c8d14dafae4608ac0e34d978cb236ba19bcd971eb20cdc7b842ab85563b5a8fdd1fb15b148d6a2d9234a48b08d40f3404b80a2012c778524397e60ea45bd4f459e8a301291fc4950b3d48e63e19272a46b094c36a91a721161ab2867d1730aba4002770d0cf1dc133fe0428cfe98b7316ccb3493d8f1624f2914c47318211fce20c8f2f0fe546968d28c5099ef1d7c67b4ffd847e4ada711c33b1c4539be7378c2c8abf15642af8ffc9ae31ac46b850118a5a404290fcbf1339a2fca90ac52d0a4e302a909cb3d182a0ea45bf521197fa14145f551fb957e107c5594cb39df606747f94c8f85ce2bea644cc8f0bb6175c6444c8f991e178465951f98a5a4e7a8fbd1f723d930d6beb8c34a3ef176c8f8c5d717f547b6d108bfc955f0e8c1ce9683155d2a766128b4b171a30c46218c4d0a5a1f343068a9c92d71834373896aa35f2d045c183a9185d2e7e3c38b9ea34b2c2420f8b8c89d3146436484e8a3431afc562519d8b7a456c9664b9f8f122e7a8b2c6dd22c90ace60582b31845466e5c18c0d03ea30ba8becb01160945be1738afc96032c04583516ba436181a62dc81d12ca31fa5c8cc5b06f22e428b4d66726cd3bfe3068efea2cb1e1c2eb93d8a06f095c81b514d863e0d8a8a4cbe703ea2dea8a0c1592b312e7e3be8b9e993710545c141b98372313248fc91f193544ee3be99629ff345b48b5855b1ff1393e37a820b0ca907960f28e4e940f1d8c3b28b3c866b24143af86b1066a281a220c4411545445e0f89736a22b1d944ff5113affe0e8a031c4bf097a018c01a42a58d6a0a92344c3170d11441e9bc931b0fc1354e3b28d528edf1e443b795d48f1f1e3c18d9336a2071d94cfb50e387c210ba86fc25d065a071a869c2ab055a434a42bc85722dd42de83b93149cf339e485b8223220540f66f18de91e9d107624e96d71a4d0d1e8308f51067640f208bc117083909fe13f834703dd4366663922104721f1a868cc25175a0fbc59f4ffb9ff6305a863ca1b222609ea6c3cd87049e598a862c73f0e8a1f1a332c6650cc6023a85fc49f301542ce34b869f0e45025604a969d041200d2858d6bd24865b02775c6c91dd542963ca9068a0970c7c1b04f299e524632124d04b0491428e20d8ba6a1430ae4219402d908600b4b8f50958e4253e2849c9cf0256299a83cd1a71c5d41de34c86a10e454036088838f02793e1e3d887b902b25c1a7bfc1d5038d37de6fb8e989be7390c6f98e1496eb3c3c806818f20f10c7618e8b749ecb45d48b985471f0d02667b2809920ed0bc610f82f0863b0c742a285471efd11ae2358469011a5b2a7c6cf8d22f9424675f80d51c79420e0a381531f6141f60a781431fd91eb63da87ad0ea9240604389008eeb1e443ba50698252573a6d0cda12935414e194839ea09706440ca8eb09e533ca40ca9094a07f03d4148503b828a3ef281cc7630ec21d945ae47f983e21fe2725c6c11c9540de10582d8842308b410850358eb2538a7afc2571ebd40ce34c82d8a0471df4ad487a6a0231b74ce585bca01f2b3c2288ac496d31f3c5b45003863e0efca60879533893fee56483f117553fde12b88f887af257c8f5881b07ad3f8612880349fbf639c3ca98ef22c93f66aaf84f09f7f53e49f44fb989664e7cd0f4fb396820fcc5664faf9d9a066c7e04f798e163de27d1c37903ea32b27cac3f5188d3e4e1918fae9f13311c5c483a9168d3e16111821f214133b600184cd098a33b27bdc003089202f443f43f587ea304a7bcc7150d590e8607a83a09ecf3e84889810f218d2086360824310413d967b28191031e3c327b2d00b032a3aca7a0d1151e81369683596371b49080e16a86f10416080c9f24f5f84060b62286c4a10a193d76001848b1bd53d5e5da868d17113d165be83a916753cf63af875d16c53ce64af87f69e5f4c14baa430183423b2a17fc2ff0602023a78dc303060a023a789c41b17713bfe3e5878527f64be2775d57b0e45392e35c8ace9c271ba436182432b9a5334982872d27650aee076939b0575375627484b7313523d635988f485730ae416286ac9b3b60d4709902d031e3cb23f2c6b32ec61f92548ccd91b3a37524c6cecf1bbe385a48ec0e1123902d636e8a90803b02d400e45ab8ea62632004c48d001111d620284748ad315a47d9448381c216aa115c22b0905261e0a4898681bf037c7254ee58f9a6412771c6b91e793b1e2ee9a0a9d4703dcaf649758d6e25d274dc5db34410ece11283b28a77122c29d4e938f165f72745c21d2aa939f63cd90b29cf3089c8344de38292378a704c0e51c1139b610e942299d31694674401980a60062389cd290e25134e3e584d28cff184c33f4e21920666ba348c6ed0d2127ce3bf89f2880f1b44203400981c20022149c765052504663af81188cd71b6c3354c918f3a324262fc6d718bd387e85891309c3b06447ed4e19832e066478649119fb2244475181911d79384e0c981971d653846871909a9183230444984171775382e888985d20953766028804b1e39373687f833b2155368611a81c69b27036476547b389521ecc2d74d8581ae038c7734d71b116187a629cc5323863a1c26391aa9acf3a4c8198225209135069488d0ba5360b42657c14f02863fc2631d8930996133489d4c5398a6) (q (ReplayFast.packedGroup 6 0xd84b7d8065023e000c6fc8def1bce37fc67884c728650a7e30986192a16061453e954d1a3e11c414f8b5516a65d7c5ab400d8d2a1fb4862800f0d4a1d440bc83612cda0a5c0bd800c853f000c3098b6316a211445b540ab8186330c34a87c10006112414087ed01550a262a283b6801b1d4400683652a71030e061800f0c0a003c0c3800f0312000c224828119da003c351874f102217f404b92328027004c001400f801e030e00184490d461d3c3df85ff102217d414085c50157047c70040978b8a047a009c5450a9634b2007c751001e02ac862883f011208d4009987d03020d7a009c0ab218a003c41f823500ee1e3440886a50ea21a546778ccb00260ee414f818c802702ac862800f107e08bc10d8065051234d400980970b4102ae00787450e7e02ac0c0968b018605fc8db881521b1030e00780ab02ba61f41df93190512004c04b84650186185430c963919fa5a2c001803f02fe09843e09359267e35aa055c00f0d361a9440a80ab01f608dc18784e73072211c00c82de89cf1e8c66e87c1102a003c0559221102217e411b80fb061e3dec273818d2502019414480130ee23d7422685fb080a4f2429093d7070a26d22fdc003007e4d64b9e8dfc89cf08dc3a886130c320ee40c1950b05120d943f18013089a43446e540ab801e1f044088cdd0c2a1864055818d09ce17ec1e383bf069e58e46b593592632000c01f80650512004c3b88f5d267d17ee35286952cf20a7a055c7c1001e17e440a881119ba1e8c001803f08921d143a7874b0c26185430c873f0772019414480130ee23d7422685fb046638ecb5983332c72246c412973d107a34b40558d448bf70ee40078289002611340c1869b0d4a1a5414b8dcb1a72332caa6939714fe3c5c32544e79a3a337a07fc0030c262914533845114f1025e83e8002801f000c22486a30ea2184c34a86190c2e003c04b90c510222054b2b966501fe5964273987d06be0724590811f1cc637bc2638cf081ff025c00790c50ea20d84b368d1f0006112430982812cfd025e0078ced000600fc30a8619012e0574b4580ff0212030c7e58607024a20343e083bf068658e45eb935919fa1194412932f0c1235b4218918b19ce35cc6d985fb01311826352875102e2332c1f480590ce503fe0bf8097812e003c0c6400d99da1e8c0018dc11b7a33940068d22812f33b430a86190f820ee403280972d6658e448d8d350b41025e1dc87c1102a204466e80030892003c30c86170502025c11b80f30622098c6e580ff00ae182492d8b210a77047c04c40ff8772019467687a3000600fc48d8d3500e223cc29d80590cd203fc6998d791a5a35144318d8a9a671e8c0018bbf268a34ba29dc06519da14ec70047e38ea2332cba680752449025e04b86a50d2a0a5c14880730fc6332c07f8d331a731d441b286a50d2a0a5ca9c4d338f46000c6e093451a4534964f189af07de28ca2d0ccdd0f46000c01f92e9267e23bc6b192190b41003e0c0800e88cb1194699400f902a2044676800308921a8c34a86190c2e138c00790c52cca060c590811f246533b60018491092637b266dc00308921a8c34a84e319ad14ee001803f104a4ba445a88ef177e37b46f2853b1a592efe2a285a0801f337400184490d461a54271880d0686204430a86190f825a9430385d30306336c919800f2c72337c5df811f0d361a940b794572fd92efe1a187a30006438c66c8bbe99bf0fec665807700ea0f22007c00308925a949198ced0d461a5427183eb06d20efcb598d1d081a098c007805719af330c08f4bbf9ba234946e7800d19cd003e00184492d4a4d6466f800f009e47f49348cd7177d34763a2875119960f849c1400f80061124b529359001e337a66ed69f2d55336e3d18003020634e46b18d61001a336a007c04f000600fc412882b265e21bc0fc8981001e35dcb878cdc99bf1e8c0018cdf1b1636240068d1ca4671e8c0018df91bde34bc0068cf0a433000c224921890332b2440c8baa9a2b08d41af447188e23a6c68a4d339ac6051c6994d35809e013469a4285850a57b249dcb0b15fa2bfc49d8b02a39701e403b886083e707cc6024f59892a3d628d6c7d5246546a63609034a227469c14a908b251207aa050c0a10d5943de889839ca1c31c3485645bb8b76415283dcf111bbe41ea841c7432c860d6283ec48b0926379272dc4951cb540ee841907d2076417a837c7a1073d3b866af928d03dd0aae1558ee0a07b3e8c25a4faba4862ce27b4c41f15f522066268b4b07522e3214cd649053121ae435888085631bac1584f519ed243ec19d90a6935b3d440a789ac9ea341840a58f509f471df43c48b8a974b1df43c48ba485570a9c1554de3a1c244141548efc8c93378c3244f559f46315a7a7cf3b188d2bae2c4805915d53cce39d87410b153b5e5fc8be71832303495a8c169307260c87b4d5d9f56472c2a491ac95e72bcc9ed8b068533093c6ae8298974b1e145d2449780b25c4424b843b1cae190c2338c770cb63b5a78ecf1d235d364e67f85209b0b36146c94ed783b25cc2317ced70c5d3c767a285db09693b5e27984f71e3937a6837906506723d52324cde9207a051c799444b9e9e3b5c8e0441d883a192422551998a1e3d3e24a91989abb52f493282d4930f261c6ae8f4ea107054484151a3975230143468b7c9e9f) (ReplayFast.packedGroup 6 0x14145da4a9b862a523a53ecb052e9a2e222afcff90abe433a0e7c1cf234d29e60958b8c94d71d8c3b08ca894c32e445de42078a5e14743d095fd0b1612040988206948b17942f38bfa94832de46134a3f873e059c693411d823a23aa000c001235928560008ee0814300040504a05800243824fbc001228109fe000827e93af000485049b580023e1a4cec0011b4d265e00090a4923700047fb48f9800223e23d6c0010f5924560008f78920f000483448d5800258a245cc0011ecd0ae600082b8874300041d048a980025c1a166c0010599220e00090ac90ff00048cf4015800200521a5c0010695218e0008edc90c300046aa4847800235622c1c0010b050d4600083508e270004389483f8002275a13cc00104f118de0008636907b000454d471180021c4241dc0012ecd20e60008c948a530004294481f8002535a3dec0010f791fce00094ba8fc70004cdb47c5800234ea3ddc001329d1e3600092308ee30004ca44755800248ba3a8c0012f2d1d3e00097648e97000450a4745800255c239fc0012df1026e000809a8b0b00042c2471980022672363c00113ed1ab600087ba8d4b0004a8346a38002493a085c001021515e600085788adf00042b7469d8002490234dc00124911a5600086ac8d0b00043aa4207840e2dc233fc5dd149d19ce2ed8c5a86d7241435987630db6635451b8cb7316e531410f804f0b2e1bfc1b5867283e707cc5be467381ce2812334c00129c918ee04180cc8c33067c7d846178de21c6230acaff083e2e0a309cbf915f6271c60c4609821e5044afe81368bf71084b1145f3832a3f922dacb81170623dc5c345aba9fe531ca788c6a8b4331345c6868d17710d6e365824f05fa0d6c41941f7862a07da2cec6e90dc62c6a2c6cc8d27d5150e3bf84d28a23504c45444e7987e2c14bad8c3689c337dcc1642bba4fe000415d44d38db618ea25fd577176511c634f84bf1646193a232c0011fb1114e1c98287086511362108b8c886f45bc56543b9a53a627a1dbcf411ea50e9e169843286eb106c5d543738bae40421b7c6eb0fe50256029809486872024b18429f8e8e16aa144c6f5206d0a063ac8f3c84ef135485f41cf8d3a0dca08cc5c709a5040ea5086850b6903fe2ea881e818712744cb40ab81b620e204bc48f076d0196be1867e80271dcc861400f8d821382006c5e31a85000e247859c8003003c3018065001e180c0008097000600346fe8545002633d403fc4cd17cd004e00792470025003600080971986003430986150cda204c08f4013812e335c000c07f1c02000c6fc8493001e003430986150cda004c37d8def015633c426380e10a26235c46a88b7265e0002055c17b001d025e007800308921814140407f8c06003a000c00102f234ba009c605001f00343a2874f001e004c03285f314c2488a032c07f001a472c02c805700aa000c22480ab10fe246c7ae8065000600fc6fe8d4f051237aa03fc00d23963802009c00f0006112414080ab0026014c02c800308920a0400691cb1bea345c2628883147d003e00686130c2a003c40988090cda0d0c03f85f90bfe03fc0018dfd0a8a0dbc70286a30e9e17143a2858704ed01fe007881300fe17d404b800d0c2a184c336800308920a046fa86150c2e0dd400184c5001a1854309866d1c0a37ac2798be4812f003430a86131026030a03fc00308920a04007800d0c2a184c409866d01fe37f46fa8545003313145f3400f801e17fc00785f500321a8c3a785c500061124140811e8033003c009cd651c02000c6f784910206003401f86130c2a19b425486fb101e0d2443085f5068636ac10d822f1bfe053c6c6804f0bce1442007c6a30e9e004c00780190bf2146404b401999b6003e009880f06861a8c3a7800f0bf217146ff976123ed003e303800f2682021c0458d65278e34440c78d49021e5bb2007c6071aca37e40a880030926004c407801900fe2f5c933836906663804081800d0c261854b508d9b101636ac007968b108e37146bd8d8d04d629aa03fccc30e8a1d3c2c685f08033000c6f384371bde37e42498d2f0a9201fc00c83b91a223354678407f9bf2000c2a484931a92150c363401380fe0dbc03f85f901fe004c35186130d2a185c08c817f31f9046600686150c2619b40018dfd0a8a046203fc0ff001a1854309866d0006112414096a500fe11b46b58dfd1bea040c2a284c518da31946338c69148231ac3ac877f0db618ec48a8919120e251cbde8d95316d01fe00180ff001a1854309866d1ad637f46fa8deb00fe15140a884c5086e155445c407f80061124b5282810c2a35ac6fe8df51bd6040c2a284c5086e319c630845308e622d446a91988027003430a86130cda000c66e80ff002637f403f85f91c0a0dbc6f58119086e156426188b882333814351874f0b8a37f43a285871bd615646308c9f0b96329a03fc00d0c2a184c33680ff002634c46b581030006112414086071bea174c2628c6d18ca31ac6348cc302320d0c2f6807e8233046408240ff801a185430980c38cda3802055c05500b200348e581cf0f8a03fa007c23b2a4500360078603001a073c02c8055001e000c22486050bfa0a0422680fe801b0034302800e801b003c30180ab218a030c6658cc3001a20ec24e800f074e000c22482810d2a1fb43a8880d0bfa4a0c1a1829f2d5a))) (q (ReplayFast.packedGroup 6 0x55349e484da800354e41f58001049e0bf4419954d262900069ef88c10cd649b4a9c99130bd2174c00090d126ce1e1c264896280031ba4a9c99130d9617a42e983ef199e2bd486884af018e4d9c6828963139a234411e850108e62ecc377800089932ee45fa8b09095e031c26449c781a2271a5dfc25110661bc4aa68bbe89933c344698d05099268725dfc6cb05fa0a1c0dd82968cd719ac68b8b3b169654e44bb8b410cd6644c66786bf0bce2cd420d8815169240d42e68b3c93cb2644342466b92ee2d0459a8b4b135e54e41f58b470d6619aca6d86dd140e2cf459d841b0bce4b344b1895f121e243440d90eb16725ecc05e94630892140c38282e113ca0a549da8b428cd72cec4bb8b41168e17ac4068b492f6a26bc6208b4b177e57ac667850519222d1459e85cd0cd532465a58977168257ac6678b47101a26bc620953916922cf41ae8ba1065208344738b42977f2d242f58b3f000a178c5df8c7d236a165459e4c7d922e11fc6678499093a14148e34b318f2e2cc25dfc46d08e62d145b1c7972afe2cc67278931085925de59d8977169a203c63e8b4a92ef2d2c2ee8b3508361ba4bc08b3c92db12e4c7b943e872b420478c818f202d00561ca80152df5235e0a788b181c6341a41bd0a317ed20a67cb916712ed1dd661c8b4307522e12387c7a1025a20e234dc0a110c6033223ec083278d096ebcd820f211a1bd497d825b08fa324463a813329e9185625883728aef043ca364459820e04e42bb84588b3f12540a9882a8ab70d54b1b451382be5bec5eb810724ce495c2b5890689b70a548d3908b1b0d117e30a8c3288b315ac04d41c3894e349a0dad4fb2e6904360f18a2681ab0ccc93340c981923be48a584f5228903260648ef109e63bca064c4f721ad02be2ad9142815b25b475a4069a29639a477c80092289000e0e1802b04a60ffc0b486d708be1a6c96992f52c6624bc0dd81dd036a00cc1188171017a130c1318003305e499c092815d2d9a600c045813f09da146406a98910ce21e8c3ba86390aaa032403480dd021a02ba034c06920c2416475f909120be15142498bbf012611644754069815a01a47648fbd208a5ccc1b8822131c620c2034c59f00de01a424980af20863edc418837131c502b647888eb10de4cbc05780ad00ce3aec5ed8e9c81931e8c09f907f0bf253e41508e2909b60324c1844db9c56064c72840c98442032471a8e331c0e00fc06b98e881ab022c06a847f291a5e1206ac13f20fe098ca7c84290bf2162416e84db01aa02bc9978855035e366486440d581ba035476644db9c2a390c73b8e831d0e394473d80d70a8a1c3c4d0400387fe094c49781c308be58cc01592d325ea06ec0ee81b5006608c40b880bd036606c40bc8f6b178a13b4aae8e570ca2000c214880f061d000e0d981b107fe094c49792d3046202f42768e570a1a1224261816904c6000c37d88152d0617f426d8e271cb202bc41b88d90a263e9a26dc4db0aaa20a445880d501b639fa458c8b11cfe144c46b8e85266a053467a8e889163024cb9994f310624cd48e0814d19ea4712414cf311e4e385c4588f2089b73b6c16e81371a2234740a081010e1e20a45988b631c29000e0d981b107fe094c49792d3046202f42768e571db6143424484c302d2098c18782a12e9a4f5c09a80032ace20444b985fd05ba33f468881410202347438784db166220a693488291d05136e77c84db242520a693488290a8e3a1a68ed0f521da43bc8788d1d1dbd000e00188169a3b151c05540038f4617f47e682dd19fa000c6884b6381c23c92387c22122ad000e387800321e203248a7470fa1da03248a240039e8615740018c1b183a309ca0c8bfa88bf1a7c1ff81c32c6650dc96982c507fe094c497823101f61c3c18741c3817a0ffc1299543166e4a2405e81c308be2d8a68bc80f169931f65a38c7d167932060be92d498fb1d8c2e499f1129a4b3cc3b8b3a98bb0f847ff4b1382fa57720d3cc8118fa31745898785034d0a1607982849a233ad471b901d0012409267ecf9f1c4a3e940048e9899eb151c2cd4cf18bda11fa318c10b2b0a18c2676c05527251196c73846527e1339e27f88d1325d339629385df29a9337e5f48ce51026337a672c5e117c9337e5f3881117d22fccbe8921e99bb24d4b264c6b827a044463540a1a88e028266dc70d0d29335e36087e09933106ccd54c899912326212ac2551fc1136e79685471e55135626d84d50d29156e2ae855b228933565d78bad27822e9a665cbaf07e22b32661c6c12341295652a8bba97bf2f7c60c4be387e62b625b7ccad17c601045b74c9f911a2d5264dc743073529163ca8129115256aa520ca4514810b7664d82dc8b6b16d45be4c9ba3da0b7474d91f08d772fdc35d8c3c992b0fbc5a04c6d82525eba635cbd72c0e0d82634c5df275d319e7b48b7e98cb463c8c085491f21318664d8bae97bf2fdc5858bdf18112c3635a8b091886301c5dc82472eba2c3262dd19b175d2ef61f68e128833106457f4b918eb230525c3c3fb14352de62ec85dd19052dae2118afe96c705a48544b5f8836177c2db84b10e5e14aa5aac78329d91f9e2ef8b55124901063b1831707de1f9c020894d0d1e661a5abc42315ed2d5640e896526012d4e3c98ae10e952d4636e978096472e9c8a48bf295772aec5af4b1b9752) (q (ReplayFast.packedGroup 6 0x2a045508a712a9e009433b41c598f217b453d418981d217f42fa8809147628242e98c7f12be4acc4b0890512c6243c3be805900ae01dc03c85e91406009433b954f15162a5c2939961263d0096039807700b201544b9945d062201d4012802700f21b34a7e965112f658bcbf2966f03ce0f4cad9874d13121e743a986f51e7e28fc66c93d1300d03a602c805700a6015403b807914fe2a7c62385ed0bd2553c4c48aab151e19dc37a877d14de268ccaa80c708462aa4754897b086502b65158023015a174c074414780b2014c02a90211d6213d480d40e994764a8c4b088e5292e280a056cc791439008e01189fb00ea01cc03b880f00f22034740818900ea01cc03b8023101e01e44068e8113f602b40ce805300b2008c4fd807500e601dc4078079101a3a040a384f31e4102b60298055206202b427c84f31d5d02b602c805300aa406427b8eac8047008c05681c513f60164029805501d228246768fcd0b2618bc2e48a7714e2176c3ac877d2be631fa074c0ad13f603a451d41c593f62ac45398527038a016402a85db09663f34556939f18fd071654180e98bb612cc8fc92a2815b008c0748a93156227ec539805900ae014c02a85e7015a071454192a3025625844ed88e503ea253c2c987bf127a628455241f5950629cc03a805900a601e455685af0b2a5d0a0e2c05900aa07142978171155a16444f781f50f42276a074c05900aa27240748a7714d207142978a710b2205c43d089e906f2273a074c9fb139203a22f0c41b2f7d03a602c802700a6015403c8a7714d2299c95185e10c5e257c056909323d6206c3bb8463148603a425784c52ba61324536908d133d1ddea31897f02e21ddc4f449c993f6284451d805900a618bc2e689c900aa179c05689f5287e1d4c3a3894f00ea015c02a80790b5e1f0c1cf8a09025627124e4c05900aa3f340b8852f2bd6278c2c88a5106f21e844e4494f80b2014c317802700f2181cba185450a8e03a49c3846708c60614367990c8313016402991bb1e6213d48e341878f223c520a3c05900a646cc27c8f268047014c02c80551022204c40480230b26180c51d89fb0bce253c0568a251456280c0c8875d1145008e02c80550c0e1624011806114ca178c542402380b201542c48a090046051c4fd402380a601640118021004a009c52f8c472e861654537414780b2014c02a807700f218bcba180ad0aba46c428281472ca219dc8dd414780b246c40298f1f028e06240c38cfd1cf604042a381b4948f016402b86ef2e6d28d629787d50f2628d2317c62f1989275ecfa818c928b3b140cb81931d55228e3be95f32c9919aec9b83930ca612a4a6e96bf046a4aaa2a8c50509862f7c619451b81ea02fa27dd86928d5126609483250d090ea659f8b810752308a208c80f101a00046268c49169606e460b85eb30be2c245dc841117ea57ac6129995329a2282208cc0730be2c243708bb90f9e1ad428284af161a55fc20789452c02228a000c0010cd615446248d2509f631042f5851b0f9e54e45fa84112592582c256880d180e31341288c1703726234c2f832918762c340ee91e8882319ac0008b4b062e146c5fa85511892349427d8c410bd65ed43e790d1180e178c208880d189910462578505000a00bc3af87810822310cabf8b3108da11fc0c5808b0932233c09b8df1237e50ec8124551901e13ee0008d252a720fac27d926d081e10cc218824f13ae3124378883305fa55346038bbf05b22e4c0f8820f0bd2310c2a890d093af000493686dd09f610c4219840f0a363494a9c8c070bce2fd428289d721a2292c4b188d1031611b48468f4293af2d2c20787d50a5e17a45c98a473162077461d95a1189a33a483a85a523ae499cc1c8c171ee6114419c8f9a8a370004692953907d6644c28d84db09f523363758a4a8ff355b43d6466b9772000600092530cd60fbc3fc880f17691fe600092531a4a54e41f586fb0ff2146c66747f98cd60fbc3fc8ba88a37146c1288c408ff31414257800124a619ac1f78d252a720fac62085eb00661fe486885e3101a2edc63e841116c62eca3fcd2c90d2e1fe44eb89288ff3094433c8a5d05c261e45d8451b8ee2146a27fc6df095e141427f451b817a518c28d92d1295658aa000c66b07de1fe4667800113ae257a000c66b07de2ea43fc8ccf00022ed42f388cd031611b4bd18c7f21a233a45db48cd8cd60fbc3fc8ccf119a275e40d90eb175513262f386e9018e339a000cba90fde34942648af5086600044eb44c987d654e42648ba90fde34943ea875110660bf43788bbf2aea553414394bd172607c492e84310bd2640c868855117651326207889309924c5a3fcc66b07de54e43fc991317691fe6a9c866b07de518c25c8ba90dd21fbc69283eb0d664b2426d90d13186258c486858f15ea17e44eb458fa8c6163cc9e44fbaa722ee4648824f07d628cc6288f130992301c98b85e7189213ec86895eb259217a40b78bf50d3e2e4cbf685053342082c8c485a12f0a33a227dc4c9262e312460385e70dd2093c2aa936712c625844af88d1111a47ac27d8bf5031611b47a186f5211a0b7c3fc8b8c89f7301c5a5946332ee140c7a184fb0d1e4f12648c66b177249b418b8a331612301c2f389d70bd243443c38c5493af2e4c01589c689b710cc3ea84b90dae275cc9e44c98faa) (ReplayFast.packedGroup 6 0x53821a1c08128ba1d0408c896d17ce072c1ba964c8397258c4868a5d17f1020608c8343181a268c3be8bab140227f459e8081324a2fe2040c75b0d621df44b18961121e24344828b69280e187cd2082d132be4fb42968493039602024d1c34309bf5e1c607434382320d0c26f8baf062e268c5f589a52f0e30a24d2d88d17f9268e3be81190f96102cb298c2933623884358841912560b44170993c89bf2d041a1c1190a4e0d0c59a978716860e762ef88cb0b6d0d0e08c97870bbe6734c6e895f25660696c158bfe8233204c1a1811902e2304ca7381a50bce300a0d2c81308162044623834329ee2594427896111ca137c404811902e20fd45e1874112da1d5c3a1873b2f0e1b544d183a5073a049c9339497184217a4964818705961aac34f81ab034a03040d6818d016e26948c991810a963e424d2cdaf08a50e761cf839d24ba10cc12782bd052d268ea7b8961120a1df43d498050b2630842f485410596499c7b9838718c90fd66238f55171104664098811188e0d0c3be81191712266c6098c2d07ea11d4210899fb2de2fc208cc343102604644cdc5df185904661b488130816204462383430efa2f0c3ab978709be1b546098c2d168e149c08c8bf1017a000c0f58bb5160a0c5c4f641198a4e30dc623877d3366171c08c8a7d0b6e2f320f5c24f297e0a741188fa103d5262639d8743155d0e3618f81292df622a41c6836092ff0eec0f08a2692f31e84483494f96fe2eac3468c14927b337c5fb42cd81de0b32333c5311545078e33381e3241111d623a800292670f343d546a3892a46ca24cc6a10d3203bc351410b8216642a010c0210931096e010825a8007008400142558042095246ec02116a5081e0108206917300846c746658042199244fc021218d21b601088b885ff008417f483980423c6a17cc02105f11f6601097e084f7008413d44c1804213023bbc0211ed51c3e01088dc8cef008443640458042011203dc02100f5046e010811a8cc30084330444f8042113a32cc0211881194e01089f886fb00841be4651804220e22c7c021192511d601084748aaf008463b441f8042681a1e7c02118e90db601089be869f0084638425f8042097a192c02113bd07d60108c5e83cf00845ec41c580422f120c4c0211355061e0108b9282e700845b8414780422cda090c021024104b6010832481d300840b940b580422c82047c021079d01e60108a8c80ef0084975407580422b82039c021157901860108ab880b3008455b40578042494201ac02100690156010808e80a70d3cd0b404983263b0a011c6dd134900865018075009228cc02980570fde008c01085cd0b9227d45088519097205c49648a2513f601844f186dd0d66106cbdf924b113e258c4bc83eb121a163c26d89c71335012601185f900ae008c02c80550bfe16243028811102628245128073135e01245088373096627ea024c0570f0e28ac02c81710092278c2f28379062e315403b4073804601cc03c98950a4102b644092130b9246ba03bc9c5211a266a029c05300eb17e4011405380a601546ce86050045015e51d80230c0a17e4406880f18f2012603b80790cea014c02a83ae804f2bc44b14025847e25aa011c023015a28944098a32804702b40118025009202d42e992f912c224142fa807500ee28ac074812d07a6009c67589fa804f1f444d7805900ae00840138055345a28244e2897320de1d4c387412da5f2258448289631232015c02a8a63137247443af9a2d15062f844ed83a520de1e843a9812c81d3174c97c896312be4acc48680e914e6298ca028a830bd260ac54940e98df601cc02b805300ee137ca7e84d706222664349869931aa0b6478b40ad93f6008c012804901d2174c97c80ad12bd03a605a80e9142217a450440e9945611cc2e992f912c223946378a02816b204440a8a251466174c97c895f1036258c46880ad142217a44fd8a0908e6062c4fa817128c6278c4bc998f140502b69028a02809301244068a3a8093008c0128049147618e440485eb0bda2a9a024c025004601242fe85f5015a200c2f680770c7201e433a8a0900b2014c02a90991d9e377c75b855d1e4102b63ec88170093203c51d402593f6009450e802318f2174c02c805700aa012451d8a2b102220540c387911466289432a86530d661a7c32c87c1142e1d8405689c51a520e7c207831f064e349405a40ad93361e2420f92c51a82258c78b890d286e627c4fa404998f2174c0568a3b0f46012403b807900b2015cc508677211a31fc4b1890d01d21dcca2e8a25133625d44bc40e98f4631e440b40ad8ba601243d18c7900b2015c03b8079015a19dc3288693138a28ec2e98c7f12c22414d1695f109ae26ba056c5d3009231e43d18817138a25ec34689e280931e8c63c805900ae204c5238cb90dde28ec51989c5207a195c4c487cb0dd21fc43ac8a17141225844af90230c1624141b687a50aae24ca012c0230bea051c0128815143a1bbc4c48a09145616545014025804a20440568a1d004617d40a385fd00e6016402b8049004e015403b8079030e1e4418786550ca619643e084671eb240544fa85051f763f6c7f59013007e235a056c05900ae009c03c8a9f155229bc3c886550ca619642338a99202a39c45264025804602b40e280e90bfa17d402c805700ee01e451d88170312)))) (q (q (ReplayFast.packedGroup 6 0x73430d90ab2bb244722eac81708c22d3462586b10046186c8be92c72ff62b62230c5d50cd61184c9a84b488c3175433584610b0d19ae0208bba8bab01045dd8587000630245a68c1918a21ae45f18a5a80832d3418b804115b20fb41218b67330e2422020c02307aa30642ea86b1169a31442e480408bab306466686b90b922dba25dc83f0e7a09643788425097605a4cd080348b731764b13458798322fdc6d18909259e607a2a8d8b104124d4416c426584ca204c6094265804609944bd8c0e89bf0e64a08839a84cb09944048c1889b3323c56444618eda100cab342658d6230344088c150efa1d6c13282d11256240c30f8461167a0734564446187fa0c8467d4265982a1df435889fd14022b2417682e705de09942308b3d07fa0c84be18935338d11863ad877d0dba07345b389b3232235c44848153092a474cce4926088a31d743af875b16b910e6cdd841b1e5d102e2c5875320dd0dc6297816f00410d06406880909860dc4c2f85eb0bda2edc1a08bb886e3203c4068809175606e45da90eb12aa0a940f9434380b62eaa1a0cba919aa2eb42ea8bae857b0714a0b990d08c202e402a429d8b92567a102c2051efd08ae20d8bb683d72d945dd8c09188a2d3460c8c4f184e29043e783170b2a1494306878b11c5072e39d974a836f0944c1e40238daa135c0114119a2a243cc1b8902a81830e145134023901204640f58023000605a40b886fb08161b540e5829d016e1fb45e197872eb21cec3a087430eae103c0bd817f019e587415e80c12f420b84a7c822b25da0e7c09b86f90d3a11040db85510b0e174c6859300836f1bec33685930bea0d040db88a316910d0637d866d20823b540cb90cc8183102c36a87ed2f0e046437d82bd0cda008c0b8800303960a7405b8bc308d60d0c06080332d7202342908341019e05ec14280110436597492e8edb02fe5d64207875703d610e42c988a31692154c6f48f49267d10e60119759081e07ac08c86d508161fb4001829d02f61bec05b8bc302e2072c15e80c100665ae404685210c0e174c980895f2566258c487978708d605fc2a881c90cda1d5c30f843909bd0d0e36a86f908821a7215ed7870046000c08c86fb02d2094c0e5829d016e02cc20586d50fda5d645e1873b0e86587415e92ab24ba0724067817102fe05ec20787570e8207ac1a184d9073e0b1422885510b72161c2e9930112c6243c486861f17da627c5ff445182321bec22845b9a10e160430344d988d6072420786fb074a5a0c119838724e65e7429086070ba64c044b1890f09b216e436e89a712fa35c465445b98dfa269c30f8ca918f6171c6604343af0e008c00181190df605a412981cb053a02dc059840b0daa1fb4bac8bc30e761d0cb0e82bd255611ac0b8817f02f6103c0f583432d0608cc939979d0a42181c2e9930112be4acc15c8d5d18190d0ebc380230006046437d816904a6072c14e80b70166102c36a87ed2eb22f0c39d87432c3a0af4955925d02e205ec207874103d60e7c162834308a3590433543438df615441a18607210e161a1a1c6dd0ba64c044b1895f121a4acc37f82b924210b1609b85f12db2217215ed4f91b5e49f411592ed2c6a0e7c5ee8136853b072c011825302d2046437d840b0daa1f4491a829d2af253e4118812500aa03dc0c642b9a96e16e42588be68397008c001817108161b543e8978717865d641a184510bfa17d40e59235031a0ae4933844112e5072e36a802308162044bc39759081e2f0c39d9935023207ac00181710fa2072c17082b9058a0af42208655174a35042a8c6b50d622fb20e5c0232eb255340b8817f081e07ac08c88112f0e0d0c22885d32602257c95985f50bf2000c37d92ab24ba11ac916866d08722f9c0e584de887325f49088f8308711146011975908162f0cc9a8811000605a40b881190df61b543e897eb08821a745e082b905a619b491a938f016e421c30396c7075d0d0e0119759081e64d440881192f0e07ac001816902e21bec66f813d05ba17c49808963121a0d0c0bd954d08a24aac92e922d099319b41d7445187960b8433c8f4530610d0e01181710be2000c0f58cdf08162044bc382530daa0a7423581190dba5d642079935173e4a3c4b1890d0d6a102c0b887d1246a0b84382850305ba314a0f5c1eb102212d20f5c023326a000c0b8811917ee154460440c18df22a8c34e4023af0e008c40481eb004620240608c19023230cc61e945d18121d04c46896d17ed0306404802318320304404802303d7102c36a87ed189d0306404802302320304bc39815187903063d185b11012008c08c86fb08161b545dd978717ee30f405e860b0d6230240f5873722f902062f08bfc8047102c36a87ed00462edc0118b49062e020408c86dd083630bc60a85df19ca3ce2040c02328ba1d043b6877312da30e45db8c15180a17844b1890f1b462fca011c343010251743b9874112da2fb4a2e8773068604645ff86b50a0a008c2e999cd12c62434d20402382320204a2e877306862ffc28286b50e821df43d181870b8a0944256869f176265ac1bc85e709922e1401188d316020b8406097e886870204a2e87570e821df408c86dd08161ac41a189a31b461144c0d8903121e2614170892b128e174cc7985c502f6422a4d1d45d0e8204644b6840b0daa337c96486ab2146) (q (ReplayFast.packedGroup 6 0xaa40658d00808701dc0218d5702ae0382021c03d061a01dc0218d9f01da019c6df40ed82b60382021c2370085019e03b80ed1a42155403381391b92023c0978106827301ac089ccf51b85041e03b803d19a2123c6dc8dd7087619146e39589032e09dc41d8d0080cf164c03b80ed1a42155466888f111d2219445f8dc9011e1c7c033806f091e04cc6dc8d6f08761914b6e96e309a9019e69081ad00ee183c306810708ee019c06e8db90266338c21d8e751add03b60aa80e1811e372203bc07701c203b42aa8d571b7636fc24a80e5007a2f5c083cdbf1aae01ac6908dc311da33d2076c03d0619038603b8d57007a33440ad84a11b9234fc68080e102721ab42d740e18ae2065c6e3407781ee055c03b80550472372203bc4a31b9101b6b5e8db8807b00f46bf811302b20e1c6d880e11b6a01b410d821f1b92364403b80f701da074c6ab406d820e348401d80e11b6a044c01e8d7f009e01b46df836900d6184430681fd10ce21bc0a68233040236440218dbb092a562c4158ce301b655346804043893e03ec02142018226053411983690c22183401e8d7f03fa219c0838d21007603846da83871b62013c0368dbf00d655cc6dd849f169e010c6ab80ef03a70654680414d86d21844306803d1afe07f4434885f01c236d4089815900da36fc3058d6f1cda098c0a684951b763724047823b1b220d5c1368ce2829b0da4308860d007a35fc0fe8113020e21bc690803b01c236d40ac804f00d620ac06981418cee3722083c113007a35fc1b486110c1a182c08392672b0a0ccc6b7821d2ab10386089803d1afe0504690810701c20874ac28d6e828301b46df849302260e1c6d8803d1afe0da4308860d012a22ec43781fd0402087c15082ad1b2249fc6804113807a35fc0368dbf06d218443068d9f044207f443488b5022634840a08db5092602520a0cd9f007a35fc11083690c2218340fe886910be044c69081331ade412c6e484a30c563cdc019846682671844305833b03a5044e6cf83690c22183401e8d7f044207f46e4886710a605540708db5022605e46ab411380d607fc0d78d9101a608e403b40e186d21844306803d1afe07f443488b500da36fc307860b0187124c22b85451b8500f601e8dc8812b183c305854908ad00f61c58d9f072e0e441b48cd10c22182c06182b7072e0e44668874101c209e404a8d91018608bc1c58d9f00da36fc1b4806b00a2123c0898dbb01ce05046da843f2aba289c6b79267007a348419d9992822701b46df848f00a201ac2538b4f1aae038c0a08db530b610fcaae84c309ba35bc9d88ce281c302546c880c3045e0e2c6cf806d1b7e0da4035860f0c1a15542be8db900a2123c23b88c3117e226c91b833324ce348401d8a192ae6355c6dd84a7169d025608981330262023c6dd82250afa14c46dc814d01b60384680809519c5089608980c30716367c1cb839106d23344308860b12f20894342411381860e2c6cf839707220da466886110c16044c15bc685120e08964c892671ade348419d81d310be22541d94113872e0e446688741022608940a682799b7212744c94225872e33441128dbb01ca21846ab4225845e129c5a78d5701ba035c6718d01057e5a720a6c06d1b7e123c02880c30716367c0358cd10c22182c0a08db5108e289c6b79267007a3484412833b211105060368dbf091e01441b4806b0c1e1834305803f2d7601c444c88c5117a11dc22b85950a920ed406a8d20818708bc1c58d9f072e0e4c1c88cd100ce050411282270e82044c6b78d910376211c1608db506da030c13c8db923ce307c0f481550c4a0534043866306160adc389869506fa4e8a1b6c06d1b7e01ac30785550262023c6dd976d1b8509e613c836d19750536307860b011e34fc02a8dbb1a0203cc27a8ce3098e356a036ccd102b601b40a684791afe0e2c6cf904b028208941138741022615ac6e48d6f1b2212a4693925d2c6e06ec42385af05f618946cb92ba88f305346688221043a11e46cf8d6f1b921e842b5857507061ef4254863688f308846cf97151b910536b6c83690c2218340a68d7f03fa21c4462860f0aaa15c42ba8dc71b725cb423c8dbb09f211667eb8d00829b05343018d56829b0e4c6d896d90ae206646e341438a96370a0a0ccd1044208946bf8dc91ade0e441cb89e48237087c6c8811b1b9101b6668851280d71844306806b00da355c0a4814f028634846cf8d3702820da41c592671afe555c0a6414180da355c0a18d37029234840a78d9f02a236fc09f8cd108b101b6036857702810536308860b0e7901b60368dbf029a1d0a39ec33306aa1cf2036c06d028334dc0a0874382f234820c2c18519c51cf60e98d6e80db043c1b4806d00d604fc66886110c1e1834b0b956324ae15542b58db9120e11dc461886f03fa35fc1c58d9f24ce052c6904737a2c23fd40ce8efc8e0b376c7a546f9857e49fa2b6d137033a3bba17cc6dd0dbe302205dc2f9049e1b5c10982970176078402a42f785ee15b40ff46d58e96241c21844d38efe1ad426997f7313d0ee635a83b921d51a763c992068cf31694303466b8a8e55ba30dc41b1779175620b84b30bba1cdc39987270e5a1cd447f45878d6224d2230c41b001d073617e824f334501060e680410b0e000c5dd41cd8baa20445a68ad908c2306418492c71b5a) (ReplayFast.packedGroup 6 0x446c01e915283f7074414a87d706a256140c640e98c6a063202fc7d703a257ec14a8235094e094ccce86710f22084c08c81fb0f6a1d143e080e300be076c50d80e9024605b402a88dd01de0b140fec11f1b39017e3eb81d12bf60a5411a84a704a666743388791042604640fd87b503fa1d4c1f487c1234e49748898da100be0a2421a839f0b0a0806b7d818c83ff3ea419c915283fb08d43eb874b0ff107ee25382350eed07de61781f5926a30a20eacc4b18ae266a0bac193205d03a60ba97b501d107461298119333a038c40b41198232469c3fe81d08233094ccce880d2bf60a548d3993125aa5724122811902f203b49ef84c882332034c98818d0362046428583d082334b54129829501c6084cc98880d031a5414302860301da05b40b895c9143607d4046823503aa62045758485153a16d40fb81fd023203248a38ff30aba2fea0faca1b25aa094c14a95fb234e038c109999d326220340c695050c0a06c430180ed02e25724889803303ea04cc24381fb03ef2fa45f285b516723d340fb8bee83f719b454e81fb03fb46bc7a285cb0c5d07ee659915683eb572497882cb261a074c629853f023e32cc4c18af283a72f9c7d58f7281db15dc07641d1b2da51520e1c15d30f906162b68fe482c7121ccc4415f8e7e10d20abc1430302152c382414da2ba151c7be4143a00a3c140c79070828305c4548413b9e16402201dc03b242e571a09cc38d18d504ce32a97130c9d04be5c1812b18350476094873f2095046e873911105523c3a089c535088d04463e7878e820f1e8420541018faa0dc207cc7cf111d03de36782bc81e310dc61040eb90121042057c127015d03961a5917081c71f5c91a40e1891e1a8a06fc6a9093103761288204818711445b040b183ea000a04ac32b005e043c87b409392060cd2048c0f31b5d023e9ba837480ef0cdc68640718e76326a037ce731c1e0674718406d833e0684753406b826a04ec29981111079019e2ed8c60809f087cb53404d81ba5bd201fd6fb007e2f5a021c151023a166a01fc97924cd00f6028848f11ad00a611a862b0c81005e00b80291a6e18142fc8d570326371a01dc7910f3a16ba00bcdc3007e00ec6ab80291a6e06446d88d031b22005c6df803d1b6a064c6e385670086338c6dd806b099601346908109300607fc09480171b7e057c6688855265e037c6b78dc9069a26742b787b2809b00ec4dd4043aa9a00fe0148d37007602446ab403b802e36fc2fb80291a6e371c0ce97511a01005e0148d370086355c00b81010e85005e0218d57007636ec24a80291a6e0134308860f007e05e469080671a0204e447480170126013a033c0432ea2355a01dc03b00720614690404f82f6338a021cdbb092a010c690803b00d6013c479803f0225010e6dd8dc302fe338c021803f807a36d4014803f1a6d010e0148d37032236c40c78d011a0636440c980e5092a0134035872d0d061a2c39380390996013c68388d9118a23cc2878043247e14043d38905119d010e307860d0aba11da01fc5550aba01b201ec03f1b7e182c307803d018500fe01e860f0c1600fc69080430286115a021c06f1b7612940338d5702c603e402a821b007e348424580431b9236e443488b918e6217c6cf81331add019e03780671b7501be01f8d21007a183c30581431fa100fe6e4815f007e01bc0388dbb011e364403b8d9f012a18046ab4095805234dc026806b116101de0388dbb0c1e182c01e806f08aa057c33080f51b86133467140718c16183c01e806f08aa13146e1406f82be1844305806f0922122c6dd8db9011e36440338d57008603e44348c7310be35bc0e8826d0309019e0148d37031e116201ec03f005234dc45d88b310de00f46ab8067091201bc24984911b7e36ec6e480771a4201c40778091831e340203bc0291a6e0134308860f0202005c0c7809110863402038c0291a6e1844306815f089e349c6cf8bdb1afd019e01e8d57117a00fc027c0291a6e0134035818f032234046d88d031b22038c0388227043e088c6cf8d7f1b9235bc0dd8385059e505201ec03d009e36fc2a48742809f22ec4378043116e20c445e88b3007e00a469b804d00d6184430786011b76013c06980f701d603c40388d911a02338c08d822704465b6c0498d7f1b3e35bc13180170ab60404690404f8c0236ec0b188bb10de010c45988bf007e00a469b804f1b725bf42fb8dc6809f22f40148d37009a01ac24d8bcb043601c406d80e71a02364469f8dc8808700a469b860d092612442458dbf1b7637246dc816301f2070c45c8c731afe367c7458d6e807b22f442280291a6e05e4ab78d20805300f401496c71b7d00a601e8bd71a4200a46da806b0926152404a88b511d6166c2aa830c805300f45eb8d210076010c6c880291b76039c035857727e65b1c1868d571b3e36fc2aa8227092a04e447888ef10ca254497481331b72013c6b78dc91afe06ecb904029805236fc01e96c68053127c0218d9100d6019c6ab802900ee03840ac8d9f020e04bc0588db8825f038c028848f1a0d041e033803d01db2f5c0c640e1807a4c6203bc03b00723484671815501ea0152014c089010a010c6c8803d005204d2033c49f0086364401e8157169e03e4a36802997ae00a40a08d9e80533484014860d0c16372411a81c31ade35fc19d81fb0542))) (q (ReplayFast.packedGroup 6 0x203c04c988318250b163cd87d32d7a506c33d86230c4e1f143348745087e00d2056c0a3101a001c04a85ed172e203c05692ef0ffe4a2c2f582bf901e20244888e6f09b202642e493a8815b203405183cb064e001ca744095901a028c1e597e307fe028c40683cb2fc60fac003985f0f3655fc04a968502e24f1c406880f25de0f2cc2f8809015a0afc160ce0b058206840cc8ebc85833ba40ca9050857f39bc79d93a90eb21eac4a9894d120a4b3cc5b895931d61362056c80d101e4bbc1e591cd0db255fcc2f8809015a39bc9d480df8f9a2c1461f8c0315a62d1c30684b3047e1b0447e91ee815b20341e5880f30be2444705898f185a2c1460185dd0375028e00380a301be0c8440680ad04d22a54c119501019d09a6c2f93de815b028c06f8321000e203c404880d015a2a5408793f104230fecbf140ada88a60c41088171288a0c2448893a91b3a39bc2e480ac8423096437b82db30be586a051c0df000e028ca57418fa08e063c2f940a38ff61d2c09487d30e8a17ac2f685f90ba6001ca22880f1012203412c80a307c60974a238309006a14f421f96fb1da6084206fc321000e5114094880f101220343e999410612037cabf86f30f2e0eac91382690ba617e42f685eb0e8a4f7ca5780a307c6155c1648a2129de084648893a91e9e334c73793c101e1037e4078007328220344e080df0bf21fec2f693df0e960a7c18694af02521f4c3a2874b288a0c2434c80a307c6097401a82bf087e05fc1aa8ed30422318c669891081bf5114a5786990d420f8c12e9625100a1e6418682bf06aa60c406f916b019d0afe0b48321170e0634c11858d04660a44a51870f03d1074e041931880d30c8433e40078852109c401880f101220340b8816d07c20f940b480070c0a05e4301817b036206cca8285770cfa01a4058cf89235e22043598f4500be293c9094069901a0f2c40480b1098613b403485891e66125a034d6bd019201a45fd85d917f902c61e5811f014f3bdc8a9819d1fdd001e05387d3101e200c400842702da0f9c1f08007016210a49ef80ad8612192c26c8c12814f1f4c4018801084e05b41f383e1000e02c40b884291012203405380ad2d3a4eec4eb8606816303b4b6383a10c0d02b61e58d9d015a60c2053c80f0852001c184816907ca0f840b88427100620244f593df1b3a192c9d485c91cdd001e0b483e507c205c421484271002200c40480b1014e27ac0fe969d24fe001a053c7fd1006103c404880d014e5b1cc01818d2d3a0afa053c809101a181c9dd82bf0a0620341e58809024e0c340768bd72632029c04595db03a60f2c08f82c1182e22047b942c1879a4f0c4aa8953119222342688c2f17062d545a042bf87963674c1891af1102172c7d5410982520d14342409b8212026a15ec71107190ade772896325f10ab60c183e8854f50dc05e8f74852b2c2cbdf8af885130d7c11d8c6c850f02340428cef00aa113c68a422994f230920aec5f90c0a1c5438d815d0452286cb7d83af04a34e2407787f3019d08a628f851d04721464409860527e63f5c0b881fc83d307a4636421187ce05e404c415d901e0572060c7d712f20c8492c80c1038e05b403a415d8fae084448a87150e421c2c190925902ba04a4166851902e608a416c843512f21f8c33342118252097c12c843502ba05cc190821102f20944514421182ba04a412f93190421094611983608423096406f86ab10261464964853a8377434c76f82a71dd10576041808b0bfe0c8409487d70e161c8438d871504a2057411c8365042249643e28435019a0b640dd921700ea529a108c1590112094c12e82590422528ca4686430bf2162213cc3c704a3048c50d4229845a08a41af423987760ef402a42378242303a11ac1c509d908be0c3802b04ae6684104869f25920a7c2e2422596621962110c959149d084e4a98961286108063908d7483ff13dc2798f0683f717742ef8c0883a306840cf8eb2835b1a4c81941a7a326067478641198846312a074d0bd216a0cf489340e39eda3d8c1548e9680bf3d142ee91ae805b07fc8ba400782e2094cafd80e3042604640e8802d000e169416e40078fae1f0c2ff87b70f5e180c2d285ad11526484003811f2136454c88d91c32356053c316402d83a207ec3eb95fb052a0d640748253005a235429187c10a161ddc0b6817102d20fa40b081ad081e046414d86af0392667410980e3058e08042558443006a14e40ed847b07925d3402f8be7181a2e64629405f834e081402f90390b9a2134a1e92c1197d08162ef8bea834f265462981a72f022faa100cc3d18661aec6588bf70ec227c2074d5fb052a03a40fdc02d03a208040fd860684030a54b19944528aa444c11a98e683f707ec0bc8a1a83f757ec14a825304266674235840f005a04640e480e302e2017c08f8e632bbe314c61e85df1851017e6288c491862305c3f38bf4805b181402f81d103f656b401687930e96162c933818c805b074402f82952bf607ecad6802d24ba1d2cc778791242d00b60e8805f03f60a54afd802d04023f7a016c1d10f46469c02f980f0aa6094c0fd98e7211656b4cce85c501c6084c08c83e9081e140c14d86af086a0a1c01682050442089425885cb18a230941b98c48844b2fdc5ce8bf0844330b45ce8c32843b17342e58c0c840b0b748dc909b2392) (q (ReplayFast.packedGroup 6 0x3e45db401f901a20244078007015a17b4c2f801f0a9a2c146098417015e30b4c41943d138647545f88b4715a61b1c299811a815f57ac3888bf107b22d1a00fc0ad0bda617c0578b09003e30c438880ea803f105c1238c17180e175443b86fd003d02be0578763172102be05680af01bd046e202897f012f44f404b40df8bda617c05886b301be03fe60685d517f1037e2f6985f01621acc06f8c2f01f3175460240df882e158449180c9159a2d04202897f0d8e28842998531012e2facc2b8ba11851032649187cf0b92149c517888933e224a44a9894d06d6256454340b1960e2bfc57d87590b92144457c40af8d6617b4c2f960b25921c44000840f095a281c4999421129a1cd418b80f915dd02b62f6985f17722ed45db8af50dc22eac05680af175e57ac3888001174e173458d87e4815f1d642f6985f15ea1b842e49540815b2ee43ac85ed30be2bd437086b313c2277417582e9015e2ecc0568baf0b9267c465b8a3712aa16642cb82a3121a3b944b598090dfd02b6af580ad175102be5dc86b30c722ea41108baf2bd602b61dc8ba6812f1b5c05e81c5036e1f6202fc20d026501468e88bb2809b0aac6f1400b988630ac6008c110d66284c5274007809a0c9c00394e902e2002c1d2857f1cfa049c407880d1012014431c957f041e17e42fe85ed061224dcb7d8011170e58dc02f80b115de2d1c59d8b4116961acc06382211d7a0414747405fa75239bc7a780f10f921e04a27805f18062b4c5828a1f144612cc06380ff23de1b0411f86ed08de255449088d719f1017e7a786390d66017c563822109b1017e8f78953329a1362028c80f009a002c1d28e7d00a217b4193800729d21ffc0568937061215fcb7d8b872c6e17f404b80af00be02c61d28f51100e0654768833b1d1d02be407804d064e001ca74830900160e942bf8b872c6e20344048c4716923134359828b079a02bc1f58f60815b19bc05640af988e34643804097809a002c1d28e7d00a217b43ff82e1012e02b69cc847d29dd025e00583a5009a39f402885ed2df62e1c2fe85f5064e001ca748171101e20344048937275239bc7a780f1015a13642e485951e5101460268327000e53a40b8800b074a15fc73e880f10120da4c2f97e313820144184817d07f606040c182c1275239bc04b8d0f015a13642e480a39c32384204bc309275239bc4058abb156a172472040958bc62d6a02fcb451a362d1a026c00b101e2024406804d02e202c2026c171000e0134a8093de809b001ca80880f000e5114184804d00be0afc164405f8016001c407880d26320c340448083278e63342f6960b0f320c3cabf8805042e1a84a57805f15e606ec08d404d8016203c404880d02e201a4058400b8016013404a880d00d30fec0bc8068812b013400585fd0421013600585fd009a05f4bf1404d801615dc005880d0796001c2fe86030c0a203c0268c812a0901360bc957f02e205b40bd817d2c664b5410c8095012e190c2768f73181a2f9c629804d16f1025e2c480af0192321c2a78b94812b02542c480af01922c5a04ac46d0c8613b47b98b15164e2c9459484d317cd01363cc8aea80170254005804d012e60c45eb81812fc5025e026800b012a203cc18810f0146013400580953062025cc66985f0619028e12983ff305e5de409a882f10b9025e0b68007009a05c44068809101e002c04a9831021e55fc0518309058239bc9d48f4f015a025c1f597e3031a20bc3038fc71ee6136204bc759015a1eac4a98905316e2c0cc258c00809b1ffc2fc85f500160254003880f101a17b402690611d7e417482b905f01b6066c24a8fb129de0c34b7d808b0112020c09f857f1e8e025c2a38e3d099606d400496eb20b6037c82c404d8bda063c86a94ef061a5bec0458089010604fc2bf8097009a065477b8e0d1d223bd477984cb0a8e25ba026ceef226a44c48998f71092a151c73084cb00120134897912d01bf10ec6784097861a0c9cb7d818329d20ab4b19999715b60b14769400b80164f7a028c2690e61002ec66800b30be0c34407800704b21bdc005957f25aa0faca5a877b30be633404a80a31012014404b86070a0658240578ca3194a329c5ad86db1d7102be05791431fe215647f44097b19a203c0028c1280a355fc4078809101a01440c080970b2600146238b89187e31244488b4719561ea430687c90a4a26da04bc6071ee603bc24f80550302556a028c7d3010a0224907987d0c0e3dcc26a8886806f12a4253860680170274c6680950146001c407880d0fa617d43fd93c7010a020ca77800b30fa3dccb5e82db23c624043138e4f0c461d143dd843d0069002e04a85f5319a4f1c04194ef2076021404385f92a9a4f246f08259000e1bdc04e97ed0ff6028c407880d006e33c421d841d08960b3483092551c7a002c82c4037a07639f46f08037042a19ec18580df1c3e025c7f68fef1c5a3fa424a803900a24cfc02682231fce55a47e24097832244d47309133225e00e426580970aba2fa411184ed2ad242ba185cde120c23ec482d905d1c7a417c2ae80390996025c5f48d671e6e13b201bd6331c9e060433a82cd1f623d1c92a9085006d0b6e83282cda27206447f940df9faa064487d409581462034b4293c7012902b6407854d185a2c1460186ed01bd025600380950bd617b45cb80ad0593) (ReplayFast.packedGroup 6 0x3d5c0118b7321f2326425a40ff896a2edc5c58c470dba679407f40fd800a204425a881301fa2edc5c58c47082a212c4af91eb07be03fe0118ad481fb0014408894f000a03f44098f57102212d46b6964d32d266d4591989506b903f65d8868d170903e6002881681d7066c0c88ee72ea2413a009c7110025037e3b593fc8193106c34440278846009c46640b38e22002a058c231183d02b63a98329022a0d3a052d15b1495015e0f88e92803f448c27a91208017007c30285ff25924e242f497b500ae002c390852f021e0d3c00281710862080c40a84b519b209dc5eb894f18ca179c8d1401f803e41d440a800a803f17a400f80a18aee5b1c303401f803e01be00281710861007e00f803b02e235b201dc0050969007e00f85e925925ed4052975102f200ec037817d0bd21aac34b827b0e6e0284a8a854107d20002050c5a30eed01be2f481792ea24b2434b8171030e05f47c987370002180c2a0403ba8e60f2c119817d0981007e00985e90c0e169c00f971d06ee08ec964960b21660fd200fc5e90c0e169c2d195eb0faa4b24bda960b0d2e1aac34f80a52456007c40b817102d6061c25a806f0302600c080803b2fda02840a08d9d10522dd40a185e7098a2982037c16b2456029434f86ab0d2e5ed43ea806f025204b41b1841f1f264c1c57696732fda02841d7406f800201bc05685ab129a474c6b697bf1e8a44d2056cd6d012e3d1490985e7076e152c8c040979fca415c0c9913680df2204226891f0bce44da00fc813002605c47ca40138bd257ac37d801f20ea05c4964818702de1a5c355869f012e02b430385a30b4e48ac002920d0046135c218987d00264f245ea83090fd25fb41059007075d004e00f90750bd24b2434b95eb012e02b430385a7000a483426b987d00461bec009965115b6275c480954d075d004e00f85e9012e02b430385a725921a5caf5907502e2061c2d18005241a135cc3e83cb1e6a10c4915869f0faa15543f48183002656540508a9101fa015410d806e80275ed437d90070902004c05880b3164501be6ce806f028620a40ab891c8167314c0ba8193203e25c471c8859204d02c637d866d1c8902b600f92c90d2e1bec0be860320ea17bc2a08816812f007c37d85e92bd6025c0d98601210e162204bc5e9003e5ed42ff805680d700145fb40578bd214bcd088589196a181a00fc6fb001717a4af585772d8e217498c40078f4214a2002c00500162dfc0038bab0636202440681b9101e3e54359801f0eb2104c02b8b3d07de508202bc00b000e0014404880d03722eac5bf801f0eb2203c7ca895b15921014057865900ae2834035809703721d6462d811f0a222fe2035c00b000e0014404880d03722eac5bf801f0eb2256c564840500ae28343e48783015e196462d80ad05661e642f6812901120784035835f0ea6162c2ff860311be60340fe4057901a0014003880903721f2400f875900162dfc3c18bab12b62b2420280af0cb2316c05682b30f321f4c02b82330a161c64059817680af20340029823191a1e642f6800700aa1ddc02b934f294a5f9a057c3232f56076c1af822d18d902b618d84130a5a480c2dc852d281d007e005880d1829002e0028007101a07cc4068005000e20240dc880f1f2a1acc0058a4f18b617ac3b1801f17162edc4ad841315aa0ee4591994b0ee20acc186842d2595007e4068005000e20240dc880f1f2a002c00f83b91645007e3598a4f18b617acca58917056650140d182252afd002e0038005101220340dc81f30bc617741598c5b0f32582c96495eb0a5e103c2168b230ca60d041ec835c800b2024002854d101a313400f8c25001630c460b85eb184a5ed460394050266310a005cc173246301a002c01f000e202440680af0d660014215985f0ba617ac02f800b182a2fe460687590dbe12ccb1388fb103a2464486895723a21eac60882731ff5002e359805f0ec602b45d78c2f17fa501400589d5329a0c7c4a98c950f5502b63b185c933e22e8c4a6405f80be302a002c0af003e001c4068005175a308c57e8c0b1246105c3ac8b3f0d8e032460d8bfb0ac22b2c2c784fb17d2133c60e405f97f6293c60d4005815e001c4078809101a03e400280b10d6602b402f80eb01be2ff2075c6b300be02b4370879b018e293ca028baf0016091c49184170de665345a08879119e4a84a4382b509fe2b3417081f117d60484122870680bf03fc5d5400581f202bc00f879b000e20342f597b5036a00145d58bf9082e031c32c802b01a23c3c40080eb00be121a075c93124523c7a002c1b50bd600140758c05018e196401580d1328a3cb42a385cd1d322fccb7d891723e503ae2f580050b2a47242e68659005600bc068994517522f944918417287e03ac59d41338bd61e6c09941b58bd65ed43cd8afb15f22c1ca028b0302671bcc099820d030d03e62f18bf90bb2178c5fe85e315f2178c0578007101a2ea46028923082e2cec363853701d703ac2b08ac681d7046c27d8be5230e2ffa057c01f101e308405785e3180502be40780af160a304c4068c47003e308406f8c2d0cb200bc01585eb0b2a03ac2e68bf1122e300c0688931018e4b8461f40eb803e20348e4860324365c140658d9c81bf1764902894124d502be406880f188e007c6108c1330be174c2f58c03185a12cc8ec40ad985e))))) (q (q (q (ReplayFast.packedGroup 6 0x460098093000a2044011817100222eac01bcc19182a2cf456483753355004600881710046004c0498005102200fc01b8c9716722fdc5f98ac5174e428ccd54037807e00440b880230026024c0338813000a204449e86d333d2245c52082f907d6060cc8685ff1fae00dc07f896111ca014407e8acb175a10e459f40fd8b2a525c093902880a32d246118bb704561ce201fc01102e2008c009809300ce204c00288110ba617e42fa85e9127a1b4c25c84e32d7a00dc07f896312c22464482803f1692308c56a8bb7045622b4602403f807e106c4498bad17524234028403fa4d62cfc56599ab175900de62781eb184e42342ca8309118210cc963910c802305c401180130126204c00288110d6a03f400885e905f200dc37f892b124e24148e980ff007e306207fd301339a08aa01fcc4f24d6309a01bcb1b0a0a302459d8439158d004626197b5002261ec23484632ca2127c0be86068023061c01580fd004600442618605036602fc629401180ce204c0c383292f6a03f42618013102200443b996512796647c0038183006e401c5768c5308fe14843cf824d0bfe1824b42839e8023204c0c3802b01fa130c011801300ce0da4408803f18a605fc0c19845052254dc008808512025a140f7909f1cf2455c8bc8fad06720d4a01fc813030e00bc01580fd0986008c009809300ce20442ff851b007e03fc1268fd703de331c09294ef205262c432584e11b3a151c26c403f830e0ca43e887a10a5e001c2c587e9007e063207ec4c30046004c04980671026001440887d10ba6061c015832902021e84964852f000e1aac34f87730fd20b2c0a080fd1e66181c01f851b031903f60c38329005e130c0b880230fa2275cc0182912a6e02142a8827f118203f40e3414180ce04043d085d30986204c0c38329000e1dcc16592c90d3e1aac0b880230026024c00288110c0a05ecba8855106122304219917d0a7e184c34382e7201e45ea080c005148103fe0468085241e51da07ec02303e22bb4c8f917d23fe2b5456c8acf32d22b22061ccf31821004ec4a80050186004c6138811189e30642ca8781012601acc65951c8027030c00281290126004c60c8c3308125944ab38c3d302a01aa061c0c30202102404980ff0266008c094806710221f44b289567133203f2099c77d2522667c20d8ba881fb1df418f8935176230745f689790026148c60780fd03ed040606180ff0252024c4088bb7184608ac0098c15185e229c3f383eb2ace2fca07fc0930dba008c094806710220ff4bab8d510a0e262cab3840f0d5e2c0407f8c2315aa2fcc61c8013047e182c60a89d9185d03fe18f877d2c9a258c49a890d12ea2b3a061c0930dba019c18f802310221e1c2f287f112c621ec06183fd2eae3544283898b081e1abc58080ff126a2b3ca758bfe81ff1e1c36e85e50fe2258c43d8ad529d63012061c0c30aaa04a400284092ace24f2061c78701261b742f287f112c220440618bb7329a2eaa061c0930d6a019c18f881101861e1c04986dd0bca1fc44b1896100462044ca68ad5048653f461c860b13963012061c7870dba17943f88c15081253f449a8c0e8127019c409800510221f446238c4b0efa024c5da80c3063e135c20494fd312a1abc61b8bf1083603fc61085e5126a53da07fc9790e22148c6098c2d01fb171c2db40c390262d1c409802315a6024c5da80051896106ccdd930512ce5efc6014093902600146258811188e1df403383690046100c0b8897b15a629f46168c37149208fc30586bd12c626f460140679026001440884b500ce030c04980fd188e308407f812907fa5d5cab3840f17e230840b88c2d191212c48fc94f681ff0f545a381d5084253640958c9f12c103f6033897b102203f4002903d0202258407f890518721dd422887a68203001440884b5012640f4210929081ff03f404980c300ce001440884b5207a05c44b0890511ca258c486890f12be1ac43e580ff0eb6501cbc7861f05a269049f68b41167e088c07383ad05ba14b41fb8a59025626842b240ff9692308c617852d0ed103f606180671022001481e84b50252008c1fe97570642141cab38999081e4a4407e893517e6308c30a8171185d03f660e8bed0c2a2dda049c0671022001481e84b510262e245c580ff000a204425a881317121b740618b811716019c3e5903d166603f45c2817117062274296809312c1030e03380c3020225ec5c241018186001440884b5207a019c4098b89171603fc599800b170604042ef99cc820366d413240ff80460ff4bab83210a0e26642078cdd1709030e005806707aa2044002903d096a204c061812907fa5d5cab3840f01fe040413240ff80ce030c6a886af2eae103c09483fd2ace0c8407e800b1022001481e84b5252207dc4af92b304ca177c3f382b917da232c5f940c380ce001440880fd0016204c13280c301fd04566148c2f336a2d02080cc2d03aa267a07fc00b07aa40f425a80ff185a07545a38c030a4e2a6cc1540ff88424a444af92b301fe04045a48b41167663d4c3b41018c16258418a99b5115630ba07fc1a5185103f64bd80679022001425a881301fa1b34b2883eb01fe3d5c080837900ce258448284d7345a2cd2033c4b506f26734b2691a32546019c0058bac820303f408094fd166504064088005102603f4b2883eb01fe) (q (ReplayFast.packedGroup 6 0x14d429b82550f621f5407a81c705060a342e1887f100210cc1d3818e803300443dc87b10062103401b80190ea614dc12a813f022603d209fc0190faa14bc4da8cff02c216fc9e381a2803300c43e187b90f621f543e088d5039e00440ac8161081a4f5c10597b321060cc401b8cff0faa042c3a281832c8e095409f81cd0032050e00284308033033412697ed013220a437b9353038600640a1413f8022060c0b08f5b19fe103421680cb027e3dd42e090950c0d04fe008815920fe058404c813f081a5ecc13187d502de3efc126891104c2112c4148f85041b209c10641cf802200c420687c10f721ec49eb87c30faa235410597b30216420c7ad803719fe098c40f970b07924fa410d8745030602d40be8255039e1924cd193c70a4241fc1308f5f089610b441380991052083641884831319018e3ea824f00c6220c16b420b806e1f54ad987452ddd070e0e1820b22fe151c7c5420b8a9215147c741c39f1a46320b7ca053345044e424970b038d03d629a80b481e70cbc01a408d843e43a2018c005006100de3ea85351ca500c60088815006e05c400087d50f721f0c0e18031010e02349eb8007136a03cc0c680f50b7e17e49e388d50e7e0e0437288c105aa0c4413e892f013220a412488370226151c1ba8c090a0a32b2089cddb122503d604381873162033c2b440f38bfa061cc5884331182033c39b4031802205c400087c1006206cc079403183860634008817100021f543e187c1006223542df860701ea03ce03093530862458a018c8150f861d4c01880ad287e364c303403180221f0c0b8817f00021f5401b87530f721f043d8874508ca41d4105831d2a9a05bc2e08031079e2c3c9a986e4806300443a9954d00021f5401881130e7e01841c0848501e655dc0268afa841755343dc87530f861f043d8874508ca56cc018873f00c20e0407982d511821b9201bc1710faa1ec43dc87c104661d140b78037037e50a41ac90832dde0f3c0c386d1078611742fe86313232015201bc011000a1ec43ea87b90e8a05c400087c30f82235429485350b7e56144da8aed041a48742199577090e00443e18233000a1f5446a85bf0f621ee43a295850f8205c400085290a6a26d4576820d0786083c90e80b50abe309c105860509560844b1080f717d2290401b8b3e8423239c26d846a841700443e18233000a1f5446a85bf0f621ee43a295850f8205c400085290a6a26d4576820d0786083c90e84332aee181c0c681c5093e40fc6db820a841f01543bb976f0c0d08369eb9353086211fc8ae915f1efa151c106420b802208cc0b880010faa1ec43e1846b063a082c4da820d8022157c1d18c27194e2d6c5e88a891735082e008840f06ce157c6138ca7194216a465142038faa23e43a880be83ff1e7c18f904b2df622bc8e741f9aa365bec82541f7802230c20f9c011189907ae19498c881bb0ca406e4117862e1f244b0895f266e206c12540e981d226c2086ca2102521b3c07b96c30219026e0c681170135078662e809883ab00447fd41cb8022295462841bb802216820dac011184906961049052831f063c104839f03471f041d7418f88620a620bac175031e39541358e48831f09c413790a682eb42e4882826d1cd504d61c98134804b1b0c012415799b60a6a0a0c5250ece0442099d38503fe3c2427c9182822b1f2c8e994791059024e20c8bae80cf063c7d88ebf0336415a028c75f2bce2d9a020c1cb02ca262201fce231c9900de5fd8bad0c362b2a011cc631cce44fa003c5e9015a001a009c4bf15e90046409881100ce024c0098011006e010401f96510046014408a814102ae04cc59a8b410a4e0e72099d9b50265055e5d88b4332d666aa0a0cacf156a2b3407e98dc822b1df4011993522fa292408a85df02822b3cc6e8ab482831df4524896310f6108c17394eb2b8a2ffa028c813007e594404980130022008c4cc88110082019c6178ad51872182c0288bb7326a2c1c7a78423047e1a446024051985e01445a4403f8806010401f83eb0022008c56680ff914e2b0a07ec5db158d00fe07e8811007e100c5db403f808205042ef80fd01261adc36e803700ce1d74ce68963121a055cc9a803f02ea08f43478241081e03fcbcd98d5176505d602081410bbe024c01b877d02ae1d7407e86b700ce64d401f823d0d1e09046a080ff93ba278415099cd12c224144b1890d123223443be86b70dba0da417082ed05de03fc5d998c5316e1e94d2081f910de167a07fc6f5211a4bdc2368a3d175100fe01b809300821b740a085df0efa4abc07e815700ce64d45d3826300261fa459a98dd176252ccce68961120a0ec44ee89e112c624343ae86b70fd6204c40887d101fe0b8417682ef02ea2ecc01f86f5211a55dcca68863093a196c5d683cf0eee15e4c794175b39a25844828963121a24643be82b70a861e94d20848f3011055e0208093339a258c07e86dd08062bd417380fe828303f40088403175d03f61f580410022024c40880fd260a259c20d88a72c9a30ba080c36f160d03f600983eb0082004445399bb168101064098013002200dc0028c33008230f4b28802307d625ec5dd8b4d062e2b6412180fc81ff1adcad740fd800a0f74452881d3056302201bc01104ca00da028c3ed114d00feb1b820f186900de5d580050126008c0098811006d) (ReplayFast.packedGroup 6 0x3921bbc41f01c90dd622d80e486e31fcc0724325864a03921b7d90301c90db6ca180e486d7613407243678eaa03921b2c75101c905ce0b980e486bf38bc072435daa4e03921acd35701c90d5e98b80e486ab195c07243538cbe03921a8c65d01c90d3e40a80e4869b1c74072434b8e3603921a2c71701c90d0638680e4867f1c2c072433d8e12039219dc6f101c90cde37780e4866b1b2c07243318d920392197c6c501c90c1618280e485fb0bf4072432b8e420392194c51901c90c4628f80e486070c0c072430f8a2e0392185c51d01c90c2639180e482eb10840ba42fb96162bfc57c92b515ed03ce19680f285ef3c8c97f908e85e7176c7dc41178eca045a177c00518790bae0028c2685d30014604424d80020932024c19f009101d61fc807483f307e46354279800a03d2100c3fb04f103ee07d820085cf114c21842b5a4ae11c2114c14f05ed062615d869a81cb039460941198d9e077c11440f9883609ca072c00518960b9c3c380f901ca655461640f982e22ed40028c4b05ce1e1c2f2841b01ca03e456983d70fe903e60028c4b05ce1e1c2f280f9160a0014625841b01ca09cc3fa8b4712be206c875818917e103e660180051896315c17380e5084623344af91eb2996258c43d89610a4a091c37582a102321d8c06382b503e20f542198b4701f22e241868111825634f408840f9aa7a03e2173c119184106260c4878c83ff0efc0ff4119800a039462582e9168e046461681712bd62ed4a7383d917e104661748b47000a312c173836901ca36042ef83eb07de0fcc5da8ad314fa000c08c86eb05190ba60028c4b05ce03940598c2d0b92149c6c085df07d6478462394c10392655490295df0f0a257ca6784e685cf00140728b89001630b45608c4a85b71e4c3a585230b790b4616d82d11e0606548b042dba0ce3b040d0906c85af1df43c38c2285a30664cd642cd86420d7a00ac01517ad0b26a9881f2858f34f499b405980b220fa085c5e30215054e0a78153212d0aa672587de81c73c0407183391dee436c15490fe81d7090407542c584be5772112c225027d0b0643582f2857f1e7c32642bd8d56526215cc5db18fd0ade1f888208557190c915860885471aac01780331a8e18a4238429b8d3e1aac3d085910b16168c9ce8e6515bd0a665688b4507e605820d3c1a720150a363fb978125262f9a03ac2530fae25e406081db00e90a2e1829326850f0a1c74a401d82421b5c05e801d30c10a068758ae5181909fe3ea8a21057909f61068ac5159a51d4567424d849a2d0213bc5250f0e179406f41418c160502139c33f12be0fbca9492fd23c909c637d80f884d312cc3758a7515b9038672d80e1238109868278fdd0322443a003c007001508a6bf8855682133e040e640f182e20002024c19d0091032e36f890f121a187c37f98b50392140c17082a681373f1c13b87511bb901be21a94ae809b25141ca4021886220fc21a40198f721ec400c8021077e1f5405989f70f8201342fc8fd7075d01363e187b90f62006401083bf0faa02cc4fb80050f82181c0b8804d08624d4caa6907a809b1f540b8809b0b7e0422010c7b1003200842e1865280430064130817100de1ee43d883c7078a564c29480330faa00ac010802f077e1f0c00288150bfa18140d9935302fa05e4514817b1bf6076c0ef98192fea032c11484e502663024026980725be1794078404d83aa013458a4229858e070c114406f80320efc037426583860752130c5fd030d08a65f381d522b10046008822883fb00440fe4255802249b2000c01100010936008897684970044440424580221132120c011191508ee0088f12845b004476b422580224cea111c011234906e600881b884430044a9c421f80220a0210cc0111e85047e008811e842f004458e42158022332207cc01101f108460088c3a841f0044516420d80222b5a105c01117e9073e0088a30839b00445c641a380222c220c7c011179d05be0088b5882c30044621413f80222ee2089c011180d042e0088cbc81eb004462840eb80223272072c0111891034e008840c811b00445a5406380222b9a030c01115c500de0088c16806300443bc401982e200c43ea87b10f7200641e183c1006e01840c3959311aa14a44da829f041205f49ef81a280c300c40c187d5003201841c085bf11a9018600887b90faa160c01b8019006210343d883a306520cac04680630dee0182046c0110f721ec43ea87c30062042c00c80370b0617f42e0864906d210343e0808d118217bc3ff988127be220c43f8099122209841248e1b1f0a034c0728489091e121479040e5a0fe4ba4411884110ce03940c8866b1d19039674f863d1d41034e0cd81951f8502363dc87d5006e160c2fe87c127be41ea030c011003200dc3dc87d50b061ec41d187530f8600c4085840d04c61f043d1957720ea25b42fe85f90c92023403093c72fea122404c907f1f9620a407280d3247a26346ef84cb106e3c42069c553041902362a985f90bfa0a84131808701a60bec242808d01ea421472d90fc811b03ac046923b043e06447e940eb81d6044c72e84cb106e601c5f34113a216387482640f59f9e1924412932f01ea044a075d10f01d63f72089d11d1cba120c88c40f58c923f3c9f14037802200641e08031081a0d9c3dc87d50e7e0dfc1c2817d0b7e))) (q (ReplayFast.packedGroup 6 0xac01e80d1029e0122026c03d030e013401580cd01de181c04580870b5e00643d781a50f7e00140b89353028629048cb404d807a061c0248171009a62c40a1404d80a600f40c381bf15da05c46ce804901165ed400081430ad2060406981831f325f0406e8283032e0af4022846900fe0132029c03d02e201240c3825700561f540948091012a050cc5883bf0e7e014c2e1921b04e2080a04ac03d2f6a02440b88049030e00142189795316207ac0ef81d70f2a59cc1d74091af6a061c015812d007a05c4024808b0c0e001421898b10412075c0b982710f2a00641cf408b830e00ac0458083019a01240b88091012a026c0b38005047210c204dd7b5030e00ac0968083019a3e640b88d9d0092022c0b2836106c600140c18aed03be10c40cb839f08ce1d1c026943f00ff152c03f4095830e00ac04180cd012205c404a85ad000a012412b8431000209c4104856901ca0bf40694095830e095c3038167003209c41e5833f06565fa2048c1710302048c0a2403d838200140a78187005600bc09b8083019a5c140458607038204f41c9951b04ae62c407d818704ae00bc09e81c1084a00ac09b8083019a5ed4045847f2e0a5bec3038393201a546c3ea81f9031a000404d831d007a0244195403daf6a5e5400286070a060b6407286d904e21e8c2a98095221241b48b99129007a45b204ac0eb08323ae404a40fbaf6a060c07d82bd01ca06b4cf3857304e213acaae84f083830014b7d8187005e04dc09e970502b2181c117802b0106033404597b502e2230484a81c1053e50fc23181c30c2507060b88aed0382453400082d10306034c1f185b30ae507462659122838f0fbc12641979c5237cc0c981971c0d025e44180d28093012404b419f85120e720c2c0d315b5042e3ac8a6a81d703ac120810a82bf08b411b8ac8809310a4024413b849204ea0abcddb219501260248ea9032e3ed20a5c7470ea6022414340af82261414105409782962dd203ac34f006901ce2e981850342067c75240698ba6025c0cc8618806b001413881c702da05c412983ff24b20a2c01a889f02f2048c0bf835b07a210d4067834d00ea53bc2f883ae806b0ffc0e3825305160cd401a816d02e2496409481690fae5cfc0348435019e057c03a828f197617c40ab80bd02fe05ec5f38d9d083a3e62034c3ff038e05744d4825324b21f5cba682fd06ca0e441fa80af191a01cc1a486d52a9a191c0724035838e094c1ff925903a210d401a8271072100d60e3816d02d20ffc0e880af006a01a41299259086a0c844f584c302e226a43eb80b702fe2e1c29e8233191a5c74138815d06ca0fd49e38441088a0d243a681fc83a3071c0b6817107fe5d3403a8a2129de07440bd969d03fb130c2f881fc83a31f5c0e3817102da01d41ff84c304a609c419a815d05ba17c40ab983718a5071e00281710006071c0f98bf3182a50f461741c78006071c10581c7052a1df41ff81d12e9a091410b85df32de00da10bc17103ed07460e3829502e20744b0e8313044607dc10b83cb022e1df410f928f12be00dc2e38da92fb107460e382950efa05c400183ff04a6577420781f70962177c08f852a838f0a543be821f02e20ffc2168281129a474c21b81d1038e667c52485df16310746140894d23a61afc21c8c67181a172c0e844398d7e1df42e681d132aa117a0e8c77d295244ec0e84437843e0a044a989052e9a045c3d3442d82e2000c5f38003052a1df4caa8bea852b03d41e6829502e230cc57285cb129a4b3c989817103f630ca1c7c51118110a560018bf6838f0c9ca74840f07fe5d343f794cf0529054e0d194df03e5017602e8210829f05c42194135897a12e4355818d15b655340b585c1016a020c2b482d12d8e04d41c781c6802b00546579062829725a47d74145800215a200ac14f028a054c0a58d691f8200547a941d183a2179c2ef81711631074658f85e30bba2cac0058b2e834f069c0e88f2d033640b2036c73700da40040cd8f02885710cc218839301c910a6024819903423a72213c29b0061107e6e68f6c883b152c0264419990617946424417a64a0bd2209c0d330c11046a80823a881b2ebc2e48baa881704645888556838b1b3c0f181c48813045449f4407877e0fec5c38a27141a5bec08c900284a309441be43a98d9e5fc4b1981690aad092e6198baf15122e0a08bc0050812101c90984b51e8a2d24125800b07522e7c29292a3022e05c45db4409a07a101c25a921304960f347a2800b07524a8c2ca95f2880f12d4909824b235e40f478e944081cb688c072405980b20392201d36d01c90ff685b80e487f3252c072402180420392145c28b01c90fde25d80e48407080c07243f58c2e03920abc15701c905760ae80e484a3094407243edb22203921f3d7b701c90f8ecd180e487bf644c07243dda5c60392103c20701c90d6e1ad80e487b313a407243d7b21e0392048c6fb01210f46cce80e4879f5d0407243c9a16203921e2c66501c90f0e83c80e4878342cc07243bd9dd603921ddd07701c90ede48d80e4876b23e407243b3a62a039217fc2ff01c90eb641c80e48757101c07243a3a6aa0392023c04701c90e867f180e4873b5ce4072439796da0392032c06501c90e5637d9086872320cc072438d98b203921c0cae901c90dfea9780e486fb4fe407243799116) (q (ReplayFast.packedGroup 6 0x2a40da852d000a03d43c3823b00af0bcc0894045880a28844bf8044802302a40da800501ea027c36e808d019204fc008847500c612c402b8327048a459401b4057a9d2103c05296268023001407a80a9036a027c046820d000a03d405481b5019204fc29687870dba1f2c1388113004e068c02b81cd048a004418a920b12c22234472805d25e615940f88d4d0431015e0da879519e60c9c212921d00ae0582059c961015206d40a080368153001407a80a9010a177c0fb40a9806e02a400280f5010a07dc980895f256660ac08940a98152001407a86dd01661fc497c878902c2073411d8423016f33cc0d140b392be4acc01b85273052044a057c171047502a604281f6809f001407a85df006e013c23a811332b604fa027c037000a03d42ef86dd00c6249440e89652416073447d890d1232234435a85b1023e149c1318113015e0314684818b09fe231c0d1846d0152423441a8161110a25244e9804f0e05027e2e985d7000207da043ca4f183101ae5fc975f181101962f5800080c701ac032820b00c617245f3406380ca082c0318cc323ea2f92032c06500162faa031c06500ea018a032c20b00c60194207842116ae540459c8b7b0eca5d3467983eb02e22fbc5f587850bbe027a032cbe704161b7404385d300ca00045f540878416018c5a8894280cb177cbc0406380ca2bdc37588930416018c5f585df0519018e043806515ee1fbc2198063174e082c3ea800b010a1acc49185d116720fac5108a44810f2fcc0438beb04e2002a043c20b00ca2bdc37588932276257c95991eb010e2fa42f2828c810f019457b8ba7010a2fac08f85df23bd019603285d300020812032cba704160194a6898eb17cd01965d3820b01f2018c5d3820b0fde2fac59c871100160c7c5f486dd0d66630c5f2878708c2258c5628919121a101412785cf17da161c8e88bf303fe2fba031cb7b174e082c0318a891671018e5bd8063069e2c8a031cba7082a0c6c3c4806304161fbc3e592910d6625844af8be710361d8cacf811f010a2fa42188c6b0a4a04ac1634063880a2b145d38b7b082a082c1f586c104861c943748be4804b085404d82990c1a1b9c031802503e603d40fb820d0efa177c25886c31ff9009603183cd1f66330c57285cb12aa4b040128ad880c72ce485d820a80674f7c00ac2212e9a0054aa680ec802b08840b688430442096403283e9059e54ec6818271002a437c01982d301e2018c19780870d2a0c24ab0954d07ce2a8a031ce3f03dd0056110825900ca0fa416980052e9a0f2c08b97511a060b3c0b4816d01e20a8402c9537002a174c4218063016618fc137826b1c8d02ce0f69245065e0c22031cad9157e53645628acd2526083200ac0f1022e0f2c00280150166412471e826f15b2177c7d980628167064cc108e2d04de12d42ef8acc802b418c00a8e6921ba440413782f080cb0884ba683cb022e5d440b683e5065a03cc0348271044201940f6953b000a5d340b4805901e2553405984b5021205d413e40b3868a0aea056d061226a06447f7409b95de068c1f98ab2812b4c64033409185ae673a045d87d0319021e1978250810b17a4000407f876a002a02ac3d70015014e1e687e0809b0cdc37488d10a0211b443d87cb0846013401a820d04ce08fc10882b105c20df2026c13f0376445c4ae403d86760bf417383568017002c00085e9069e012401e834f0002002c2f480050062014c078817100aa1f741f582d7009a2fe4605894f03aa4a8c18f8961064a01b667d8c0e809b1734026403185ae254c4a691d3333e2fe40188c0480a7014c02acbf321d63052029d1db17ce01365f297d317d100f600580010bd20d3c2e9803d009300dc0da81132fa607ca01ec2d7007a2f9c5f98be90eba6534109403d85ae00f46118c05182a1d8ccf1403d8eb2084c9e1894d23a6667c5fc8031b29a2fea005c0010bd217ac1a7827905d601ac627837b1831001e875894d23a65e8c5f483b917f500063ea803d030e06cc0d897b5005600bc024804d02e20154029800b016614bc3d0865125920004092800700621a5c0be817b05460f14155863303b21ddc0b985a3063a215c5f3405380a60156026803d02f60fb2029c03d0c0a180c0c3802f2c2e05c4026800500565c24bda805306ee11a402a807f15da06f40eb8777010a05f40364085867602146c1406d88662304036817904c90216bca80e5069a058a03fc323145101561918405066a076c4e881b680a700f43018187005e585c0b8800500565c24bda81b1000204940be806d086210ccbca84870abe302c5208f64809b09c4024c005007a061c01781b103661f540248171009a51b4b0b827f24ae02b429795eb069e28d42d28ce902f200040bd82cb072a0c745f387ad10ad01360c3804902e200f4026800100565ed400c817904f501360248171007a061c015970900da10c4219879500320692024c17d007b012401e804d000f001c96481870a5e002c83a8426809b09c401e800b0262061c01780ad2f6a4b2429787d50cf21eb467482b51969012601e92c90d56001cbda8171030e0014af5800b0f4214bc059834f00620a6c09892670092181c2d1804d00aa48e402981dd075a02dc1f1405380021aac069818d17aa04d4aa6842b183d013604280dd0309012600585ff040d00f6002804d030e) (ReplayFast.packedGroup 6 0xf9c194801d2a0a0f640db80c5014a58f421e971b0fb2180c2fe8179021e04cc2c482e923ee40c47879189231e461496f80aa803b003c202801c827b04d409cc007001504d600383de825f316c2e581b8825b1fdca64859c82570bfc1fe4093b06e12aa012c093023500160028024809b0014026403d800a00f2093c00505f50496002842a82470014112406f800a01ba010c0050041046e0028c32822300140e54109800a4d4a07dc00503f503de002894e81eb001412a40ef800a0e9a075c00512750376002945681af001481e40d1800a47ea066c00508bd032e00282228193001454840c5800a2302061c00505b902ee00282148167001462240af800a10d2054c005085d0296002843281470014627409f800a17c2043c005177502060028b4c80f3001456c4075800a3062035c00517a501961c280e480bf2df46798c0080bb05f46ce4057800a2c2a027c17d01464c2a008c1f70022325401a8bae80535af41e4830f09d900467d981f6801f001c03a400d8996018a003c00f000a013c00886b3000e015c0068c33159a2d0436e91ef12aa253448691d33186306c02e840f16d6096c014405d809e003400880051866003c5668007168247bc4a691d32f7e2ff2006c1710019015e00681710022013c0078007000a01146198b4117064a14881404581e23eca014cc2b0f0a0066ccf8bfc800f0034002804f002205c46068c330ec600645c192850bf667dc0b4816d12c6001c0068005009e05c4619801100322e0c2fd8965109e25844729285181a1e2436e800f159a282c50786b318360b74097852510a215942b181ab02a2123c06b933f05da3502003c271001a0014027800702e230cc36e8011181a1d8c0078acd11ba00a44f38c2880530fec0ef81e70f820b3200cc00d000e0fec094800f0fae288413880a5077e265ca6093cf0b4a1a740a5802902fe08d2007c00d08ea001a006c00f000a0034003801104e200042fc94630032072c56c8045129a480402b9489171d015e3ea85bf28c2265c5a64045800e003c00280010bf2518c00c8ad9001a0044cc78c188033001c0078005000217e4a3185d305f202141388019001a0044230841b01f22ad45658ac72f7e25844af8ac910361d8c29287ab07d601143ca831f298209fc08699c4808b02141868abf02860442007c005001a013c00380110d6630cc36e827117fa01146308b830496003c4258b41159a258c60681210ec6032c6144045809e004400386dd17fa1acc02b8b41077e30343b185e112be206c23087ab159a0fac506811a801b013c5d780651756017c5d68525009e2ebc3ea805d00221acc3e48bbb0dba1e1c0008ba90ba64a8cb0c896112be03c4472881b02521f7c0228b7326a610c4186892d001a04ac6708bb7176634f42c9854500321e443b79337200a1f1c189861d0f59011600886b300ba2eec02f8bad009e2ebc5d492a312be206c3ef86dd0f0e00042e9961901e20fac5d58007097209fc08680451762400cc7a8bb680bf013c0428bae809f013c02f80110d662eac33f8ba880bf017c0088007000601ac36e86b30bbe01e42e488f480f3281c59e8ac907e65e44b0c979315f61e140618b7e80bf0044035805f07f609c43c98079081e177c9808b5112be4acc49c82da80d700440028c190b921d8c1c7405f800a017c60485b105ba0044359808680bf00142d882dd00221acc02f806b09660dca02ec0110ec62eaa027c00507aa001c00886b300ba020405480af038e2fe414e809f129a12b48e98045009d02be4538080815302044538011010202a476c86b30bb6293c02e826307aa16c400381c70fb6032c0af40a98bb612cc47d8963324a1cbc2de40818022302460c808111f6634a040c00700ba0f540408255024230f43058011227a0fac60484b3017a0be435987c9121e21d4529823d161658ac05d81c90a2a61ac310409f929a4b3cbf7408198120204008405d8022017460483d50396020660c86b314b5017600886b3114e0fc456385db149e2b22003c005000d015ead3894d23a60202003c057000e08b202bc0630022015c0fd805a80af004435980630b9a567c4a691d3000e30cc02b8c1b05ba5e8a02bc0110d66018c2e6959f000e30cc95e86dd129a474c4aa890d000e0044359930125ca4be4207878918562e0c12d8b6a809f2df44258ba8800f018c008808500ca00042e9800717f25d24027400780c6015c04280071816630c1528962800f018c00880570002174c042800680af01946048c1907720042027cc092f462fea013c13f04ee00da008c01103ee001407a80a9036a044c01380f1011a05c4057813f062e45a2013c01103ee044c00280f5015206d404f878704e205c409f80370a12258c48788d1004e08342c78063031608640f28da30421009e00881f7000a03d405481b50f0e044c0b8813f0a1225844728963123200dc29287d5013e09c401382430346013c0318057042247440598161039a5e5429a899680af06d436781e301ee0f1c2d681232ab61dbc09382190ac9013e4688113000a03d405481b5013e1b743e58271095e062c43a846d04320abc1084011800a03d405481b5013e1e1c36e8271002200dc027805d0fae080402b806327b2103c522824480af06d429680f50f0e02941228056814b08041fd87d70272400c0e2840680bb)))) (q (q (ReplayFast.packedGroup 6 0x1afc026405f800e00a413c83330652017c03c800f017a03d427684491dc60bbc1a683aa80bf00a4174800305d6021408d82790d82013633f80748053001c00180290666017c0da8bfb0dd2018460d800b000203c41ef85d3009a5d1a030c1b50efa50bc605405f810a00dc042800300521df402f8bfd0dd201841498bae80c31ba419980850f4600443be875f006a2b3436085e72c31017e00180290efa017ccaa8bf880bf1df43af87a30dd20ae4a1785db12be47ac40d805f00c25864340945f175501861f78baa80bf47bca178035159100a600380290f96014461181f3180a02143b286e9185e12cc95a85db00c6017c01a8ad50d820fcc8f7961912aa1cb47d1927907ee2c1a02fc085185e176c0f98bb7045609ca028c007069d00a6003834f0145009e09381a28007000c003834f0aaa0ccc031800b006e1d9435f80290f0e5e2c0138baf038e030c51c8bfc8053001c005803700c60d3c2aa80a30236030c9e04027806a1afc2aa978b1f66014c4a6808f23a602445fe4003800e1554199800304f200dc120878707be03c40b8823b01a61fd400b895f23d6018437480268007001c1a6834b069e155400180a30f020ba4014809f023614b447b80b306a60d441be877705de181c30586b90b26354c028808708ea01e2014c00707be02aa001c0070bca03e43c3834f0aaa017c4b1896112be243c48c8905103647bc001863919d63ddc23a8ac68007001c3b2834d06960cf41a78333016e000c15380bd17662edc27680290f4e045c4708f36816f001c8f7876515aa2b443d3837d159e441c72595f880bf024452494d925f2017c5d440ab800e0d3c051807923de254c482926b00e9023e2f2811a80df172c08d406d86723e3a02fc05f15f101363608aca806f001c13c801d069e02340f981f7006e07342ef94d9345e258201bc00700da00dc13c834f03e61df40fb801d011a013418b8319027e003c10685df00de018ccd992af03461b8c679816080df001c13c85df06d20d3c0f9877d041e073c1fb81a302a6044c211823f018e258c4b089650966234c43d88d1120a213ca438ec707620b8c172848d2e76295c0d4404d800e07dc01b852704f20d3c0f9877d003a02343af806f0bbe3bfc0818161023e33cc19481130346054c25980c7009a258a037c00700da06d40fb80370a4e09e41a781f30efa0074046875f017604fc037811f0652023c055816106f25314110820d11425182055c0070a4e09e41b781130bbe0844374860b01bd023e0038331027e00dc13c877d011a068c09199b90dd66664123988507d608844b18161017a237c43d839709da37540ee8f37080501be003834f03e609e4339811280db001c0fb80370a4e09e41a781f30efa0074046875f0bae165403781cd338209e42eb91d3022a01b418b813e80df1df43af8315081233da036c2790bae1fc446d86eb016e058200ec01d03ee01b400e806f04f2044c2ed84b3233901be293803680db001c00e834f00b6103c00e82790822103c094812301960fec162405b809209e200ec00700de03042ef805b01fa0d3c00e80ab32ba05b4036808f0a4e48148f0895f304d023e0478c1523522b22036c007015605742ef831f0b92047c0478c1515921df4a7b86c112c2035c090806c81af657457d86eb0eb20e9481140ab8156172420681d5114d02ae2ef80ab1b02149c8f082c88157177c0478818803b01bc06085df001e02ac00e8b5f0685030603780c100ea50f400e8079022203ec6be40c180de003c0a5405b800e0d3c01d800700de0d3c2ef80c1006a007402d80f68183001c03785df01fa0d3c06b944101ee001c2ef834f01ae5104564816917f2001c2ef80d728822dfc60a8c6900c65364047832102520bcc2918733242a1d2c134879d15f6304402c89f3029e303a037c007069e30bc08d80fd0eb21df403780c12e9a04645668ccb19ae25348e980188233001c07e806f066a0db417e837f049e018c14b81c9181a213461440c1800e0d3c060803518b5030608d928501822b3436092bd20690306003811b00de1df407e8129069e02ac56686c101820c84606821d02d2018c02c8b8317fa24b4ccf8c1b12c2046461589f31852053e0ef819e8233001c08d877d06d60d5467d8c288183001c1a78c5a80df001c3ac80fd069e030405781190156053c0ae832102da01bcb19821d02d21aac03183d90aae05fc0f48b87046614f208cc00702360d3c62d8b8315fe003c962887d15990306003811b16d61df418f80c101560c9457f8c2933de658a060c00701fa053c18f93df02ba2b34360811b16d61df40948aff17fa658c2f3903502a21a94060811f0a6604640fa4151800e658c4b180c70bce08fc37586c1013e344c79291dd139a12b4277806307f25af478f414f959a1b0408d8b6b0efa1d64665942b0dd62bfa0a0c5c900e903f6202814101fa052e03c86c100ea03ec52782e881fb001c0a08405069e052c56a877d01fa5104564414b82820fec1f5814b0eb2335c4a691d305722ea41f588a70281052e003814107f60fac1a788a7176d05164de82e88283001c2028acd02360fac1a78c2f0efa1d6466b894d23a6006408d40c18252097c060413d800e1c3c1f64061831e05bccdd80608243283420540ab827a0074261811e803b003c0038335080a018c05e836d0242) (q (ReplayFast.packedGroup 6 0xccc01980e904625b146af8307005600bc03f974d02ed00ce06a8004805b05f4ba64029818a02948af4021800e0cd400782fd004203140038dd3068217f4000886c804700dc3b286bf27862534967931302361004a544015800e00540148005001a0ccc011802d068a0d04019808902aa00e43ea800b0972025ca1b8a1501d100e60038005001a00540148023068a0d040198155001262a404f4033800a043c0018137010a380c436402d800e0caa014c0070656181a011c00702e20024193800500a200d40068333013e1e84098802306520c441858f9d07360f84c3e8bd48047001c002817100124f24001809f0b021e841e7857b0d4a04c40b68015001a0d14011802d00e200a412e965a805b001c00a93c902e205b40048005013e04c42c08345004600341f0802d02fe0a14074402d87c200140048171013e04c4199808a8053000c00a800502e200249e48051006a027c2c080e11bb21e84193800d06660bdc15683e9016238240c08e1b068e41ac4c3933e8047001c0048003084a0fdc095809306e10056003800502b600542d182ff24fe001c002801502b6168c17f8575000600243d083cf0ae202142ff80370c5e2ff417480fb0e523cb484d819502590056b6c8004801b001c199834f320100160038023000a00340048333069e4bb4b4281b101320e14010983f06b200b2002c0050bf2001401186051b3900160118005013217f40d34005800e0024006802300060eec014834f014a00d400285fd002900160038003001a002401183bb005202940b883e106660d3c01a835d0712103c01996831b3a05ecca983bd018600148ba40338bea180c6ce4029800e01941d94023800e0034199834f2d0a4f1a006c00d00123f5c0118007001a000c04e97092a9a4f7c02a83f5000e003404e80090666104cba68047084a0604b1b80ad04c2352c1a38229007e06441368fc88047340c37c8398801b008c006833301320084014802d81a608847ff4029813236740048425002b07840038333069e005404d4023800e003400483330bfa000402e81a702f203a401096372d8a3a8c1ac8fa08043001c00782fd0149003600685fd000e000c00680090666000402e817b02f200b407486050c060f0c0619637020d00366ce98491b0a17d4001800d2076001c001834f002a0bd4442885b035e427200ac099081e174c19982a1014a00d40f08171002200dc1f98729299201e2006c22722a90026003834f0666003402f8035002a05b401180090042130c08b83cb005254dc05f81d300cd00a608b83cb01da019c05680330996397a010c5fd004100260038063002a017c0069633028e0f6401a833300520ea40f683cb001205fc03b400980be00d419980150012045c1e5800301a2032c1f9912a80470054004800d00be00d40148333022e0f2c898912301a20fcc06540158012003402f803500520ccc08b83cb0006008c03181830029008e004805f02e2008c06580cd0666045c1e580030b964552011c00d0666045c1e5804c802b001c1de93df308e05f404a4009800e003402f8171006a1f5c01080290666045c1e580030676096400a8061007244d4898802300c60cc403d809f0bfa0ab41c082bb00ce39847778581001244ba011c4cb0306398200ac00700be096419d8035001a00a419981170796000c1f593e12c6605b400a81690e9203cc1d982df00b261148de8063004610ec1e74039800e017c12c833b001a05c401a87d7004200a419981170796000c030807309860cc4bf8838100f65fb404f82bb0bfa17d415696370aaa3f2c03380690302160401c89870096038404380432e6606544189073104d010e75f8ef51d22151c0214087810e3bda039c06100c6060c0348073010e3bdc0be80ad08fa4c62043c19502fa4182039c4cb00e63bcc0ca817d20b901ce2fe905d0322021c7f5406980e6383403481911c5a021e0b6863b263101ce0ca806982fa38f2030c00704b258cc0b69127224605a402c80630996397ca9b98450765017e003800d00520ccc08b83cb0006017c1fa822101a6042488f405f8666045c1e5800d019201360019138801b001c0148003001a0fd400780a8801b02bc207800d009a0ccc07880210ba600dc02283f30e5200ecc848ac6809b0ccc00680f1006e011400fc3f30b922b22006c02100520ccc08b83cb000603740a19127224605a40068eed01b601340bf817b1ede16ec82a96e1061a4c646eb8149224a1554041801f0a8e242c148404d81da17f42dd400d800e0cec161954d0702003472f4021800e00a419981170796000c026805f1a060f0406e8143015e008401a80632a6e005472f81d1224d017e02680290666045c1e58003015e0a84030806900be455a034c0031df5017e2bb819d1fd613dc02f4061b22e181a02fc17b0aee029c71695532e6901360148333022e0f2c026800700be00040148333022e0f2c00197510c0e01840b4954d105e0ef403480631a5639a2030c00700520ccc08b83cb00060184b4e80c9077a44d4898800d1cc1018600380290666045c1e5800306760fd41c080d30442018c097912680bf00a419993c9022e0f2c026c04d014201ca026cef9226e066c0ca8ff10aee418a014c5f9000e000419480630666045c1e58003006e08748aa4003800600a413c82eb05d2021408d805f00c6) (ReplayFast.packedGroup 5 0x1c042834f00b5005616b96188027001c1948003047a561c13a83ba801b001c0068005006e0ccc06980130b96018c00483f70b922b2400a80748027001c56691ef129a474c08d834f185e1df400c400d806e0024009974d002e2b348f7894d23a6003200bc017000a172456486c123de255400a8057047e051200ac00723de25348e9834f0bbe5e4458382b915f1004e00d801301fe01e2009c037002600142e4806b0eca0c5c15b4013a3de25348e980090006008415080150026177c97c4021a3de253490083db0bbe5e4457a401b806e2b3408d8baf002b47bc4a692013375003608d8bfd16d65efa002c007001a00140048015070e0e2c01183290622008434c86a90d42062400582d50036009a010c007000a002400a802307160e1c194800d06660f749dd801b0056008407880268057001c0048005002a0e1c006838b00460f749dd801b02b205cc119821b06d20ccc01580c501a6443c87290c11e1a098c4c080d9058100ae9dd8b130bf200bc7084023800e003400a800500120e2c1c3800306660eec1a783dd2d0a00ac1de805500c600b458995dd07d6033c01185d3005f3864180804e8047001c01b876500060024002838b0746008c4ff8038805b001c00a800d066600140ac834f07a608cc00183bb00560f8c004838707160f740698221004100ae0038015001a001400483870716000c1dd83dd07060ab40154015800a0ccc9338007002a00340028009005a00bc0198fd7074100ce003833301a63f5c01e402f800e00b400280092e9a00bc01e954d072100be003801506220ca4017402d805a00cc06280a5007e00a2019c007002a0c44194800f005f181456d402d801a0ccc01683e100120ccc0068015005a0c9c1ff93bb02e200bc2fc80331c3206840be8eca80674eec3028e10805f00241998d4b2c6e0e6c3d0809f0186464a016c00701a603140528263221e44d4114930a802b003400a802d008600cc0b8802e8087001c0068015005a000c1dd800907d65774062803f80da44d2016c00700060eec004833305420fd41ee8da52c6e107c074807d01ce034c01689ad082e0d1a019c0070006003401b8015069e0eec0048333004200bc01a8327055a0ef40be8063006658dc6a583470332445401ccb6b023500ce003800d002a000c00483a309be020cc5480cf003603aa017c015000600ae0629194804357740144015800e000c006834f0776001400483330726005409280e5006a0084071809b22ed00860038003001a0eec002801507c2049200ad751002a55340c6401587c2001c001833301a603bc1af400d802a05f40038005002a003401081b30012))) (q (q (ReplayFast.packedGroup 4 0xb5c020840f2f32001c0068005002a0d3c0008037006a103200dc007001a000c0098329286e0f041818305066a1a7c1fa86a70e9e00540008037000a02f4276834f006a06c406280a51cae04cc00d8bc90b922f1a00dc007001200340098329286e1a7c00183c1060a0c0c05e84ed0362395c15f83f5069e00d40628017002a000401b8765062e229c20084fc802f001400a8001003600da009c01500020014031801300de09e2009c00700c600540008005069e003401a800900060ccc00b831700421d942e586bf112e014c4a680132aee100420d84fc8027001c1a78013165a1df4af14021802a000401b4017802a000401b8007000a0d3c006803500c6005400085cb175d00560038005069e003401a80030ba617e41fa8015002e018c00580370026172c35f811b334a09cc57a4017801a17e40029463006e005c00dc1410235005e00385f9001a518c01b834f006a005c00cc40d0009005e003800d0bf2518c01b800307ea174c1a78035018a09ca00ac007001a000c2fc83f50ba60d3c01a80a3002a0c5c0804015800e0d3c5db40138246172c012400d801a00042e9801300f2083407c81711585004e003800b0002174c042834f002e1d9436091ef12aa254c43988e500260d9c36c8337002a028c17582e9016611cc6378074802f) (ReplayFast.packedGroup 3 0x1400e80010bea17f4004832900aa55340b880c5014a00a48338f7d029a1cac0824009800a04e400e4005800e000c0068005001e093459a808100160022006c00700060014007824d166a020419494630013229c5a04005800e000c040808d156a1b04002834f1692014c3be894d23a6667c59d40058006001c040808d008a177c1a78b490efa510459e4003800a001c001833301e200dc1a78009006a0062002c007000a000c19980f1006e0d3c00f80108013000c1f780368007001c1a7800900060ccc00680150002004c1949437017a0f0425b84ed006e0c143b280170036181c28689d7075a0a0c2d3815b2b66)) (q (ReplayFast.packedGroup 2 0x1f542df817f023a055c2a3813a8013001c1ef81d507da5534164808502860c3415985950275000e0038005069e000c13c801d010a0122001c00700120ca4002801d00aa060c0038005003a0024194805501720e340428135069e05ac0bf8003076e02d409e83750216441c018803b0472412a001c0070006) (ReplayFast.packedGroup 1 0xe000c1f58005069e00740058171010a00041f683df0bfa17d408881d5009200c43b18009021a0aa413f954d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40422 : (runProg 6 (evenMask 217) (s40422,get4 s40422 0) p40422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h77 h78 h79 h96 h103 h106 h110 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3246 128),Z7254,(R u1 Z4 1)⟩,⟨Z943,(R (R (R Z4431 u32 32) u96 96) u106 106),Z943,Z943⟩,⟨Z1535,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1535,Z1535⟩,⟨(R u112 Z2498 112),(R (R Z6694 u52 52) u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3547,Z7465,(R u68 Z167 68)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5707,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2725 53),(R Z6874 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3746,Z7640,(R u1 Z389 1)⟩,⟨Z1218,(R (R Z5241 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2003,Z6061,Z2003,Z2003⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6997 u110 110),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z4158,Z7773,(R u78 (R u77 Z684 77) 78)⟩,⟨Z1369,(R (R Z5434 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2233,Z6410,Z2233,Z2233⟩,⟨(R u57 Z3002 57),Z7131,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,Z7278,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z4454 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u15 Z1572 15),(R (R Z5621 u32 32) u96 96),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2585,Z6743,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z214 65),Z3593,(R Z7499 u52 52),(R u65 Z214 65)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R u68 Z1859 68),(R Z5755 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6904,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3806,Z7690,(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5268 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u103 103),Z6129,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2905 128),(R Z7020 u52 52),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4222,Z7805,(R u15 Z725 15)⟩,⟨Z1392,Z5486,Z1392,Z1392⟩,⟨(R Z2268 u48 48),Z6494,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3041 121),(R Z7156 u52 52),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3417,(R Z7409 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4475 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1698 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z6789 u110 110),Z2645,Z2645⟩⟩,⟨⟨Z281,Z3645,(R Z7535 u110 110),Z281⟩,⟨Z1162,Z5096,Z1162,Z1162⟩,⟨(R Z1919 u103 103),Z5825,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2762 53),Z6936,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3859,Z7712,(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5344 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2141,Z6206,Z2141,Z2141⟩,⟨(R u121 Z2933 121),Z7050,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4317 u32 32) u96 96),(R Z7835 u52 52),(R u65 Z849 65)⟩,⟨Z1429,Z5526,Z1429,Z1429⟩,⟨(R u77 Z2336 77),Z6550,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u128 Z3096 128),Z7199,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,(R Z7440 u110 110),(R u4 Z146 4)⟩,⟨Z1070,(R Z4540 u103 103),Z1070,Z1070⟩,⟨Z1750,(R Z5663 u106 106),Z1750,Z1750⟩,⟨Z2703,Z6830,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z347 4),Z3713,Z7588,(R u4 Z347 4)⟩,⟨Z1182,(R Z5142 u103 103),Z1182,Z1182⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z6972,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3883,Z7738,(R u68 Z589 68)⟩,⟨Z1337,(R Z5379 u106 106),Z1337,Z1337⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨(R u57 Z2951 57),(R Z7093 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z901,(R (R Z4371 u32 32) u96 96),Z901,Z901⟩,⟨(R u77 Z1476 77),Z5576,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2418,(R Z6622 u52 52),Z2418,Z2418⟩,⟨(R Z3180 u64 64),(R Z7236 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u112 Z3293 112) 128),Z7260,(R u1 Z10 1)⟩,⟨Z954,(R (R Z4436 u32 32) u96 96),Z954,Z954⟩,⟨(R u78 Z1545 78),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2507,Z6716,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z171 68),Z3570,Z7471,(R u68 Z171 68)⟩,⟨Z1116,Z4628,Z1116,Z1116⟩,⟨Z1818,(R Z5721 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z6879 u52 52) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3775,Z7649,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1230 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨(R u128 Z2890 128),Z7003,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4174,Z7784,(R u78 Z692 78)⟩,⟨Z1374,(R (R Z5439 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u57 Z3012 57),(R Z7135 u52 52),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7284,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4458 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1594,(R (R Z5626 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2601,Z6749,Z2601,Z2601⟩⟩,⟨⟨(R Z249 u14 14),Z3599,Z7506,(R Z249 u14 14)⟩,⟨Z1135,Z4716,Z1135,Z1135⟩,⟨(R u68 Z1864 68),(R Z5776 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z6908,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3827,Z7694,(R u15 Z506 15)⟩,⟨(R u121 Z1276 121),(R Z5274 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),Z6142,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2917 57),(R Z7027 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4261 u32 32) u96 96),(R Z7810 u52 52),(R u15 Z730 15)⟩,⟨Z1398,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1398,Z1398⟩,⟨Z2276,(R Z6517 u110 110),Z2276,Z2276⟩,⟨(R Z3075 u64 64),(R Z7167 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7423,Z88⟩,⟨(R u53 Z1039 53),Z4490,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1712,(R (R Z5648 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2649,Z6797,Z2649,Z2649⟩⟩,⟨⟨Z304,Z3675,(R Z7561 u110 110),Z304⟩,⟨Z1166,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1166,Z1166⟩,⟨Z1938,Z5837,Z1938,Z1938⟩,⟨(R u117 Z2782 117),Z6941,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,(R Z7719 u110 110),(R u4 Z557 4)⟩,⟨Z1317,(R (R Z5349 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2151,(R Z6218 u110 110),Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z7072,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z864,Z4324,(R Z7843 u110 110),Z864⟩,⟨(R Z1441 u96 96),(R Z5534 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2354,(R Z6561 u52 52),Z2354,Z2354⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7211 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3500,Z7445,(R u4 Z154 4)⟩,⟨Z1082,(R Z4560 u106 106),Z1082,Z1082⟩,⟨(R Z1763 u106 106),(R Z5668 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2709,Z6836,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z361 68),Z3725,(R Z7603 u52 52),(R u68 Z361 68)⟩,⟨Z1189,Z5171,Z1189,Z1189⟩,⟨(R Z1974 u110 110),Z5998,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2820 53),Z6979,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z3915,(R Z7746 u52 52),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1341,Z5405,Z1341,Z1341⟩,⟨Z2217,Z6340,Z2217,Z2217⟩,⟨(R u57 Z2955 57),Z7109,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z913,(R Z4384 u106 106),Z913,Z913⟩,⟨Z1495,(R (R Z5589 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u112 Z2428 112),Z6642,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u128 Z3197 128),Z7241,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u112 Z3302 112) 128),Z7265,(R u1 Z14 1)⟩,⟨Z964,(R (R Z4440 u32 32) u96 96),Z964,Z964⟩,⟨Z1564,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6724,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z175,Z3579,Z7476,Z175⟩,⟨Z1121,Z4638,Z1121,Z1121⟩,⟨(R u4 Z1831 4),(R Z5731 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6890,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3782,Z7657,(R u65 Z427 65)⟩,⟨(R Z1234 u96 96),Z5252,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2055 u48 48),(R Z6086 u110 110),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2897,(R Z7007 u52 52),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z711 15),Z4194,(R Z7789 u52 52),(R u15 Z711 15)⟩,⟨Z1381,(R Z5443 u103 103),Z1381,Z1381⟩,⟨Z2241,Z6453,Z2241,Z2241⟩,⟨(R u121 Z3027 121),Z7142,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z7290 u52 52),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z4463 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2608,Z6755,Z2608,Z2608⟩⟩,⟨⟨Z258,Z3620,Z7514,Z258⟩,⟨Z1153,Z4732,Z1153,Z1153⟩,⟨(R u53 Z1879 53),(R Z5788 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6912,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z529,Z3833,Z7699,Z529⟩,⟨Z1282,Z5303,Z1282,Z1282⟩,⟨(R u121 Z2123 121),(R Z6162 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7034 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4282,Z7820,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1410,(R (R Z5515 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2295,Z6533,Z2295,Z2295⟩,⟨(R u128 Z3085 128),Z7191,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3467,Z7431,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z4504,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1729,(R (R Z5652 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2662,Z6815,Z2662,Z2662⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3684,(R Z7574 u110 110),(R (R Z333 u79 79) u103 103)⟩,⟨Z1174,(R (R Z5122 u32 32) u96 96),Z1174,Z1174⟩,⟨Z1948,Z5914,Z1948,Z1948⟩,⟨(R u117 Z2786 117),Z6947,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R Z7725 u52 52),(R u4 Z564 4)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨Z2160,Z6294,Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z7078 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z887,Z4338,Z887,Z887⟩,⟨(R Z1445 u96 96),(R Z5542 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6582,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7224,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,Z7453,(R u4 Z158 4)⟩,⟨Z1093,(R Z4580 u106 106),Z1093,Z1093⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨Z2715,(R Z6852 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),Z3730,Z7624,(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R Z5198 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1979,(R Z6014 u110 110),Z1979,Z1979⟩,⟨(R u117 Z2836 117),Z6985,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4128,(R Z7759 u110 110),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1349,Z5416,Z1349,Z1349⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z7119,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z917,(R (R Z4421 u32 32) u96 96),Z917,Z917⟩,⟨Z1509,(R (R Z5594 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R Z2453 u79 79) u103 103),Z6661,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),Z7245,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z7272,(R u65 Z20 65)⟩,⟨Z969,(R (R Z4449 u32 32) u96 96),Z969,Z969⟩,⟨Z1568,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6733,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3585,(R Z7481 u52 52),(R u65 Z207 65)⟩,⟨Z1125,Z4680,Z1125,Z1125⟩,⟨(R u68 Z1851 68),(R Z5749 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6898,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z3789,(R Z7676 u52 52),Z440⟩,⟨(R u57 Z1245 57),(R Z5260 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2070 112),Z6110,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2901,Z7013,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4203 u32 32) u96 96),Z7797,(R u15 Z715 15)⟩,⟨Z1388,(R Z5462 u103 103),Z1388,Z1388⟩,⟨Z2258,Z6471,Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R Z7148 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z7402,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4467 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u1 Z1666 1),(R (R Z5640 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6762 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z269 78),Z3637,Z7522,(R u78 Z269 78)⟩,⟨Z1157,(R Z5077 u103 103),Z1157,Z1157⟩,⟨(R u117 Z1905 117),Z5812,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6932,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z543,Z3840,(R Z7703 u52 52),Z543⟩,⟨Z1300,(R (R Z5340 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z6194,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z7044,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4308,(R Z7827 u110 110),(R u1 Z817 1)⟩,⟨(R Z1420 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2319 u13 13),Z6541,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u128 Z3091 128),Z7195,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,Z7436,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4520 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1738,(R Z5658 u103 103),Z1738,Z1738⟩,⟨Z2694,Z6823,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z340 4),Z3696,Z7580,(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5126 u32 32) u96 96),Z1178,Z1178⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2806,Z6963,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),Z3879,Z7733,(R u68 Z580 68)⟩,⟨Z1330,(R Z5371 u103 103),Z1330,Z1330⟩,⟨Z2194,Z6310,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z7086,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z894,Z4354,Z894,Z894⟩,⟨(R Z1470 u13 13),Z5558,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u15 Z2414 15),Z6606,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3158,Z7229,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,Z7458,(R u68 Z163 68)⟩,⟨Z1103,Z4600,Z1103,Z1103⟩,⟨Z1791,Z5686,Z1791,Z1791⟩,⟨(R u53 Z2721 53),(R Z6861 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3737,Z7633,(R u68 Z378 68)⟩,⟨Z1209,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1209,Z1209⟩,⟨Z1995,Z6041,Z1995,Z1995⟩,⟨(R Z2857 u103 103),Z6989,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R (R Z4140 u32 32) u96 96),(R Z7766 u52 52),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1363,Z5429,Z1363,Z1363⟩,⟨Z2226,Z6382,Z2226,Z2226⟩,⟨(R Z2998 u106 106),(R Z7124 u110 110),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z938,(R (R (R Z4427 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨Z1531,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1531,Z1531⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6674 u110 110),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3237,Z7250,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3247 128),(R Z7255 u52 52),(R u1 Z6 1)⟩,⟨Z944,(R (R (R Z4432 u32 32) u96 96) u106 106),Z944,Z944⟩,⟨(R u78 Z1536 78),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z6696 u52 52) u110 110),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u68 Z168 68),Z3548,(R Z7466 u52 52),(R u68 Z168 68)⟩,⟨Z1113,Z4616,Z1113,Z1113⟩,⟨Z1815,(R (R Z5708 u103 103) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6875,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3749,(R Z7641 u52 52),(R u1 Z395 1)⟩,⟨Z1221,(R (R Z5242 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨(R Z2882 u52 52),Z6998,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4166,Z7776,(R u78 (R u77 Z686 77) 78)⟩,⟨Z1370,(R (R Z5435 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2234,Z6414,Z2234,Z2234⟩,⟨(R u57 Z3003 57),Z7132,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7279 u110 110),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R (R Z4455 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u15 Z1573 15),(R (R Z5622 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2598,(R Z6744 u110 110),Z2598,Z2598⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3594,Z7501,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1130,Z4702,Z1130,Z1130⟩,⟨(R u68 Z1860 68),(R Z5756 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6905,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3809,Z7691,(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),(R Z5269 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨Z2908,(R Z7023 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),Z4240,(R Z7806 u52 52),(R u15 (R Z726 u13 13) 15)⟩,⟨Z1393,Z5498,Z1393,Z1393⟩,⟨(R u112 Z2273 112),Z6497,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,(R Z7159 u110 110),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3418,Z7415,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4476 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6790,Z2646,Z2646⟩⟩,⟨⟨(R u15 Z289 15),Z3649,Z7540,(R u15 Z289 15)⟩,⟨Z1163,(R (R Z5102 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6937,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3860,Z7713,(R u4 Z551 4)⟩,⟨Z1313,(R (R Z5346 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2145,Z6210,Z2145,Z2145⟩,⟨(R u121 Z2934 121),Z7068,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4318 u32 32) u96 96),(R Z7837 u110 110),(R u65 Z851 65)⟩,⟨Z1430,Z5530,Z1430,Z1430⟩,⟨(R u77 Z2339 77),(R Z6553 u110 110),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u128 Z3097 128),(R Z7200 u52 52),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3493,Z7441,(R u4 Z147 4)⟩,⟨Z1076,(R Z4548 u103 103),Z1076,Z1076⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2704,Z6831,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z351 4),Z3718,(R Z7593 u110 110),(R u4 Z351 4)⟩,⟨Z1183,(R Z5146 u103 103),Z1183,Z1183⟩,⟨(R Z1971 u110 110),Z5989,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2817 53),Z6973,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3884,(R Z7739 u52 52),(R u68 Z590 68)⟩,⟨Z1338,(R Z5380 u106 106),Z1338,Z1338⟩,⟨Z2212,Z6330,Z2212,Z2212⟩,⟨(R u57 Z2952 57),(R Z7103 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z905,(R (R Z4372 u32 32) u96 96),Z905,Z905⟩,⟨(R u77 Z1481 77),Z5583,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u15 Z2419 15),Z6630,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3181 u64 64),Z7238,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3295 128),(R Z7261 u110 110),(R u1 Z11 1)⟩,⟨Z956,(R (R Z4437 u32 32) u96 96),Z956,Z956⟩,⟨(R u78 Z1546 78),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6719,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3572,(R Z7472 u52 52),(R u68 Z172 68)⟩,⟨Z1117,Z4632,Z1117,Z1117⟩,⟨(R u4 Z1822 4),(R Z5723 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6884,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3776,Z7654,(R u65 Z421 65)⟩,⟨Z1231,(R (R Z5246 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2040,Z6077,Z2040,Z2040⟩,⟨(R u128 Z2893 128),Z7004,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z695 78),Z4178,(R Z7785 u52 52),(R u78 Z695 78)⟩,⟨Z1375,(R (R Z5440 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R u57 Z3013 57),Z7137,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7285 u52 52),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4460 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1597,(R (R Z5627 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2602,Z6751,Z2602,Z2602⟩⟩,⟨⟨(R Z250 u14 14),Z3602,(R Z7508 u110 110),(R Z250 u14 14)⟩,⟨Z1137,Z4720,Z1137,Z1137⟩,⟨Z1865,(R Z5783 u106 106),Z1865,Z1865⟩,⟨(R u117 Z2751 117),Z6909,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3828,(R Z7695 u52 52),(R u15 Z512 15)⟩,⟨(R u121 Z1277 121),Z5284,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),Z6146,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2918 57),Z7028,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z4262 u32 32) u96 96),(R Z7812 u110 110),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1403,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1403,Z1403⟩,⟨(R u112 Z2285 112),(R Z6518 u110 110),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R Z7168 u52 52) u110 110),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3460,Z7425,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z4492,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1720,(R (R Z5649 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2658,Z6800,Z2658,Z2658⟩⟩,⟨⟨(R Z328 u79 79),Z3677,(R (R Z7562 u52 52) u110 110),(R Z328 u79 79)⟩,⟨Z1167,(R (R Z5118 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1939,Z5868,Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R Z6942 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,Z7720,(R u4 Z560 4)⟩,⟨Z1319,(R (R Z5350 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2154,Z6222,Z2154,Z2154⟩,⟨(R u121 Z2939 121),Z7073,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z879,(R Z4326 u103 103),(R (R Z7844 u52 52) u110 110),Z879⟩,⟨(R Z1442 u96 96),(R Z5536 u103 103),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2356,(R Z6562 u52 52),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7212,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3501,(R Z7449 u110 110),(R u4 Z155 4)⟩,⟨Z1087,(R Z4566 u106 106),Z1087,Z1087⟩,⟨(R Z1764 u106 106),(R Z5669 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2710,Z6839,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z365 68),Z3726,(R Z7608 u110 110),(R u68 Z365 68)⟩,⟨Z1192,Z5179,Z1192,Z1192⟩,⟨(R Z1975 u110 110),Z6002,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),(R Z6980 u52 52),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z3922 u32 32) u96 96),Z7749,(R u78 (R u77 Z632 77) 78)⟩,⟨Z1343,Z5406,Z1343,Z1343⟩,⟨Z2219,(R Z6342 u52 52),Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z7112,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z914,Z4398,Z914,Z914⟩,⟨Z1500,(R (R Z5590 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u112 Z2430 112),(R Z6646 u52 52),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u128 Z3199 128),Z7242,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u112 Z3304 112) 128),Z7266,(R u1 Z15 1)⟩,⟨Z966,(R (R Z4445 u32 32) u96 96),Z966,Z966⟩,⟨(R u15 Z1565 15),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6725,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3581,(R Z7477 u52 52),(R u1 Z176 1)⟩,⟨Z1122,Z4644,Z1122,Z1122⟩,⟨(R u4 Z1833 4),(R Z5738 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6892,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3784,Z7661,(R u65 Z428 65)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R Z2056 u48 48),Z6089,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,Z7009,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z712 15),Z4198,(R Z7791 u110 110),(R u15 Z712 15)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7145,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z7399,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4464 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2609,Z6756,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z262 78),Z3632,Z7516,(R u78 Z262 78)⟩,⟨Z1154,(R (R Z5060 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u53 Z1885 53),Z5792,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),(R Z6913 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z535,Z3835,Z7700,Z535⟩,⟨Z1288,(R (R Z5314 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7038,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4290,(R Z7821 u52 52),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1415 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2300,Z6534,Z2300,Z2300⟩,⟨Z3086,Z7192,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,(R Z7432 u52 52),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z4510,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1734,(R (R Z5653 u103 103) u106 106),Z1734,Z1734⟩,⟨Z2663,Z6818,Z2663,Z2663⟩⟩,⟨⟨Z334,Z3686,Z7575,Z334⟩,⟨Z1175,(R (R Z5123 u32 32) u96 96),Z1175,Z1175⟩,⟨Z1949,Z5923,Z1949,Z1949⟩,⟨(R u117 Z2787 117),Z6953,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R Z7727 u110 110),(R u4 Z566 4)⟩,⟨Z1327,(R (R Z5363 u103 103) u106 106),Z1327,Z1327⟩,⟨Z2161,Z6298,Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z888,Z4345,Z888,Z888⟩,⟨(R Z1446 u96 96),(R Z5550 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2401,(R Z6588 u110 110),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7225 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3531,Z7455,(R u68 Z160 68)⟩,⟨Z1098,(R Z4584 u106 106),Z1098,Z1098⟩,⟨Z1782,Z5679,Z1782,Z1782⟩,⟨Z2716,Z6853,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z372 68),Z3732,(R Z7625 u52 52),(R u68 Z372 68)⟩,⟨Z1205,(R (R Z5209 u32 32) u96 96),Z1205,Z1205⟩,⟨Z1982,Z6018,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z6986,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u77 Z644 77),Z4134,Z7760,(R u77 Z644 77)⟩,⟨Z1355,(R (R Z5418 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨(R u121 Z2977 121),Z7120,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z924,(R (R Z4422 u32 32) u96 96),Z924,Z924⟩,⟨Z1518,(R (R Z5595 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u112 Z2485 112),Z6662,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3233 u64 64),(R Z7246 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z7273,(R u65 Z21 65)⟩,⟨Z970,(R (R Z4450 u32 32) u96 96),Z970,Z970⟩,⟨(R u15 Z1569 15),(R (R Z5617 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,Z6734,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3586,(R Z7483 u110 110),(R u65 Z208 65)⟩,⟨Z1126,Z4682,Z1126,Z1126⟩,⟨(R u68 Z1853 68),(R Z5750 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6899 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3792,(R Z7682 u110 110),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5263 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u128 Z2902 128),(R Z7014 u52 52),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4204 u32 32) u96 96),Z7800,(R u15 Z722 15)⟩,⟨Z1389,(R Z5464 u106 106),Z1389,Z1389⟩,⟨(R Z2264 u48 48),(R Z6478 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3038 121),Z7149,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3412,Z7403,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4468 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6781,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z3639,Z7525,Z270⟩,⟨Z1158,(R Z5078 u106 106),Z1158,Z1158⟩,⟨(R u117 Z1907 117),Z5813,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6933,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3841,Z7706,(R Z544 u79 79)⟩,⟨Z1302,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1302,Z1302⟩,⟨Z2137,Z6196,Z2137,Z2137⟩,⟨(R u121 Z2930 121),Z7045,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4310,(R Z7830 u52 52),(R u65 Z840 65)⟩,⟨Z1422,(R (R Z5520 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2320 u13 13),Z6545,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3092,Z7196,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3473,Z7437,(R u4 Z143 4)⟩,⟨(R u117 Z1065 117),(R Z4524 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1739,(R Z5660 u103 103),Z1739,Z1739⟩,⟨Z2696,(R Z6825 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3707,(R Z7584 u110 110),(R u4 Z341 4)⟩,⟨Z1179,(R Z5127 u103 103),Z1179,Z1179⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨(R u53 Z2807 53),Z6964,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,Z7735,(R u68 Z581 68)⟩,⟨Z1331,(R Z5373 u106 106),Z1331,Z1331⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R u57 Z2948 57),Z7087,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z895,Z4364,Z895,Z895⟩,⟨(R Z1471 u13 13),Z5560,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2415,Z6610,Z2415,Z2415⟩,⟨Z3177,Z7232,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z7459 u52 52),(R u68 Z164 68)⟩,⟨Z1104,Z4604,Z1104,Z1104⟩,⟨Z1799,Z5695,Z1799,Z1799⟩,⟨(R u53 Z2722 53),Z6866,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3738,Z7634,(R u68 Z379 68)⟩,⟨Z1211,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1211,Z1211⟩,⟨Z1998,Z6042,Z1998,Z1998⟩,⟨Z2859,(R Z6990 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4142,Z7770,(R u78 (R u77 Z680 77) 78)⟩,⟨Z1364,(R (R Z5431 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2228,(R Z6386 u110 110),Z2228,Z2228⟩,⟨Z2999,(R Z7126 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z940,(R (R (R Z4428 u32 32) u96 96) u103 103),Z940,Z940⟩,⟨(R u78 Z1532 78),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2489 112),Z6678,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u128 Z3243 128),Z7251,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7257,(R u1 Z8 1)⟩,⟨Z945,(R (R Z4433 u32 32) u96 96),Z945,Z945⟩,⟨(R u78 Z1543 78),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6702 u52 52),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3550,Z7468,(R u68 Z169 68)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R Z1816 u103 103),(R (R Z5716 u103 103) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2727 53),(R Z6876 u52 52),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3756,Z7643,(R u1 Z396 1)⟩,⟨Z1224,(R (R Z5243 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2033,Z6065,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z7001,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4170,Z7779,(R u78 Z689 78)⟩,⟨Z1372,(R (R Z5437 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨(R u57 Z3010 57),(R Z7133 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z7280,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4456 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1590,(R (R Z5623 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2599,Z6745,Z2599,Z2599⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3595,Z7502,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1131,Z4704,Z1131,Z1131⟩,⟨(R u68 Z1862 68),(R Z5757 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3823,Z7692,(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5272 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6134,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z7024,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),Z4254,(R Z7808 u110 110),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1394,Z5500,Z1394,Z1394⟩,⟨(R u112 Z2274 112),Z6498,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3073 u52 52) u64 64),Z7160,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,Z7418,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1036 53),Z4480,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u65 Z1703 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z6791 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z290 15),Z3651,(R Z7553 u110 110),(R u15 Z290 15)⟩,⟨Z1164,(R (R Z5115 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1935,Z5831,Z1935,Z1935⟩,⟨(R u117 Z2780 117),Z6938,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3861,Z7715,(R u4 Z554 4)⟩,⟨Z1315,(R (R Z5347 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2147,Z6214,Z2147,Z2147⟩,⟨(R u121 Z2936 121),Z7070,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4320 u32 32) u96 96),(R (R Z7838 u52 52) u110 110),(R u65 Z854 65)⟩,⟨Z1435,Z5531,Z1435,Z1435⟩,⟨(R Z2342 u110 110),(R Z6554 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3098,Z7204,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3495,(R Z7442 u52 52),(R u4 Z152 4)⟩,⟨Z1077,(R Z4552 u103 103),Z1077,Z1077⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨Z2705,Z6833,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z352 4),Z3719,(R Z7601 u110 110),(R u4 Z352 4)⟩,⟨Z1185,Z5164,Z1185,Z1185⟩,⟨(R Z1972 u110 110),Z5990,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2818 53),Z6976,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3885,Z7743,(R u68 Z592 68)⟩,⟨Z1339,(R Z5381 u106 106),Z1339,Z1339⟩,⟨Z2215,(R Z6334 u110 110),Z2215,Z2215⟩,⟨(R u57 Z2953 57),Z7107,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z908,Z4374,Z908,Z908⟩,⟨(R u77 Z1485 77),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u15 Z2420 15),Z6634,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3182 u64 64),Z7239,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u112 Z3296 112) 128),Z7262,(R u1 Z12 1)⟩,⟨Z958,(R (R Z4438 u32 32) u96 96),Z958,Z958⟩,⟨(R Z1548 u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6720,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3575,Z7474,(R u68 Z173 68)⟩,⟨Z1119,Z4634,Z1119,Z1119⟩,⟨(R u4 Z1825 4),(R Z5724 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6886,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3778,Z7655,(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R Z5247 u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2042,Z6078,Z2042,Z2042⟩,⟨(R u128 Z2894 128),(R Z7005 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4182,(R Z7787 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1377,(R (R Z5441 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2239,(R Z6434 u110 110),Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z7140,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7287 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z4461 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5628 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2606,Z6753,Z2606,Z2606⟩⟩,⟨⟨Z251,Z3604,(R Z7510 u52 52),Z251⟩,⟨Z1146,Z4724,Z1146,Z1146⟩,⟨Z1871,(R Z5785 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6910,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z517,Z3829,Z7697,Z517⟩,⟨(R u121 Z1279 121),Z5289,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6150,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R Z7031 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z758,(R (R Z4263 u32 32) u96 96),(R (R Z7813 u52 52) u110 110),Z758⟩,⟨Z1404,(R (R Z5512 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u112 Z2287 112),(R Z6519 u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u128 Z3083 128),(R Z7170 u52 52),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3464,Z7428,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z4500,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1724,(R (R Z5650 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2660,(R Z6802 u110 110),Z2660,Z2660⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3682,(R Z7564 u52 52),(R (R Z329 u79 79) u103 103)⟩,⟨Z1169,(R (R Z5119 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1942,Z5871,Z1942,Z1942⟩,⟨(R u117 Z2784 117),Z6943,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,(R Z7723 u110 110),(R u4 Z561 4)⟩,⟨Z1322,(R (R Z5351 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2157,Z6224,Z2157,Z2157⟩,⟨(R u121 Z2941 121),Z7076,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z882,(R Z4330 u106 106),Z882,Z882⟩,⟨(R Z1443 u96 96),(R Z5538 u103 103),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2365,Z6570,Z2365,Z2365⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7217,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3503,Z7450,(R u4 Z156 4)⟩,⟨Z1088,(R Z4572 u106 106),Z1088,Z1088⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨Z2713,(R Z6846 u52 52),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z366 68),Z3727,Z7615,(R u68 Z366 68)⟩,⟨Z1195,Z5182,Z1195,Z1195⟩,⟨(R Z1976 u110 110),Z6006,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),Z6982,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4122,Z7751,(R u78 (R u77 Z633 77) 78)⟩,⟨Z1344,Z5413,Z1344,Z1344⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨(R u121 Z2973 121),(R Z7114 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z915,Z4406,Z915,Z915⟩,⟨Z1505,(R (R Z5592 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u112 Z2433 112),Z6654,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3209 u110 110),Z7243,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u112 Z3307 112) 128),(R Z7268 u110 110),(R u1 Z16 1)⟩,⟨Z967,(R (R Z4446 u32 32) u96 96),Z967,Z967⟩,⟨Z1566,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6728,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3582,(R Z7479 u110 110),(R u65 Z202 65)⟩,⟨Z1123,Z4648,Z1123,Z1123⟩,⟨(R u4 Z1836 4),(R Z5745 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6895,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3786,(R Z7663 u110 110),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1239 57),(R (R Z5258 u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2067 112),Z6090,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 Z2899 128),Z7010,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4201 u32 32) u96 96),(R (R Z7792 u52 52) u110 110),(R u15 Z713 15)⟩,⟨Z1386,(R Z5455 u103 103),Z1386,Z1386⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨(R u121 Z3029 121),Z7146,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7400,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z4465 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2610,Z6759,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z263 78),Z3633,(R Z7518 u110 110),(R u78 Z263 78)⟩,⟨Z1155,(R (R Z5075 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u53 Z1888 53),Z5795,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6914,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3837,(R Z7701 u110 110),(R Z540 u79 79)⟩,⟨Z1290,(R (R Z5327 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u121 Z2126 121),Z6182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z7042,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z811,Z4294,Z7824,Z811⟩,⟨Z1418,(R (R Z5517 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2316,Z6537,Z2316,Z2316⟩,⟨(R u128 Z3089 128),Z7193,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,Z7434,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z4512,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1735,(R Z5654 u103 103),Z1735,Z1735⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3690,(R Z7576 u52 52),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z5124 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1951,Z5954,Z1951,Z1951⟩,⟨(R u117 Z2788 117),(R Z6957 u52 52),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R (R Z7728 u52 52) u110 110),(R u68 Z574 68)⟩,⟨Z1328,(R Z5364 u103 103),Z1328,Z1328⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7080 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z891,Z4346,Z891,Z891⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨Z2412,(R Z6594 u52 52),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7227,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,Z7456,(R u68 Z161 68)⟩,⟨Z1100,(R Z4586 u106 106),Z1100,Z1100⟩,⟨Z1787,Z5681,Z1787,Z1787⟩,⟨Z2717,Z6858,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z373 68),Z3733,(R Z7627 u110 110),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1984,(R Z6022 u52 52),Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6987,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4137 u32 32) u96 96),(R Z7763 u110 110),(R u77 Z645 77)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z7122,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z926,(R (R Z4424 u32 32) u96 96),Z926,Z926⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5596 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6666 u52 52),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨(R Z3234 u64 64),Z7248,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7275,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z4452 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u15 Z1570 15),(R (R Z5619 u32 32) u96 96),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2581 u52 52),Z6740,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3589,(R (R Z7484 u52 52) u110 110),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1127,Z4690,Z1127,Z1127⟩,⟨(R u68 Z1854 68),(R Z5752 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6902,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3801,(R (R Z7683 u52 52) u110 110),(R Z462 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5266 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2073 112),Z6118,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u128 Z2903 128),(R Z7018 u110 110),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4214 u106 106),(R Z7801 u52 52),(R u15 Z723 15)⟩,⟨Z1390,Z5476,Z1390,Z1390⟩,⟨Z2266,(R Z6486 u52 52),Z2266,Z2266⟩,⟨(R u121 Z3039 121),(R Z7150 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3413,(R Z7407 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4470 u103 103),Z1023,Z1023⟩,⟨(R u65 Z1692 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6782,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u78 Z274 78),Z3641,(R Z7527 u110 110),(R u78 Z274 78)⟩,⟨Z1160,Z5080,Z1160,Z1160⟩,⟨(R u117 Z1914 117),Z5816,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6934,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3854,Z7707,(R Z545 u79 79)⟩,⟨Z1305,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1305,Z1305⟩,⟨Z2138,Z6197,Z2138,Z2138⟩,⟨(R u121 Z2931 121),Z7047,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4312,(R Z7833 u110 110),(R u65 Z843 65)⟩,⟨Z1423,(R Z5521 u103 103),Z1423,Z1423⟩,⟨(R Z2321 u13 13),Z6546,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3094,Z7197,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3488,Z7438,(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4530 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1741,(R Z5661 u103 103),Z1741,Z1741⟩,⟨Z2698,(R Z6827 u52 52),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z3710,Z7585,(R u4 Z345 4)⟩,⟨Z1180,Z5132,Z1180,Z1180⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z6967 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3881,Z7736,(R u68 Z586 68)⟩,⟨Z1335,(R Z5376 u106 106),Z1335,Z1335⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨(R u57 Z2949 57),Z7089,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z897,(R (R Z4369 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1472 u13 13),Z5564,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u15 Z2416 15),(R Z6614 u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3178,(R Z7234 u110 110),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3543,Z7461,(R u68 Z165 68)⟩,⟨Z1105,Z4606,Z1105,Z1105⟩,⟨Z1805,Z5700,Z1805,Z1805⟩,⟨(R u53 Z2723 53),Z6871,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z384,Z3739,Z7635,Z384⟩,⟨Z1212,(R (R Z5238 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2000,Z6050,Z2000,Z2000⟩,⟨Z2875,Z6992,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4143,Z7771,(R u78 (R u77 Z681 77) 78)⟩,⟨Z1367,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1367,Z1367⟩,⟨Z2230,(R Z6394 u52 52),Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z7128,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z941,(R (R (R Z4429 u32 32) u96 96) u106 106),Z941,Z941⟩,⟨Z1533,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1533,Z1533⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6682 u52 52),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨(R u128 Z3244 128),Z7252,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3292 128),Z7259,(R u1 Z9 1)⟩,⟨Z952,(R (R Z4434 u32 32) u96 96),Z952,Z952⟩,⟨Z1544,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1544,Z1544⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6714,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3566,Z7469,(R u68 Z170 68)⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨(R Z1817 u103 103),(R Z5720 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6878 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R Z7648 u110 110),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2034,Z6070,Z2034,Z2034⟩,⟨(R (R Z2885 u52 52) u64 64),Z7002,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4171,(R Z7783 u110 110),(R u78 Z690 78)⟩,⟨Z1373,(R (R Z5438 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u57 Z3011 57),Z7134,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7281 u52 52),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4457 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1592,(R (R Z5624 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2600,(R Z6746 u52 52),Z2600,Z2600⟩⟩,⟨⟨Z228,Z3596,Z7503,Z228⟩,⟨Z1134,Z4714,Z1134,Z1134⟩,⟨(R u68 Z1863 68),(R Z5759 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),Z6907,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3826,(R Z7693 u110 110),Z493⟩,⟨(R u121 Z1274 121),(R Z5273 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),(R Z7025 u52 52),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),Z4258,Z7809,(R u15 (R Z729 u13 13) 15)⟩,⟨Z1396,(R (R Z5509 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u112 Z2275 112),Z6502,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7161 u52 52),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3422,(R Z7421 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4482,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1706,(R (R Z5647 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2648,Z6795,Z2648,Z2648⟩⟩,⟨⟨(R u15 Z301 15),Z3671,Z7554,(R u15 Z301 15)⟩,⟨Z1165,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1165,Z1165⟩,⟨Z1937,Z5834,Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z6940,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3862,(R Z7716 u52 52),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z5348 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2149,(R Z6217 u110 110),Z2149,Z2149⟩,⟨(R u121 Z2937 121),Z7071,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z859,Z4322,(R Z7840 u52 52),Z859⟩,⟨Z1436,(R (R Z5532 u103 103) u106 106),Z1436,Z1436⟩,⟨Z2353,Z6557,Z2353,Z2353⟩,⟨Z3102,Z7205,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,Z7444,(R u4 Z153 4)⟩,⟨Z1081,(R Z4556 u106 106),Z1081,Z1081⟩,⟨(R Z1762 u106 106),(R Z5667 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2707,(R Z6835 u110 110),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z353 4),Z3721,Z7602,(R u4 Z353 4)⟩,⟨Z1186,Z5170,Z1186,Z1186⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨(R u53 Z2819 53),(R Z6978 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,Z3886,(R Z7744 u110 110),Z595⟩,⟨Z1340,Z5386,Z1340,Z1340⟩,⟨Z2216,Z6338,Z2216,Z2216⟩,⟨(R u57 Z2954 57),Z7108,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z911,(R Z4378 u103 103),Z911,Z911⟩,⟨(R u77 Z1487 77),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u15 Z2421 15),(R Z6638 u110 110),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3183,Z7240,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u112 Z3298 112) 128),(R Z7263 u52 52),(R u1 Z13 1)⟩,⟨Z961,(R (R Z4439 u32 32) u96 96),Z961,Z961⟩,⟨Z1553,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6722,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3577,(R Z7475 u110 110),(R u68 Z174 68)⟩,⟨Z1120,Z4636,Z1120,Z1120⟩,⟨(R u4 Z1827 4),(R Z5728 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6889,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3780,(R Z7656 u110 110),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1233 u96 96),(R Z5248 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2052 u48 48),Z6082,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2895,Z7006,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z710 15),Z4187,Z7788,(R u15 Z710 15)⟩,⟨Z1379,(R (R Z5442 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2240,(R Z6442 u52 52),Z2240,Z2240⟩,⟨(R u57 Z3015 57),(R Z7141 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R (R Z7288 u52 52) u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R (R Z4462 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1601 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2607,Z6754,Z2607,Z2607⟩⟩,⟨⟨(R Z254 u14 14),Z3613,Z7513,(R Z254 u14 14)⟩,⟨Z1151,Z4730,Z1151,Z1151⟩,⟨(R u53 Z1874 53),(R Z5787 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6911,Z2753,Z2753⟩⟩,⟨⟨Z523,Z3830,Z7698,Z523⟩,⟨(R u121 Z1280 121),Z5291,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z6154 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R (R Z7032 u52 52) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4264 u32 32) u96 96),(R Z7819 u110 110),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1409,(R (R Z5513 u32 32) u96 96),Z1409,Z1409⟩,⟨(R Z2292 u106 106),(R Z6526 u52 52),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3084 128),Z7190,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3465,(R Z7430 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z4502,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1726,(R (R Z5651 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2661,Z6812,Z2661,Z2661⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3683,Z7568,(R (R Z332 u79 79) u103 103)⟩,⟨Z1172,(R (R Z5121 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1945,Z5899,Z1945,Z1945⟩,⟨(R u117 Z2785 117),(R Z6944 u52 52),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,Z7724,(R u4 Z563 4)⟩,⟨Z1325,(R Z5352 u103 103),Z1325,Z1325⟩,⟨Z2159,(R Z6226 u52 52),Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z885,(R Z4332 u106 106),Z885,Z885⟩,⟨Z1444,(R Z5540 u103 103),Z1444,Z1444⟩,⟨(R (R Z2370 u14 14) u48 48),Z6578,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7220,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z7451 u52 52),(R u4 Z157 4)⟩,⟨Z1090,(R Z4576 u106 106),Z1090,Z1090⟩,⟨Z1770,(R Z5671 u106 106),Z1770,Z1770⟩,⟨Z2714,Z6850,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z367 68),Z3729,Z7620,(R u68 Z367 68)⟩,⟨Z1198,(R (R Z5195 u32 32) u96 96),Z1198,Z1198⟩,⟨Z1978,Z6010,Z1978,Z1978⟩,⟨(R u117 Z2833 117),Z6983,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4126,(R Z7757 u52 52),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1346,Z5414,Z1346,Z1346⟩,⟨Z2221,Z6361,Z2221,Z2221⟩,⟨(R u121 Z2974 121),Z7118,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z916,Z4416,Z916,Z916⟩,⟨Z1507,(R (R Z5593 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2439,(R Z6658 u110 110),Z2439,Z2439⟩,⟨Z3211,(R Z7244 u110 110),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R Z3312 u96 96) 128),Z7269,(R u1 Z18 1)⟩,⟨Z968,(R (R Z4448 u32 32) u96 96),Z968,Z968⟩,⟨(R u15 Z1567 15),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6729 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3583,Z7480,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1124,Z4676,Z1124,Z1124⟩,⟨(R u68 Z1848 68),(R Z5746 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z6897 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3787,(R Z7674 u110 110),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1242 57),(R Z5259 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,(R Z6094 u52 52),Z2068,Z2068⟩,⟨(R u128 Z2900 128),(R Z7012 u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4202 u32 32) u96 96),(R Z7794 u52 52),(R u15 Z714 15)⟩,⟨Z1387,(R Z5458 u103 103),Z1387,Z1387⟩,⟨Z2256,Z6469,Z2256,Z2256⟩,⟨(R u121 Z3036 121),Z7147,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z7401,Z35⟩,⟨(R u68 Z1013 68),(R (R Z4466 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6761,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z268 78),Z3635,(R Z7520 u52 52),(R u78 Z268 78)⟩,⟨Z1156,Z5076,Z1156,Z1156⟩,⟨(R u117 Z1903 117),Z5810,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z6915 u52 52),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3839,Z7702,(R Z541 u79 79)⟩,⟨Z1299,(R Z5329 u103 103),Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6193,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z7043,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4302,(R Z7825 u52 52),(R u1 Z814 1)⟩,⟨(R Z1419 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2318 u13 13),Z6538,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u128 Z3090 128),Z7194,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,Z7435,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4518 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1736,(R Z5657 u103 103),Z1736,Z1736⟩,⟨Z2693,Z6821,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z339 4),Z3691,Z7579,(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5125 u32 32) u96 96),Z1177,Z1177⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u117 Z2789 117),Z6961,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,(R Z7730 u52 52),(R u68 Z577 68)⟩,⟨Z1329,(R Z5365 u103 103),Z1329,Z1329⟩,⟨Z2193,Z6309,Z2193,Z2193⟩,⟨Z2946,Z7083,Z2946,Z2946⟩⟩,⟨⟨Z892,Z4348,Z892,Z892⟩,⟨Z1469,Z5557,Z1469,Z1469⟩,⟨Z2413,Z6602,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7228,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,(R Z7457 u110 110),(R u68 Z162 68)⟩,⟨Z1101,(R Z4588 u106 106),Z1101,Z1101⟩,⟨Z1789,Z5682,Z1789,Z1789⟩,⟨Z2718,Z6860,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z377 68),Z3735,(R (R Z7628 u52 52) u110 110),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R (R Z5235 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1986,Z6030,Z1986,Z1986⟩,⟨(R u117 Z2847 117),(R Z6988 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R Z4138 u32 32) u96 96),(R (R Z7764 u52 52) u110 110),(R (R u77 Z651 77) u79 79)⟩,⟨Z1361,Z5425,Z1361,Z1361⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z935,(R (R (R Z4426 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5597 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u112 Z2487 112),(R Z6673 u110 110),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R Z3235 u64 64),Z7249,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R Z7276 u52 52),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R (R Z4453 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1571,(R (R Z5620 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2582 u52 52),Z6742,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3591,(R Z7486 u52 52),(R u65 Z213 65)⟩,⟨Z1128,Z4696,Z1128,Z1128⟩,⟨(R u68 Z1857 68),(R Z5753 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6903,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3803,Z7688,(R Z466 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5267 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2076 112),Z6126,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2904,Z7019,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z724 15),(R Z4216 u106 106),Z7803,(R u15 Z724 15)⟩,⟨Z1391,Z5478,Z1391,Z1391⟩,⟨(R Z2267 u48 48),Z6493,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3040 121),Z7155,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3415,Z7408,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4472 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1694 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6787,Z2639,Z2639⟩⟩,⟨⟨Z277,Z3642,(R Z7529 u52 52),Z277⟩,⟨Z1161,(R (R Z5089 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u117 Z1917 117),Z5823,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6935,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z3858,(R Z7708 u110 110),Z546⟩,⟨Z1308,(R (R Z5343 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨(R u121 Z2932 121),Z7048,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4314,Z7834,(R u65 Z845 65)⟩,⟨Z1424,(R Z5522 u106 106),Z1424,Z1424⟩,⟨(R u77 Z2334 77),Z6549,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u128 Z3095 128),(R Z7198 u110 110),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,Z7439,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4538 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1744,(R Z5662 u103 103),Z1744,Z1744⟩,⟨Z2699,Z6829,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z346 4),Z3712,(R Z7586 u52 52),(R u4 Z346 4)⟩,⟨Z1181,Z5137,Z1181,Z1181⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z6968,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3882,(R Z7737 u110 110),(R u68 Z587 68)⟩,⟨Z1336,(R Z5378 u106 106),Z1336,Z1336⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R Z7091 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z899,(R (R Z4370 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1473 u13 13),Z5572,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u15 Z2417 15),Z6618,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3179 u64 64),Z7235,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3546,Z7462,(R u68 Z166 68)⟩,⟨Z1107,Z4608,Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5701,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2724 53),(R Z6872 u52 52),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3741,(R Z7639 u110 110),Z387⟩,⟨Z1215,(R (R Z5239 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2001,Z6054,Z2001,Z2001⟩,⟨(R (R Z2880 u52 52) u64 64),Z6995,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z4152 u106 106),(R Z7772 u110 110),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1368,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1368,Z1368⟩,⟨Z2232,Z6409,Z2232,Z2232⟩,⟨(R u57 Z3001 57),Z7129,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z942,(R (R (R Z4430 u32 32) u96 96) u106 106),Z942,Z942⟩,⟨(R u78 Z1534 78),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6690 u110 110),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨(R u128 Z3245 128),(R Z7253 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40422 ok40422)
