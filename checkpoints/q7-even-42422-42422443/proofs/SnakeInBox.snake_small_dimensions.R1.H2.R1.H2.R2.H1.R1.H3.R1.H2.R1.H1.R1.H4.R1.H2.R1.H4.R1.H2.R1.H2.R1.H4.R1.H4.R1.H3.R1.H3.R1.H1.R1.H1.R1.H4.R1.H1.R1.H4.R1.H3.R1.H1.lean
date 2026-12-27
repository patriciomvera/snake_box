import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s26869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963857190736281630) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 126457528238156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1044938477039058956) (lf 13758980291) (lf 13758980291)) (lf 17248936145)) (node (node (lf 1646745) (lf 963882479369502796) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 1022413881831981068) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 846773496901402644) (lf 14027448465) (lf 14027448465)) (lf 13872496543862660726840)) (node (node (lf 3422740499) (lf 918833285130780700) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995749) (lf 140752723329050) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810637) (lf 936852086921494554) (lf 1810637) (lf 1810637)) (lf 3293463)) (node (node (lf 51129237069845) (lf 1144001175227400222) (lf 51129237069845) (lf 51129237069845)) (node (lf 139650796044462) (lf 1022435875957178438) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 990893079400251448) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 1204359) (lf 94566926450732) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 139652339056726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 1153002877996924942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1153052362061512880)) (node (node (lf 13624270987) (lf 1144027564110495822) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1022418280012775438) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960776175764) (lf 140750106034196) (lf 120960776175764) (lf 120960776175764)) (lf 14093884496544902529118)) (node (node (lf 810731505810817156) (lf 1008908577555300380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639529) (lf 1022424878693253158) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 140750106165284) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 52228882915351) (lf 8265060173910305767468) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681079912863791333380) (lf 140752723869788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 108864268386374) (lf 909411) (lf 909411)) (lf 3252619))) (node (node (node (lf 1613957) (lf 963869285229969460) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 9298077849736501100602) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 7010591488410552565774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023651)) (node (node (lf 81604190059559036492267526) (lf 125352379449351) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 124807187431444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118761685827734) (lf 846767999477399574) (lf 118761685827734) (lf 118761685827734)) (lf 3227907)) (node (node (lf 3825410071) (lf 125352379449372) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 140752723509296) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589619408) (lf 140750106263600) (lf 140752589619408) (lf 140752589619408)) (lf 3522881)) (node (node (lf 6509813789) (lf 927837188803641390) (lf 6509813789) (lf 6509813789)) (node (lf 127007486173379) (lf 666609716973174796) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 7969930296323065118788) (lf 8389501029) (lf 8389501029)) (lf 3408255))) (node (node (node (lf 335897) (lf 15301910628) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 1135020364117508174) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656582) (lf 990869989656068110) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2007221)) (node (node (lf 139277) (lf 1035914782559158300) (lf 139277) (lf 139277)) (node (lf 3557187603) (lf 1022435872735952918) (lf 3557187603) (lf 3557187603)) (node (lf 14832722075) (lf 891795195900248086) (lf 14832722075) (lf 14832722075)) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 126454441230366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138551150198956) (lf 124809066807384) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 990895284463304760) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 8486430114392524308532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 8117306059743079727116) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 990910671586295896) (lf 7449927759) (lf 7449927759)) (lf 1105948)))) (node (node (node (node (lf 286727) (lf 1134993976442454046) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 117661569302606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695947) (lf 1153025967607234572) (lf 1695947) (lf 1695947)) (lf 15906709713)) (node (node (lf 1006739467) (lf 1026932874287022156) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1022425976460066828) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 7010591491709087449108) (lf 15101206729) (lf 15101206729)) (lf 1007675)) (node (node (lf 12013707411) (lf 98964099989532) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 124807187562532) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980353229) (lf 140750106083354) (lf 16980353229) (lf 16980353229)) (lf 3244315)) (node (node (lf 6241361933) (lf 8264952087519248678956) (lf 6241361933) (lf 6241361933)) (node (lf 516153) (lf 140752723689542) (lf 516153) (lf 516153)) (node (lf 66527500738601) (lf 882809993186279486) (lf 66527500738601) (lf 66527500738601)) (lf 3211625))) (node (node (node (lf 1335443) (lf 11678031918) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 138553498501216) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 7010438366023221690382) (lf 121509793849485) (lf 121509793849485)) (lf 958547)) (node (node (lf 1155085) (lf 117656670634070) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 1022431474152505358) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 1153029266679037972) (lf 1761367) (lf 1761367)) (lf 115457101795695841518534718)) (node (node (lf 10256777027746147745798) (lf 963882476215304220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416614552) (lf 1044959919260631078) (lf 12416614552) (lf 12416614552)) (node (lf 6510338129) (lf 990895283255345190) (lf 6510338129) (lf 6510338129)) (lf 3309873)) (node (node (lf 52231030431767) (lf 112161863598126) (lf 52231030431767) (lf 52231030431767)) (node (lf 13758963909) (lf 6789041407241773760524) (lf 13758963909) (lf 13758963909)) (node (lf 1958125) (lf 114361826525264) (lf 1958125) (lf 1958125)) (lf 3449251))) (node (node (node (lf 319495) (lf 1026919677798285319) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 9372080998813587701818) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 855787292823371790) (lf 52232238784583) (lf 52232238784583)) (lf 2007157)) (node (node (lf 113810124972175) (lf 126451891093511) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 1022431474555158548) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7010591492808599076886) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 5972893717) (lf 138546787581980) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221098) (lf 1022421581366280248) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892579) (lf 1153029268558086192) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 237593) (lf 8486511175887282241582) (lf 237593) (lf 237593)) (node (lf 8486430125394151096454) (lf 6493947545257412608012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 1153042464039993412) (lf 8389500973) (lf 8389500973)) (lf 123154228576263))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1144031961552978006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416623758) (lf 6789077440436839301140) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121147479)) (node (node (lf 663569) (lf 918828887084204060) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 1022407285701640218) (lf 12148170915) (lf 12148170915)) (node (lf 14765605018) (lf 6494001596149522546714) (lf 14765605018) (lf 14765605018)) (lf 3260687)) (node (node (lf 102815008776339) (lf 7896125284738862252062) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 17181728956) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 8117423177522647384120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211609)) (node (node (lf 55528894308389) (lf 113262180548666) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 1153018271025725452) (lf 14027399367) (lf 14027399367)) (lf 7449731119) (lf 126452763508764)))) (node (node (node (node (lf 548875) (lf 810742499852582956) (lf 548875) (lf 548875)) (node (lf 10846892702916925472774) (lf 13825409102) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 1153035863212032012) (lf 1679437) (lf 1679437)) (lf 17248886993)) (node (node (lf 5033287691) (lf 1135019265209892940) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 124803965763596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443482329) (lf 828743701605318676) (lf 16443482329) (lf 16443482329)) (lf 1711436586065756252)) (node (node (lf 801725406134829203) (lf 14362001436) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 6936804533563976614036) (lf 1022431475628900388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332689936415) (lf 846773497975144484) (lf 53332689936415) (lf 53332689936415)) (lf 3244321)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1044959922079203408) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 990896384243367998) (lf 15638257865) (lf 15638257865)) (lf 3457387))) (node (node (node (lf 1089541) (lf 1035923580733145134) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 139653278580836) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 6789095451536813932558) (lf 121510062301325) (lf 121510062301325)) (lf 974899)) (node (node (lf 81000833945388945089052676) (lf 1026943869269082208) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 1044959917650018318) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 1153042460818767892) (lf 52232775720983) (lf 52232775720983)) (lf 140754603131070)) (node (node (lf 118208171532435) (lf 1008919572671741980) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 1022421580829409328) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 1153022671488221232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 105014031999119) (lf 125356003328046) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687899719) (lf 6493920523659648335884) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 120958896291932) (lf 1958115) (lf 1958115)) (lf 3391869))) (node (node (node (lf 1368199) (lf 1144013270325116980) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 9371909871923351961676) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 855762000834707470) (lf 52232104501263) (lf 52232104501263)) (lf 8389566565)) (node (node (lf 7600770206283894702214) (lf 139646903238776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 1044959918052671508) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987383320) (lf 891816090379272214) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260681)) (node (node (lf 10268893333) (lf 8264952079822667284510) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 1022435875017654328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 990888681353740336) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 7674539165976971395084) (lf 1646665) (lf 1646665)) (node (lf 1941709) (lf 140750776680518) (lf 1941709) (lf 1941709)) (lf 86870344319004))) (node (node (node (lf 1187973) (lf 17046757502) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292748) (lf 1144037459111116896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632502292552) (lf 846761402273316884) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 17114783975)) (node (node (lf 14026940559) (lf 1035922479140667420) (lf 14026940559) (lf 14026940559)) (node (lf 837768498751226002) (lf 1022418280818081818) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332555702301) (lf 7010591495007622332442) (lf 53332555702301) (lf 53332555702301)) (lf 3227925)) (node (node (lf 12550660251) (lf 927828392710619166) (lf 12550660251) (lf 12550660251)) (node (lf 8523341871) (lf 1022425980218163268) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288167) (lf 8117459206319666413624) (lf 135805324288167) (lf 135805324288167)) (lf 3244381)) (node (node (lf 88255274414891845003001860) (lf 126456320278586) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 8117396131735627300876) (lf 14564270277) (lf 14564270277)) (lf 1958063) (lf 139646903238684)))) (node (node (node (node (lf 1138821) (lf 927836090164428844) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 140746884366348) (lf 44535388872717) (lf 44535388872717)) (lf 1153052362330144976)) (node (node (lf 11476770955) (lf 1008919575289135182) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1022399588314824718) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443449493) (lf 972880883537870868) (lf 16443449493) (lf 16443449493)) (lf 141304224522429)) (node (node (lf 10182836929063844724740) (lf 983068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 140752723410980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 8117396144929766834212) (lf 69825364418591) (lf 69825364418591)) (lf 3195173)) (node (node (lf 6375596055) (lf 11543707692) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1044959922616074328) (lf 13624729795) (lf 13624729795)) (node (lf 1049465172316979368) (lf 107764756758596) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359091))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 16912449656) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1153012773601722382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111830139851395718072385586)) (node (node (lf 7527046280383705464964) (lf 1144037459580928096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 1022407285298987028) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 7010456384819777716246) (lf 119311441649815) (lf 119311441649815)) (lf 17249067233)) (node (node (lf 963857191877664902) (lf 1026943867054456860) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957843482) (lf 1022438073504071728) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345441489) (lf 972880885416919088) (lf 141302345441489) (lf 141302345441489)) (lf 3522875)) (node (node (lf 104464276209806) (lf 139649654702126) (lf 104464276209806) (lf 104464276209806)) (node (lf 98531217821735768226848774) (lf 7231790286609372577804) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 140753059151976) (lf 1859755) (lf 1859755)) (lf 3506557))) (node (node (node (lf 335879) (lf 13825515598) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 1144026463994839116) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 1153030365788028942) (lf 114912858267791) (lf 114912858267791)) (lf 2072821)) (node (node (lf 1187857) (lf 918821190502694940) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 124807187447830) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509721) (lf 140750106050582) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 14563877013) (lf 113260301500446) (lf 14563877013) (lf 14563877013)) (node (lf 139100905971885) (lf 140752723574840) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 855787295641944120) (lf 130307766132901) (lf 130307766132901)) (lf 3342663)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 6789140486433576091660) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 1153040265822011472) (lf 16980484301) (lf 16980484301)) (lf 98965106622492))) (node (node (node (lf 1253521) (lf 1135009369605242938) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 1022399588180606988) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 693635712783958036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 66527500640313)) (node (node (lf 1204243) (lf 11677319196) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530132) (lf 1022431474957811738) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492374438441746460) (lf 828747000140202010) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3162391)) (node (node (lf 1946378261) (lf 8486511167091189219358) (lf 1946378261) (lf 1946378261)) (node (lf 140200551866543) (lf 124807723860036) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394278) (lf 936849883871707192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 125905692565667) (lf 113263388508236) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 936852085981970444) (lf 15638143177) (lf 15638143177)) (lf 17114718415) (lf 918821194328277022))))) (node (node (node (node (node (lf 548869) (lf 1008893186875850782) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 13691191372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679563) (lf 140750105968652) (lf 1679563) (lf 1679563)) (lf 17248936113)) (node (node (lf 1646761) (lf 1008918475777507404) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 1022418279878557708) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 8117360107336654782484) (lf 15101206733) (lf 15101206733)) (lf 13872496542763149099064)) (node (node (lf 5570224147) (lf 1008905279020367900) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 1022408385884373028) (lf 103915996995733) (lf 103915996995733)) (node (lf 2072797) (lf 972880883940524058) (lf 2072797) (lf 2072797)) (lf 3326231)) (node (node (lf 51129237069837) (lf 95669054717996) (lf 51129237069837) (lf 51129237069837)) (node (lf 139650796044446) (lf 1022438074980466758) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500755017) (lf 1153042463234687032) (lf 66527500755017) (lf 66527500755017)) (lf 3457381))) (node (node (node (lf 1204363) (lf 1135001673023848492) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487942) (lf 125359358771296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947084) (lf 5682272792713718054926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153051262549885104)) (node (node (lf 11476885643) (lf 1008923973335646294) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 124807187382286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184308372) (lf 8117423157731438084116) (lf 134155184308372) (lf 134155184308372)) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 1026922976333217820) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 1022425978204897318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338141) (lf 1153018272770555942) (lf 6510338141) (lf 6510338141)) (lf 3375405)) (node (node (lf 52228882915343) (lf 9298167914032467279916) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940559313576148996) (lf 127558583386206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 140750777450566) (lf 909355) (lf 909355)) (lf 3375481))) (node (node (node (lf 1105927) (lf 1008905281503756340) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 9298086856935755857978) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 8117396132835138928654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603)) (node (node (lf 81605370651179753903570950) (lf 1135032459349426276) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 1022421578950361108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135254427492502) (lf 846773497035620374) (lf 135254427492502) (lf 135254427492502)) (lf 3416479)) (node (node (lf 5972893719) (lf 1144039658134208540) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 140749300523056) (lf 103916399583387) (lf 103916399583387)) (node (lf 827491) (lf 8117423173124600873008) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 6509813785) (lf 9298086850338686091310) (lf 6509813785) (lf 6509813785)) (node (lf 127008023044291) (lf 8559955859918876213260) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 8560226106682844512324) (lf 7315693645) (lf 7315693645)) (lf 3441023))) (node (node (node (lf 598041) (lf 15436128358) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 1144027563506466894) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 1153042460416114702) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023543)) (node (node (lf 3288473613) (lf 86869471903772) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 1022438071759241238) (lf 3959840803) (lf 3959840803)) (node (lf 1802442) (lf 936831192174034966) (lf 1802442) (lf 1802442)) (lf 3162383)) (node (node (lf 10404098780955983101962) (lf 10604183582) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1135011022429913260) (lf 124809335242844) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074083391570215076) (lf 103366441812024) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260753)) (node (node (lf 1351717) (lf 8412724202890844700724) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 6789194529629104635916) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1153042465382170712) (lf 7449927727) (lf 7449927727)) (lf 112159112134684)))) (node (node (node (node (lf 548871) (lf 1144001175697211422) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 123159127523406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893197963) (lf 7969876222341210996748) (lf 13893197963) (lf 13893197963)) (lf 17248919761)) (node (node (lf 1812045835) (lf 1035940073541779532) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 1022431474018287628) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 7674674278363839266836) (lf 15101206673) (lf 15101206673)) (lf 2072701)) (node (node (lf 10403111059) (lf 12482723868) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022421580024102948) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001999) (lf 855768597904474138) (lf 53332690001999) (lf 53332690001999)) (lf 3277083)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 1022435876628267088) (lf 516145) (lf 516145)) (node (lf 13282128667113555558440) (lf 891817192441036862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260777))) (node (node (node (lf 1597587) (lf 837765197128482862) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 139653010145376) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 8117243010447808053262) (lf 121510062301381) (lf 121510062301381)) (lf 958515)) (node (node (lf 42334217707533) (lf 117656804851798) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 1022435872199081998) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721043) (lf 8117459186528457113620) (lf 52232775721043) (lf 52232775721043)) (lf 141304358953151)) (node (node (lf 10256777031044749778950) (lf 1026932871938015260) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 101716906541208) (lf 140752723427366) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321753) (lf 140750106181670) (lf 6510321753) (lf 6510321753)) (lf 3375413)) (node (node (lf 87421577519247) (lf 113261375242286) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369609413) (lf 7674485122781442850828) (lf 15369609413) (lf 15369609413)) (node (lf 1941731) (lf 140751448539216) (lf 1941731) (lf 1941731)) (lf 3187075))) (node (node (node (lf 581639) (lf 1035926879268028468) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 9371873843126332932172) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 103363623239694) (lf 44535523106831) (lf 44535523106831)) (lf 8389599349)) (node (node (lf 113810124955787) (lf 1144040758250029158) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719405) (lf 1022435872601735188) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769431) (lf 828744801116946454) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 466969) (lf 139646433427484) (lf 466969) (lf 466969)) (node (lf 855787295844221082) (lf 1022424879901212728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859779) (lf 1153030368069730352) (lf 1859779) (lf 1859779)) (lf 3260741)) (node (node (lf 237585) (lf 9298167915131978907694) (lf 237585) (lf 237585)) (node (lf 8486466154191170060422) (lf 6789095450437302304780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 8117504250012521594950) (lf 7315497005) (lf 7315497005)) (lf 125353386082309))) (node (node (node (lf 1253511) (lf 17046683653) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 8486529217773582450784) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 846759203250028564) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800679)) (node (node (lf 5436219409) (lf 927836086473162780) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1022408385213284378) (lf 12148170899) (lf 12148170899)) (node (lf 1654938) (lf 846773497304055834) (lf 1654938) (lf 1654938)) (lf 3326223)) (node (node (lf 10671579283) (lf 918821193455861790) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 1022424880303865918) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 855785090578890808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)) (node (node (lf 55528894341157) (lf 117660227125306) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 846777894411108364) (lf 14564270279) (lf 14564270279)) (lf 1958119) (lf 8926461980)))) (node (node (node (node (lf 286739) (lf 11543814188) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 138552290541646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1153040261258608652) (lf 42336231399437) (lf 42336231399437)) (lf 17248886961)) (node (node (lf 5033385995) (lf 1144026464464650316) (lf 5033385995) (lf 5033385995)) (node (lf 8707709976289488486564) (lf 1044959917515800588) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832836757) (lf 1153022669609173012) (lf 14832836757) (lf 14832836757)) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 15033171996) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1022435873675477028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 7010555471708161441828) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 140752723771472) (lf 4765294659) (lf 4765294659)) (node (lf 15638257833) (lf 104466221875262) (lf 15638257833) (lf 15638257833)) (lf 3506539))) (node (node (node (lf 106501) (lf 1035923580867362862) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 15436021862) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 7010456380421731205134) (lf 130306155323533) (lf 130306155323533)) (lf 811091)) (node (node (lf 81000834017453136398098436) (lf 1026943867054456839) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 140752723230734) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 140747421237268) (lf 48934106488855) (lf 48934106488855)) (lf 140754603065534)) (node (node (lf 711652314142883974) (lf 113257751363612) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576050203) (lf 1022424879364341808) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961617) (lf 855787295105073200) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 855771350710796430) (lf 126455514972206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 6789068428839538032652) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 140752253845596) (lf 1958091) (lf 1958091)) (lf 3416479))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 8412724216084984234060) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300615) (lf 1153025967741452302) (lf 114912858300615) (lf 114912858300615)) (lf 8389566517)) (node (node (lf 7600842263877932630150) (lf 1144052852743716988) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 140752723279892) (lf 11879702697) (lf 11879702697)) (node (lf 15101272279) (lf 936852086653059094) (lf 15101272279) (lf 15101272279)) (lf 3293449)) (node (node (lf 12416393367) (lf 810734802398773278) (lf 12416393367) (lf 12416393367)) (node (lf 103916399665325) (lf 1022438074040942648) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 1153042462697816112) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 8117261023746805940236) (lf 4899528773) (lf 4899528773)) (node (lf 1941677) (lf 8117540284307098763344) (lf 1941677) (lf 1941677)) (lf 95666437472284))) (node (node (node (lf 1253509) (lf 927843786880041018) (lf 1253509) (lf 1253509)) (node (lf 11068532857727317475340) (lf 9372081019704308629600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 7010456383720266088468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114783959)) (node (node (lf 11879456909) (lf 94566053412892) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 828747002086359066) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 7674674281662374150170) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 12550627475) (lf 8265105202209998159902) (lf 12550627475) (lf 12550627475)) (node (lf 8523341855) (lf 1022431477776384068) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 1153030368606601272) (lf 128108608413863) (lf 128108608413863)) (lf 3342685)) (node (node (lf 88255274414894044227608580) (lf 12483231802) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 828739303558807564) (lf 15638012101) (lf 15638012101)) (lf 17114718439) (lf 774706006252159006)))) (node (node (node (node (lf 1204357) (lf 963864887183458348) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (node (lf 59929625501773) (lf 5682263785514463297550) (lf 59929625501773) (lf 59929625501773)) (lf 1153052362330144944)) (node (node (lf 13624254603) (lf 113258624122958) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1022401787338113038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832672917) (lf 990895282047385620) (lf 14832672917) (lf 14832672917)) (lf 1153060609204256988)) (node (node (lf 10182836931263069331460) (lf 16912449564) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424645268) (lf 1022413883576811558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364353055) (lf 1153022670682914852) (lf 69825364353055) (lf 69825364353055)) (lf 3309861)) (node (node (lf 4228112399) (lf 138550008840236) (lf 4228112399) (lf 4228112399)) (node (lf 1017924579749298371) (lf 140752723837016) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 909421) (lf 140750643232836) (lf 909421) (lf 909421)) (lf 3424627))) (node (node (node (lf 1155205) (lf 837768495663366196) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 17046683768) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 7674638246268285353998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023669)) (node (node (lf 918828891447050372) (lf 1144037459715145824) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 1022408384810631188) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804250415255) (lf 693636812295585814) (lf 135804250415255) (lf 135804250415255)) (lf 17249050849)) (node (node (lf 963857191810515078) (lf 1035951066443415580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124557991190806554) (lf 124806381682736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709823844560) (lf 990895283926433840) (lf 123709823844560) (lf 123709823844560)) (lf 3350935)) (node (node (lf 104464276177038) (lf 8264979110216524578862) (lf 104464276177038) (lf 104464276177038)) (node (lf 118211393167559) (lf 7305577262904345001996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 891817186132803646) (lf 1663147) (lf 1663147)) (lf 3539325))) (node (node (node (lf 598023) (lf 13825531982) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 8265105228598277226574) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967695) (lf 8117504219226196017166) (lf 131405666967695) (lf 131405666967695)) (lf 16980549813)) (node (node (lf 1140973581) (lf 927828389891653660) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 1022424877619511318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101272265) (lf 8117423158830949711894) (lf 15101272265) (lf 15101272265)) (lf 3244301)) (node (node (lf 14564139161) (lf 117658348077086) (lf 14564139161) (lf 14564139161)) (node (lf 103916332548268) (lf 124807321976894) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108474179749) (lf 891816092660973624) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 846766899294666764) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 990906273539784784) (lf 16980484269) (lf 16980484269)) (lf 229381))) (node (node (node (lf 1384593) (lf 1144016568860000314) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 1022401787203895308) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1153006176934510612) (lf 123709085573325) (lf 123709085573325)) (lf 13872496543863466164312)) (node (node (lf 1543675923) (lf 1026916379263352860) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 1022435873004388378) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843421) (lf 8560117997202043240474) (lf 1843421) (lf 1843421)) (lf 3211543)) (node (node (lf 1946378253) (lf 9371954882630858309662) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866527) (lf 1044959921273897028) (lf 140200551866527) (lf 140200551866527)) (node (lf 8781695141208057757862) (lf 1153035866164822072) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473761)) (node (node (lf 125906229436579) (lf 117661435084876) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 972880883000999948) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 918821194462494750))))) (node (node (node (node (node (lf 90119) (lf 1008893187010068510) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 138552156323916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 8117423153333391573004) (lf 13758980235) (lf 13758980235)) (lf 16040730801)) (node (node (lf 7379454317793767374980) (lf 1026932871938015237) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 124807187365900) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 1153018271562596372) (lf 123709085556881) (lf 123709085556881)) (lf 1024123)) (node (node (lf 10134659219) (lf 1026919677798285340) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1022413883442593828) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 990895282450038810) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 1946329101) (lf 783720901215895596) (lf 1946329101) (lf 1946329101)) (node (lf 139650795946142) (lf 124807858077766) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500754985) (lf 140749837156408) (lf 66527500754985) (lf 66527500754985)) (lf 3424615))) (node (node (node (lf 1335435) (lf 1144008872278605868) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 6789077437138304417806) (lf 121510062301387) (lf 121510062301387)) (lf 974965)) (node (node (lf 13624369291) (lf 1026938371845161046) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1022424877082640398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154915709076) (lf 855765299369590804) (lf 134154915709076) (lf 134154915709076)) (lf 14093884496544902398014)) (node (node (lf 10256524826167014998022) (lf 1035930175722176540) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716906541208) (lf 1022431475763118118) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690018385) (lf 1153022670817132582) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 52231030431771) (lf 8264952088618760306734) (lf 52231030431771) (lf 52231030431771)) (node (lf 13758931139) (lf 17181728862) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 972891881338503248) (lf 811051) (lf 811051)) (lf 3408249))) (node (node (node (lf 122887) (lf 1008905281637974068) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 9298122885732774887482) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 828740403070435342) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 81605370723245044590043142) (lf 1144039658604183652) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715618958) (lf 1022424877485293588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270018969750) (lf 1153018271696814102) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3514795)) (node (node (lf 204821) (lf 126451891093532) (lf 204821) (lf 204821)) (node (lf 105015911276715) (lf 103366441852984) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 1153025970023153712) (lf 843875) (lf 843875)) (lf 3178821)) (node (node (lf 253969) (lf 963865985822670894) (lf 253969) (lf 253969)) (node (lf 127008023109831) (lf 1153002877862707212) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 1153035866970128452) (lf 7315693613) (lf 7315693613)) (lf 3473791))) (node (node (node (lf 598057) (lf 1089656) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 9371954913417183887446) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 140747018584078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523817079)) (node (node (lf 5435957261) (lf 783720896249823260) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 124804636852246) (lf 3959840787) (lf 3959840787)) (node (lf 1802394) (lf 990874387702579222) (lf 1802394) (lf 1802394)) (lf 3211535)) (node (node (lf 10404224882845128286226) (lf 138549069316126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138551150149804) (lf 15235252318) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 1044938479991849016) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 55528357404707) (lf 8486511179185817124916) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047159881) (lf 846773496364531724) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 140751984640088) (lf 8523735119) (lf 8523735119)) (lf 123151744991239)))) (node (node (node (node (lf 155659) (lf 1144001175831429150) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 125358150811726) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1153029266142167052) (lf 1663171) (lf 1663171)) (lf 17248919729)) (node (node (lf 1812062219) (lf 112159112495180) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 1022435872064864268) (lf 130303739076749) (lf 130303739076749)) (node (lf 8265082710607389065360) (lf 7969822183543728963604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 13690830876) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1022424878559035428) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701911) (lf 1153042461221421082) (lf 69825498701911) (lf 69825498701911)) (lf 3178785)) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 466993) (lf 1022438075651555408) (lf 466993) (lf 466993)) (node (lf 108807751456828358694338600) (lf 936853188714823742) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359083))) (node (node (node (lf 1597603) (lf 927837189676056622) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 15301804132) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 675618015739559950) (lf 114912724033677) (lf 114912724033677)) (lf 974947)) (node (node (lf 42334217805837) (lf 1144031962157006934) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1022438071222370318) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 1153040261795479572) (lf 52232775721031) (lf 52232775721031)) (lf 140204310388927)) (node (node (lf 87421443301523) (lf 112158239719452) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416516248) (lf 1022418282294476848) (lf 12416516248) (lf 12416516248)) (node (lf 6510321745) (lf 846777896827027504) (lf 6510321745) (lf 6510321745)) (lf 3424565)) (node (node (lf 105014032031895) (lf 117659421818926) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 5682263784414951669772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 118759873036376) (lf 1941707) (lf 1941707)) (lf 3219847))) (node (node (node (lf 1171591) (lf 98964099989511) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 8265105227498765598796) (lf 15637815465) (lf 15637815465)) (node (lf 61029271347279) (lf 140750105985038) (lf 61029271347279) (lf 61029271347279)) (lf 8121131109)) (node (node (lf 113811198828687) (lf 138547391594616) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719377) (lf 1022438071625023508) (lf 3288719377) (lf 3288719377)) (node (lf 12691792317210438467608) (lf 1153022669743390742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211529)) (node (node (lf 729113) (lf 94568603549726) (lf 729113) (lf 729113)) (node (lf 855787295844155546) (lf 1022425979412856888) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859747) (lf 1153035865627951152) (lf 1859747) (lf 1859747)) (lf 3293509)) (node (node (lf 794653) (lf 9371954891426951331886) (lf 794653) (lf 794653)) (node (lf 8486466157489772093574) (lf 846761401736445964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941733) (lf 1153035867104346182) (lf 1941733) (lf 1941733)) (lf 126452897726469))) (node (node (node (lf 1384583) (lf 17046741118) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 9371972933313251541088) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 6493947549655459119124) (lf 1712209) (lf 1712209)) (lf 8523800663)) (node (node (lf 9731956877) (lf 963864884028997660) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1022413882771505178) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 1153018271965249562) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 102815008776331) (lf 7896134291938117009438) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 1044959920871243838) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 1153025970560024632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145)) (node (node (lf 88253503491431971867082756) (lf 123157785346106) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 7010591487311040937996) (lf 15638012103) (lf 15638012103)) (lf 2089199) (lf 8053293063)))) (node (node (node (node (lf 548883) (lf 837764097616855084) (lf 548883) (lf 548883)) (node (lf 10847144904496058220550) (lf 139651802185806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458688525) (lf 990868890144440332) (lf 51132458688525) (lf 51132458688525)) (lf 15638077617)) (node (node (lf 9597722763) (lf 1144026464598868044) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 140752723214348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449541) (lf 855787293226024980) (lf 16443449541) (lf 16443449541)) (lf 14020088513050675347548)) (node (node (lf 83417800140907063963435012) (lf 15301640220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 1022438072698765348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418639) (lf 8117360116132747804708) (lf 69825364418639) (lf 69825364418639)) (lf 3326241)) (node (node (lf 2080563215) (lf 125355869110316) (lf 2080563215) (lf 2080563215)) (node (lf 5033730115) (lf 1022438076188426328) (lf 5033730115) (lf 5033730115)) (node (lf 15638241481) (lf 1044939579771912254) (lf 15638241481) (lf 15638241481)) (lf 3285391))) (node (node (node (lf 172037) (lf 95666438078510) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 138553901154406) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 693632414249074702) (lf 121509793800333) (lf 121509793800333)) (lf 811059)) (node (node (lf 774698310208405636) (lf 1026943869403299936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1022399588717477908) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232641372183) (lf 6789095455934860443670) (lf 52232641372183) (lf 52232641372183)) (lf 140204243271870)) (node (node (lf 7895918115861830975622) (lf 1144027563506122780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 1022425978875985968) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474265) (lf 882808892869345328) (lf 141302345474265) (lf 141302345474265)) (lf 3440955)) (node (node (lf 87421510402190) (lf 11677925422) (lf 87421510402190) (lf 87421510402190)) (node (lf 98530627489893313900199942) (lf 846758103201513484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 127555966140510) (lf 1958059) (lf 1958059)) (lf 3441021))) (node (node (node (lf 139271) (lf 13691297868) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 9298167931624653324364) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 1153029266276384782) (lf 114912858300559) (lf 114912858300559)) (lf 7852564533)) (node (node (lf 7600842271574581174406) (lf 810734797835190300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 1022401787874983958) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 972880883672088598) (lf 14564384969) (lf 14564384969)) (lf 3326217)) (node (node (lf 14563877015) (lf 102265185058846) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 124806918553656) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 140749300285488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975)) (node (node (lf 11208532131) (lf 113261777895476) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 693631314737446924) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 972891875030270032) (lf 16980484325) (lf 16980484325)) (lf 98964972404764))) (node (node (node (lf 1384581) (lf 1026922978548154426) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 1022395190134030348) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 7674539170375017906196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16577781975)) (node (node (lf 14026940557) (lf 1135001672419213340) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 1022424877887946778) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718491165) (lf 7969822186842263846938) (lf 68725718491165) (lf 68725718491165)) (lf 3293461)) (node (node (lf 12550627467) (lf 963857189729648670) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1022435875822960708) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 7969930289725995352120) (lf 135805189808295) (lf 135805189808295)) (lf 3162463)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564335817) (lf 1153022669072302092) (lf 14564335817) (lf 14564335817)) (lf 16040911055) (lf 10604290078)))) (node (node (node (node (lf 1335429) (lf 1026915281966759980) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 14362280022) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140365) (lf 6789068429939049660430) (lf 51132727140365) (lf 51132727140365)) (lf 1071986469257216176)) (node (node (lf 10403045515) (lf 113258758340686) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1022407284896333838) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 103364025892884) (lf 16443285653) (lf 16443285653)) (lf 1139544861982818492)) (node (node (lf 12147925139) (lf 17046683676) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 1022418281623388198) (lf 1515577) (lf 1515577)) (node (lf 12913153249393488019486) (lf 855787294299766820) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162407)) (node (node (lf 6375596047) (lf 139649520484396) (lf 6375596047) (lf 6375596047)) (node (lf 1613893) (lf 124809334472796) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 972886383780364358) (lf 893027) (lf 893027)) (lf 3473779))) (node (node (node (lf 1220741) (lf 918833288956182580) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 139654889193596) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1153018271159943182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 918828891648401540) (lf 1035953267681312868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 1022413882368851988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 1153006177068728342) (lf 135804116066455) (lf 135804116066455)) (lf 141304291885280)) (node (node (lf 1677910037) (lf 123153356161052) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 1044959919931719728) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589652184) (lf 103365904941104) (lf 140752589652184) (lf 140752589652184)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 8265060175009817395246) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 7674512144379207122956) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071986468854513834) (lf 936853182406590526) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3359103))) (node (node (node (lf 204817) (lf 15033475168) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 9298122896727891165262) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 1153035863346249742) (lf 113813078204559) (lf 113813078204559)) (lf 2007269)) (node (node (lf 139279) (lf 1008893184392282140) (lf 139279) (lf 139279)) (node (lf 1466419) (lf 1022425977131155478) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 855766398881218582) (lf 15101272217) (lf 15101272217)) (lf 3260685)) (node (node (lf 1269787) (lf 123155906297886) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 124807724630084) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 936852088934760504) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490125)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 7231862344203410636812) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 1153042464845299792) (lf 15906480301) (lf 15906480301)) (lf 1089564))) (node (node (node (lf 1646737) (lf 927853682350473292) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 1022407284762116108) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448525) (lf 6789140490831622602772) (lf 14027448525) (lf 14027448525)) (lf 13872496543863466164280)) (node (node (lf 1812111379) (lf 1035923578652311580) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 1022438072027676698) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101305037) (lf 1153022670011826202) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 6241361947) (lf 1026907584512950302) (lf 6241361947) (lf 6241361947)) (node (lf 140200551768223) (lf 140752723673156) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870067985174806694) (lf 972878680890736696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 99517413531813) (lf 123158993305676) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 990895281510514700) (lf 5302231115) (lf 5302231115)) (lf 16040714415) (lf 927828393583034398))))) (node (node (node (node (node (lf 155655) (lf 86870479274014) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 139651667968076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 855760901323079692) (lf 13893198019) (lf 13893198019)) (lf 17248919785)) (node (node (lf 1138699) (lf 1026932874152804428) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1022424876948422668) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432081) (lf 846777894947979284) (lf 14027432081) (lf 14027432081)) (lf 1040507)) (node (node (lf 10403094675) (lf 1035926877187244060) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1022418281489170468) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386013) (lf 103364428546074) (lf 16980386013) (lf 16980386013)) (lf 3195163)) (node (node (lf 6241361941) (lf 98967589650476) (lf 6241361941) (lf 6241361941)) (node (lf 4228325425) (lf 1044959921408114758) (lf 4228325425) (lf 4228325425)) (node (lf 66527500738633) (lf 1153049060304551992) (lf 66527500738633) (lf 66527500738633)) (lf 3457383))) (node (node (node (lf 1597579) (lf 810743599364210734) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 15033368672) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 846759202847375374) (lf 114912724082829) (lf 114912724082829)) (lf 958563)) (node (node (lf 7453250302387237781643) (lf 1035945571099918422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1022425976594284558) (lf 97318524510375) (lf 97318524510375)) (node (lf 134155184144532) (lf 1153025968144105492) (lf 134155184144532) (lf 134155184144532)) (lf 14093884496544365527102)) (node (node (lf 84023517438318590189256710) (lf 1144016568389681180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416614568) (lf 1022438072832983078) (lf 12416614568) (lf 12416614568)) (node (lf 6510338137) (lf 855787294433984550) (lf 6510338137) (lf 6510338137)) (lf 3457327)) (node (node (lf 52228882882575) (lf 102266258800686) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369543875) (lf 140753059471464) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133264657432618) (lf 990906279848018000) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424633))) (node (node (node (lf 188423) (lf 1026919680013271092) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 9371954898024021098554) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784587) (lf 1153022669206519822) (lf 52232238784587) (lf 52232238784587)) (lf 135256306630834)) (node (node (lf 96217938927759) (lf 126452763656294) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 1022425976996937748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135254360244374) (lf 846777895082197014) (lf 135254360244374) (lf 135254360244374)) (lf 3547567)) (node (node (lf 3825410069) (lf 1144040757645852700) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 124807187726392) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 8117450194722365145136) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 794655) (lf 8412724199592309817390) (lf 794655) (lf 794655)) (node (lf 7896134315035445444742) (lf 846759202713157644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 8560262135479863541828) (lf 8389501005) (lf 8389501005)) (lf 3539327))) (node (node (node (lf 79791760605869320014184452) (lf 16912523388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1035945570093285462) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656526) (lf 1153049057485979662) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8121147495)) (node (node (lf 401425) (lf 11543085084) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 1044959918186889238) (lf 12550840499) (lf 12550840499)) (node (lf 14765605018) (lf 140747555454998) (lf 14765605018) (lf 14765605018)) (lf 3244303)) (node (node (lf 10404224882845128286218) (lf 139648580960286) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564735) (lf 127558584074344) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 140750106329144) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 55528357437477) (lf 112162668904506) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 7674638245168773726220) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 140752253075548) (lf 8523735087) (lf 8523735087)) (lf 125353251864604)))) (node (node (node (node (lf 286731) (lf 783720902088310828) (lf 286731) (lf 286731)) (node (lf 56628003266595) (lf 126457662455886) (lf 56628003266595) (lf 56628003266595)) (node (lf 1663115) (lf 8117459182130410602508) (lf 1663115) (lf 1663115)) (lf 15906513073)) (node (node (lf 2885804043) (lf 112158239719431) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 1022438071088152588) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832836805) (lf 8117396136133673811988) (lf 14832836805) (lf 14832836805)) (lf 1711436586065756268)) (node (node (lf 12013756563) (lf 13825064988) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1022425978070679588) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701903) (lf 140747823890458) (lf 69825498701903) (lf 69825498701903)) (lf 3211553)) (node (node (lf 2080595983) (lf 113261241024556) (lf 2080595983) (lf 2080595983)) (node (lf 175926021652528) (lf 124808529166416) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638257893) (lf 972881985733853246) (lf 15638257893) (lf 15638257893)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 1026916381478387758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 138553766936676) (lf 7046766631) (lf 7046766631)) (node (lf 130306960662733) (lf 1153003977508569102) (lf 130306960662733) (lf 130306960662733)) (lf 974931)) (node (node (lf 80999653353768227677749252) (lf 1026943867054456837) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 124804099981326) (lf 131403519221927) (lf 131403519221927)) (node (lf 65427317923927) (lf 990873288190951444) (lf 65427317923927) (lf 65427317923927)) (lf 140754603131118)) (node (node (lf 118208171548823) (lf 963883575726948380) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 124807187660848) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288977) (lf 8117396151526836600880) (lf 6510288977) (lf 6510288977)) (lf 3277113)) (node (node (lf 105014032031887) (lf 123156980039726) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 6051198665889813790732) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 140751985410136) (lf 1941675) (lf 1941675)) (lf 3375485))) (node (node (node (lf 1237127) (lf 1135006071070359604) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 963882478497087564) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784527) (lf 8117423154432903200782) (lf 52232238784527) (lf 52232238784527)) (lf 8121131061)) (node (node (lf 6420178585566483398790) (lf 138546787581959) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 124804502634516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 855787293360242710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227913)) (node (node (lf 5973155865) (lf 98966650126366) (lf 5973155865) (lf 5973155865)) (node (lf 846779546229620890) (lf 1022431476971077688) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876069) (lf 1153040263674527792) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 10625756948515482959888) (lf 1144009971320422446) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8486466157489704943750) (lf 7010456379322219577356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072813) (lf 1153042464174211142) (lf 2072813) (lf 2072813)) (lf 8926461959))) (node (node (node (lf 1646727) (lf 17046683655) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292772) (lf 9371981940512506298464) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 6789095454835348815892) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 11879456911) (lf 1008900880973791260) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 828747000475746330) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057741) (lf 846777895350632474) (lf 68725987057741) (lf 68725987057741)) (lf 3195157)) (node (node (lf 10671579275) (lf 8265069173412979130398) (lf 10671579275) (lf 10671579275)) (node (lf 4228243487) (lf 140752723623998) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 1153029269094957112) (lf 131407277777063) (lf 131407277777063)) (lf 3342681)) (node (node (lf 88255274378863047984037892) (lf 125356808634426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 7674674273965792755724) (lf 14027399365) (lf 14027399365)) (lf 1958095) (lf 138547391594524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828890909671468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 123159664394326) (lf 96218610196643) (lf 96218610196643)) (node (lf 51132727140421) (lf 1153042460281896972) (lf 51132727140421) (lf 51132727140421)) (lf 17248690353)) (node (node (lf 10403029131) (lf 963883579015348302) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 1022398488803180558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564237461) (lf 936852086518841364) (lf 14564237461) (lf 14564237461)) (lf 141304224719037)) (node (node (lf 10182728842672787832836) (lf 15435874332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002839869819446395028) (lf 1044959919126413348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641437727) (lf 1153018272636338212) (lf 52232641437727) (lf 52232641437727)) (lf 3178789)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 124809066037336) (lf 13356277955) (lf 13356277955)) (node (lf 15638241449) (lf 140750240579646) (lf 15638241449) (lf 15638241449)) (lf 3482023))) (node (node (node (lf 303109) (lf 1135002772535476270) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 139653412798566) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 1153011674090078222) (lf 130306960629901) (lf 130306960629901)) (lf 679987)) (node (node (lf 918813498284261508) (lf 1035951068523839584) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 1022401787740766228) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804250415303) (lf 846761402407534614) (lf 135804250415303) (lf 135804250415303)) (lf 17249067261)) (node (node (lf 963853893275631750) (lf 1144031961552699420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 1022431476434206768) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474257) (lf 936852088397889584) (lf 141302345474257) (lf 141302345474257)) (lf 3473723)) (node (node (lf 104464276209814) (lf 138550143057966) (lf 104464276209814) (lf 104464276209814)) (node (lf 98531217785703672605851654) (lf 7010429357724455305228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 17181409374) (lf 1859787) (lf 1859787)) (lf 3473789))) (node (node (node (lf 204807) (lf 13691314252) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 9371954907919625748556) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 8117459183229922230286) (lf 131405666967751) (lf 131405666967751)) (lf 16980549861)) (node (node (lf 7600842271574514024582) (lf 10603446300) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 1022418280549646358) (lf 11879686313) (lf 11879686313)) (node (lf 123709622509769) (lf 103364160110614) (lf 123709622509769) (lf 123709622509769)) (lf 3178765)) (node (node (lf 12416393365) (lf 112160789856286) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 1044959920468590648) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1153049059767681072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 1153006176397639692) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 8560262142076933308496) (lf 15906676909) (lf 15906676909)) (lf 98959536390151))) (node (node (node (lf 1646725) (lf 102263507845178) (lf 1646725) (lf 1646725)) (node (lf 103915728511147) (lf 1022398488668962828) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 8117261028144852451348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 139654554501334)) (node (node (lf 14027202705) (lf 1144008871808172060) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530148) (lf 1022425977399590938) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567305453124812828) (lf 8117396139432208695322) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3326229)) (node (node (lf 837756402512576650) (lf 8412724190796216795166) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911243935) (lf 1022438074846249028) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394310) (lf 8117504242315940200504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 855787292689154060) (lf 15638077641) (lf 15638077641)) (lf 16040911023) (lf 10604306462)))) (node (node (node (node (lf 1138823) (lf 1035922481221517356) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 666610816484802574) (lf 51132458639373) (lf 51132458639373)) (lf 1153052362329948336)) (node (node (lf 11476787339) (lf 1144027563976278094) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1022408384407977998) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184308420) (lf 1044938477575929876) (lf 134155184308420) (lf 134155184308420)) (lf 2089087)) (node (node (lf 12147957909) (lf 927843783054671900) (lf 12147957909) (lf 12147957909)) (node (lf 8120639541) (lf 124807187578918) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 103365099634724) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227943)) (node (node (lf 6375858207) (lf 9297996777246626889772) (lf 6375858207) (lf 6375858207)) (node (lf 11953832472922519257092) (lf 1044959922884509788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 990900782289879110) (lf 892971) (lf 892971)) (lf 3539315))) (node (node (node (lf 1351813) (lf 927840488210939956) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 8265060181606887161914) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 846777894545326094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007219)) (node (node (lf 1171471) (lf 125353252028516) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 1022418280415428628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254427492550) (lf 6789140491931134230550) (lf 135254427492550) (lf 135254427492550)) (lf 3162371)) (node (node (lf 204823) (lf 1144037459110920220) (lf 204823) (lf 204823)) (node (lf 105016045559979) (lf 140749300326448) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589652176) (lf 1044938479454978096) (lf 140752589652176) (lf 140752589652176)) (lf 3408193)) (node (node (lf 253981) (lf 8265069182209072152622) (lf 253981) (lf 253981)) (node (lf 118211393151171) (lf 8117234002149041668108) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 140750239809598) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 598033) (lf 15033491552) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 9371909873022863589454) (lf 11611234443) (lf 11611234443)) (node (lf 131405532684431) (lf 1153040261392826382) (lf 131405532684431) (lf 131405532684431)) (lf 16443547829)) (node (node (lf 5435957263) (lf 1026907583170199580) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 1022431474689376278) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905540248) (lf 1153025968278323222) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293453)) (node (node (lf 32437673631771) (lf 125354929586206) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198964) (lf 124808529936464) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 972880885953790008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178833)) (node (node (lf 12013887651) (lf 8265060178308352278580) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 7969732107153134878732) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 140751447769168) (lf 8523735143) (lf 8523735143)) (lf 229383))) (node (node (node (lf 1384601) (lf 927853682484691020) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 1022408384273760268) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 6789194534027151147028) (lf 15101206735) (lf 15101206735)) (lf 13872496543863466033208)) (node (node (lf 1812127763) (lf 12080021532) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1044959918455324698) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980386013) (lf 855787293628678170) (lf 16980386013) (lf 16980386013)) (lf 3277079)) (node (node (lf 15944730714125) (lf 1134993975838441502) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 1022431477910601798) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 1153040264211398712) (lf 1908841) (lf 1908841)) (lf 3391845)) (node (node (lf 125906229469349) (lf 125358016593996) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893214411) (lf 103363489021964) (lf 13893214411) (lf 13893214411)) (lf 17248936169) (lf 927828393717252126))))))
set_option maxRecDepth 524288 in
private def p26869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1041d64e038d0a380a2b1c5470ac538660268e189e0f174c7834e7980a239e2725c0411c953cf666281991aa93cee27e84e29e73145c75646bf8d7e005a79bc0eb07aa3b7a79ac0cf013e3cce05085bc9e630f2c2a586469e5f191c08880a69e5b16e43234f2b9b5614bc6d740a78b7216dc0538e6e9b3f359c1c68d409a53367c2b38d288ad7177c2b54e1981e21154794445388a63862794c0a101a13c9e026805105813c962e281eb04dd3c8e02984c09b7b15342dc8207052932be676817b17d1328e649817919f93016602818519452f4e0bc818517a50c960ad8324982b30540c38189178130566578185182936ee6288dbd089636ea790c5ef08fa187a78fc2570f7b0dd42f387318d0a1ef2364c6c90e613c7632885c10d1f1a1434747258f2e1c9278dc03b0082120c2214f1987662e1278bc37110513c562f7847f08d11a4634286909c03095c7004f1384ee16f2788c5ef08fe187a72dc5eb0c351ef63478e5b0f793c3e1b8836d10552f360bc818517993c363dd86c7071d3a0e3428e830d1d3c2e16f82f69e130bc43234f07807600fc16882590529388e71186389e0b07ac5844ef584522ca26c3cef500cd2f0e15482b106a12ee601e803b00822f0c2a88bb89adf17ac2bc4d1b9b0e346c2a88d6e9e07385c39e47838f2e1e0a2b4c5df0ad11b3e3d086cf00cd1c563b281cf0e761c5276fc4771dbe019a780c6510b82150c18b81e30aaa1a3c3c0c7810f521ed277fc15301093bf6155821e9df712e40dd4ef98ece1be63d586f89dd3073c77486fc8ddf1eb43774ef780ce02bc77acee50d993bce07d81268db30554099416782ce1b62778c48b01091e6e3d4879b0c713bbe373876b8f421daa776c70d0dc71eac3714eeb8ed63ba63d087109dcf0db44fa4ee58f5a1b62771c4d10da3019c368876c9dbf3b7c3674ee18ed63b7e3d087609dbb01341634edb81e202126f8cdf1071d3b660ad80849daf0b442f882c29dab08c40f64ed3872e127a768c5c90d2539762818e5c8e8703dc04247398e861ce23c3c7970f0d0a9616582a49d9f0b7432347bd8f7a1cc4351c6870d4618c419a4ecd8b5a138a765ce170f5d3b260ae84ea9d8f39bc2de456d8a8a15b2762c0ef01a13b0e2db84e89d830ecc2b4442389e2172c05684229d7f092c1974ebd88fa119275dc3ff08711c163d587049d731b440334eb789a6130a3c8c3790d651b2636487228b4f1e442d34eb58bda1aba759c5d308123a12758c5f1057d3abe33986ae9d5b0ecc6e84eab8d0a19b43524ea98b7613aa753c3511d4b0bb41778405880a13aa3d8c40309c51b0e36187b09d47098c2de4ea187fe3a7e06684669d3b190c35a4e9b881e13aa353c6870d4d3a662f286a69d2f100c6f44e958bda1aca3bec5ef1c891b16362877c9d27042c09d4e9182e21392747c4e10d393a3632c84a29cf7172473d86a09d170dec35a4953837e254a744c5b31cc53a1e10b82c69d0b17bc2de440b8816101c017468d8d0e1a34741ce611d031a1c33585df0d4539fe2a485f5078a19d42be4e7d89a614ea732c3ff1cc939ee73086929cf315242a6821e8f1b1b243c685a69cef1a543dfc5a70f5e1efc3c64405881e101273ac0a502e61016206802e88031014200802e9ce705c4738c4fb09c91e163c287c29cdf152c2a6802e9cdb13f42744e6b880613aa734c4031cc5399e33685150d411d6e3cb875a9ccb17747224ca78d0e1a8a604cca7030a3022731c17109d5398672d87bc8f0b1ea43c2456d876615b2350c6870d41397e2838e5d8cb21a6a72dc7bf0f5d1c9e3cb87268da31e54368456f872e0f22157c0510ade0abc10f431b807e08f40ea820686230c4431f831a9cb3014411f82ab043902d601d82850169395e37781678f5a1c3a0b2c167001a059272ac1090c8d394e17383489ca300f40ab80849c9f07541024e4d8cc20c52725c5470a960eb2724c23f047a0a4a723c3e707d210e2722c25d0b7938e60288e389c87014412080849c83041c0904e3f820e055c0904e3d84b2177471dc4030b7938e6110802d079538de01d8e309c6b152433886469c670a2c7154e31820e0c2c0904e2f9c5602dc2ee82929c5b0d040bb4e2b807602d238cc7ad0e3138960288e249c5308f402881d50441389e15587989c4b088400e80848f33014411f82228ea31eac3a8459d8b3a1a543d786c90e621e6419a85a50c7116762ce859f0c720cd4711c79b0f521cd23c9c4fb1c151d763ae85a70d8a1e4a710c50309c9387e2fe846a9c3b05ac0b7802e9c371e3c2758e19881a0f2270bc7bf0e61108e23783fd084538562048de88aaf150c32a85c50aad384e17383189c2306dc15881b48abb151c2ae4e0f83c60b24137474189da1392363c6c70e813836349859f0669382e20484e29c1308042a383ab0ac5380e32985c90d1d1cce3438e030d921ebc6fe87330d861f0435286a70c4a166c3474dfd866e18ac6fe4e078f8238163d987329c071a1c39887bd066e18c43524e0185be0cd26ffc5030d39155e0f585569bfb0ce42cf868e8ebf1b8c3d5875e9bf705c43c7c40909d50ca634385e704a61a8c2d387c10f661e3a193c32900fe0c9a6fcc64b0b8e1a3a6fbc4cb0cd237d6327831f0cfd37ce16585e706e20e3c3518df18e7a37be3df87bc9bdb196434e4deb87320f3a6f4c50309c5) (q (ReplayFast.packedGroup 6 0x17ec1be86b29f5b17747d64ffd81fa3ff2817c15b065940b608586d8a057124c64250299aaa14a46a6502787b21b3a812c5ad0b760a4a811c5db0cb61a72810c427086616f280fc233006e011c0a08eb8892b1254323501d880610fa80dc45901a51b4e3c386d2a033043c323501781f6045a80ac1171f921e820ecc1d9040d404e27085bca02308f410e500f822a0034057500d897204da3bbc6e90eed402e04b80b6a01319d426150078b1e0f2237ac71b0de9401604480c30162400e77286e4a00304547e481269fff03fc0b181270dfa1c227fec08b015e3fee0b187050dad1cfe04a80ed01a11a8e6f78e170d451cf639f873d1c0a37bc3514ff98d123fdc2d387370f8a1a8a7fbc62d0c6a3fd66538ff39c0e0cd27f8c245040d3fbe12382049fdb074c0f882150a9e15942cc4feb87c214bc0748ede9fd31dcc33e4da59b5a14a46d24fe78cc212927f2c7810aa53f8e31883349fc3055c184832e88eb0234061447188e2017c23a4fdf8bde119a7eec3e117213f6e0ab831894e30204041832c94db29c42c08a6c9faf01ec7eb4fd982a60cb27ebc07906593f56040832c9c5f0f9c7174fd38ee61f0a7e8c28104093f3e15880ef05b53f36020803b08793f2e08a8fc98dde1bea7e3c0ed01793f161a882ef02753f0e11a8eb89f83192c3484fbf8dba1bca7dec2df066d3eee13183509f733cb41a44fb78b8e1a4a7dac10b02693ece33086468beb17d433a83c50aed3ec60f586550aa93ebe12c82969f5b09642de4fab8bf60de435a4fa9881616f27d3c5490cea191a7d2c65f0ab93e8e32985c90d293e860a881329f3f08042af4f9d8cea15e2718c5e91c613e6e133834c9c1319747044f998ca61a4279bc64b1e6d3e5e0aa81389f2b09041114ec782ea05cc1a38ec69f2701f41d64f918cba0eb27c7c2e706293e3633986b49ef3146c7bc4f8b8402175c2b14f8984aa0ce27c3c7730e693e161a083829f07170432886949f03027c06b4f7f84ba394a7bec0991c553dee0fb82929e77100c79d4f7986e63a627bbcde90b5a39727bac6710be61aba7b9c5c90d1d3dc6730868e8f730e5c1e346c589de3cdc23786c50f713dbe3478f6d9d960cda7b5c3ad093d3da6121821c9ecf0bfc0904f65873e1d3c0334f638a0a10e27b0c09d019d3d7e36187a49ebb091c1964f5b87fa39da7acc10b1eaf054c0994f558c9a160433e4f538d9a1c841084f5185860b1413082209e9f055c0904f4d84c60d227a5c09d01ad395672a81209e9304a437c86c09e8f19742ae44ff89fe1a6a762c09d1d893d1604e80d09e87042c0bb4f41880614042714f3f8bf63aba79bc4ef1e6b171c34a4f019d960ce277ec0f101a93bce2ec85090d351b1636285309dab13ec2714e778d0a095c73b4ed1805604ca760c10b02653a1e265867a9cf703bc06a4e3184a6169a231c5b308c538be1cb83ca9c5b012c79b4e1b8d0a3c02706c6851cf51676342859c9c031a147064dfd809a3cd26dec5471b7937ce01d8e2e97a71a146fe47b38d0e37ca3d6c66f1d811eae0298e1a8ad715142b547a9830e2f4a3d3c6891c011e860238ef28ad315142b4479f80a23bf23cec0371da91e5e3428ed08f2b0984743478b82ae38c23bfc0971c590ce634483388aa7150c2a94115806a04520f7c03703dd07c601b81f083db00dc0f643a180720e821cfc039073d0e8e01c83a2815f00cc05740b1806602c2059c033016504a60238128824f011c093412b808e04aa092c0470249046601a81188183011406040c3808a030a062c0450189084e0248212842b012410a42118092084208dc035023507ce01b81f2822f00d408b43b780960eda1dac04b07690ee602583b88d4b1a1c35247798f661dfa3a5c7950e951b763ca86dc8eeb1e543c546e98f2a1ba23b1c7950ec51d5e3ca8756802f1e8400b47498f421d2238fc7a10e3d1bf63d086fc8de31e8437847558f421d522d3c7970b4d1dce3d487a68e5b1ea4396473b8e761dca3a7c73b0e9d1dbe39d876e8ecb1cec3b247598e761d62394c7790e511c863bc87208e371de438d47478f5a1d1a383c7ad0e0d1afe3d586be8e3b1eac3ba46d58f561c7231cc79f0c711b4e3ce863880cf1b5403346cd8da6019a365c6cd00cd1b063658066802f1b0400b4e998d0e3a6219ac68906690cee344833a866f1a2419b46958d0a1a52349c6850d2537e63428df88d531a1c35445558a861552229c05308a53ca60268f288db3013c36c4ec5809a3b126b7c5491add3c862e88f209e37174478d4ed784b23b5a3c8c5fb0f210abe11f82ae816b03cc05a456f80a615ba749c04f1d25399e2f28e669c9f08f47274e3f807a38fa720c03d1c8138de0ab8e369c67025c719421d80a2087210fc051043d08860288220844b014411243cb80a60f2a1e7c053079d0f2602983c8878f014c1e343cd80a60f326f5c0531bd5088e0288222840b00fc10240bb807602ea05bc03b016d07862a681e08737152c1cd4121807a0482069c04d01a5035e02680d68afb15242be4135809e04d209bc04f026d04ee027813a8273013c09c40d5809a0352067c04d019d034602680d0817300ec05c40bd807602f2099c04f0265157e2a3855e8ac3151c2b0457b8a9215ea2bcc5490af115de2a48576840700fc101420b807e082a103c03f040d082601f8208875b) (ReplayFast.packedGroup 6 0x2e6c33c8b5891fb0c7c5ac45df8bb643442ef85b10a8e152430c861f05ae23ee1fc85988bbf434485e835706b216c42a385490bb61a6486990d70d6e187416882c9050a3f9c2ef8947120e249447e836d0bce0c7c12b873d071d177e2c08667120a250c49188fb0bbe0db46538e070f4d435e5cf852d172103260648466a1a7151c2a4861307f2166412790d316a614b45a750d3a1a643561c68b36a1a714b482750d1a18e1a64868852f0a5a2e52868cb8d0a562e2a867c5470a9a092410350cd85b2187a865cef31c954326038807b01ea03dc6de47d9853e0b3a3eac7d50fb2021285ec49d0d32289c2a385db217a25042a38549218643142cc83f907ee431e5cd852f1725431616b824f1841430e2d885470a96186430d8ba704fe2c642a88b7d218310ac85fc3ef075942f60e68a26a1770b5c127861a899f00f426750b9962e2b4417a8b56a16f048408384e8a16b1a6424e50b3a1662a3c0c28acca167061c0c48a76a1630db44f650ad830e42b2857cb57071a2cf2856cabf213305f40c3838d213142ae58385511695426655e8e4115d9413e5a9838d16713f9e7f38a8f030a05ec566909315f93f9e0c4817d030e29ec8498a768acb2e7c0be85649f3f06145684e3982b602141258247052938b607a848c98cf14544b74c3982de30e262fc51b14b531561238206987305ac7374c37828a08bc8264c2196b20e345a04ab385a20e02426cb85172e12cc572484985a2186a3bac15d0da316dc275458d889638b22b2caff173e061c0c48ad11526133e08380971cdd12762db84e2892b1adc75a41198cbe3e7a02cc04700b230ba02dc6d10999016655980491872012c62c8e390aea125482d8059201a317a02cc49d0a9e04640248c39209e311c559804b18b238e42ba849520b615cc633856500b6016433c858d0eea1db42678fe7026d127608c80491872413c6238ab30096316471c8575092a416c2b98c67063630dc24e8c5f0cf2213484c82f50242308231fc1dd05e112760248c391566012c62c8e390aea125482d900c892b012c62c8049187238e42b98c670aea0464559863f0cba413c18d8c47186e127462f8495093231544248c20a147175c2ae4e39809230e40258c591566428c110802903ba42ac8528e39026d42ae0258c59009230e485182210052403462f8e29186e046432e904f188e127463390a787da166224ec65d215a19e462a884d093a0bd4610500d82aa4032851c049187238a461b804b18b2020c03f90a318be12e41e5802b026d428e0248c390482311c1218c6700fe046433c884d05ea308484dc10502411f3e0ae8e7082332acc0258c590cc2046485190a48233012461c804b18b204643e7815302aa38e46238c5f0ae619e4633411985e6001c02b87cf023e3f9c61087690dde04623e7c7cf0cc2012461c804b18b22acc8554fe780ae016c0aa8c5f21361342267c04b18b2015c02d84a90972133c62f47cf8f9e012c62c83eb07ce3f9a3e7c0810cc2012c62c8ab3020a1f3c62382ff214d1f3e0258c5907d6020c040807d0cc21f3a856c6790aa223023a5c74b0ed9212617a8551109142ae09b802b20b615d41e550a98812119a3e7c0491872012c62c8ab30f9e088401481dd214f429409b47cf98be012461c804b18b2013c55985730aea319c82d8679026e1f3c1de8084a14b12f432350a3809230e485181dd214a3f6462350a5871a0e2461e8e5918a5428e11f8241187a0e3462350a18e1e1bbc08a4e39810201fc71c509f8482088284ec10502a204da84dc52718c942660a8815318420bd4623509783aa080a779c6591de50d26176826506913da62be8f690aed42562b182490ab9424e0ac8e40a1232ffc68f826d1a79181630786050b7906f6027804d0379423e0b88ea520fd4236754834e9cdb100c736508b85ce3eca6ffc5cf20e9196e32d85cf1bfd42262a486751f65188e7b886a08c43188c2d486208f5b15143d650878d2a3d7e7af867aa10b054c09c508380f204ca840c675097d41fe73181710b760d4283ec5091bd941ee20484608ef3171418f81eb0ef141e612282daa0ef1b6c05750758a0637b2839c65920dd41c665385a3066941be35d906e9e170c7c785506f8b9e13fa836c5ed1d5d3f4e7e98ca6a0d70fcc1d650698d6e1a6a781cf03071d419e12a833491cb09544724dff86aa37fa832c24f06593aee23d8eba9c13177470450638806418620683ac9fd3190c18947a59fd21f0a3bcc5550cfa1de43d2433b82ba0cea7cfc5d71f3d417e1508210a0bb04dc82dc10d0c8d3eb604a80ed1c5602dc39f80cf07fe17f47d6505984c2086c2fb82be8887055425c8134887703ec08c4437888616b421d4429886e10a42de471581d21c54239505785da09941a742138ace084a82ac5d70abd414e07487110ec2073c239818b088a1cfa828c0e10066051408d86f30dba3ae400280b0a09f054c120832aa09b0384019804701f61b2c825c6ef209102ce0c280b2a093061408b504781fa05e408b504587f21664821856280c31d1c377806500c2045c08d801503d20e8a821c5cd0b3111a63ac870288c7118c23447298be61ad2167c6cd0e520b3a820c37106d227da81fc52f1bc91d3e1cf874f0dc140f62938d4ea07712c44ba503980f2137a81bc08300fe137a81ac3ed079940ce31d84a2a063))) (q (q (ReplayFast.packedGroup 6 0x3c4069518d814a028c2de518b8cba45ba8acc0f522b14626174802ea30f1c3c0e7501183aa40428c2c0f10919460e2f783ff230317442de517f89d605cc017474b8e960e7a210c3fd084145f62a585490c8212fc8bdc3e9079145e606e86e706e2031281cc6e30df2030c0068124858b01f481c42bd858a16d415e517783f207828bac0971c5545ce0b187050dd944d61ed8393089244d280bc13d202d45c68448120a2df17342af516d8c7612928b5c26b041145a604480db0161459e13d85bca2cb408405b516380720f6c75c416782ce02c28b0c3eb0109457e0469118a2bb0fa422c83c6a2af455c08a515b882211ca8acc42d016d176e75c8713039d0a6e07a85da85230a442d7829aa2af0bcc19351558ab616623a5c74b0999454e2b98220a14342840e7515187da0f2a851c2032146081a8a7c435016d4536216848ca297022c0585149828a066489d51478ce6443a774c13f031a3ba409351458112450e06d80c2a283173430d513f82b6390a89ec3eb078d44ee07d90fca273042c09b5137812a03b405b5135896a0ed2899c73f06ee3152406c1052019202e406880b010937ce04b8df2a263012c813430d861a0bf4323512f87aa1124239500f9dca403a3a7c015001a107c3a780b0a25b107c058512b801a02c2894c04b07263d92893c24f0b3144960cc90e09e9f0c247a75047828a411a891c3091c7d448604c809b0b79447e2ad83aca23b113c0ce80c2a2370a840605097847a425a88cc44b0185439e01a90e6a22f0e4c2b383b6a22b06bc7b050cd8ba643327dac1551f69444e0768e2aa223115422d85bca21f17e435a510d86d21e9a811c37d0439117e325868e88bb0d6481142b388ba117c2de42a985520acc2de510b81ea109c04d80b8a21303f417a81149dd7073c77584cc9f8700dc0a1804707ca3f0a883c02701a5441611481d303e1440e3ab8eb900060ed2880c48d0ba2110287fc09f0552034a87ec1871caf073c72b8116a1f700e41ee8eb8a1f3023406050f787122d6a87ac293053203cc05b50f389662b9a059c0e1016543c65cc8527174543be04e8e6ea1db2bec2978af8a197432c5a350eb81ba2aa24f0c56713c1430e09e80fb02493bd68618b7b07b62e42581cb031dea2c5a874c14d028a2b2a873ceb90de6045a872c0ed012a033a871c03f00760a6286cc0e1011602ba869cb47071a2cba7f8c5470a9a3fc2284c509075943461be86b4a1972b0417a8b089fab15242a3824f1faa1662864c0f1012a176e21880b68393176c0e490749fb70c9c7ed832c960708d41178b02a18b00e401b8b0ca1870f8c1ef8b72a17b0cb40ad84a4a15b42b436550b781c203a4545493d908a24f285ac6cf0d961b6c807c6ef201d42b6377811aa15718f4252509b950a06145605099803e01a405b4fe78616072a779c1571c97092c1964e49972214bc5cc4dbd80922a7e0228a9e98ab02540694b979c9208825cacb95167a08ac5944b95847208bc58d49e393c62e2c2938b8e93c714bc2948b96938f2b2c2978ac8927f1bfc093493b82f22bd2491c17915f1177e070808b0bbd24860408083065d22d60c38ae28393072431e85db216a13fa459c1271df213323d2c17b0f49210e0a8909a8f4b0384045818d0bbf02bc0b3c167039d083e18f89e283930d6419381c88397151c2a68c54839342f42ef87a5108a072c0e488b506b21524421869912463084249827f041e279418f8a83030a2afa107c5470a92153413585810b0616144f188b3115e1b2c16b82d1063e1c6410f89c7160e07bc1078b1c908b151c2a4893b0b0224e2421cfe71086062454686791505210e5a9867917291e9645a87a50bbe42f41ac85db124224fc5ab831f174e211442189030d32159249fc24b1fc20cbc040815b21a21a6486590c8924316e42a3854d052a315485748b58f4a177c85e83590bb60a2c1428327116923f670b872a916b16c42a48c21215e1a6482788b50b02279449d831f12421874855808121b122d62a389e3127222d418f818702fa2afc2678af08f4b177c85e835706b216c42db85470a92176c49f859901020fdc1f9832f0f4a1a6430f8285087a36f447e89de9b7b2e4c5be841915291e962bf863d0d36184c35b87a4927f18f42ed8dbd0d361adc126824f00fe42f42bf85df06ae0d643d2c7a51243413c725909902fa390457847a58a8e152449d8939120624fc49086670c9a0db418f87a51d01392e856904e9b7b1a648624b3b95e22ba417a8ab68bbf151c2a485df1de60fd486983591de6430c2ef90b707ea392c21680410c7a176c34d85b90c2e36f414a8247209e148c5aa838d167542de31e90c31de60d642db84a702b242da870c13f024d430e77985db06b216c434c84930c3609fc16b83250b62151c30d828516b22b4c58c90c3152a0bd40c28904a1bf012c0238adca1bb0e3459950db871a2af2779c5df217a3bcc04183f707de432631e849f094a1a647f089249de742f42ef8ef306b2151c2a6863d2192081c86d8617219624947f084a4a1b716c42dc863d0bb6186c14a8699093e43662168e4aa193177c77983590b6216dc31e85db00fe0b5c30d8699216e128a779c5db06b243242dc85470a9218f430890cf0b3209348658ef300fe0a5425290d7816e008c09050d38c2243142cc50d18c7a128a492cba71247) (ReplayFast.packedGroup 6 0x49c612b9270a4f338a415f472b8e560be28fec68904aa0ff48fe52778486088a7fac3750bce095c7fa5275a31a05da624c19d189149ce2c7861aa4e317a41fe878ca4df03340dd526d8b9a1572935c5d30529472e8e491cb09c549a66f78e1720e1499e2e982968f7b09542e487bc9e033c04348473386da1cca932cdaf1b7219e46b352638176475c04d84e8a4c346b48f9861ea4bf19cc32350698b9e41a292ec31f0cca1eca7fcc5cb1ff1496e2f686b4a4b3130c0d69233a46613aa92bc03f007a0c627fcc5e507fa3fe292ac31f1e05494e2f68f8ca39f05448e7471786e229ba35fc5cf0d390b9606682bc85c70b9417186bf0e2e07b28e6c17123b1319e23e861c8c731a1c31c4a6f8bce329a536ca6d14dd317e62f851918cd317e62f8972937f179c4df4e3d84a64732641c5f11c791e6e34c8c828b4b1cd42d246398b4218e43cd87390b4b1f0c83845a18b4a16824ddc371137549460dd81b7013a034a4dfc5e5137d46d68da87a6a49f06746264ea38be23a8a926c5c91ee1464e2f89192a4970db4924c369139905ce0ba81731cdd1ac633986b0a48f32c40c28c16a48b36dc62681a719b148be9178350a0ff0dec83f52438b1e1872920c6731d153f3603b8041007601c48808fcc9d4317b423e8ea0a47f11f41ff843ca47b171c5294fcb81f604f47e551eb86fa443a7b4d1eb1ed13d361bc8f4c8ebb1d74210523b8ce6419a868c041007e158a850c31f13b1419e2fd90d0a03b05e485044fd8906174427e901c9c1f17247b982cb04a6419c3db455f8b9a1874707855ea47317c41c25237871a33ba8ffc253059647fa91ad121017548ce20292318b6e191a917c25d06c910161748404a45b4624323522b8b4a18d419a44af895e1e6a1a6c351069a0b9c1b252299a8634ba913c3e30d9d489613183770699488e17391d8a4430ff42d34f5b8b8e17a47ad521f80a2014c2be521d8b760a526a1c3891a85087e0ea821ea43719cc25f52198bf63e3290bceed039d059e04580e102f6059a90ac0fd02293f2e7e58124a14303f40a290a0a42710242734f09805600b4784521188123a7a907c36904ae0ce2906c25523fe0e2c7c4520b8bfa10242de50678e4a09c2736ce6d23923872781cf0320cd470e17491c2a4131b3c82951c384b6470a903c26104360782902c03f00760a42901c027005605da71dc5d11c75480633a8d6ea3ff02b42e58270a3eb47d40fb8e751d8d2ff664d818517f947f62e585a6a377092c16d4c27a376335c0ce8c26a37706640ca8c4a984b46ec665819d184947ee12e82e706a60d3a7bfc3531efd47768ee8a38a3f33aa48fc4e9d869a0d2c2da8e9c9f770de47dd51f99d4a0d3a8fbd121016d47d687a8097053147ce07980bca3e316a42d98438a3df0ddc8e851ed80ce1d942394c05980a061c0c48bb6a3c7478c51d51eb80a60f0c01751e98c861ad48f3c5b309d547960aa8134a3c70c7c4ee51e1809e01340dd51df8b66138a8eec31f13b5476e19683169d4f3aa475350958ac642541014eab86e614647554e9f8bfa3a7a8ecc26306ee0d428ebc097017547562e9861e9fd318ec7f44f7b84b63dea8e9c153026947461318e52a11b05c484651cf820a04d2842d0850272054418a4f6f9e3a1ebc70b8def0ca217047b783390c62168c65345558b8219442aa51cd8b8a0b2c0bd8270880b0bac20251cb881e00ba8e4c40d09c5471e01f8075007a01cc1968310a38b3f6c18951a9805e014c8d451c383ee07828e0c5d3237b097414951b38596094c79251af8f5e168c8d9519384b2174c2de517987da0f1a3bec5d308121df25edc0ad17b53dc67b88ca69de31224778506785be419a7f6c2291fd91d2e1ee874aa277066c8bc504b828a412a72bc1451cad44a609f913aa2070f4c89450fd8096440a828c14521f91de60c290508cab19543bc500787d2401a7f5c14d1fd53cc60298f30a293036c8c94ee981fe3ba2826c5232291177e0bd85dea08b04fc8264fa1820a3e827fbc24f208916862d08ff6a35317cc8de519f87ca467a8cbc147232d44260a39108a2bf037c8af511981be446288ec0df2239445e1ef91168f4b04fc3d250bb8ba642ea824c1452091401606d9004842708bc1094f558cce3d528d2c155235d45561249154a2a70fb48d451338492469288fc0ed2265444e1f9911ea1b3090c8a9507d82f643623d6c5e10f593f461228fd08ad719ac2b547a1827a1e822b4c66b0ad11e7e11f879e8f1700f43c54f8b812a444a02cc04500b131560768c548e5319c4394465f8cbe3e2a2ecc5d920f91ee61f387b888a70fa4229456f87ce15ba727c03f1c9d46fe2fe80cd058d46f63388f68a37706540cc8c44a3130bac8c451b9830a321a785c64f1e1546de1b48f0322193ebe1688faea36b1ce43dd8690a367385c19a459b8b36167c7fa4ed984963b628d8c245040546be25d8136a35b03d405e51ab8cba15823c4c7470f1145561f99154a1ff06ac7a24fa584063e9410241ef845e15440e981ee9e6703bc06990ff1e6546a62b983c8a34f16b423351a58ab6081a8d1c14f0d9d46862e9861ca33f053c33c84d0a33b00e43a486cf00160e7a8cdc0f322e946660778f608ebf036c044844f0a5244743af8472a32f0bd408d519581ea10c48055193883e40128c8c38d198d43e60c790f8a31f)) (q (ReplayFast.packedGroup 6 0x4dd65d38b7d0aa22c629b9c16902da39ba9b8c2c107094dbe790911e97372e6c2938ba4a6db151c2a5863d0102055c86384a3094a10ac1d6536b87f24d929b4c18502f62ada9b3c5b10b56186c30f8c21128f093c4a35365849a41c2536c5470a9229b29b1c5470a9a4cea9b0c31f236d4d7e3618f1ca6bb16c42a3854b0106092c94383aca6b3151c2a4824f26b14d6e5428b5d08322d7a9acc3f30b3120967838824a6af0814183829695db2bb41c68af095d32ba4576826d14f54d5603a807105b54d4e3098b68a6a301f403d907096932cb4583826d15052c2e5858b4905ea2b0a9a7c42d07594d365c1852d16fd4d2e2a4854b09720f2a5b0cb610cf22d1a7b5c57f0b5616c430d861d0a8e152c31e92870d7a122429b85391ed54d2626484a49d7f151c2a5863d1d7e24840ad8157094a128c9a3c50507593c367868f1ca68b16e42d5829505a20b5c73c53438196119a9a0cf8b05812d0658c8b4104da2a5299fcb1916b20bd4569533d8a8e153413f933b848a08127cfcf9f15254ce61f884a29b0f2a1c57a80e1028a361a99bc14501c21b3c75c86db0de602bc99ac00d209143be08590eea66716045d3494787ee41c24a1c94b128616044a353318b5e16d430d532f82fa06245eb532d830e06245e24edb87ea3b6a995cddd0a52379a917d22f0695469e2d491a69b9b05dc01291ca98bb31742288dcc9ba3377c6e8844b18c94ca6035806f09bd3a062048e80a64f01ac03784df264b19cc98f4ebd8bde014c02683ff1d794b562f292d4a43f17cc338921ea6470fac80684b900560f1a152c25305491a4e2e4837114de0b2c12987c50f821c94361827103121a4a990c1711c414c7e0278053098d47a6027804d03693aee2ee8ebaa0ff05c48f4907ea63b02dc05e85d322414c6e1c58d96a2c3014c8b052838b7616bc9415319835a40b2364d10d0d9246ca98bc56f09814c5612a83752627179c3985233815a2ffa73ec4fb1cf948c60c28bf6a45b063c6284e818bf211aa2b5ce810f0a15aa8bcc3e907951efe35b8f768cdf18ac347456d8cde15b231ac6610b6e103c9164633a46213aa316c6610ce648ca313c5430b821efc78e459d8c66189c31686350b3941c62a485470b313fce1b687318e6241c43158ff2a0e3329c31287309fc70b7c838457986da3f8a1ccc57d0af20e648bc531184920812987c2ed04ca0d42986c2411fb54c2e1d384a68adb17842b65291881a0e6a8fac78f0bf20d043594637812e00ba317c35323e918a631b862f0c5246be1b6859b8b364a448d7868ea4af198401f803d062d476e3308075007e00f403991daa3eb1984173925723e90cee76592ba80af0b7419d40178de2005c02b81149d370ffc74d53098cce28d219dc25706754c1e2c087aca4e31ae47ba51f5a3ea47ea743c6691d0d3ebe2e98fae8d131a24938530583ae09a27b1c4031ec547d68fa8f7ea60735242a88d168ad316042b4530186da3dc297fc37311ad4bf60838176a57f102495f46a79cc21a9a97dc0f320153f8e35386a50b463f8a97cc6b91d694bde2cc86209fdb1c8438d8feca5eb11fc9084f6f86da3dba7adc4f51eb54bce9078ecb08bd4bc62f88e3aa5df05c48fd52eda42214dc70551f5868e47d2975c3bf098d4ba638b8e07241d4b9e2fc8460a5cb02747a152e387d60f2a970c09d02ed4b7e7df9016a5af171c96b52dd98ca065467352db863e193c33e52d9899637d296bc4f50d254b5633286a0a5a7187431085cf0d790a9e11f81db054e0872493c373124d4b4604480c0a59f0a148cd52cd80923ae2965c3f1008201340778ed8a59313ec29d4d6d871635b2943c5d10c3a186c24186bc9f9b100c7e64fa387fe11f421c4f83870a394a3c0cfa303d64a1c3da477b8aaa1e047c145318ef614c2963c50308b9361e6c3907ca52f17c412c82d1252e0a5a962c8b30002016a961c0fb21cd4b061bd908ea57f11fc7ef52438b9a490a354c66d0d513f3678d8fcca47f174491f4fb18b8a3ec295ec5d10c3543461fa848c91cb095c4724e9b88fa11822eac5d521a1387e03c848c8177475c74d80ba8ebb033470f43fd87fa1d72836c6b920d916462e9919304b23c1c1688f270c36187c2c89024a00303ec80052bb84ae0cd27b6cf6d0d214ae66f485ad1bd94ade8e48e1d09c94a9e1cb83ac9093174c2f88848a48717ac9214fa98bde3ea2459c14311650ea6330849f09460ea495352b58946129c26d83aca267075489952218b8e4882959c3ad094d4ac60ae8e6aa55f1dcc2d24e998a1e3a62956c38103714aae1f884a6a553013c0978ef0a54f047c04252a587ca1b3a951c2590be20b4415f52a189864a7e33a856e818f0fdc76b80c709194a7626984c1098618ec33a856f0949108623684208d53179428a86a8a537096416052998b5a16cc30d5297a26e0b022fbc6750bee15e2141c275050616f294ac40f016d16461248ef08aef17ac2bd43bd8b2219d42f583bd0aed3e9e3e285e523f90f0e33a8fa7078612fa949c25d05b54a462cd8f70a51f17ac33a858f0aed4a361a7864523054a2e086813aa513174c30d52738bd649ca943c72d05ed3f362e88041007648fc7e65285877e0e6a941c04100761102940c9bf0d413b261fd8ec887870ba420283c31c3949fe82d813aa4fb3984733527b82a604da939c5cd24e5) (ReplayFast.packedGroup 6 0x2dea585d1271de92bb61258fd895d303a40e74a6d895215242a584b1096a2dd49718b70946f28dc55280ef056244540c68af4946f069c5bc4943809208bc365486f80922c3486281d31ea521ae2c08b7a8cab0f447b583d90acb4d2c5b843158c8a18f499e83151fe113fe3098b7c890f0f449b28ef487632d745528a87070f025405a436f9fce072c56282f3030a0a860a2811481534cf45ae40a7954a036c05480450316004c15080a7035a2b6c5bc80fb027e2b141d486e70e3e0e1c1b78b20875302242a4854b223a450c5b9844508a245ec5b8438780660ea41c38b4a87531bf432086450a9218f411682150d9e04ac1e884a907623cc45b840a781f22bd407e80ff158a2b6c01e804f014d0e1e8918b5c842308b4108436fa6f63c6486e8b4a854316c42dc82a1058e3c6416142a1954a2dac150808901b6062c1c386e70e3e004c2a4854d044a2c841b78adb01fe03ec57a8ac5042208b41148b4b0f162c321b7caa516d60a8407c80a9009e0dbc57a80a701fa00f4562436f809e2dac32085b10d6a0794414937306da269a150c5490a9a0a74150836e870f15242a680c122360a741b7c22516410d4687b8b46857f065454d41e7831a063c54c41e586a207941b385b10b720afc78c81e713720b1c43883a905a226749b1836f0a8e28c41d486450c7a39b21b7d3630c8a18f47a786451cbe2f0c1b04351857e0ea41a8861316b20e240f2435186a20afc0e49363133a07941b385b10b723c640f389b9058e21c42a38a310752191431e8b1703d62e9c5b389dd0d320c5c5cf891d1f16397c549818315fd0d462a48a370a8e42f451842bf8a9228dc2a38a3103ca0ea415f90bd16ae0e1c59e42bf83ca0d9c2d885b9090e0afc4dc81e790da21c40f283670b721914820836f06a24dcc4b341e58752079461081e516d207940f38a3d0aca185427f8a2b26ca0fe486344ff8b56079431e84fe8acb07942a48a370a8e159451841e783ca152451b85471462079c2b2d3331475079e0f286150afe151c51886510b824cf478c886b10de0ea45b78b5916322cac78e8b930466074c3db87830aa60f6c0a580e90d9a1c84108829d07020d0448e8b0102f6383c54a8285133907962b2861303ca151c5188655147a15942bf8f1d0f6e1e0c2aa81e310e216e42d5829503ce1a7626786d083cf24742a38a310caa28f42b2857f0d3a3c743db87830aaa078c1d486450c7a386c4ee835f16160d0459d817921b62afa0f2c5471462195451e85650afe3c743db87830aaa078c1d4899d0b7216c4309848703ca0b2c4dc82c11f160e345a441e58a8e28c432a8a3d0aca15fc34e8f1d0f6e1e0c2aa83a9133a194430881e703ca184c2e085530e4a121c435886f165a2cc458d8b37029603a41ed86cd123a0d843908341042238f457646558d3a159424388710a8e28c41d485b10b7219142a6863d03922674988861316b619545988b0503d627741aa8317123a0e041608f8b1cbe05f457446558aca0724309899d0d3a15fc2a48a370a8e28c416589b914da28ec333865513ba0e344a14b5b8aca184c34e86990752413a34ec5650a8e28c41d486450a9a18f434e8b5b147a07244ce93111cdb0c4c7824b5b8afe151c518877b03c6184c7ee469d923a16ac31e84ed0d3a28f443688710b6216dc2a684f309ea2d6c5158a071d8639b476383828acb152451b85471462159485ec581147515964368871217a28f45b386990aca247285ec68b217a148435e50bd8b6e3b545154fdd8a8e28c41d485b90c8a16ac31e829306262674782cf0513b93d3e18b83649e3315242a6823f04413b7678c80510b6216e41bb8edd1e3319149be461b8b6216ac30d4e5f807a15342a5809d020e00ba592c34106bd29b62d885b9057e121c5b6494386aa0e040e483a90b6216e42a3854d0d76250c5ab9311090e184c9a08b488bb306c40884509830a29f2243c5490a9a090c11043a9864e14242438fd51e9e01042a3854b1fae4dfc9ae832d010201ac1d685050751142624386bb0b56397a243ca71064e3d3c24385470a960eb42ec85091faa16c42d5863d0612128c817824b0c3a10b4859891c898b11142b744879faa16c42d584870d7a1862243c5470a963d3c53683f1075a13140208fd50b62121c76c928694db3d3c7ea86bd174e29b49ae936d0659232e46583e507c62e2a465cfdd173122b62a3854b218122865c88567164913167a786410a8e15242a5806f00da013c02988cb11760eb481784c51d7a22b4450850b1e313dae1ef83e516e93d3e9bc8f4f1fc242f27a7cfd50b5616c4125861b26f23d3c9bb8f6aa6f715242a6909ea6f33d3c9bc894394da151c2a481cd12854de69bd8fd50b6216ac31e9379094a127c0ab853727014de69bd8fd50b6216ac31e861b26f2392a9c0ce4b0c394dee7ea937b26ff056c2d885ab1c96186c29c861ca6f7056c7ea85b10b564dec725861aa6f7056c32285ab0c7a0c9c19686bd048e4dea7a7cfd50b6219142d5863d174e3d3c0ad8327065a392c123861d0a721af49bb937b8632124c34e53778d324dda7a7cf4f26f54df69b991d89e9f3f545b38fd5174e3d3c31e84a5093e0c2434c83649e9f16c42d58fd50496187412385b90c7a0a54252849f1e9e008c14d537b8c7a0cb49bcc157094942f631e90bca6ef18f42538309064d)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8a56dc14d02962d42562c2271cf22c0a552c0e921d52a1e2a4854d0d962c0c1a8879f21a51c56225871494db00d401b8ab894b72e648798b86946f2b9c1ec8adc927703fc4594907886a44da437c24f1ca121ae18790ce909b11642b747d987ce4d1a3ebc5b10b564d9430f4777827a40023bac6dd015d1cbe09e92c28cab12d47ff463787ae468a2b2c5470a9618f499c83ac899f17043288e82876302fc2d885b70a92119c2b743a98a8e152c1f7934e83e321340f884ad09622b720f8cb81096a2b82060c5470a96025c21a8f93229d02a6027810b0c6d004e2db801309c5029e80180ae8027029c0098ac50a92152c2498b7501520f441f083d716e62dc423f83c88153029c05483b116e502a60098ac50eea2bd42498b7506de2a9408381f1014e14842368b79018202a42b28adb009e133c54384cd1dde0ea22b2c013158a2de4054846d16ea041c06080a70a4213fe26687670df204aa1d8c53716f907c600981f115890c8e0ac83f509bd0b3e21891ac814f16dc05384e281d7148c0c4813f039d029e5bc8013158a029c249852716e9029e5bc80a701d62dd41918013158a1904322863d0c664654543836f059e2a921b7c04d1cbd0c8e25484ad028e2dc2167cb790a92152c167917d14b60f3c2288b70859f2de4222819d07521ddc28e41478a92152c8bc40eb8026124c56240a78c82191431e8633028e2dcc5bc8013158a00f4083849316ea053406080eb0ece1b8c37c80a7009e43bc7378aa5010e4472053cb790152004c56281070c822b6c26180a721c1051e5b98b7900262b142928146814f228c4b986371cbe029c54341f1829a051e2498b7481d72dcc5bc8013158a0f842668a6d0182041456d40c196f2004c562803d0b6216dc2a4854b095229b42568adb16e2013c8e783cf268639ba054c013158a00f40cc819d15b62a9402790ee802702a45a590dd0182004c0758185150d03ae060801312764b3c5ae40c181522d2c089823704662ccc18a8b0c802703040548b4b028e004c56d80fb059e2a1c191811501d607c2191c0a91696151c2a682f305ea2c345ae828b04110b3e0098adb01f603045b980a91696051c08985b10b5603940f8811505e60bd45868315219e18720f8c0fb008e2dcc0548b4b028e00d42a4854b0dda1bcc37c8eb907a20f545b883cb095204a2009c0c116e602a45a58147022600d432285490c7a013c1b783b10e5e1bcc07482cf154a011436587190aca2c3418b82f52212045457a80f9002607b40f88637150e09b45998907064613fc43546378a9a152c01d86368acb03045b980e9006a0dbc0548b4b028e0b3c55280450d963b941d886f3009e044c2d885470b5615342a5803f062a1594179811501f2003407e802f15ea025c54380af04d64c4430e45658152044c18a8b33008a2d2c0a380350a8e153418d8209164209ac3ec42cf81822dcc07483b10de60dbc02780a91696051c01a85470a9a15945998655161a00fc8778af501fa0454179831b219e08245ae8b2116f609ac1458943150e3b94167465587621bcc2b28b3301822dcc074836f009e02a45a58147006a0bd4884811515ea001c00990ef0d9600ec38c8a8704da07b22b2c04f01522d2c0a38113062a2c3417a9109022a2bd407c886f21dd0ec606080eb07610ab611f82ad1cf10ec601a80c116e60dbc0548b4b028e3ae40248b2101522d2c2a383b106362c3417a87d68763044c32285490c7a38a418b436f87a20f841ea856516e90b3e04580e3015d03060548b4b071a2df430b8b328153195477280a907622ccc51b80e71616051416787190dde0e2c5b58b5d068203048ba8e3304d60724586835f05e61e74009811481830b3c1d88b3316ba0e2c5b5834101ce28dc0a286550dde3b942dc85ab150e0304057900f001a0bcc1b78b2b852a0d6a58dc23922612c2e07a80f1150e2a940608aed811202ba51bc2cf015206140c38a87232a2dda437c073035604ca2ecc2b122290ec6054861716f90b3e57a80fd0caa1bbc49d814522ad02a608980350c8a15342a5937b1642012407580a9166608ac0a2838b16d60b3c14e829f154a01341d8886f007603b404a802f0bb2033a437c3b126f62c840548b33045601245768035150e03046c343b181522ccc9bd8b21006a012432a80eb045605141c58b6b059e0a7c552804d053a1bbc2a6854b222a027403880ed005e2a1c07c9048859f2bb436786e70b6e16ac167826b01822df45ae8a871f162a9487c8af523ae0d0421c83878d320d82060c5470a9a09ac1368fef161902a61c38aa501822a1c044865526f62c84075804915da2dcc7728035028a02a40c28b0d22d208a436787110dce21bc0cd83b116d521be061846f039d0ec60c58a37031e2b6c7ac8af481830e1c552824b26f62c84075804915da00d42a3854d1fa203cc586822916ba0a1496782db15ea0a740468145031e1b3c37380c0854303f41504387870e4dec590865501d60ec457681450dde3b94543818510de09ac057800d022d21be586822901de092c16d829d10dd0ec60e5830716b903ae5b980eb01be03941d88b32870f0e1c5ae4aed87a22c2a32ad37b0caa2b6c37d8aed162f03ec09e81289617151c2a48b0a95db29b45bc46558caa2bb4599465581ce2c841158b21009200d42a38549028a1b2c1e88655224e) (ReplayFast.packedGroup 6 0x125c2b2841115ba2a6456a83d50e290d46079854d0a8e3f4400983a9026a000c1f88041093a0d449658ed9154a013c3ec8ad901f6395c0ca8aa2911f2a940098003091e2e345548adf032a44a23ecc05300a2010c0278aa50026000c247934d16be004c001848f0a5a0f5458a8ae3164e08a439743518026000c24783510fb2221629688458a522e723ecc01300060d441d4879f891e2e34283c523171d0d4600983a906a203a45af43518026000c24e8135028a15342a38fd1092e432c08d86ef0de20ea42a483510f3e2d7c9a98b670026000c24b8a6d091e159420883e312862a1c8298a9e893b004c0018497158104d60098003091e125c8598135259e2b040098003091e061c5b141358026000c24784971179000e009849d0a8e152c00183f30a020eb2001c003026a08bc3ec85068a13426c99e85091571072e2dc85470b561534582935703951f669bd8b950d1b4dec581933d163d04d60018507026a072c1838b6689a303bc2ec4135a6f62c0a060c17b1dd1000e009849d0936000c56590e90a0e04d41db8013093a22b45c580e91196230457d84d101822a32268c0030026127445688cb21d22b2c5c580e90a0e04d41db80350d961bbc5cc8b8122621c445ac8185208a41240e78ae101f2062c7ab413596b2004c24e88ad00062e2c0748507063a232c2a385490a9615bc1f38445075a126c2828411086a43a45658473151a13440c287610fca1b3a001cb590005019e3658ee50f95000e2838013093a22b446587d9076e1a340a6831d0006104424d8067026a134402d8845158e12b45674845876e053418e84d11dc61b2c377805b029a21140c28a89095a2a42422c5b10b56211408d861d05e63afa09ac49d002622b446585070fb2152c2a380030822126c0338885075a020403e83b7029a030489b80b70046021c447803511821b3c02d8af715361b9c25484b322322b540c58134911f2b1c55b8a9708962c8c375876508ed22161db814d002622b44678ac9006a016a033c013115a2a9489b90b68007004c24e88ad111e127400988ad11961a343ec800300ce221424d8ac6910b22b424d8ac908922b3a033c49d002622b446585070fb20edc0a6803500ce1d9402d8479119d1fb699a80b08f9705ec8a544d1806a00dc0198b4914ed0ede9bd8af48007053400988ad0082151c3f688a1119e11cc3b087650de21dac26887cb0006126c5638035208e019c57b804521be43bc55340038eaa44c400183b70b0222bc2828884919f004c4568b4716fd23060bc88c09143004c456888f81b22a9485b8095229d1fb60a684cd0ece1d443f680e901ce2a945bf8b3707720ab445047ed899a1db459e90fd16fd1f66009849d115a151c2a4854b0ade0f9c7178445075a12a424d8411086a14145ac90b7029a133459e876f15162b2401981850fca019a346c14d0026127445685470a92152c5c88e4901d21a342b783e71c5e11141d684a908222cf2346c14d002612744568e490d1a2a4c5898b9101d2232c5c3804b00661b3c38881cf03161b2c37785070936016c56884a914b641240a980f902691a365c3804b002612744568b9101d239240a688cb09362b4401a868c8a0f004c24e88ad1196151c2a58adb0fda1f642838b9917222a4c72480e9093610d456883ad006a0f9c5c3804b0d1b016c3658a5b0dde02a48238afe8a0f004c24e87ed0fb22b6c45688cb0a8e152c24d850716a22d3c5418abf0a5e03a421a8035075a0f9c5a6804b00b61b2c25986ef15ae411c0548af08a0f004c24e88ad09361a343f687d915b6232c44780450a0e2aac2978a8b120e2aa2447c49d0026126c456888f17162b2c54680e901822c1c36590ed11931bbc823488f893a004c24d88ad0cf2223c29789c7151610d40609137124643b455288c181fa439a447c49d0026126c4568b07144e03a45528505226e2a2a346c5b10b5629b418a861c8a0f004c24e87ed0fb222b427685b10a8e16ac2a48045155619e451388c111921414283888f119e186435c85c30ca207941c4868c95572a344838aaa960f127400986cb00ce1bbc3b7919f15962a3482380c115f51fb62dc85470b5615242a682270fda08e411d8235045e2cb45838b1d040a4cf45cb47ed844e15242a68b57045a088459447d996b203840198adb0026127445688cb0a9215343ec8b9916ae2c4c24d87ed15a20e24857831f16da046c3cf86f3259a2ca2589c013030a126c56847d9893a004c3ec8b13030a126c55f4b138026127445687d916a22d64070803315b6232c5ad8b4d0096016c2568b548fb32d6456d8013093a22b44658b130fb2126c56547d981c200cc00985470a9619e451387d909363b8c0258ac696272d64070803315b6004c24e88ad119606145ad8b130cf21fb63f68ee296272c4c5c04b5b8a8e152c1f383ad0a0a24f25acc013093a22b44f14b138476061407080330a8e153402591310d961b6c37790490236465c00682f3162645ac0574b4b871a2a0a5a4ca7d1fce2a0a5a3c4ad171d1c560c78714917b22f457e8179159922f60be8187156d1f365c6818715911f2e02185470f9a16042c287cb00cd1f3602185470a9222f43e6858900cd2cf61f084731dc21332599cb4d071a2cd2598d0d5169d2c8e0c7915e9643063449d4b0d81ce03845404b0b8966016a57ac04b0092)) (q (ReplayFast.packedGroup 6 0x70e04380130006123c1f88b9f170e4d2c232412980264d6409a8087028a00d40098003091e0fc424b85470a9245542cc806d044e090c094856f15ea070c37886cf03ce0f543e68b4f232e2c420f3c0870026000c2478b83161e2d340c39196838704d402180130006123c24b856508221d840e1847907aa2cca0e1c043166104d602180e901ce2cda094c0430026000c24784970aca104422281290ec211c459841298b6e16c423086f10b56004c001848f092e15942db843f010e05141f880410b621524717934b0952119c04a8e6f01f2045c45a8087028a1bf409440878086004c0018497157a021c9ac8134810f004c0018549010e123c24b856f008615942d885ab18cd021e0098003092e2b1c0438043157a16ac2d8838d157e4d6430e40878086004c0018497157a021c5688947026b0e3455f40878026000c24b83a914ee00cc24790b30096010c55e80e70aca10442d885b90a9208e41ec8135157e4dec0438abb01e212142b382c1152e45a414f86db0dae272436786e303864b4209ac0430026000c24b90da810f010c0098003092e2af41d48a77091e42cc1f880410b7216ac2a4815b1c862aec2b38087152e013476d8e39048e2ae413688f0810f004c001849707e2056c0208e431576159c53b848f2166010c55e8565082216c42dc8549017e45a414f82c10db620cc38f80850426091c0e98ab88087004c001848f092e15941f880410b6e16ac0f3843f01ee18540438ad1057e2b1c021823b045e2afc89f8aba8087021c0098003092e010c55f814b03ce29dc07080330b56123c2b285b7087e185456880f7026a104489886db071245a43e58ac3152e176455b404383ce004c0018497010e29dc070803307e216ac24785650b6e10fc30a8ad101ee04d4208804125963b6454b804f0086014c8b48ab5158e1b6c09f9026810f08a400980030b56123c24b85650b6e079c21f86150c8a152431e808701c203745498a75109a0ab49658a8914fe0c5418b8a830ace29f417a848313c9021e0a2801300060fc42d5848f092e15942db81e7087e185407b81350082021c36d86f10236405c1798ff1076242e4573804f1db10ec609a80130006021c36d86f1057e051408d82f31fe2123c24b8565006a16ac2db81e7087e185c5c48b19046a44c215fc013000616ac24784970aca16dc0f3843f047f152411f40878b56004c001848f092e15942db81e7087e152424e83b1010e2a2411fc47d0add021e24e83b1057e051411f801300060fc42d5848f092e15942db81e7087e185409a841100820d448b480b1010e001400690e7098a4134346804f269639bc0858af68d1b152451b884d153113160098aaf0a9221345c2449d847e004c00185ab091e125c2b285b703ce10fc30a813508220104549835122d22bfc558804d21de11965d1904d15cd0ec60258145006a16ac0098003091e125c2b285b703ce10fc07b813508220fc402083d9057e1cbc36590e70dde003408d80b105e629e47f8804f14fa3b648cb8a82857f16ac0098003091e125c2b285b703ce10fc07b83f1008208ec11a822f057e2a0c89f8a7e857f004c00185ab091e125c2b285b703ce10fc30a8135082245a4059826b26c62c0c1568a9c847f004c00185ab091e125c2b285b703ce10fc30a813508222b345478b9f08ca05140708b8300960f6411f9169016202cc556800d04d60ab48739363160508fe0098003091e16ac24b85650b6e079c21f8615173e11945c183d9151e03845668145006a1b6c7729131128608ec3468b528453079c0098003091e125c2b28411045208fc54780e108ca2e0c1d882bf15f911960098003091e079c54785ab092e15942db843f026a10441f885490ade21349a58445155a2e7457181a720090ec60098003091e079c11f8a8f01c216ac24b85650b6e10fc30a8b9f0452051401a813508220f641d88aad22d21b6c7729131128608ec593937b16a50ec60098003091e16ac24b85650b6e079c21f8615047e2e7c54782290082013415690ef164e30dc571435181c20afe8238fbf0f9508fe29185ab0026000c24784970aca16dc0f3843f0c2e2e92114c0130006123c24b8acd0a462b3a0f3c1e70026000c247888500260ea40f3879f0005079e1a892cf00260ea409a8003091e125c2b2841103ce03a45c68ac915f2411c37b873b09ed079e1a892cf00260ea409a8003091e125c2b2841103ce2b2455b8229152e063c11f86eb0dc61d9438681cf00c611cc1d8844b158d08fe0c780130006125c2a48b2308ea131456342298a9a151c7e880130006125c0f38ab907522b241a892cf14da04d4247856508220fc40208645009a025415692cb1cde2aec55f8111009208a40a5934b158e0f5490441e786a24b3c0798013075204d400183f1092e01042d885b70c8a079c02680951cde03e40888e572696062c23080d083cf0d4496780f30a9a151c7e88013075204d400183f100820afc76c81e7093a1c5456a854d0a8e3f440098003092e03cc02083f11db20d449678b3b07522be4322863d062e16c42db854902aa4d2c0428465049a08fc5758af715fe112c4f0471581fa063c72b449d828a004c00183f115422a6c5548a9d153208cc9a58aa700960f5446041e78246079a15fc145009e014c447849d03cf03ec72b81e7057d12760098003091e) (ReplayFast.packedGroup 6 0x2ac2e1801b0032194410388a90cda1e4c44d85e505c3145431140ab81563d0444640ab803602ac17088870657197418ac4fb07610b862828f1a8157006c7a0864d0156134c17087af1e0e41cc40b88910b8a1a5470184ed076e20f2170c881003237bc733879310f902ae01e804109f6128200dc42310aa13142b288650b0616042bf85070036218c3308073007a010403b85f50629006e2c1857f0aca21942c0850710ba01cc038803b007e010403a807710ce3c1c00d8811109617d43ea84df108202b42658c0b0aa22f7a00dc86510ba15942c180190cca16042bf801b0bea218a00dc07500e60cac00d807709be04dc40985890b0e00ec01f81eb015619e45ef80ad0fb902ae0f58f370f6a1dcc277864d007a00ec018803f0f022f6463e867f197e0b84055813d0996011c7a4450790ca217443380191e6e1ebc6f7850710b1160e78385828bb30b9c8ed4583898a1594432885d0bb20064330858310cd17662ec8f3710cd17663db878310263ec441c45d58cb212922b2c565090a22c22b2c4850ac9160e332803d0082192c79b87b50ee64d2433d4565839a1f9a283c50f25a9127628785e50c45108e01d8041247e01c401d804100ee14042019101086d0ec601e8041094d006600c85f103ca0ec421188928763006424283b11189121601f80410cba11962e68562884714049418e3a8763006426288d3104a00f402083b109f6129c330885103d61fc401d803f09ea02b45f043b18032209446888b91e6e1ebc70b87b70e4a1d6c039807100ea01dc232880b0762227c21187f088cb22e40e087f087631e3c0ae81710fe2483443d40198762121423291eb00321fd2232c073007a010403b863b08c912163c983b1803212143fa803d008240c4833863b076214d42524485898a127400c803d0082141c2508485094a13b428087fd100619243e887f91e6a1edc3ad84231e0e1fca283c07300ee137c91d87f4898b00f402086590a06129a24ec01900e601dc404923b09be121601e804122da419a232c673062b137c25240198032119418a91c71e0e0d8200cc5030031119600c84ed062a1194429883906d60b7c327850310ce3db40af87dc88cb06fc3f5443f887e219200cc18b062a006c00c817709c910fe18f8838876f00f40208661094d0c5618a8fab076300f402083a98c76129a18ac073007a010403b87911f5618ec33984a50a6a137a15fcbb502f631c2156c14b19190a7e33984c2847f21d40f38878846b17042e4881c8453150c3c687231e49081e01e804109a612820f3c6570ba9072e028804d0b7616cc16341c38386200428a87fe8387146428d8896826b0f9c953412982d20bbc8ec40b381e20fa422c9107079102a624c8646810f09e47be405f8c7613ec8ef86ae80bb000c1ce90aa8027017402f8013024d010e1c983b480271bfc3ab83b48007004c0218003161a0ea409a4003825214840438145006a010c0098003091e125c1f881c3216602a437d80b303ce2e7c0e5904f02b64dec26f8b270952250c3d083d915c64d2c5c141cb8166004c001848f092e1594208808703862a3c1a88afd0082072c571804f21de2e740ce8aac8397004c001848f0166079c5cf81cb03862a3c043904503320f6411f41e78166004c001848f092e15940e185ab0b6e10fc3088ba08397004c001848f008602cc59c85ab092e15942db81c3087e072c0f38947173d02ce0098003092e123c0e190b30b5615942db843f0252021c0a280430a8e1534291823f0452089c0e580b30db61bc408d82f3174a081c3088b0326f642e20e5c227047208ec11a81cb165908fe0098003092e123c0e190b301521bec2d585650b6e10fc04384110a92131411f80fb202e065437990e10dba12a48b48e2f151108fe009800307e22e149a58ae4845304a429180130006125c24781c3216602a42d585650b6e10fc0438145006a012c36583d9174a18445d140b38026000c24784970aca104404385ab0b6e10fc09482290a46010c2a3854d016609ac5d1861126222d02114ca950c222a4a0e1c013075204a4001848f0386004c1d481290a5a141a0e1c845171902a60098003010e1bbc8238129091e125c2b284110452405c0e183a9047e02a456f852d15c508fe09480130006123c57c852d15f9070e09480130006123c5478523152104a60438145006a010c0098003091e125c2b2841102520ea458690b3038608fc14f870f0e2208a45408b1b15110a7e0098003092e123c09483a92166010c5868087028a159420881cf03160ab43778229022e405c14f80f91eae29e2156c087028a004c00181290752010c586823f038615fc01a85470a920ab49bd8b95076e1b2c1ec8b890a72289c2c3858314d508fe09480130006123c24b823f0ac90ab6009812907520a7c0018043184214e40e18b0d010e051401a848f092e15942a48a2708fa15bc1568b2d169a08e402583d90d950ab604380430026000c24784970aca104411d838d063e2cd41ec8778853f010c5a58a80838704a402181c3053e1844610429f8386010c85741c38026000c24b848f02520ea48598043161a021c0a2856508220fc4320815b128e2a4c0e18351075e2bfc114870f039e062c5d385391eb2131c26f42299dca1bbc3f641e7844e004c00183f1046e41c45ab41298b6216ac02181290c39))) (q (q (ReplayFast.packedGroup 6 0x101232bc0192351192600c8ef08c6f00648c44631803245fa313c0191db117f600c8c388beb006475245d980323cba205c0190815175600c8e748803006420045c58032390a017c019005d021600c80848b87050c585459f980609b469043bb8bda48e2163c01905de0bb412e8fa883d317bc23f81e91d3e03342dd82c3058e3c5416982d50776389409781ba8b13167c2d186a70d29161e00c83f50e85005e01a801685c700dc171403d87c200f2075c0e101d5160e02586368afb1a1431345658ba64a5a1ccc5b30731045609e8114878b067c1e2427181e209c2021c3d300850a860bc82a08aaf036c96845538cc23e3a189c66106250c66330831885c70b7c17145438cc24212292c6852441141e32991b48a0b0e346a144cf8072440a262d11d0a523bb4152411581f6045200dc419233a1b6c05880050022006a170c2812335069e0d3813d01f612d4170893e807b149401e4485890a36fc0cd8c64890b067c0ce8c5288830e246b3443f8cda46ba0b9c01902e63b0a211c4f51e691056670844b19c50f16026804f076f066c0cb8c2c87630b447c5432f8216420c7b043178cc20c5a195c14d02fa14ac0e743298b26396a04fce1901aa0344246809f0be2460218ac4b51dd1019e019806685ef063409342e18dd21d5c061801107690b361c983d307450b260ab8f66854b06740e742a3a2b20a6c250427188b2034211fc1bf063e046a11ac4530c0908a608581ad0efd081e173908883d300642fe8675078a15f43ae821b081604c426341e781c21f2a0afcca1030a300a0a4c38d1ad901de078901a80eb0064321931f250a00ba039c1ad1eb1010679d900a807f050c093403d829212c40d384cd1df21e8201dc019009e3bfa00ec17f2211006e01c841907b63d9200cc0191052006c01d88528037006c00e836910ca192c8ed82dd25761ce43dd869109da0eda01dc5d9003900c61bd907e803b20e400e803d10d9007603a8073065e006c432865300ea01dc18f815f0a9e170478e87b70f6a1e0c3968773003a15fc2cc867d1f6215542a986830c6219a40f483dd05f249c47ba86130c220524018803b030a00fa01dc03b00622f8c5f780e70a5e1f2402d403f81c24cdc0028007015e3efc824401d82be0c7c01f8041003a1ae468d401d863e057c78e87b50ee63d5400e88b7039a1fa20afc48510c100763388019003a01d410e8d6e815b0b7c88688fd05ed02460c28179179101c62f7847f20f500f6056886705c20dc42f3815f10ca199438b87c50e4e0a943e08e05045209ac00c9355059602b401e803b03ce01c442391c706aa1f9c11f81bf039a08d47c480dd203a2ec2038c2e106e2179c0af88650cca1c5c3e28727054a150c2e283290122173c12982cb05461c94114826b00324d540398071007a01d403b827104de03741038c81238e06143ea4207807a00fc020807500ee08d41038d492606104c6ab80b11fda1b7a103c3fb0076010434c84410fc610542098206846b06140c4879b190908a60af826b00324d5417082cb06e2094c2f380ad0d0e00fc92e82350cd623340f385cf117e231c2e286c903d615242f5822910ee344468983fb067e16f211ac2e102be497405687170f8a1c948d988cd03ce22fa0afc2e1015a057c11a85cf238e0b3418a920521c60b2412e8877107619941b8831f1be21c5a18ac15f015a0b8411a91c7007a010440888210cca1c5c3e187731bea13242ea42cd82be0b848e382cd1022208416f86651fe90b360af9205238e20e416482e102be471c21f91b6846b208c46692050ba60b2487191c704ba213c9b0887882bf02b42628823119a174c17080ad007600fc332815f10f209741a98295109e0dc438b82c9063e37c20afc66505c2179c056803d007600fc020837504ae3fd4351873d14de18ac16e82df0f461f044278e050cbe495c19c88c30fde0c740af838f0cfa0b340e6817b203a08d2170c019015a131441b427386ea0caa056c485062a0b841d88019015a209c407882f03d60064407868b007600fc3e9836517b502b61708813062a218412985e707621a1c039807100ea01dc78e86270f6e1e0c13980ad0826155c3ea42739e3a1edc39283b104a6171c13981eb10710c5600c882905c20ec424284230b8e179c267881d10ea094c18a44cf85c20ec424284230b8e19442678f1f1029133e32887bd10a5108e00c882905ce495c18e83b1084620743f387b3015a1894707442386e2179c1739257063a0ec42e38651099e3c347b882cb0cda207c844881a85c300f401f82e10cc2108c1a98e128847214c1d885c700323c3c195882885c30b8428285e708460ec42e38f710cca2192170c6510ca60b82282c4230762171c00c88270ca612144178f1d1d061ebc4188def1c2e15242828ca70bca20b47f1877d1055141600c86651069108e00c8f16876321542808fcc8657095c989431586ea1cc2170c485108d08d62bf8bb9175d081e0208d470d3234d2055c0470e5d006600c801b898a219a00cc01907620b843308649015608d42e58665003600f4020868f0f6a1ebc3b98def0f2613ec2508207099237d44208e67107d0b8618a801a846b006c19584c50762006c00c8f070cca208c11a864b0f2613ec40c82070bca0b8440d43b1803613ec01e8041076222fc32e84a687630ec426288cc8763) (ReplayFast.packedGroup 6 0x210c0d94ab1977606246554aaf81e23d82547ca8f031a064c67348cda65e305c0bd8d0c8e2b233438a4a919522372a556c19d033230ba414c82918ba3742555c36106be0a2c18b4aa9830e3282553c0e101612a96996924695431fac6fe4a9f8682367a54ec0e301ca353253eca7d02b6393253ece4d1eba0c6241ac83514fa31ea54dc48f09c92a660a2814b19252a462288c5a951f32f40cc8d0e92a325440bd817917651006547840118e92a3e200817b17790c961258324918322fc0fc88c0951b06145f44a8b82da2a26176802e94ff29fc658817d18f52a1e0ed821c950705e468445678ace355a540d1211c55271e1c48d30886f0c8c24b84368f531ea44e3817d03122eb253fc179030e34320bfc17f180529f60c28bd68acf348c2b38d4a85e318fc17881df05810ac61588e7a927f126449f4a7b850a47ca53cd3031aad22b64568c84869b0d341b04a77990a05e46764a75830e05f46384681a1161a02536cd3b03122f9252dcc81030a2f9205cc0970171077671481dd062d25b66d3818917f120de127902e812325b4048817b176110060bc818517a10c461888e4c874b10041d288b68fb30d241a5883686231f641884a3786820d824f2c6690cce286a4f0d1c92279231e89088c693bb0e2c6b449c9850e3c4a4e3c7a918ee05ec5df496d812231b24a8cbcb030a31ba4a3cc01030a327a4a1d36914ee05e453d493f81520c0c340493b99020e346434923871a2faa483c185030e303a47ec30f052920160df81cd10090a662d585b9053123c68e48f412565234e735929509d1234613c82890b79221e4438d64919f16ac2dc8296919b007c0bb48cb97fa061c0c48bb4918f100c05b48c587d60f32341c3f107591a060ac8e548bf71ca42fd92788c4b1a043128682918725541b6896691831974985802e917f197482a48bd8bf60b02146c28d22cd22e62d6921c916f0e6c01748b5828a052c64548b182aa44e2457c5290a5a36c2456c1451181223e85181d9111d0f2e1e592e69103039c44048a9a142289a44dc2bd0482226a450c54b1e11227e0ce8c22911b22346ae487581ce21d244dc7290bf63d4244bc18d032e066468548939996064c65a487b828a21ea448c0fd1cad03ae0cc80ea911f1534323488d871a34da443c38d1a7d221620b8a529003451423a8bc88feb1fd44004655806a42b2156c14d055906860d08654910303840748be690fb038407480dd175521ee0a5813f18d121e61be81ba90ef0134076808490eb03740748c3a90cf219c68b486d848a092c18b4867a20a348a432c3f909bd218e2968d4c8caf3c743288fe48be717cc8c6865690c3091c18c485d8cea38a242cc26d0ff1029e05391448f731ee425345c3808e170a42ac1532271214e2a685ab0c8a3e9418b4851835a3a4a427c5d11f45213626f84a910971e847e49016908f0fac25c884582aa137a420c5ab0b6e10f2237c0e50d821b3c37186db228a11bc058483f835a3e82182c661060a191a41ec83d1a5e08c468c483d846608dc68a483b9a4a08ac69848398476489a41bcf9b005d0afe5e682be906b05ec0bc8bc49067063c0c681931859069e22881a6906320c44a881cd11a920c60e381bf120520be1ea8449034d20b696f80ae905720ac4168c17082e3032416c419083a3722415cdc51822107c6ee444b987a112c6a548299ba2113c2248c58904f08cc11b8d1680370f6c00d459f8b3e35021d2c3a5005d209614e837e90470b9c48588230c862094833836911f120961b6891c9047208c1b588d690470b9c4854821a52200ba337c2ff1c7d0cd612a85c90cde0cd22ebc5470bae16f240fc5c92629135626a84a48033013400c481d83ae080a40dc3e11275206613b828705650b0e04e80a30585205e01a90b4902b10d4805475981ea0fbc8a643f3829a3baa1a8c41106a10abe3ac86e085070754157805107e6156c727828308024182409c10b23a5204607d9124887f0b7c329843e844331cc0c28bce83bb0774110480f85be27723e6c5030f9a3972404c2df13d9200e02882430109200681f8dde8ffb2ffc0c28c9c8ff315444ca47f58a52149c6ec47f3807200dc0198bdc8fe31fc49248a468fe326ec1ba89ae8fdf317c289850f0a1a25b23f6ccbb032a30d23f5c2b71c3216f23f4c66525b51f9e9188c948fc715fc96d47dd881a103c01747d985d208123eac1df0b791f4e12b837506711f466f687cd8b5a13a231ac40d0c691f2e323849f073a000a1a5c2ef02d20d2a3e4c1e3063a0c4a3dec2551fe51ece124824f062d005e95584a280170db46538e071f79002612d9176800b002c0048007000a061400b907684f703d413d87a3a24245923a5c52b029a1d2a3cfc11309451e6e06d92170aad1e4612283128f1b0fa422c91848f0b4be4513421f847a087a064c48101911e062b88e288eff05743c7477d83f6418a3bcc09702ed1d761b68ca70f82381436186910c5638023abc37b1d291d0e3d687851ccd010603c80408e7b088c1128083005a0f2200cc0191db51cc600c8edc8e5f00649b9462d803218b231ac0190c691c9e00c91608e47006475347158032373237bc019256d1bae00c8fa88dbf006495446dd80323da21e1c01907851b2600c91f88d4f006470e46958032472a346c01924b11a1e00c92c08cd7006484744058032)) (q (ReplayFast.packedGroup 6 0x138431a835f171d13a60b992511c1613b451483599f821ebc70b81b3971a27b20b9c5d305a209642fd8294802f244c00b81730fa21af45bc4173802e39ac162903702e629ec0d985eb06ae0d5446982db02b204a409041b3802e39ac0b98a7b0f1e0b1499490370bd61f3428188d30c063b0c49f835905a20e040d943598c8613a42dd835b05b60c3c08e8ab7087207820d9c5cf05a20d6479981b28bd71af441a8493119905ce00b8e6b058a1e3c8689329206e219446988c10d7a05cc57488350922123c3eb80bd051617ac98e48c1858a005c735878f21a2219446990371181234e3e6850311a62cea460c6bd06c20d7c41a8a7f23aa1984145848f0bd711942f5459d8b3a3d6a432c15909262dd4274455b8c963d7c7e0445d8cca299200bc171002d10de1319292802f005c6ff8436802f05c400b4439843619da00bc55b0872173c32c82c5265240dc28185fd02d605bc72e861308ba005c478886511820d6a22ec497212605641878303127e117439382db1042481c33b4865802e1bdc47881fb22dd156e21c82c52652173c32c8e150a063d046f486f7158e43442dd85b316ea2d4457a815b02b223c4253855b052a0d6c5658316905742c4515443982e210de16289bb0d7a10dc8ba83611806062447144378d7a174c21b8aa90646125c8498159105621945b98438886f174c35e903706be198441584371c124b3c52384a7085a17ac30f482b8d7a0574162900b154a0c8c24b882b0cbe295c51f8a551ede294a523c323092e05645ba843893770b1424986bd137645d41b0815e9377140499485fd09c2464c0ae8a27137629cc5238a57139a2e562e392f293774ca42fe84e123260b1480586bd092626ec1c08c08971f424c4654437886e2a920b9c173171d2e4e7a089fc971f233446384e8971b483c4d74b8985ba2b6a4ddd24b13752e1e2f882d123a92a0e5418ca096771ea434c82be927724ec0bc8b3a970b16742924b7f96fe1aa25c1cc03031236ca110c22102f605e45db4b818882365a5bbc64116ed2dfe70387d296fb0e346b04aa9955236ca5bdc0f3158d2de66848a8302fa32842498db2958f3d045634b778c8a17f43194b7590ca2d425b9c5ad0b6618625b8c16f02d61bdc24788208fa3140c3e84b6d8fe2365a463c5ad0b66231a5b5cd63071a34f25b1c18f20092d7611682371a452d6e330927e9083000c1ce8840919f0c7c4b14305919e0c141484b59806a00cc5da4b578c8a4d8c18c45958b2e16540424b5583ae4cea5a9d057068a099c088802e96a316b42d9861c969f11f42f79141217d2d3674686bc96972d2c0c8922c9697342c0cd8c3496732ce444b8cbb033e32e25a4c5af0b6a18725a3c0fd22e648525a0d31b1a81248e4918be4967748dc6754b398322063466e4b379b7e065c67340a78112029a59acc51032a3372599cdb103122ffa598c1070e292cb677684749653170491e4a658cd22992540c0f5150246b2468c8d11f152c9e84b881d237d2c7e04e92fd11952c763368910963703d480541dfa60a09a40ef8312963316f48909304950f09045434b158b5e0b02589d06b217e1872588c66d142d2c2e0c48d908a5b14b45854b078a2a1cca470c8e1160d1ef62e487bc91df268427a88ee866b38143618334961f38a40eb82bd04d12c2e58585270a52374a296c5230a592c360408e1e84b7096c0174b0b9bb614bc6f04b079bc6149c6f34b05820e49d2470c52311c114b6295852d1ba9238e35e8db291c314ac6f248df91be238c2c088e0960703c486849dd8c02277257fc5d31d092bf62d685b30c3d0c6e18d928f1c512bee57d8c7902f62f0257dc18502f22f522f5c5eb15d24bda3ebc5b10b561f5c30c4af98cca0db416f92af1be9027e078809e95ef442c4eec60b0b7915be09a92430add141628289dd24512bd61fc83f50c392bc65788197032a313a578ccdb033630aa575c5ef08d5085e15e85f10436085c7a84ae987f20fd431049d5863e2752573c5b70bfa13aa572c2d706c90b562f6924085a70b4c16a808485b30ba417582690dd50b5e16b82d901092b8e1bd86b095c318d41af4adf83760d040da4add8b8e09ca56dc36925752a365468c9295b345a4801855695af31940c78d0e95ab05c41af4ad19966061460c4acda65614b42918dde938f271c672819518c12b2e17682e906b52b267358ac680eb115c3ea8074951b06145fa489f951a3212419c529039d1fb641987ed0332227a563d00b016e026e04d84ea95871c3438786f91dca44ac09342f781fe0bda55ccefb08c52ab64ac850f12cd2a2e7d08aa491b7236c49a851312610b1e55692dc854b191416340e581ba0a9200dc0e50035131607484c4901f3e5455c416982d22a2a156c1450559195e2e086568593203c4fb40c181c20302002c0e1000903262f780c88213042416442f7827e0bda21dc13d08752b062f78e9a865f06ac197462da64a18b2203c40725092afe0a192c48b2317c42c8406781c2019a36ec6750db91a36330868c878719841e141a59a8a33b40d28d54938f06640ce8c2a924f0dac493473d835a05260a489c71a8915ce2b9873c85e30bc41c04abd8a5a2ba2558d2131e52139a483c90715612aee89b8ebb1f1529d655d8a7519352aee53a81791a092ae6808822505d20c4a540c43315012ade3ee84e88367) (ReplayFast.packedGroup 6 0x17844d4885704ae19ac27691c909c613941e783fb035e368c2be88290a7a0d841af89ff091613742ca81188cd7192c3e78f008c5726cc2748a008bfb1ae48188f751d2a0d9c79d8399146615142f08a03136a17ee12b84e90a4a18ac2fd43999e7628443258a0f13f2171c27a854513560e642f18ec91ced06ce0d981288873368c6b38921079906ce0d984390cd629245228a430a2a3cec5208e7109f63b542fe9263133e0d84919466b836628f40d98a1f036610e45098ee70d521f047028ee71e7639c427d8ed502ba3e244cd85fd8b6e16ec2d6816f0be20b4479386f70cf606bc160821b03aa19dc57090f4887306cc4fa81b3147a287c4db84391ce205742fe443994c229744e186690e2e1f0470281cb8f9e483a0d9cf3b036627dc4f589e709ea072c4f44363852a0d8a164c1f922dd06ce0d98f3b144227ec2e38a09143a17943258665260106ce33581e503663cec2f88e7109f63b540ae85bb1476192c4388a070dee13d434887b70f5e1c9470b920d133a0b4433d8367035e0cdc1608439059119ee951821b028d19ae7388f4102ba2c1c3354439887218d2335c15d0cda27e427a8a110c960db43ae85a31e01167696a856d9cc23f020d9c1b3135a15b452f8a6906d2192c2748f4114a115b61ba8e711e8205743e987390f8e15b456e8a4e8adb199453741b3836626e42b689aa836716747388f4102ba17f41b481b28bfb0dd45bf45fb8e6e2b6a2cec59d14c639c47a0815d172a292a2cec2570cda179c1ba8a6f0d461f043d78e050f9e2f4a0d9d20f0e6e1ce40d987bb1bf2281a2b6c5150f9e1cca274c4f50b39117672383cc873326ac9798a1086b336846ce84b119a10d5e70b836924561a220d9c9cf14b2095c2f484f5170904a6489800982521efc004414785a23b5c9519193226e38a445c4009945204a40188008819348fc7178ac0801304a40648a270c9618ec1ac800906ae382c27686910f5e385c0d98147142d06ce3c7816f02ba102432081b3019a48448c9836106fa19048c98e950c2e277444d8b0f1fd10d5e0948a2706b20e641ab8a1687330df422e4357944e3d041ab8df913f90d5e3db835713da1e1c5128a0b13fa15142f0856d23fa0834951899286af192c1cc4147944e0d7c19390a11abe358c25884ad198e356c4218e2f094903260948359001200c4833878524b60d5c22e8409019219842f686af20ce00c43c78ac702de06bc74090a900a6051c71786170c16191c25282d906060c1222ec64b1e820e665128a0b0a8a0e621abc3670c960d644f2868500120d7c85083271abe2d146b189d91012285c1ab84ab1c450e664f689af1eb627f21acca29025200c40948a2706b219c439483670cc2192c90f86351c6a13ac27182dd02ba13b434887af1c2e0cdc4f64359944e192c094867120ce1ca41b383590d1e1a442e484ed1c16138c7a08399165223bc808858f117d0d663d78e1706af27b41ac89ae85f31e7c17c435586aa083e173908c8253244c515820f02e239ac094820f16220b9c0b891cd23f60d5c1aa87d086af05c43c7866b0f8a1f0439286c306ae19ec3cb869309ea26f21abc9a3134223bc7db41cba4fa3eda094c20f1cd213a42e7820f02e20d5c398812906ee072c7514357841e37ec1ab8a2708ba19ac3e28725144e264c4d791ff24ba277a1abc20f02e20d5c274c20f0bfa05c45888e6b06ca05c4912878f0cd61f143e087250d8617ec33d84e90f2d19ee52a91ff139517f610781711cd617f2335c9bf0b42329a2fec20f02e21d0450b867b1bf62c442fe866a8cf705c4398812906ee464c0e5d30f039519ae94087c10d8628a47db8f9913bd17f628a8a0a8bf7268c4c488ef1f3117ae1bb81bc8397103c20681cb005d0d5e1ab87d08b430d9c0dec171037a19aa2cdcdaf19b212c46db45718afe1d0a107c9ed14563d041078571258e385450b90b11416264c4fe85a11f4e399a2b8c20f144e173c22e80090a0639745a681132162276485082df0c9e49a439543598f4e2762107c9ed145228ac10783671622289c3258f4113fa171c6fc8f710f5e168c2f28e1706721dfc505420f86b21984588820f2162289c33b86bd0c962dbc767859a841f0d643308b11041e15248588a270d7a192c6cb859b06c20b7495188490ae2191a1acca17087e2762107cb110fe2083c4d78273103e171c2e0899313fa3824511420f841e0b7c4ec420f9fea166c32989a482e713d45c940178d4e1e3a004c9130012196400b850320d100260048017058a4ca481b80310f1e39ac27284eb158e434424985bb081e103415f817306fa034c817836106be06d431b831702aa09fc5ba4173802e0b140dc80d302e60d32004c01726521a1c51380090cd2285a004c017144e40dc81782c5158e4ca4004820f06fa0b6c51483610bd6367a107c00906c2005c92d8a29002e1ca481b902f11620b147a093290bfa057451384c906b249bc4628b7104c2083c274c4f513f9083e3258e950e5217b47e087b50ee619fc33d857f144a160410785fb1c5218348098d28841f190c31d831322de083a1acc35924a100265148017144e0b140ae9329158e22c4274837d0bda40dc2f58f750d5e088c321800906b30d6470540098ba63d041629329206e434430c88c507f216640048b708bd7057435585eb09c60d6627683588bd7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe213fcdb70a5236aa112c3e907de12fc31d84d484370614656420d859e29fa0c3c079158d01d603a821c819717bc8d3861e8123114423a40758652089202ac32701960154048861700ea1a8c106818704361aec29d8b2509ae13648f08ae4843701d402a80cb041a086c8498c150bfa478c454850f1c161f4210dc6a300ea0154065820d030e02443098ad50d2e3a344218e410982127c7a0806b1d221bdc09a82c906b508360658055012203cc3d8900a819713ec03a85030d79015627280550122183430180750d46032c15f8b3b12860d941af89c905a21af429a820d009e04c40978ae5077a086c0dc922f054a3cca10dc27704fe0cf43c387dc841b06d426088191e65032e03a80910196013c306860315ce03be079820c819738440db821b0369015635180750122210c70881b7036a086c077804d0926130430686130c2e180c254818b07020bc42908eb70c8219d479982b31c4e111406583bf067e099412e8437005e46c411380f90c7e053424d87a70fe61f3c45980551fd6334a178c091108638440db80750d4606d410d84930c26185c25486bd0d32131c3a18a2709361e9c8508d5f198e2c84677421b84363e2c89b847d0701086e1d88c54841b021c8fb4187a5721eaa048c20d0d4602443d186bb09ca15bc27185b71d223a5c19385cf00ea478437b81871bda17f4602835b23c619ec0e54187841a1a8c04887a30d7613942b78e911c163a5c193807524c644dc58d8ed70cb2128c77d8505043618ac0c385230fe1086e2b988a8841b1a8c04884e502d6138c2d985bb1d221e8c74b85cf00ea0d9c0d781ad07020bc41608f27041a1bdc10d81d506362cac6f6431b864e1aec2b7887b02ba103c2db85b32392382c93180b71636409403e92d30d2e0f242bf86470982198c264831b066e061c2918a2713b228ac2b58af913e1061e0c38c90866f478c3e8856b0bca27c465387c11c0a0cdc51282df09e2274a18dc327107a1eb43358c8f188636046bb831b1ae11eb63e887ad071a35423e5c7cb093e4a7c26047a3812201d435184e309ca3a441af87a30f571f3446547a3881e1e8c3d586bc8adf1ec470588431c82424c58684c10fae15bc24f47cd9086424c26087d70d7a3b4c29d847f0f991eae26982a30a751e8e720909300f21af480584830a75163607a87a28123140c04845738702478c3e881cb0a1e36ea048c0750122138476a86bc8acb0e34699431b8a5200d42c6427d88322cf2048c5030d4609f403a831b10860c9c048838d12a10c6e27586bd0a6a14dc26084c30f562d4213ec84100ea1a8c84c913706361a641b2828b04fa0d7c35e85350a6e2b7c0dc8131067a0ddc73192bf081a103c5a8802f03c215cc84092768637210484c80750d46215c292881b09d61e3c20690250eb615948a9831a90af13ac207829b16a11cce3998c9090833cec03a8e970d791fe66da8d1f1b3242443fc481f89d62b9c463409b81360a6a3d5c67507da1eaa349cda50a4e1a4a40dce6b017505a60b48fb8851f09f414785bc90134bac01747d78c76130a06fc0df089e11d23eac047157d1f4e25b86468f5b1eb454847d193aa28423d6c449089e315a3d3c7ad0f4e375c1ef8dc08f5b0f843d647cf9166016c0248cc08c7f18fc68147cd9d6e19d494e83c9010239023d6c3db07c6371a3d3c3dd07ca370a3cfccff02f232523c3c2951c4e07823adcc5525591d0e2978da48e6f05340a28c988dbb31ac0c28bc68c7f05ec5fd44c797f205ec68041cb86da072a233c52f10350b5664c818517f501d6351867320da0b5435b925b06be0c9c03a84e5035a0a7c849873680eb1a8c35b932515ce17b4339925b05aa48ec03a84c70d460b543398731064e0d7c3a14075a64a2b9c339925b0bda1e3c20481ad035e05ac0b7846b08ce0a7c3058491091e01d2263c1ad02d6131c14f83eb0922497c450863f079235bc30386dc8e870afc5bd893a8e6f1cdc3a0c1cd11511cde6b08187190d01d603a925e8e6706145f946dd8a92463480c86470dba13843ea47319086124c261472f87c2016a395c43b1f92430a214cdad0966335a043c0f3010e10a2257c31f140512ae25584ae8e2f0c7c50e46a3839a151234dc7731bed1a4e2978da888fb11f475e85ef04ba39943978841050a4a32344c4ad096a3352343c04d00a62baa335cd2f030e31fa315c187191117f62fe8c8f030a2fc22fec18703122eca2fdd1b917d517863d483411809175e38b86930f824d7c4ca4545836639cc094452582e217d484644398b9e1aec34d41b3825241cc0d94421980605ec6844399a13a1292128c15320b906ce0d987930251072e1b889a6836704a40d986b925f217b48188f750c7609444fa8a1f146a26dc79d8a0507321cdc0e5439994260ecc51c85e30a8a1e1c8fe87ad260e266c2bf8a2f251245bc08c827f23ba10e2128c6b91d2a0d9c7ba903104a227ac5048f3b073226b432584e913f50e664e28a67149e17a42a285fa84a31ae497c863b1eea17b479d825113e227a44f989e70b8e13d46fc87b70eb61e1c98387ad0afe27bc2e6926d0c320e742104251a5f23cec35c8e9506ce18ec7ba90310bda0e642fe864b0c5615142f083b30cd617ec6fc87b70f0e47f429293070f5a260c12889b10afe175c944916f1bd609fc6d1466b86ce3cec325862b0766) (ReplayFast.packedGroup 6 0x11767bf83bb0c5d10f62e9825905a223f47d743ed81a21fb21cfc9751cce25c21cec193033232da1b7cb390326225c65c43258a3614645044307860e067c5a543079696064c0ce8c32854f17d4202835e8533146c28c892e850f0a1c6034297851247ca13ac71713ad08fe6f5845c844b2d3c3104209a516150a03ac2a700e905ee1fa822481b705ec5b140a781b6029a0f9c27516a907c6022846e83cb051411f41c987ae170a02ec3d1073d006e07d81951cad000e2db84e3000613ec3158053009e19042a38549263e4ca40f888ab11462294453858121e1000e0f9801b0c2e07940e4805d0036000c27d89e3144e3bcc5b08b6683e72da40f2c01b00061e9c0e4805d09f6079430b89251736289a0f2c01b00061e9c0e4805d09f619042d889e3144e249434c86bd0d6a079451b86d083cb006c00187a7039219042d8805d09f6278c51389250d321af435a863d03e60b441a98b7706fd072602e801b09f616c42db86130c2a4d941f6846113c6190425f85b10d5e0794094868080bb124c001401b8a06006c0e4805d00061a5c2dc85ab052e1d0a0e4c00309f616c402e861b0c82191431e86bd0d6a072418787ac839319042d886b5003616ac2dc86450c7a0a54319405d8036000c2db805d26ce184424984eb0e620dbc3af405d8036000c2db85b90b5621ac14a850909d5006e34e800384120a64183801b2136000c0e4936316ae0c94865854700b90c960e48b57064901763d18904800713ec104829900362da4001839d0c8216dc30b84870d7a496c27584d10ebd006e104933d0c8a017418b801b06b6152c368405d8412006c14c83070b6216ac21e869900ba186221ec307087a14262a583608037082499e864500360c5c001839d0a8e0c1c0f986170c064dd499f890483e7072427d86410b6216dc2d586190d7a13ac592925a80370824183933d064a0bcc00d805d8bb2017200dc1c904d60a6410484fb000600e41ce86410b6216dc2a385ab0a9218f4243861905a24d1435e8b7709d62b148cc8dbd24b601cc43e87870d9a1c6c0f9801b0caa237c567819d152d07ce0018f9f0a1215440f94325864a017214cc2090a8e15347e882990c8a0c6419390cb11fe08242a3854d1fa20a6427d864506320c9c865805510610c1e9b5805c85331eac104c5b90b560a64183867b052e08243a1467b853216c42d583630c3918ce51b8632860f13ec14c867b060e18f45bb85470a921f3485788df038e24f23e6d0af0a8e15240e681bf144e25e42c089768cf74d9c34c85ab0b620a6427d861d06c616e414a86410c8a18f435e836124b60d04319436381ea2b1a14cc36326ce18442a385b90c8a16ac2a6867b052e426c9888319053119ee2a385490cf609242cc83f900b919ee1b193510c8216e4322863d1be618ca1b1d3670d3216dc2a385490cf613ac02e854b07f241c4893824906c519ee3e685470a9a19ea3e6c6451faa0c5c27d864126ce1a6435e925b0c8a18f43d6cb250c65176607b83f50c4d10f6001839d0b7219141b2834d10da176442942098c8a151c2a6843d04110d8e2dc86450b560d8a2ecc24b0c82191431e8fd91f9e176221ec43d1c991d7e001839d16be2a149ad8aa30ebe2d9200dc0031722006c54947aba59e1b423d3c24b1fc11e8e0018b090aa22d9a3c3c145027e2ad21b1c31706c51d0e3a18b2e860f000c1ce86410a8e18f41238307111d1d0e0018547150a2c2442c8b66887b000c1ce85ab0a9a091c7d242998532000c1ce85b70b5610f42a3935b161224ac48081eb11d11cc600183db07ba2e2a34bcfe721a51a063f78ba48cf70a2c988466b84920c4a2a5c5b70a9a152c0ba8630851b0a3458c463f82161de2140c28120f118ae037806d20e1180e5698179030a2c049678a948bfb3e8418b43bf8bda0efa2e7d09d106915ce7d0883488773f2421d456f8b6a16bc58240758b5e01d22b5c15b206e0cb2282cb5d10751366467894e89af26d44d684cb135d13562e69094898f258c332896688fb009400f802304be1baa23cc5d30bda47dc07a90cc879310c471643bf8c42410c30f407583b601d219ec07b00fe435a0b6c7d902da00ba18dc6651fa619fa143c185194909fe24c868080ab0c9c02a409b86820d6a02ac0551eee026a059c035007232a204dc09b04fe0d94142805501660a1c421833c84ff0a1c02785250167015404d8287108602cc1af8a8302be3cec97d40b384fe026c1b282850d4601541af8ae3050e210c18d80b315a109fe14388430136015418d8a8302be2aa4454919504fd02ce0b880b2877b03a48b14287850e1a8c02a83b189a60b2627d853c850f0a1c02a809b05920d7c1b28285067b05c441a42c98d460154254818b02be03cc0af8aa919422a0c66c87a1201620548ca86ff0822366c13f8dab0ec60f6c0748478850f1a8c04d82c906be0d9456f82d11d220a1c24987310982190440c8e891e650b2619e80550592424c272433d80aa124c164c2c91acd0c6e6518a8d259e359a0c0cd09194206046d942f18926360a059c8a923c6143c3c787d081370bc402a809b164a052204dc2f106be0154059883514fe026c19b40b380aa1a8c42181b715be0ddc18d88cd0e62124c33a84c101660cde57e84ea86374dbc89b42f180aa367a164cdb71b5e149c45442b3a32a057a152cc97030a)) (q (ReplayFast.packedGroup 6 0xee2033cbe901c2091c68b803700f6020c03f85c51a46074c024824f1aae089c0c58d450e3e30f40928cc5035635546768caf0116223c6a786d500ce051464284971a9221c436b87050926354c3a781a48dab0f8c1ef83d91a9a35246a58459072e12e489e40678e3e30f40708d2300921ee436080670bb61b542088529042a35343c68566911f05341f285270bb504960c5824f048e345c5f480e11aae04fc0928d4f1f861bfc43ec12b0b3f12c46aa4125827e2fa4070824f1aae01ec041807f0b8a348c12382270f720494642889f1099049668b80370092125c6a483df1d721b2c37f8719024a07bc67691230b3d21c65f4808b01c244b42498d528e3f0384691808922361b9c38f905e90d7053495241a599da06940b1486781ba2cb4072486581e22ac242bc04f026e00a437b48539062073a420c0e101ba2fa47e38c3c90471c9c6a547cb893635223dcc4fb05751e2e417912f187a14f620891368577050c27242b7836e06d462a82b70576152a196d1371879060e54e8183011610747fd80b08287354c400883d02863214121d1231a81050e41e818910a6050c121832d00e63314418881911aa354c08a86ef0e1e2af46a687b91aa90cb641888d51682448c64287cb10aa3f2c66242439062062441e8853028614f40ad8d531aaa208c642849922461e2c337849709a62154662813f168206bc61e82430e1e1c64196930d049e29e443348239062062441e8853028614f429f8d5510821ee60a28113028620f442981891aa620c433087cb10aa33143bb8115096a1bbc6a5870f048630f422c87b88f97198425487ca8a7b240c0948661095214f464287cb8eee331403984bb1a8a208c284453d82b6041c3c5866f22e2125c7fb91ab14f224e20a1c853107a06246a988311a9e14ac42b8cc510ca355429e84b1120604a40a18661190a19bc70587ca90cb354c6a7852b031220c443848579aa6353c2958853107a0624418807310ae351425488650cc2208c2d88d4b07ae21ac438c53d11b921ae6a98d4f0a56062441881ab187a03741f948658a7a240a42cc0e901ba353400c8c3c90af204c29e812890a70bcc420c327107b062441888d7029234c40a581891aa620c40d781ad187a33146aa80dd04861c3437c8d55207204ac2228451095212c46a589e11a9d20ee8d285088313354c0be8ced03122fa427187b10b5a16cc58d861e90633cf40c58d55033a064c0cf8c3d19da35140858f57013a2a7c0bb481b9f42153444f4819827e05146628fa119090cf62a68c3c865703d4216863c859f439470c86031f8d000e14d82cf0792174c00142438a4603920e4c41102fa0574126824f1a62052c1248d17006e090c6918049044e01ec05f80dd06560cf405e81c8867b05f4126824f1a62052c1248d170486348c0e9826b1032089c2ef81cf17d21c3c19e871905e607b240cc24d1003148c6aa432b987a33b40468c8505ea2d1a0e4cbe9083e352424b8d4f0a560cac0e4870d1a961b8c1cb81351002111480341c987ae07242ed805b198a062c25491ce882b105461648158a5e35f23fec5290a4e35d23f9cc190a4e304a3f8c5f10c920b4c30f47ef870a0eec160428181e60a023f5c41d02cd0a5e38786ef202d049607f812483e3022402280e1006607c42ed40ef8aa21b62043c0ef010e0a5a3e4cf8725b510ee21d87a08b4b073417c800910090be60278f2285cb0db457c84c905be1694396864f063e0be2122cb27212e09141724479925211e40df896888f311e42908545125111e652681cd1251035e7c0847901ad09be3dd86c70f6e1c9413787c9071d1f9e738805f09f62cc425141cba082072a34ec4f30f2d1a6634c84fb0d79097e23d83ff1fbe17bc2e886b90d3a3c420e5c1cb1371096e12f825a8fbb1f7460f818f18f11f760ce81931835050e0a180fb20291f6632590868fa7171c1ab47ad8f5a2a3a1dfcae9077d1f3e6df819919bd0dbe59c819f06dd1f3633091c48a8f174c2a3435786ae1eba344c4bf22f63b4426144798142150a214c5ed08f24982159c2b315050d661ac8689085110f61af843d06c11eb67b082c68f57480c1a447a786820d0c2db81488f473bf415d864483531f9c0d487fc88fb03c47a24003800611f22c6c0030b1911e600184788adf000c2b7478780061f4a043c003010d03be00180ee851f000c147427f800609fa128c00304a1051e00181468ebf000c5ad474380064bc2398c00315011c5e00189dc8dd7000c75946d180062bfa34ec00311a10a36001828c85b3000c16c4697800649d2340c00315ed19ee00191f68ccf000c5504647800648d22f9c0030be5191600187ea8507000c141427b800609ea11ac0030469027e001809e8c83000c92f40a9800602a231ec0032639164600185908c67000c375462f80063a8a315c0031905186e001918c8c27000c9054605800638ea301c003232517d600191828b87000c84545bd80064442154c003055116e60019018861b000c18645b7800618122d8c003214916ae0018fb28aa3000c82d454d80063eb22a5c003204115260018dfc8a8f000c7224543800616f2284c0030c8d119633081fb08c9121e3328918804704ec09c802300f20342206c3a704090d2620684ea835306a436e416d869205b222ec5d308b90c8633383210b0a19f2237c3411895) (ReplayFast.packedGroup 6 0x62c3958c84806f02fc0ae81b5006e06840ae80dd09ca355408281510316124c24d8d4f1a9204dc29383dd09520fca01bc1a101ba01143dc818900ce03fc05e84930936345c69880091a9e052c6a48037046612a41ee805a834b0c0c28441a1990a03f40ae8a77011a062c06d870902c5036e06d8c84829f09ac145907d17d103fe02a83091a81036e3789046817b124c81e8d5480cf057402a8a77061e350201cc1d521b1004e0d280bd190a019c0098d4f029e00e4676818b035a06bc6628d55028630f4258852701ba00f44088d4d0df24654386889f039d02f60098d4f007233b4113818b034a06b40d78cc51aaa050c61e84b10a4e126c06e8d4907ba1f52009c03919da019c18e807f0106062c3dc883d092632140098cc509be213405cc4a900aa0bcc21d4013807233b4009810b201902ae19483cc80b310c421a8d4d077a352201cd2b102ba004c033807b0106062c3dc80b900b230f40a58039091a05042228be9195e45146aa88670dca148c2938d531a9e124c055403981ba052c0ae822700f6020c6a680db01fe02f422284750dce1b8c367870d006a00e415787cb190903fe5f48caf03e102f66a6814b011a02f405b8027078e12a407f8cc5097235546a787f5223a3bbc26640ff81ba03fc87086ff203e35041458d16828338b422b863c81b70f6c1f08d491536353a05cc0130f721e346a6806700fe01ec036818b048644dc0ae8caf02961ee43c68be9153a00cc6a68167039e1f9420c8711107235246ab8595026902ae64280fd209500760258227047e3ae2009c18b010601ec11380671a96004c05c8ced03a62fa465780db028230f40708033009635540558d570492345c11f80e10066052c2ed8eb90a4e1bcc6a7801d205502ae033804b063a089c0c583d9111e353c0a48493036202aa0a0c0e10066052c0d081411a9906861ea81f08283012c3dc848d088a11d437386cf0b06084a06dc1d317d2038401980b900ce052c67680131a96089c03d808303161ee46a98141187a0a846a6848d088a036c23a86e7226207246ab414183a62fa405c8ced011632bc033814b1a96050466281a11aa90506033831d02810a861578eed22bd074e05c807b00da207a05cc1430172004c6a5807b2016074a11fc3d704270f4c6a781ef891e35220e9cbe91aaa03840198cc500ce089c0c584b5034a06bc61e8451228a1b9c37e858310220a820d2c067063a052205cc067063a1cf2009cd4b00ce0c7405c8013034a1cf467641a58312019c0a58d5308220c7411381a51002062c0b381cf17d21c4c3b181d31a9208946a6912f1aa9074e025803907a6176a0d2c0dd187a05060d88148802702e46a984111a96019c0c58cc5028206240a18ced01fe355429184b50342059c18a801117d203a40098d4d088a0ada05cc0b917d210446a58067044e052c07081a51a9a10ac2678d48834b03840198d4b00960f540d2824323d902e62088d4b00ce10c421a8d4d1a92052c07480b8834b352c2248d548173089c2674067844e01fc03d8083031634c42e28247049e348c68b8d5703a6019c0d280b91a9a07bc6a5823f08220cac21a8d4914f20e4c1d0874d0e8a1c843a88213222e0a742228c5508950cae2b38d4d01d2345c01b8d2300921ee46a9818910c6176c0a681451a9e321424b849914f247c42b0857b14d508fe6a680e9049e06941238d17006e01ec041807f0b8a348c02482270f7208fc6a9818910c6176c0a681451a9e321424b84991a9229e42b08884847f089c03d900b19da08fc0a68145054340ac6a7423f81d200dc02486c10dc62c8c19641ef9a6202e46a680e9049e019c0d282471a2e00dc03d808300fe17146918049044e062c11f8eb90d961c4c38c82af0542402c67681ef093622b20f7cd571a2e35240f7826b01790a860c58d310172353411f82471a2e00dc113824f00ce069403d808300fe1714691804901d23ae438982af1aae0a8421a9302855f354c0c48abc854334c41278067034a091c68b803700f6020c03f85c51a46012405c8d4d01d2089c11f86cb0e32062c88282f300aa176c121c5291aa908fe09f814d028a33146a7880d190902e6698824f00ce06941238d17006e01ec041807f0b8a348c02482270f7208946a48a79017238b41e4841108664af46a983290be2315461e80dd048645ec11f839109520e843a587471a9e1b2c25c813f1989090e6ab8d4b0ace0e4c2c58789074102e66988067044a062c2228247049e35240d28d17006e01ec041807f0b8a348c0248d57044e1ee479085ef217602e44208fc719da30f423a86e70eaa1b3c88b813f029a352c66288471a9d08963dc87590bde0caa0d2cd570f720f8c1ef83d91a9a35246a58759072e0892033cd31024a019c6aa4125913e090c65740679a622fa407082471a2e00dc03d808300fe17146918049049e355c113818b111e353c09283df1a922a6c3dc8497190a019c03f8083031606b44268cc4824b062c1138d31049e355c03d808300fe17146918049048e345c01b8be901c2223c6a78067024a0d9c75c86cb0bb61bcc3858ee50a46354c0d28ced035a124c055ccc5015632120d2cbe9011641f42498c8501fa0a847818160824b018c09f814d028a33146a78c8500e606c408284971aaa33b4657909d201a30f46a484a91a96159c4388451055e))) (q (q (ReplayFast.packedGroup 6 0x20c43dc81890926227c8ca854d1aaa353461e844f0a52032c4b7403782ba004c07480e101ba35345f48c3d1c3200dc2734019802620c43dc80190312237400c88011aa5006600a8d4f0926006201bc431059d00660ae8a77190a03f482386ed0e0a004c00c808b011a0cf45f440199062058a00ac0131aaa005425484b1198a473c00c8a77113e204c6a08229029100660098d550a4e20c43dc88dc802b355429384c90026206441887b912e600546a584c107ae00641f984cd01d2038406e87671a9a2fa461e8751044a1cfc6a48445008500566aa85270f7220c400983af11ba1ee44188d550a4e004c4b984c910322d0c59f81890032331401b8a270936130c6a486630ce619d41ee897b12f213344598769002a04040818747074615a432686d2806f06240098c8514ee227c2a69195187a00f46a64019831220c4009881b1f4230f453b889f021646543bc8d411a9a0d0407f8d4480271ee40c58037187a016c6628047027e004c6a7805917d200cc070805d1a9a0064676809d0286355429384b100c61e3403b842f084a10ac2f88d490a860f7415a83f3099a04943b685051d71018e0098d4f00b633146aa84b10a4e01645f480e103161ee46a584c107ae00241f94019806e30f402e8d4d00b22fa40318ee50026353c02d8cc50f72079c208878d1a9612cc00c80c080bb004c6a783e10a5e01645f480e100b633140c587b91aaa12c403383f280b3025401b8c3d226e0174381876f0026353c02d8cc5027e062c02c8ced08ce353411284311a92354c1ee852b0999016602e87030ede1bfc0098d4f00b6331409f80470286355402c852700ca133204ac05b198a004c2cf8d4e80c71bec02ec0131a9e016c662813f031621f200cc5271aa9004e02e902900ba00dc61e8013003205640ad8d310292321401b8c3d0f7206bc6768a771aaa148c6a980630f1a10442188be903ce036c36d4063806e30f4078805b198a004c0c58d4b096a1e843bb87010df60bcc17a87211dca350468b814f212e082c101881d1a462d7401281d1042a08442b3829d0ab216f4069405d80b6331401b8c3d0026062c02e8d4d003205640ad8c852186321437d86ef00c6411c6764063806e30f40d7814880bb016c662813f006e30f4009818b01d201746428d5500c606bc6a283891a62056c04a87a10dfe1be43b1870d039e227c076878b1045025602d8cc500ba3214074813f0f7212a4004829710a5018e02d8cc500ba321407d80e9031629dc72b405d9aaa01746768493028501760ac805b198a04fc0c5805d17d2059c20c84971a91017602d8cc5006e30f400980ed10ee1c9c1f88d4b1a9212d489a846905ed016e01b8c3d0026355402d8c8502a2025442c80191a9a14a42498d5300c603b443b872707a20fc46a58d4908920e4c20b84730ec21d2402e4063806e30f46aa81ab19da06c402d8c85012a054400980191a9a14a42498d5310b235140c58be9195e1fac20e818300c6079c00a86db0dae1b8424b87490e0a1d9439d8d4902ca11cc27c83a106661134223857c812b016c6428037187a35540d58ced0316353c0a68527012a353404d8be90fd6059c6a984190f95026e6a78037187a3554293805b190a06c46a287b9036206ac0948f8b10861ac48fd882a812b025401b8c3d1aaa149c02d8c8502a206ac0268013031603c404283d107d2352c25683f3031243246574095806e30f46aa805b190a0544026801301b203a407080851a9a2fa41f483ef012a0a6c6a58d491aa612b41c9853d0e95016e01b8c3d0226016c07480e11a9a2fa404a82a30026055442c405b80b600dc61e81ab19da05e40a28d550362004c0c581cf0292149c29481531a9e00646a6405b806e30f40d58ced11921c3a01bc03719da026c02d8cc5035a2d0202dcd55013600dc67680af0286124c642805b01ba062c3dc8d9f02b621341e883eb034e352a04dc0a7095200dc67680af0286124c642814500b6037405f818b1aaa02c466281bb0f421ddc37d86f905e63b9438681cf0a52026c6a6826b232a2bb45f440b1815e00dc6768013035a40bc0a440a7815e00dc67680a711623312053cd5502461ee4094803719da02bc0a18493190a016c05f818b0a522b7c6a6919517d2029c22284510a16143c6a589371eea2312053d145014e1b9c13586f106b60bcc08a40af9aaa353c0a6805b0f72149c07287110ed602bc1f080bc815f016c6a7814d0a4e0394388876b0e1e3b9438686e3006e33b40a184ed01ba062c3dc8b43167e35348ca8be9011202c4057879b228a172c12985e907fa0f7405ec4cd095204a202dc03719da062c3dc818900b633140d68d451aaa02f46a78527001212a407f8d4d232a04940a440ff8a4e053422783e1099a1d9c3b5871d2276147a05ec03719da016c6628d55035a062405f87b90926227c8ca8d4d0a52113c0048ab91415016e02a8661031200dc67680dd0f72016c6988125232a353405e8d4f092632146a082fb1aaa20bc29485091a9612dc00440bd806e33b40c4805b1a6204948ca8d4d027e0154330801303161ee429783e1001212a426687670df21e846428e37224619bc7ed405b827e01540c480dd008a062c3dc805b0926353c6a0830f104e02f437f812b039a12a400440bda1f61f2a033c13f031614bc1f08009095213fa02dc05505e6) (ReplayFast.packedGroup 6 0x150a010c2b31551007e010801f09da138c3f080ed0042007c27a84f309da01b4201888310fe034c2a280d900a10086029804d0bde1024235401f8042034c02780210a42007c03680ed0fc2151403587fe809f0084290806d0fc2013c2a281c2809f034c010c06d0042217c287885a804301bc034801f1e821234036810f01fe03b43458053009a008435e8828804305743ff889d02e24784325887306ce1624780401f80da043c026804f138e138434381130242008400f818b02ee01a4029804d009e01bc280848d0246105406d819508dd048e3f081c111310486289851b1131044e2708ed480d7167440340518fc203b427a8021021e007c0bb806d00d601a402980b708f221fc33685e50d421f0436180511116044c1d985c30242241a028c7e101da13d40288f1d1111044e07f867680db03fc3f0806d039a22ea036cf3b0a421f8403680d30a8901b607f804d0fc201ac036806900de202c076889509ea013c08984fb15e1044e035806d00d201bc07f880b021e008400f8177009a013c1a08c26821f47a408940ff8fc2013402780ff0a4241b435c8e95021e0b1c3fb4113809a013c3f687f6821f0dec0d941018012257207fd3270b4a1f82076c869004203b400f80ff02ee388207fc5030fc20154330843910be07343f040ef8bda150a076c04d009e03b40b881b481db1f847bb86bb1009014602980510b1e15da06dc04d009e0f1459a40d98a363cec3fd40d389a60be2067c5e50f7903362e4827311f1032e2b98a8e819340cc25184a1097e197409a40c1821e2a240bb40ada49e36da02bc8930332063467c4027839a23e200bc0271c2a005c81891eb0ce2190c066837d247617e401880ff0f1e215443c40278182015448d80170d6e40c200bce15018200c400b8673004e14840d9891a804f030451481cd1235005e06980c10bf23a2c97c910f092a28a41b389f5136e28e49848a35002e28bc3268581004e276c33080ad0f1e015c28440ad81821cd43b98e8701b2287a013c7c92219005e4db8a3913ea1974284801713b64774886864f015a1cd40f187730fc645ba00bc5cd10d20ba4175863300ce0b64013801680cf019c32f40c181de034c06580ef0062036c06785f9136603040648521036623e2064c9b5135a135c07640c181de032c4d989b5019e26b433480db0cc200c42fc83ff0ba22b040648e2f051a097c2b1884f09ae26c427680c081db26bc33486611352171c27787d90afe1604204878f136205bc07640efa0621ae40778a27039a2462077d0310d72033c094864b0d160df40668ed7206247ac33886630c863a8406d8661019e00c42fc812313d627ec4c880ef0b9609543db87b50e4a1dcc08081130cf9040676b8991143615fc2c081011431048e265864b019a3b5c34580ef0f6a1dcc33f8113863a03fa080d16f0abe38a430b82bc81ff033476b840924221e3c30b871706c20b0c587831281b7033c345803100aa0c9c06d91eb06fa40c40668ea10c76198c35c8ed706ba091448c80ef01fe1ed44f589d10d3627b207fc6850c9603bc3da877301fe04048508a1713b237d45a28d6305be12aa080c7b50ee61cb4080810380aa23fa080cf0b25b607ac6fb857f22de286207fc98713264b644c840ef8c963dcc6fc898c81b7015406588f8819f032c91d88f901b20152065c0310196451c1b380cf01b2015470584ed0a0e23fa06cc6730b560ba498f91471c161a3400b848f080d033e339931f228e1e3c0b7816b035a242c404805505d216aa065c0cf006203647a08e0b0f1e13b40ae80cb13ca036c7e0857f0f5e156c70b84cb241e27aa065c9f30196280a06dc64b1f821edc3da87af0e4a1dcc70b80da81db45bc2e68119260a150a06dd20f13e227ac48589e71d0e01548ff8581131604644f740d9853a034e3948f750ce210243c781af02d63f7c74086110c161c5c1e08d6f03b617ca067c79310be244c09480550ce6451c2d5878f02de05ac17481ad1011032e7db8ecb241d030e33086370a1103062e085810fb102fe29b8535259102f62f686048163174c168929b03aa0a4a057c90900aa254a053c4c10fae4a8424f409b99fa064c6c24095838e06fc489408986e627da033c3a704b5018e04e8c2680bb1994172405b831a335a02cc7ed1f421f7201ec0ef09763e5a00ec33b0d1d006632e802f074e135200ac1150dea1e72009c0151a9a00f400988310f72016200ac01919da00546a78013003a40b4662401d9a8200546a782bb092632141fa803d10621ee442682bb003a00f40098831003233b446c842f002a353c1fa805b17d21ee403c815b02920d0402e8c3d013a027c22d8645019d007600a8d4f003233b415d8493190a0fd402d8be901c200cc01e8013103220c40318c3d009a027407880cf04e238643018d551a96019c66280fb096a43843bb86ff05e60074042815b1b3e1e9c1ad4067802600646768015205a353a031c2bb00b62fa400c8ced002a353c009883100c633147da810b088635542548d4b08a245143738755008607ba031c05b17d2022400a8d4f0576124c64284ed08da038401e883116862cfc247801b202e212c4168d490dda172c20986e30186155c2858e310a6101764128ad880b700646768143007a0064676883100261ee48ca8d4d00b3090c46e403d803233b400a8d4f0026)) (q (ReplayFast.packedGroup 6 0x38413e8dab00861164078893121fe1082021c02b189a02b48a240079b6e01846d78527076212a401580070822010c6d5842d08562e0c4894043829a03a459e40078022368c1cb84bd00c236bc0a68db70a4e12a401581350cba15440628dab01d20f8459e84cd0ece1da43b580430dde1c4489b83e101d205346db8527180610746d9849b1942057c824825f000e062c7ab81e4818b00446d18397026a19740308daf029a36dc29383b10f1a3134021870d0ece0394010823b09362e0a021c3b11b6e01846d78527015a257462680dd0022368c25e84a900561b8c38e8475018a147c684829d0d3e06b40b48b6c802301846d7814d1b6e149c1d884a900560f5c26687670ed21d447728043076a366c008811b1b5607640a58a2683b31044216842b18062e0c553414b823636ac25480611b5e0f5c015814d1b6e149c26687670ea20ed41c880431b360ee43b6814b21fa039c07080dd1a82300c13c8c4c8297089c2c2822d051636e400991130462348208dc4a9005601846d783d7029a36dc29384cd0eda1d8c084c0e908ed01866db80611b5614a425c83b10056244c5bc80b308c6282a059c1ab1f4201ce2a6815e80c301cc03080e701c203746a082a3180501ce25d814b028a359c650849902121422030c2830972368c02584bb095200ac6db80730a4636cc249848f092232840108d9b0166142402187530ea21bbc3a386c102360b34113806105e6153c0ec8d2080e712ec1d884a9046601cc5bc8055004202a40d682b4850712e46d183b11b6e0f541e98dab1b36125c2478021046f36cc2918912846736dc4ae8193205a342204fc0e701c203741548d411806313423d827880e7062c0158db7039e1c3438e851c805701cc290802b04660aec04f4233859201ca04fc09f005601cc2228db7097214cc6d18451189a11f4432402b80e611146db82330592479411b802b1b5644f42248da2846f0a0c01082331b6e3ed41498d08846701cc2228db7046606ac626844f08a236ac6d183e9078e0b2429991c88467062c0398521050632842228d09150603f404f82a91cad027e03984451b6e36ac2a08449046501ce039809f025208dc04fc073050636dc04f85290a2236ac01088d6813f36dc4ae81931d263422039c4451b6e0adc04f8daf0a4e2574927819f0326365c68482b100e6367a04fc2b7088a36dc25c8da3089211446d58c4d07ea027a15bc2b7046f0a0c65084451b6e14a429185271b5636cc6d783f5079208dc6018c4d03562c0c1a88d08856f062c25482831b6e0aec6d782bd1b56113c15b8c4d03562a0a15ec2830042244a15dc18b050632842228db7097208dc6d18c4d089206ac6d58d0915060aa444842839f420a0c2498237189a06ac27242838506210a154c0e701c203746a08c03189a44dc62a842708660aa215bc0e907c20fca141d09d1f4236dc33082831b5611242278da3189a16c40d882b585fe2e02141c2c9213a0ad433082831b4616c417f8a2724ca18546cf4283856a244c7d08db708a231340d881ab08420a0c5a042b59b6e0ace29185271b66124c6d7417f800605fa157c8430cc2127a153d173022d08de6db844508a208ce9918da2845b359c119823683cb00d46b3838d1a8205341168eb90bb63b8c37981e4845b359c11682331a5634840ea8e59170108de11b8d20851308cc6b342799f8e09e414485bd05a23152151cc4d050744dc7c585dd084e09e42de82a918a908ee6d784a9047636cc295817d1a12127c04b84cd22b20f846d5423b895236bc27d823b099a3cac8ca80f5159108ee1e883e1000636aa11bcd67045a08dc11d8d2b1a820a0c6dc42a1a31642fa141d13305060bac08e8e4c852f12ec2d5402d805a1032048c0dd01210a4e0c988d6851b4b24489428b87de03dc01d425f81d220ca12dc8351225095e4898253037e2572129d23b135e244c02a8673006227b424a87850b562e2439c87bb14523f046fc84ed0f6227f2122c95d0487073446b423f8a36145c49b42298de6003c3ba4225a0ce0df47a08671028d08561b682551ff105b61a5816c8427029c42180c882cf174c26e84db0a72059c30e40939e3a1ebc70b920f0f6a1dcc3db87830ca20da42e0801d04ae178c2c083210afa195c2aa8093072a0b8a108c111005d082e168825924d5080e177850883e3246418f88fe83df192c26581ee8277473c7cb813b0272128c250802b01023e420f7c50b0d8907ae0518e6a82eb134c79d87931ce213ec05380c902a23b02037c17500dd07a612c861283cf392c7f441db81e2199a035c5f123a20b9c33082630ba6151c1688faf237a3dec035911f03a7142442e82c083a3171c1ab8df8838716d42d780f10a9103067a081c2803f007c0604067803e019a061c01f0185006600f80188393007c3f841c3803e11720d3c01f054d05b600f816c8343007c2ec4169803e05a20cac01f0a49062600f8b528307007c1694167803e0b5a0b1c01f116d053e00f83a48293007c4104143803e07a2095c01f0b0d049600f886e8247007c31a4121803e1c8a089c01f0ded043e00f83c281ff007c36440ed803e1a9a06dc01f0d29036600f840481a7007c3244085803e18da037c01f0c6101b600f862680d7007c2054069803e1752017c01f005d014e00f808480a31ff440a8d78809f1984320404d881e) (ReplayFast.packedGroup 6 0x1e40d684c1040e114a03cc0610c16185c30082e7069e394c01081db00f2034c095937080f3182c38b86611d1e1af2030c5bb1daa16bc83a80f2805b00b47d2402185ce198403f807901a2046c13382631e5a19d4010812f01ea0d1c3e684372662455407b815700c2101c8c781b481ef097407c40f5825e0b9c3308f2d0cea098c12e807902da04f418980f501ed04f6097867500f201fc3308fdb237603de9989155080e4942010c11b01a203dc0ab815304c6070c01040f78236098c173825d01a203da08dc2e7069e05c47c182e7069e034403f80770be247bc3e6806b023605040a8813c8283046c2f88e4d02a604f609b82c1046a130209bc09d04e2130208dc5f11cfe17dc23e8615058101ae173834f1ca6198415581d51c5249cc33a82050b7201aa068c07900ee0b9c33086010c2e1844305811b02ae054c18c8137027a0d3c38b861b028247bc06881d2828340447ce8116827b054c03f825d04ca098c5438fa51f3a4c5a09bc60b08fe049e83a86bc8237047c2a9411788a6130205dd191198501de173807714f902ae016839a8043008405d407785ce19840ac807701a60c8c320812680ef0b9c0ac81170cc201dc2d785bb04ce0994055811d092e058a055c3f50f0e137c23f8539015501de08d82e702b2124c03b83f50cc2394c1a79319155e04dc7a086411636137c29c8b83017504de03b8f8302370b9c7a68127023504ae120823d0625049e249866109a61afc079411b8be2124c0ac83f509be09fc23f91c90cee44f42c982190af5045e08b812a80ef05c48f782e7069e415c2dd826714fa02a408e8497234a058c03b81b4822f092c3c8410985921fd409440f986ee0b9c07bc3131b3e03d607b907881e71af400040eb86c20002070cf4111ea13bc47440118d7216ec2d681c9030601ec94c80d1002222f206ac4fb09a600e47d080c88187170c3d580c2818b16a458a40bb858e235a05cc25d24cd02ce7b08f4b155e01f41e540598316341c0bc8058816311e428b8a4a815b13ec29f40a781aa17bc2a4409f8be202c204bc5e11195018619f806081231804340408b83260242037c06900dd00de073803680e7094c094406d83564b92032c2910ff101861a38188808709ec398403f8cca0dd42b68a6e8073134c053402b88b619140e185bc80370a5c84e40138d7a496c339813680230fe440140078a421512001c5bd18a900060018daf0002149c6db40018006001c2cd8013000636bc0038cd90002328407d801b116649140c580108037000c6d7800107c200846d540138026001c66c8001194203ec09e81170dda1be458b40138006001c2cd4003800e33640008ca101f6000c29080430056395c00d80131b45006e00180011b6e00846d5815f0036019401580430a42001c66c8ca101f604f422484b5105e049c62686ff226e1d8c8ad401380022a0c0af801b07d6004c17080f300da0a2469040138036004c1158239046234ac6dc80391a41006e00180430a42001c66c8001194204f401a8047007e313400d80211b5601846db844f1dbd006e01f8c4d0006010c290800719b2000400d8ca0807f00ac00180430a42001c66c8001194203ec01f80611b5614cc8288db280c300ac00180430a42001c66c8001194203ec1ed8d9b1cae00042478aa8807f00ac00180430a42001c66c8001194204f401a80470bb61b040af8a8300221be47c58055035e1e847bf84a90365000e6db80031b560004650800719b200fc0c580fb01d214a472b80b9020100fe6db80031b56001c66c81990a522572008c00100e500360e389128007004468483f5001a000c601808b007e001c66c8001194203ec09e818d054d00361fa8011001a00fe6848001194205fc0c0402b800e33640cc8db680230004010800d122646546018db7000e33640008ca101f604f4008802b0332368c28581170dda1b8c8a28c4d0a021e32015c00719b20664000884b194100460038cd90332000465084b51095003611b8db6801304a44ae40019b6e0acc0038cd91b6e0664000800912ba124c00680551706138c5638f410176044c2d680f31ef5003648980098002134c6db8001001a124c29f84971b36001c66c81992392457489e8c4d088a00246d98c0317064522006c0010926125c6cd80431b6e001c66c8da3096a00246d9800719b2066409f8c03170603ac20f8ac280130d8c29f40018592001c2cd8daf19b236dc0cc813f12ba04a426087d70002126c6cd83dd09fd00066d78913000e33640cc813f008e36cc5c1817d1a12025c24f915907ce36ac07483e1099a1d9c3b686e30df200fc000800d1d724474113822d189a055c43b4007800e027c008802b239e002448980110591002616480088057004404f8007005600845418541016602b4080402b80220b2404f89128023027c003802b1b6e055400880611f2e427445881371942342407c814510ce395c62680e901ce06c46d58d411b2e0684220409f9b6e149c6d785291b560fd40038521108901860038db70316064c7da8d08808703a404f8daa8023001c4588b78800f01846d7814d095236dc29380071b360f74266876d0ec600ac00881091b55004602183b10022368c1f480f50282010c030800708620abc25040439b6e01846d785270762053425480071b360f7426687670dc600446d1802b1806)))) (q (q (q (ReplayFast.packedGroup 6 0x244c00e85ed047e092a066c8e70342242c127891d019e033497a890e849f079407941a191ae093c47b892702160294488851903ca06846c9424f91ae042c4858927066a1f0448e8eab025d068648580eb003a244c48e88e707020e0c06792ed121d00760f2852101e614841b381e5121608fc47c81a112320074165925511fd092e489810b121623e41b481e5002e3e341258910847f08fc1be810a847f042c90c8017047d092e6c9850b121d08fe4898911047e072200ec8f906d223940e481a112321724165845f0c96007416e826e80b309cc2e080a68083010402c42458cc200f2120c0f50a7e11f461341ab80123eaa0a7c095048902b617582e9010a0e5c0a7400984821ab400480ad0906122c31e837b06f21ae416485330ce63e5c0d588cd04870d0400040ad80121ae405642418012025635c8e94801319cc1208095001109060188095048508fe48c81ef9e82243c0f7890c847b427445884a2847749dc3cc9298841717c42e98259170e16341054237909203aa11ac4c9063508ce35c86ae845f11446e7422d84c63e02113c18b050e3e8459a411b8236244a10dc0a512250866200852915f5057e0f2869280b70e7402d8d068017002c0af40e180160382079c00b01e5004e0058012842f002c8ee4215801610f20d3c00b034d084e0058a28841f002c555420980160d32103c00b146d08160058b2483eb002c35e41e580160d820edc00b12c90766005894883a7002c4bf41c98016246a0e3c00b1395038e0718ef682ef002c1af40638b72018c0bb4191847208bc6744117822e067c0c98cfe82ff0a6411f89348237062c0bf41179b26064468340b5955a14442898a148153002c08d81168133002c489891b09de243201cc00b016a0a1404c834c803f472404e801f020e00bc3c9803908fa3b147a5853b0a7e416405486b90ced06ae3d688d6834b002c1b2418f831e256c28a818c831f1e4c192418d8f2625620c4c00b1336062447384f51e8226320c4c189131e06343c98992831306344c98189014a151447341898016266c0c7899d129a3de43e086c3031106860c689930d7200020c7c18f031a264c35c8f75132e02944c881a1129a3a54000834123ea0d244c783cf1e7106860c689930d721d5a0c7c18d13261ae4075418d839a239a0c4c7971f8226620c1c7ed060e1aac3af41819a3a34cc1368bf681d7002c075417d8a4e086a0a1c38b1a7100ae01587a280bb050c1c485648017060c0e681510a06060402e817d1c2a1394487848702ba179410a800b11ce4b1c081405d8312063432d88ff00ba24620c6c90b031307340c1d073031227b40c1817d20e6244c02a92c71325060e839818106da3a5c70a825513fa3fe4505418182fa41cc0c08073030506260be907312260d5402a4183a0e628ac0c0c1cd0f7e24720bfc51111b50326064869709d50226461836b0111057e92986bc80bb1efc0be932102be0bcc0be8055123a140c0be8e150cb20bcc02a866500ba247c28792d50f861dcc6fb8df51222132474b821282bf0bcc0be805502bd05f6839810a82bf41cc489412f814a2442085c0f1001b003412240db9be21a92064c5b909d502961d88e7d0a6e14e470591c902be029479d80c8814b04bc79d8e7d0a6e139458d85391c1647240af81ad03563a4408580db1daa029435d86170dbe085c0be832702960d7c6ac417d8b76021408781f5117207841b0880e825f39f429c85371c1647240af84e5035a06ac0978e910216036c76a85b30d72072c3ca80d282e712ec2e1416d833e2cda0b4ccc9033235aa0afd009098245ec9644159a05a0b220a8cf411219052e02a81f0828735641c58d2c82833d6417385fc812f063c0c98c448083309c7d08ec10082025a09dc54b163503267d080c9027504f6082883a826f19840d2412b8cc20bec28441278d2e0d1c092c4e10a85046e27684f109e61ec4502411782e628a207cc34909d6103c01740f1837e0912068c0f1017724540538a2f00aa198483780d11445029e07880c5143202ec51885ed1f1a48ec51680a7136102ee0688a231e7627fc48a84f501f227bc0628a19145a00fc4d886650d3e03c405d875d0286179450640f9945a03c434f80bb0379031606880c512be12a42a2891481ef000407ac6b90bda1e4c1648ed51ce21acc26e84db081e0d04008c01106fd03c6062895e81a3073448a40c5837e245205dca310cca0d9c3258915017627bc06286910eba1ebc2d185e51c2e0ce43bf8a0c818b13cc27a8a231e7627fa05dc05506ee26c497785d6814f0d9c325837b002e27bc506891509d23d044ff40798bfe181c2a140778626093c3e6406180a6049433540218002182c3088617004201dc0308553032a473c0358b6b184e01e405380e7110e08e405d8d5f07ca149c25887d4814f01dc01086170c2201840ca8553239e182c0358b6b184e34b403cc38d198634e469f8679207501ae70c80f10c5e029a030c07700c214dc24186110cc24724251849f06160a82030c60b00c2049a016c02d005d01862e180610d560002030c03105ce3d340108e5303863a5435c8209184e0912010c2e70cc2190403c820f00d601dc1738061069e00847609089022d01ae03085b705ce0d3c729802100ee0eec1c28ec10a8604dc062812b00d61f3203cc2e700c20d3c72980770e2e) (ReplayFast.packedGroup 6 0x304193805f1b09006e1a0854d003501760f78e908087033c02e825d24ce47042e98043234215fc0f181f500d207e40ea92c9099203442a687ee81a30d9c060805506ee009c0a5891d090e29bc3e287c30f061dcc31281d90aaa2502034c0ff00d2151a067c32701834bbc06040cd803a358c0ce8c3e80572c7c02c40218056007400b83810042033430481e880430084015801d002e08dc1c040cd804203aa015c021058e062c0678021151e062c24080211ec221241038000804311fc0fa86ab0c1618041938021003a005c0fa40218cc2062c01587ed0b721a5c1a0802080db0dbc0db801c8093007402492e100da153408381a8809705dc066804b003a034431f854d184d0346193805902ee034402f85fa817f02fc0ac40d1819a012c08392e1108605dc613801c819f182401540b5980a067c60a40a7827646548ef404b82ee000402580cd003a210c02d404b80b229d405f8059019a03c200ec01d00962552044c20b0215012e0858151014e012a00ec01d019e0cc40ed894f05be03d404489670c52131c31c401d83b600740c480b51c12255c2e38119019e0cc407a808912ce3a0c2c78960816b034405a80f5803a062446b80f1047e041435c80f509ba164205ac1db1e3a1ebc70b8def12ce3dbc2bc815d1ce21e3c05a895c819f076c3258962803b033c4ae826b0662076c0e6801c819f033c35c8114819f076c3c98959019e259a08ac26b066203aa057d1511c5e3d1a02fc0af02021ae4052814b00be1e4c27d84d909ca08f41204101820207c40e088a8815f07c43a0821723c607c40578793014a1f4413a8e670f821b0c2118f41095e274a082c09502a20dfa057c64b015d04060a584d8815f194c057402791f2009c0808031039a2732080c1d111f1009e2d0810111f204144c280270a8a02945134027804e1a743d78def1d3237ec4e04105820206246fd80270cca192c92685e51355040647c92ef00a9009e01386a311f1009e0528027038d0386070891280734b3c01c409f84c2027a06fc1a301bd017e35c805e81ef067443340e3826e0c1206ac1c5036500f6248803c8163179470640498092312c0cd8d9280a702c40db85ed1f1a1ad484e864301aa054c7eb832714e2218402940d58bda1ad432180b1036e3e3484e8e9d1c9a0332058c117029d01863399036809703540e94049833e312201dc44508a24c8c6b940339b0a026c0ce84d1188d006e26880b8802b14a46c2400f8fe605f4568400b8a3202c2002c00f000a002c000838b00ba01648e880211ca623e469b8b4906e202ec48988370a5e050a005c005071606fc0e6800114da02fc0058100800b00140e681bf17ee2c2c00080bf0202095c0fa4005800a003e193805c800b34cc179805d01ce2fdc0008005199e003c00d81811a3a00cc17f8c95002a08a408a40339fae0c640ab83d100c236541ef83e51b12125c6c7401b848e006c817861102e9006e1238d8d07c240bc6c7400f827e011c0738661001e0bf401982390456365469387810a11003e5fb81811a3a08c4007400597ee039c330805d01c600ec0c08049000a325408282ff0036363c0a6800f0096362c2d8927a80370bfc00d400581ce0bcc0a28005001d012602482e700b101261e881530cc20c647eb80611b2a04f407b403b80ba038c33082fd009200ec01940e382a608e4071403b848e0f447eb803a82eb365407bc3e51b1d038e8328d948093012c0248d8b1a4e16c40ea909f0aea0942019c0e705e60c2c64a81450ca9003e01982f301c61b3440b800f0e3632540f6830b1a3903564c0817511ae1e4c1cf87c10d864b5c78e896b12fa17440c640a78f2603dc0ed80d50b7e171c2e08957014e063624183ab1ec5035606a86b912cd0356325868f0f5e37bc4ac92d51e8203540c740f7831a029412481db12c6111432584fb01ee235c27a84230f5e37bc96a8ed5239214fc70c848918c60f1c11740f781ee259a124cf3b12ad08fe35c82c884171ae407b416d82da1f3a0f7c0bf03e9074629080a50a8906ce2f2864b063619f42ce8df9047221ac3b884f6834307942e181a482a3002497c40d3839a0162066c05500b1031e0d28000818b029408540998012170a049c1b300b101c62e9860b02bd01660e4890b01260164332836d0132192c038801d121e17947b885c70c56243202cc059122602ec48e809900e23cfc818891111ae243c28b87ab1eea0f3c756891681771ae448e4099803a01c412c86ea8127007403882590dd600744858093129601644898933025e0db421f86a911fe1f043618f1d128204642c7809881270074038805912261ae4818820b10922e1c12480d309ba1f9a038c91900b2244c05d86b91eea024c47c801d121600040bb865f014a38bc0388f3b121e0744486409380b2244c0978059122602ec35c88f9003a09ac4858f75123203143ef8093122d02ee48e890b11f209cc48c866525d205742e38e6b121902662b8894480b3026402c891881331484085801d044a05441bf80cc80b3148400e890b01e607d40bb891d0176042c06388f900b200fc32f83ab0131031e2e982590e8608dc5c38613018d02ee0fa8381070609641058743046e078c10080990afe1dec05d4151921623e400b8919121e05443e98f36819b148408585ed1f1a244448c801703dd007606680eb0d72)) (q (ReplayFast.packedGroup 6 0x3d04249883f0082010c031801c8087198428482e90bda1ad472c813705d6048c2e1823300e6408c021807b2016038a020c5c3006e17b409186610a120bac01086b509c608cc2498eb5026e01140398043008204dc07191950d2501162f6869725c215bc1bf860d1179010e75a85ed02be01c438b861b0d2e419c0ef40418c2e1a4a01bc021006e198428482eb0b8617b411984a7094a1ad475a8059008240dc02185d3024e07340394043870e0c42020c5ed0b8608cc0698256804300dc33085090246170c2f6823302560c3417f84a7094a14040ad84eb0d6a4c6441b8fd70ad6392c805825700ca008402080588043008486840418a520a9201bc12309d6048c2f68041006e01e435740378bda048c02085430cc2142401b81350b863ad438b80590246010c271848f2435010e2e981a10b861984284803723ae1834091888124b6138c428849b091e2d6439b86dd128e296c152807105aa0d6402382390e5d0106330850905d616bc2e185ed04661a5c01ec0d300e500de05681eb017900ce00180c6805339c4011c4eb006600a401184e5006e0a7c0f74037804613940148037009618b40f740238052102400e803d006e008c025830703060e0a01ec029081216cc2d68349003a01b43f6854d0562035c15c805b034e00f47dd81f4807b103c2dd85ad0096079414a91c3061e0842019c40f081200f4019801d058a0fb2019c04309ca18b40f78029805200cc01ec037048a012a019ca8f003900a600e8a8f00521fd44898fa1150600cc01b810d0052100c2078fa1007a02dc7eb820e807b1fd412d402988123864014403789ca00f420484030b6616b400e80ff00820d4c04c86990c8e032c489803700521fd2019c349081e00bc7d08f5702661b6404080330087012c020c0ff00060692019c40f0cc2021418b877d094900a6201801d161a1fb40998403161a00743f6803302723e840bd848d00f61394014810d007a010430881ef0ce6013c344804b240206ac10e403388062c3409c85ad0b7616cc2c68fa10f520afc0218699034e19cc02780330341010e065801c808300742018b0d0fda16cc09c8eaf02362b5a01bc121056213ac70c8afc806b16d42dd8f8103861182019c0030095009e0cf8199033a30a200dc923111a10745be4015876e2cd2001c015000606f200ac00301820c9c02f8041003a0054020801d033e0104060805f064e000c013854d003600746448bed0326174c0c28cf100d640b43fe828c804f00740cf819d1881006e00e8843002b067c0b4400381820c9c02f80031086005400e80270036015a013c015003a03040018843064e017c612401580660ddc01380410062030402a800310860d9c193805f036a2b7c00a909300860b22019c377004e030402a80410062040c0018367064e017c13581af002a00cc05d848714de01a43e185470ee600ec96481670afe1fa448c40338a42210c67e8ccd05921e94249849717ea2aec88f4015922607d4293852305e235fa001c367012e00cc0288377006a06c402280c1064e062c02f825d04d6174c00a800300761c5c2db8c9317ea00dc7fe4015804e00c4060832700be097413580150a4201740438ccd0da21e9462a8bf4802b244c0fa80151af5021e2d985d301820c9c02f826b0a420174666853f0c3e1e940438bf480bb1484060832710f6062c02f83310176121c53787c70d8e022c386805c81171c140b2405d839e039c1c7404581820c9c0138031031623fc02f8cb518de33f407d81f50a4201a42a3803b19e603a472b403b814211548c7403580a20ddc0138097008200c40c58033018223fc1b3832700be097402e8521036a022c022803b15e631bc5778cfd006a051406e81ef0176174c67b84870bce29bc03487c50a8e0fec0468cf30a72185c308858d19ea49ac67d90110322223a046c0e50e261d8c262844f011e11c420d85a68077148402080c1064e017c04682c900762a6407b408d8082062c060832706620594290870b0e0e1ba438780df011a14e415680e4811b22d4072408b8a42062c06088ff064e017c12e833104d630c460e8c47028a010c2ef85d3175201a414281650b1a1c1c43a918680bb00c40c58331122607d467e8c93188e03f404681610e161ba46238cfd036a149c0458d7f108e35ca028c03301820c9c02f8041003a026c028805c8137007401980c1012e0c9c02f8041013e02ec04d409f8a3204ba028c01d00660304193805f04ba026c0fa83bb0ba603bc0d5840901ad00ce01981af003500ce0608205012e065401940438062030447f805f0176179c03480430c2e0142034c0bb0bce1804028c9192592193c11a4033818208140198151070a027c1dd8068806700740608205064e017c12e8913184a40b402880a70172185c019409781820c9c02f804100aa007404b8205003617ec0678c24812f00744a8854d00bb025c0ce8c3080830304193805f00ba015400e80410336065c6228ccb0a9a210c39940418182017402f832701a2035402a801d1ad60d0400d8c25017e0102068c05501a2007206ac0550215034602b8cf9108605e464840cf830e3b0202ec0c100be0c9c6c280cf01a2054402e40cf8182007406880cf0176246497f84870d4a1f0436187c30ee6017c290825d0dd6072448787df0fb6035406d40d18216033c01881f4819f) (ReplayFast.packedGroup 5 0x3e12005c00b08f1004e2908013002a17ac049401589f60054964815510ae004a00ac4fb00261e4c0898025231e005400881b8802b004c0d68e7080273a4c014401183a205c402c400f804e0052004c0c3009500162f68019001219cc33880050d563d04008808906fa005c0258129001e018416290d1077e2b3416d848f0ba6197c47d8618801f00643398089002204a400286ab002e3d040078b0d0fe9003e00c80090ce6022402c80050d560df47a0800f09d616b421481090076173c0da400f800a006435580890ce6004409488e100120164025801706fa19c4270816f02d604248ca800f0042004c10f880f00ea49ac10340218c76185472585b70c1e15740f98fe904ee081a009c5ed00260fdc94480ea8027012c1e68149238603aa007c49b001d004600c80050d5600242f68e7109f63b343c98ed50c3614fc24482c909ba004400c86730012001c02c4005800a39ac00c80090ce6016404a8671005213ac03985bb00a608240a381b7213a06e489b803b0431001600c800900b200bc024802f1d2a008404a80190ce6190c0b58005002642740a98e4c800b006432180090ce60084011850109c200b4017816b012a01cc0b78e95037644dc01a83191c9a15ac03880ef03e6001201ac0730ce2002432185ed023e124c24d807101de00d43e6807703ce020c03d861d002e123201ac1f303ae058c3c6815f0c3a07f4853402f804613842f68e95003200241c385010ce2051c2e9828f0c3600bc04a803c805f002433980590ce200747a19203016600ba016c0231d2a13842808019001219cc02c86710bda173430d80ef005a00747a19203015e01241c3828f028e00d4017c027076e089a016c02309c2173407785ed0c36008400c86710ce60024321863b02d6019c0f28017006e07fc0fd802f005a40d4055403780ee45ba011c021012a006433886730012190c31d85ed2392008c2e68f41006e03b427181fb0b7645bc0f080770b2e088c11281e4806f016400e8697020e128c162867b0169008e8e48f410042006431d80230946047424f80950ce6002485f852d02521c52011c0190c7619cc11e8e0b0012016401080950bda0b147a084e323922b1c86885ad0d060ea408e869700e6494410a88af12d9008600c8009009500662f686b50042197428485cd0bda0064025812305d20bac0778067004609a483380c8804700842e685ed0032012c09180ef0cba142405180d88033197428485cd0b86000c10182ed068a013400c4021804217b411986b5009600c401181ab003a081419381011ac603340cc832f198d008609184eb0042198409185c30bda00dc09b86b509c6))) (q (q (ReplayFast.packedGroup 4 0x463c11d81b5021e4272010c1f515f9004e0098054803f070400e401b839a005a00cc11d01f1005e0548005042628ac51389ed1f821ebc6f7803f000a26bc513866503ea03ac1b68259194e17943758a0a802b1fd42498acc8027488c10a40119d263f12006c1c90012003402c80110012244c00180150a1a004c07088f31bf6167447540138b92005c32580091226004400a850d00262c7402c8dfb1e8224cc49684ef0161005e004891300220054286801300b21a7c0fa800f05ce2c748e688f90bce188a00ac0110012244c009805900062c7450e88ed0c96172424e8dfb125d004e10d80590026000c0c4401384d6016406280111bf63a440ca890f09da06842f2850f0cc63832008c0051239003e019804a801721b43d98620801302940028011001e1e4c014873f1d8a02747a584fd09f64724271800b00560024025821503ca18ec95a82011171002e3c9800f00523b1423e8f45259213ec8e4807b0e7e13f47a5801d002608b40378003205e005400b8a6d0036002c59940178026003c3c980291d8a3d2c7a2807b08fa4b2427d822d239201bc001902f002a00740bf8016802b00a410381a51d62005482c81dc802f40bc5b54015803e00a2008c0111ce1003e0098017003a00540074017802600440da40158026309c3f6818b000a) (ReplayFast.packedGroup 3 0x4e0028007005201548fd8ea90bea004c2f8875b0029004e75486048017001c014805523f60b44002800700062acc00a81cb00721e7a003c003000a001c00987a8800f00147548003000e024410640078016000c00381f514fd001e7c58019034a07940148adf259205cc003400b9f1600640d281e505ce000c014803115be47640f7800b1fb20c5c14083368033002400280f2802b000c1c081cb0441004e0f788348007002401484e50926015400280d909d6006424d85ad0b6611940fa80130212005457e8619021e005c12685990006476403e82da802713ac20785bb0f1e015406c84e505361084187801303c2)) (q (ReplayFast.packedGroup 2 0x6001800106863dfc1738661003a12140b68fa1205a0cbc00881411d8216c42f88743010201fc2708125094a173405583ac80070024005802900aa198400385d31d52000c00991e7002a499c14a830103ee080407c8349022204b40988b1307322bd426f4015800e174c75491e70a860014005858d0041) (ReplayFast.packedGroup 1 0x34003800302e2001400040078012006a000c0010012007c00b4001800200240fa40018006090c007801d000212140b6854d1515))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26869 : (runProg 6 (evenMask 217) (s26869,get4 s26869 0) p26869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s26869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R (R Z5449 u27 27) u91 91),Z908,Z908⟩,⟨(R u117 Z1903 117),(R Z6846 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2893 120)⟩,⟨⟨(R u68 Z172 68),Z4478,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z5982,Z1114,Z1114⟩,⟨(R u120 Z2066 120),(R Z7108 u30 30),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4787 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1319,(R Z6290 u64 64),Z1319,Z1319⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z7356 u30 30),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3428⟩,⟨⟨Z659,(R Z5055 u124 124),Z659,Z659⟩,⟨(R (R Z1601 u91 91) u96 96),Z6634,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2668,(R Z7727 u111 111),Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4178 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R (R Z5480 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1945,(R Z6900 u64 64),Z1945,Z1945⟩,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z214 65),Z4552,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z6058,Z1146,Z1146⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z7136 u30 30) u64 64),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z487 u78 78),(R Z4819 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1412 32),Z6418,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2454,(R (R Z7530 u30 30) u64 64),Z2454,Z2454⟩,Z3505⟩,⟨⟨Z718,Z5131,Z718,Z718⟩,⟨Z1735,(R Z6698 u64 64),Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R (R Z7751 u30 30) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4278,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z5530,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z6983,Z1975,Z1975⟩,(R u121 Z2936 121)⟩,⟨⟨Z302,(R Z4683 u124 124),Z302,Z302⟩,⟨Z1178,(R Z6130 u30 30),Z1178,Z1178⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7217 u30 30),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3321⟩,⟨⟨(R u4 Z554 4),(R (R Z4891 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z6490 u64 64),Z1476,Z1476⟩,⟨(R (R Z2505 u80 80) u111 111),(R (R Z7651 u30 30) u64 64),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3619⟩,⟨⟨(R u16 Z762 16),(R Z5265 u124 124),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1803,(R Z6745 u111 111),Z1803,Z1803⟩,⟨(R u53 Z2758 53),Z7803,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4346 u27 27) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z5750 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u111 111),(R Z7031 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4746 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1245 57),Z6214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u109 Z2330 109),(R Z7275 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3380⟩,⟨⟨Z620,(R (R Z4961 u27 27) u91 91),Z620,Z620⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6550 u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2610,(R Z7693 u30 30),Z2610,Z2610⟩,Z3691⟩,⟨⟨Z859,Z5368,Z859,Z859⟩,⟨(R u4 Z1836 4),Z6802,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z7843 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4114,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R (R Z5455 u27 27) u91 91),Z915,Z915⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6855 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u120 Z2897 120)⟩,⟨⟨(R u1 Z176 1),Z4492,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z6002,Z1118,Z1118⟩,⟨(R u120 Z2073 120),Z7119,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4796 u78 78) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z6362 u30 30),Z1326,Z1326⟩,⟨(R u106 Z2391 106),(R (R Z7361 u30 30) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3445⟩,⟨⟨(R u16 Z667 16),Z5081,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6650 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2681,(R Z7733 u30 30),Z2681,Z2681⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4194 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z5492 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z6908,Z1959,Z1959⟩,(R u57 Z2917 57)⟩,⟨⟨Z228,(R Z4610 u124 124),Z228,Z228⟩,⟨Z1158,Z6078,Z1158,Z1158⟩,⟨Z2189,(R Z7151 u64 64),Z2189,Z2189⟩,Z3237⟩,⟨⟨(R Z517 u27 27),(R Z4840 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6442,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u16 Z2463 16),(R Z7593 u30 30),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3550⟩,⟨⟨Z724,(R (R Z5210 u27 27) u91 91),Z724,Z724⟩,⟨(R u106 Z1749 106),Z6720,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2737 117),(R (R Z7756 u30 30) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4291,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5586,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R Z6992 u30 30),Z1982,Z1982⟩,Z2946⟩,⟨⟨Z316,(R Z4699 u124 124),Z316,Z316⟩,⟨Z1182,Z6146,Z1182,Z1182⟩,⟨Z2242,Z7239,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R u4 Z561 4),(R (R Z4901 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u125 125),Z6498,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z5293,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1814,Z6767,Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R Z7814 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3947⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4364 u27 27) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1070,(R Z5815 u124 124),Z1070,Z1070⟩,⟨(R Z2028 u111 111),Z7042,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4756 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1270 121),Z6238,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7320,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3386⟩,⟨⟨Z637,Z4993,Z637,Z637⟩,⟨(R u32 Z1555 32),(R (R Z6566 u30 30) u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z7701,Z2634,Z2634⟩,Z3726⟩,⟨⟨Z879,(R (R Z5420 u27 27) u91 91),Z879,Z879⟩,⟨(R u68 Z1851 68),(R Z6828 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2822 53),(R Z4030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4126,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5461 u27 27) u91 91) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1924,(R Z6873 u64 64),Z1924,Z1924⟩,(R u120 Z2902 120)⟩,⟨⟨(R u1 Z188 1),Z4506,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1123,(R Z6018 u111 111),Z1123,Z1123⟩,⟨(R u106 Z2174 106),(R Z7125 u111 111),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z436 u105 105),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1335,Z6378,Z1335,Z1335⟩,⟨Z2410,(R Z7502 u30 30),Z2410,Z2410⟩,Z3471⟩,⟨⟨(R u16 Z708 16),(R (R Z5093 u27 27) u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1659,Z6666,Z1659,Z1659⟩,⟨(R u120 Z2698 120),(R Z7737 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3806⟩⟩,⟨⟨⟨Z35,Z4234,Z35,Z35⟩,⟨(R u4 Z982 4),(R (R Z5498 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,Z6921,Z1965,Z1965⟩,(R u57 Z2922 57)⟩,⟨⟨Z250,Z4650,Z250,Z250⟩,⟨Z1163,Z6094,Z1163,Z1163⟩,⟨Z2196,(R Z7169 u64 64),Z2196,Z2196⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z532,(R Z4852 u78 78),Z532,Z532⟩,⟨Z1447,Z6458,Z1447,Z1447⟩,⟨(R Z2475 u64 64),(R Z7642 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨Z748,(R (R Z5216 u27 27) u91 91),Z748,Z748⟩,⟨Z1773,Z6736,Z1773,Z1773⟩,⟨(R u117 Z2742 117),(R (R Z7763 u30 30) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4310,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5679,Z1023,Z1023⟩,⟨Z1995,(R Z7006 u111 111),Z1995,Z1995⟩,(R u57 Z2951 57)⟩,⟨⟨Z329,(R Z4726 u124 124),Z329,Z329⟩,⟨(R u120 Z1212 120),Z6162,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2268 u42 42),(R Z7250 u30 30),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3355⟩,⟨⟨(R u68 Z574 68),Z4945,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u125 125),Z6514,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R Z7682 u111 111),Z2576,Z2576⟩,Z3642⟩,⟨⟨Z811,(R (R Z5313 u27 27) u91 91),Z811,Z811⟩,⟨Z1818,Z6773,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7831 u64 64) u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4368 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1100 u30 30),(R Z5851 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2051 u56 56),(R Z7058 u30 30),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z367 68),(R Z4763 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),Z6250,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2363,Z7344,Z2363,Z2363⟩,Z3415⟩,⟨⟨(R u109 Z641 109),(R Z5009 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1562 32),Z6602,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2648,Z7714,Z2648,Z2648⟩,Z3745⟩,⟨⟨Z888,(R (R Z5426 u27 27) u91 91),Z888,Z888⟩,⟨(R u68 Z1859 68),Z6835,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,(R (R Z5475 u27 27) u91 91),Z950,Z950⟩,⟨Z1937,(R (R Z6882 u64 64) u111 111),Z1937,Z1937⟩,(R u120 Z2906 120)⟩,⟨⟨(R u65 Z207 65),Z4528,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,Z6034,Z1127,Z1127⟩,⟨(R u106 Z2178 106),(R Z7132 u30 30),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3200⟩,⟨⟨(R Z464 u42 42),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1339,(R Z6398 u64 64),Z1339,Z1339⟩,⟨Z2420,Z7518,Z2420,Z2420⟩,Z3489⟩,⟨⟨(R u16 Z712 16),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u65 Z1698 65),Z6682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2716 u124 124),(R (R Z7745 u30 30) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4254 u27 27) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R Z6970 u64 64),Z1971,Z1971⟩,(R u57 Z2929 57)⟩,⟨⟨Z277,Z4670,Z277,Z277⟩,⟨Z1172,Z6114,Z1172,Z1172⟩,⟨Z2224,Z7179,Z2224,Z2224⟩,(R u120 Z3298 120)⟩,⟨⟨(R Z544 u91 91),(R Z4883 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1471 u30 30),Z6478,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2497,(R Z7647 u30 30),Z2497,Z2497⟩,Z3596⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5221 u27 27) u91 91),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1790,Z6740,Z1790,Z1790⟩,⟨(R u117 Z2748 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4326 u27 27) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R Z5706 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,(R Z7021 u64 64),Z2010,Z2010⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z334,(R Z4739 u78 78),Z334,Z334⟩,⟨(R u120 Z1224 120),(R Z6194 u30 30),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2275,(R (R Z7256 u30 30) u64 64),Z2275,Z2275⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R (R Z4955 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1544,(R Z6530 u64 64),Z1544,Z1544⟩,⟨Z2599,(R Z7688 u30 30),Z2599,Z2599⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R (R Z5320 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z6795,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),(R Z7836 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4414,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,⟨(R Z2056 u56 56),(R Z7065 u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3072⟩,⟨⟨Z387,(R (R (R Z4769 u27 27) u78 78) u91 91),Z387,Z387⟩,⟨(R Z1311 u30 30),Z6270,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2372 u45 45),(R Z7350 u111 111),(R Z2372 u45 45),(R Z2372 u45 45)⟩,Z3422⟩,⟨⟨(R u16 Z653 16),Z5037,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1594,(R Z6618 u111 111),Z1594,Z1594⟩,⟨Z2661,(R Z7720 u111 111),Z2661,Z2661⟩,Z3756⟩,⟨⟨Z897,(R (R Z5443 u27 27) u91 91),Z897,Z897⟩,⟨(R u68 Z1864 68),(R Z6842 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2846 117),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4094,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R (R (R Z5451 u27 27) u91 91) u124 124),Z911,Z911⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6847 u30 30) u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u120 Z2894 120)⟩,⟨⟨(R u68 Z173 68),Z4488,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,Z5986,Z1115,Z1115⟩,⟨(R u120 Z2070 120),Z7114,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z4792 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,Z6350,Z1320,Z1320⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7357 u30 30),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3430⟩,⟨⟨Z661,(R (R Z5058 u27 27) u91 91),Z661,Z661⟩,⟨(R (R Z1602 u91 91) u96 96),Z6638,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2674,(R Z7729 u64 64),Z2674,Z2674⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4182,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),(R (R Z5488 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1948,Z6901,Z1948,Z1948⟩,(R u120 Z2911 120)⟩,⟨⟨(R u65 Z218 65),Z4596,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R Z6062 u30 30),Z1151,Z1151⟩,⟨(R u106 (R Z2185 u105 105) 106),Z7141,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R Z3233 u64 64)⟩,⟨⟨Z493,(R Z4820 u78 78),Z493,Z493⟩,⟨(R Z1418 u27 27),Z6422,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u16 Z2458 16),(R Z7577 u64 64),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3527⟩,⟨⟨Z720,Z5176,Z720,Z720⟩,⟨(R Z1736 u42 42),(R Z6702 u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),(R (R Z7753 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩⟩,⟨⟨⟨Z88,Z4286,Z88,Z88⟩,⟨(R u68 Z1006 68),Z5540,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z6988,Z1976,Z1976⟩,(R u121 Z2938 121)⟩,⟨⟨Z303,Z4686,Z303,Z303⟩,⟨Z1179,Z6134,Z1179,Z1179⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z7228 u30 30),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,Z3331⟩,⟨⟨(R u4 Z555 4),(R Z4893 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R Z6491 u64 64),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7656,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩,⟨⟨(R u16 Z765 16),Z5266,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1805,Z6746,Z1805,Z1805⟩,⟨(R u53 Z2759 53),Z7806,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4350 u27 27) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z5751 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2025 u111 111),(R Z7033 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2999⟩,⟨⟨(R u4 Z346 4),(R (R Z4748 u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),Z6218,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z7280 u111 111),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,Z3382⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4963 u27 27) u91 91) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1551 u78 78),(R Z6554 u30 30),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2611,(R (R Z7694 u30 30) u111 111),Z2611,Z2611⟩,Z3692⟩,⟨⟨Z864,Z5397,Z864,Z864⟩,⟨(R u4 Z1837 4),Z6818,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z7845 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4118,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,(R (R Z5457 u27 27) u91 91),Z916,Z916⟩,⟨(R u117 Z1913 117),Z6858,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2899 120)⟩,⟨⟨(R u1 Z180 1),Z4496,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,Z6006,Z1119,Z1119⟩,⟨(R u120 Z2076 120),Z7122,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6366,Z1328,Z1328⟩,⟨Z2406,(R Z7367 u111 111),Z2406,Z2406⟩,Z3446⟩,⟨⟨Z705,(R (R Z5088 u27 27) u91 91),Z705,Z705⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6654,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R Z2689 u56 56),(R Z7734 u30 30),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5493 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z6913,Z1961,Z1961⟩,(R u57 Z2918 57)⟩,⟨⟨Z244,(R Z4612 u124 124),Z244,Z244⟩,⟨Z1160,Z6082,Z1160,Z1160⟩,⟨Z2190,Z7154,Z2190,Z2190⟩,Z3244⟩,⟨⟨(R Z518 u27 27),(R Z4843 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6446 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u16 Z2467 16),(R (R Z7596 u30 30) u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3563⟩,⟨⟨Z742,(R (R Z5211 u27 27) u91 91),Z742,Z742⟩,⟨(R u106 Z1755 106),Z6725,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2738 117),(R (R Z7758 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4294,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5662,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z6998 u30 30) u111 111),Z1984,Z1984⟩,(R u57 Z2947 57)⟩,⟨⟨Z322,Z4708,Z322,Z322⟩,⟨(R u32 Z1184 32),Z6150,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2248,(R Z7245 u111 111),Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4902 u78 78) u124 124),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1496 u125 125),Z6502,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3637⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z5296,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1815,Z6768,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7819,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3950⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4365 u27 27) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z5838,Z1076,Z1076⟩,⟨(R Z2029 u111 111),(R Z7043 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z353 4),(R Z4757 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z6242,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z7333 u30 30),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3390⟩,⟨⟨(R u109 Z638 109),(R Z4999 u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 Z1556 32),Z6570,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2635,(R Z7702 u111 111),Z2635,Z2635⟩,Z3727⟩,⟨⟨Z882,(R (R Z5422 u27 27) u91 91),Z882,Z882⟩,⟨(R u68 Z1853 68),(R Z6829 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 (R u117 Z2833 117) 120),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4130 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z5462 u27 27) u91 91),Z940,Z940⟩,⟨Z1931,(R Z6877 u64 64),Z1931,Z1931⟩,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z193 1),Z4510,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1124,Z6022,Z1124,Z1124⟩,⟨(R u106 Z2175 106),(R Z7127 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z440,(R (R (R Z4806 u27 27) u78 78) u91 91),Z440,Z440⟩,⟨Z1336,Z6382,Z1336,Z1336⟩,⟨Z2411,Z7503,Z2411,Z2411⟩,Z3472⟩,⟨⟨(R u16 Z709 16),(R (R Z5095 u27 27) u91 91),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u1 Z1663 1),(R Z6670 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2699 120),(R (R Z7738 u30 30) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4236,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,Z6923,Z1966,Z1966⟩,(R u57 Z2926 57)⟩,⟨⟨Z254,Z4651,Z254,Z254⟩,⟨Z1165,(R Z6098 u64 64),Z1165,Z1165⟩,⟨Z2198,(R (R Z7171 u64 64) u111 111),Z2198,Z2198⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z540 u91 91),(R (R Z4856 u78 78) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1461,Z6462,Z1461,Z1461⟩,⟨Z2491,(R Z7643 u30 30),Z2491,Z2491⟩,Z3591⟩,⟨⟨(R Z752 u80 80),(R (R Z5217 u27 27) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1782,Z6737,Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R (R Z7765 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4314 u27 27) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5687,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2004,(R Z7008 u64 64),Z2004,Z2004⟩,(R u57 Z2953 57)⟩,⟨⟨Z330,Z4730,Z330,Z330⟩,⟨(R u120 Z1215 120),(R Z6166 u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2269 106),(R Z7251 u30 30),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3357⟩,⟨⟨(R u68 Z580 68),(R Z4949 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1531,Z6518,Z1531,Z1531⟩,⟨Z2581,(R Z7684 u64 64),Z2581,Z2581⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R (R Z5315 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6775,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7833,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4380,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1101 u30 30),Z5852,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,Z7059,Z2052,Z2052⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4765 u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z6251,Z1288,Z1288⟩,⟨Z2364,Z7347,Z2364,Z2364⟩,Z3417⟩,⟨⟨(R u109 Z644 109),Z5022,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1563 32),Z6606,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2649,(R Z7717 u64 64),Z2649,Z2649⟩,Z3749⟩,⟨⟨Z890,(R (R (R Z5428 u27 27) u91 91) u124 124),Z890,Z890⟩,⟨(R u68 Z1860 68),(R Z6836 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2843 117),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R Z5476 u27 27) u91 91),Z956,Z956⟩,⟨Z1938,Z6885,Z1938,Z1938⟩,(R u120 Z2907 120)⟩,⟨⟨(R u65 Z208 65),(R Z4542 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z6038,Z1128,Z1128⟩,⟨(R u106 Z2180 106),(R Z7133 u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1340,Z6402,Z1340,Z1340⟩,⟨Z2421,(R Z7521 u64 64),Z2421,Z2421⟩,Z3495⟩,⟨⟨(R u16 Z713 16),(R (R Z5100 u27 27) u91 91),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1706 u105 105),(R Z6686 u64 64),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2721 53),(R (R Z7747 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4258,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z279 u78 78),Z4672,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1175,Z6118,Z1175,Z1175⟩,⟨Z2225,(R Z7185 u111 111),Z2225,Z2225⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z545 u91 91),(R Z4884 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1473,(R Z6482 u111 111),Z1473,Z1473⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z7648 u30 30),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3613⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z5228,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1796,Z6741,Z1796,Z1796⟩,⟨(R u117 Z2751 117),(R Z7779 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4328 u27 27) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z5718,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2013,Z7023,Z2013,Z2013⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z335 4),(R Z4740 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),Z6202,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2279 106),Z7261,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3375⟩,⟨⟨(R u68 Z592 68),(R (R Z4957 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6534 u30 30),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2602,(R Z7690 u30 30),Z2602,Z2602⟩,Z3675⟩,⟨⟨(R u65 Z849 65),(R (R Z5325 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z6796 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2788 117),(R Z7837 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4418,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,Z5966,Z1108,Z1108⟩,⟨Z2058,(R Z7067 u64 64),Z2058,Z2058⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4778 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,Z6274,Z1315,Z1315⟩,⟨(R u109 (R u106 Z2375 106) 109),Z7351,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3424⟩,⟨⟨(R u16 Z654 16),Z5041,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1595,Z6622,Z1595,Z1595⟩,⟨Z2662,(R Z7722 u64 64),Z2662,Z2662⟩,Z3761⟩,⟨⟨Z899,(R (R Z5445 u27 27) u91 91),Z899,Z899⟩,⟨Z1871,(R Z6843 u30 30),Z1871,Z1871⟩,(R u117 Z2847 117),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,(R (R Z5452 u27 27) u91 91),Z913,Z913⟩,⟨(R u117 Z1907 117),Z6852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2895 120)⟩,⟨⟨(R u68 Z174 68),Z4489,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,(R Z5990 u30 30),Z1116,Z1116⟩,⟨Z2071,(R Z7117 u64 64),Z2071,Z2071⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z415 65),(R Z4793 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z6354,Z1322,Z1322⟩,⟨(R u106 Z2385 106),(R Z7358 u30 30),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3441⟩,⟨⟨(R u16 Z663 16),(R Z5070 u124 124),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6642 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2675,(R (R Z7731 u64 64) u111 111),Z2675,Z2675⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z5489 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z6906,Z1952,Z1952⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z219 65),Z4600,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,Z6070,Z1153,Z1153⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7142 u111 111),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z514 u27 27),(R Z4821 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6426,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2459,(R Z7587 u64 64),Z2459,Z2459⟩,Z3531⟩,⟨⟨Z721,Z5201,Z721,Z721⟩,⟨(R u106 Z1743 106),(R (R Z6706 u64 64) u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),(R Z7754 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4288,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5557,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,(R Z6989 u111 111),Z1977,Z1977⟩,(R u121 Z2943 121)⟩,⟨⟨Z306,Z4690,Z306,Z306⟩,⟨Z1180,Z6138,Z1180,Z1180⟩,⟨(R Z2239 u105 105),(R Z7237 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3337⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4895 u78 78) u124 124),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1484,(R Z6493 u30 30),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7659 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3632⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z5282 u124 124),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1808,(R Z6747 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2760 53),(R Z7807 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5801,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R (R Z7035 u64 64) u111 111),Z2026,Z2026⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z347 4),(R Z4751 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R Z6222 u111 111),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z7287 u111 111),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,Z3384⟩,⟨⟨(R Z622 u45 45),(R (R Z4964 u27 27) u91 91),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6558 u30 30) u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R Z7695 u30 30),Z2613,Z2613⟩,Z3696⟩,⟨⟨Z871,Z5398,Z871,Z871⟩,⟨(R u4 Z1838 4),(R Z6819 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R (R Z7847 u64 64) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4120,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5458 u27 27) u91 91),Z917,Z917⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6862 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u120 Z2900 120)⟩,⟨⟨(R u1 Z186 1),(R Z4502 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,Z6010,Z1121,Z1121⟩,⟨Z2078,Z7123,Z2078,Z2078⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z6370,Z1329,Z1329⟩,⟨Z2407,(R Z7394 u64 64),Z2407,Z2407⟩,Z3469⟩,⟨⟨(R u16 Z706 16),(R (R Z5090 u27 27) u91 91),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6658,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2690,(R Z7735 u30 30),Z2690,Z2690⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4210,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,(R Z6914 u111 111),Z1963,Z1963⟩,(R u57 Z2920 57)⟩,⟨⟨Z248,Z4620,Z248,Z248⟩,⟨Z1161,Z6086,Z1161,Z1161⟩,⟨Z2194,(R Z7166 u64 64),Z2194,Z2194⟩,Z3255⟩,⟨⟨Z520,(R (R Z4846 u78 78) u124 124),Z520,Z520⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6450,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u16 Z2469 16),(R Z7633 u30 30),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3566⟩,⟨⟨Z743,(R (R Z5213 u27 27) u91 91),Z743,Z743⟩,⟨Z1761,Z6732,Z1761,Z1761⟩,⟨(R u117 Z2740 117),(R (R Z7760 u30 30) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4303 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5673,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1985,(R (R Z7000 u30 30) u64 64),Z1985,Z1985⟩,(R u57 Z2948 57)⟩,⟨⟨Z327,(R Z4722 u124 124),Z327,Z327⟩,⟨(R u32 Z1190 32),Z6154,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2264 u42 42),(R Z7247 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3352⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4906 u27 27) u91 91),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1497 u125 125),Z6506,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3639⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z5297,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1816,(R Z6769 u30 30),Z1816,Z1816⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7822 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4366 u27 27) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,Z5842,Z1088,Z1088⟩,⟨Z2030,Z7056,Z2030,Z2030⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z361 68),(R Z4759 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z6246,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R Z7342 u64 64),Z2348,Z2348⟩,Z3412⟩,⟨⟨Z639,Z5003,Z639,Z639⟩,⟨(R u32 Z1557 32),Z6594,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2639,(R Z7704 u64 64),Z2639,Z2639⟩,Z3729⟩,⟨⟨Z885,(R (R Z5424 u27 27) u91 91),Z885,Z885⟩,⟨(R u68 Z1854 68),Z6830,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u27 27),(R (R Z5463 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1933,(R Z6878 u111 111),Z1933,Z1933⟩,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z202 65),Z4512,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z6026 u64 64),Z1125,Z1125⟩,⟨(R u106 Z2176 106),(R Z7128 u30 30),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3183 u30 30)⟩,⟨⟨Z461,(R (R (R Z4807 u27 27) u78 78) u91 91),Z461,Z461⟩,⟨Z1337,Z6386,Z1337,Z1337⟩,⟨Z2418,Z7508,Z2418,Z2418⟩,Z3475⟩,⟨⟨(R u16 Z710 16),(R (R Z5096 u27 27) u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u1 Z1666 1),Z6674,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2704 120),(R Z7739 u30 30),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5501 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,(R Z6929 u111 111),Z1968,Z1968⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z275 u78 78),Z4652,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1167,Z6102,Z1167,Z1167⟩,⟨Z2207,Z7177,Z2207,Z2207⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z541,(R Z4858 u78 78),Z541,Z541⟩,⟨(R Z1469 u30 30),Z6466,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2492,(R Z7644 u30 30),Z2492,Z2492⟩,Z3593⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R (R Z5219 u27 27) u91 91) u124 124),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1787,(R Z6738 u30 30),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R (R Z7766 u30 30) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4322 u27 27) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z5691,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,(R Z7015 u64 64),Z2007,Z2007⟩,(R u57 Z2955 57)⟩,⟨⟨Z332,(R Z4735 u78 78),Z332,Z332⟩,⟨(R u120 Z1218 120),Z6170,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2270 106),(R Z7252 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R (R Z4952 u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,(R Z6522 u111 111),Z1533,Z1533⟩,⟨Z2582,(R (R Z7686 u64 64) u111 111),Z2582,Z2582⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R Z5316 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z6776 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R Z7834 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4398,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,Z5954,Z1103,Z1103⟩,⟨(R Z2054 u56 56),Z7062,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z373 68),(R Z4766 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z6262,Z1302,Z1302⟩,⟨Z2368,Z7348,Z2368,Z2368⟩,Z3418⟩,⟨⟨(R u109 Z645 109),(R Z5026 u124 124),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1568,Z6610,Z1568,Z1568⟩,⟨Z2659,Z7718,Z2659,Z2659⟩,Z3750⟩,⟨⟨Z892,(R (R Z5429 u27 27) u91 91),Z892,Z892⟩,⟨(R u68 Z1862 68),(R Z6838 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2844 117),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5478 u27 27) u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1939,Z6890,Z1939,Z1939⟩,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z212 65),(R Z4544 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,Z6046,Z1129,Z1129⟩,⟨(R u106 Z2182 106),(R (R Z7134 u30 30) u111 111),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1394,Z6406,Z1394,Z1394⟩,⟨(R Z2423 u45 45),(R Z7522 u30 30),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3498⟩,⟨⟨(R u16 Z714 16),(R (R Z5101 u27 27) u91 91),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1712,(R Z6690 u111 111),Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R Z7749 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4266,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5508 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R Z6981 u64 64),Z1973,Z1973⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z280 u78 78),Z4676,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,Z6122,Z1176,Z1176⟩,⟨Z2235,(R Z7187 u64 64),Z2235,Z2235⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u4 Z548 4),(R (R Z4886 u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z6486,Z1474,Z1474⟩,⟨(R (R Z2503 u80 80) u111 111),(R (R Z7649 u30 30) u111 111),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3614⟩,⟨⟨(R Z757 u111 111),Z5251,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1799,Z6742,Z1799,Z1799⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7784 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4342 u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z5723,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2016,(R Z7026 u64 64),Z2016,Z2016⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4744 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1235,Z6206,Z1235,Z1235⟩,⟨(R u106 Z2281 106),(R Z7262 u111 111),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3376⟩,⟨⟨Z599,(R (R Z4959 u27 27) u91 91),Z599,Z599⟩,⟨(R Z1548 u96 96),(R Z6538 u30 30),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2607,(R Z7691 u30 30),Z2607,Z2607⟩,Z3677⟩,⟨⟨(R u65 Z851 65),(R (R Z5326 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z6798,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2789 117),(R Z7839 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4470,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z5974,Z1110,Z1110⟩,⟨(R u120 Z2059 120),Z7084,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4779 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z6278,Z1316,Z1316⟩,⟨(R u109 Z2376 109),(R Z7352 u64 64),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3425⟩,⟨⟨(R u16 Z656 16),(R Z5044 u124 124),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1599,(R Z6626 u64 64),Z1599,Z1599⟩,⟨Z2665,(R Z7724 u111 111),Z2665,Z2665⟩,Z3762⟩,⟨⟨Z901,(R (R Z5447 u27 27) u91 91),Z901,Z901⟩,⟨(R u53 Z1874 53),(R Z6844 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2848 117),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4112 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R (R Z5453 u27 27) u91 91),Z914,Z914⟩,⟨(R u117 Z1909 117),(R Z6853 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2896 120)⟩,⟨⟨Z175,Z4490,Z175,Z175⟩,⟨Z1117,Z5998,Z1117,Z1117⟩,⟨(R u120 Z2072 120),(R Z7118 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),(R Z4794 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,Z6358,Z1325,Z1325⟩,⟨(R u106 Z2386 106),(R (R Z7359 u30 30) u111 111),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3443⟩,⟨⟨(R u16 Z665 16),(R (R Z5073 u27 27) u91 91),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u32 Z1611 32),Z6646,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2680,(R Z7732 u64 64),Z2680,Z2680⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4190,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R (R (R Z5491 u27 27) u91 91) u124 124),Z970,Z970⟩,⟨Z1954,(R Z6907 u30 30),Z1954,Z1954⟩,(R u57 Z2916 57)⟩,⟨⟨Z225,Z4604,Z225,Z225⟩,⟨Z1156,Z6074,Z1156,Z1156⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z7144 u64 64),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z515,(R Z4825 u78 78),Z515,Z515⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6434,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u16 Z2461 16),(R Z7588 u30 30),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3540⟩,⟨⟨Z723,(R (R Z5208 u27 27) u91 91),Z723,Z723⟩,⟨(R u106 Z1746 106),(R Z6710 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2736 53),(R Z7755 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4290,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5571,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1979,(R Z6991 u64 64),Z1979,Z1979⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,⟨⟨Z315,(R Z4698 u124 124),Z315,Z315⟩,⟨Z1181,Z6142,Z1181,Z1181⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z7238 u30 30),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,Z3339⟩,⟨⟨(R u4 Z560 4),(R Z4897 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z6494 u30 30),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7663,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z5292,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1813,(R Z6754 u30 30),Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z7810,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4362 u27 27) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5808 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2027 u111 111),(R Z7036 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1268 121),Z6226,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7291 u64 64) u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3385⟩,⟨⟨(R Z623 u45 45),(R (R Z4965 u27 27) u91 91),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1553,(R Z6562 u30 30),Z1553,Z1553⟩,⟨Z2623,(R (R Z7696 u30 30) u64 64),Z2623,Z2623⟩,Z3725⟩,⟨⟨Z877,(R (R Z5419 u27 27) u91 91),Z877,Z877⟩,⟨(R u68 Z1848 68),Z6823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R (R Z7850 u64 64) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4122,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,(R (R Z5459 u27 27) u91 91),Z930,Z930⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6865,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u120 Z2901 120)⟩,⟨⟨(R u1 Z187 1),(R Z4503 u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1122,Z6014,Z1122,Z1122⟩,⟨(R u106 Z2173 106),Z7124,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,Z6374,Z1331,Z1331⟩,⟨Z2409,(R (R Z7396 u64 64) u111 111),Z2409,Z2409⟩,Z3470⟩,⟨⟨(R u16 Z707 16),(R (R Z5091 u27 27) u91 91),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6662 u111 111),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u120 Z2693 120),(R Z7736 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4230,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z5497 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1964,(R Z6916 u64 64),Z1964,Z1964⟩,(R u57 Z2921 57)⟩,⟨⟨Z249,Z4649,Z249,Z249⟩,⟨Z1162,(R Z6090 u111 111),Z1162,Z1162⟩,⟨Z2195,(R Z7167 u111 111),Z2195,Z2195⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z526,(R Z4850 u78 78),Z526,Z526⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6454 u30 30),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u16 Z2472 16),Z7639,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3585⟩,⟨⟨Z745,(R (R Z5215 u27 27) u91 91),Z745,Z745⟩,⟨Z1765,Z6734,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R (R Z7762 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5677 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1986,Z7005,Z1986,Z1986⟩,(R u57 Z2950 57)⟩,⟨⟨Z328,(R Z4723 u124 124),Z328,Z328⟩,⟨(R Z1205 u56 56),(R Z6158 u111 111),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2266 u42 42),(R Z7248 u30 30),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3353⟩,⟨⟨(R u4 Z566 4),(R (R Z4937 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u125 125),Z6510,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2560,(R Z7681 u64 64),Z2560,Z2560⟩,Z3641⟩,⟨⟨(R u16 Z780 16),(R Z5311 u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1817,Z6770,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7829 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4367 u27 27) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),Z5846,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,Z7057,Z2032,Z2032⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z366 68),(R Z4761 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z6249,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2362,(R Z7343 u30 30),Z2362,Z2362⟩,Z3413⟩,⟨⟨(R u109 Z640 109),Z5005,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 Z1561 32),(R Z6598 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2646,(R Z7711 u64 64),Z2646,Z2646⟩,Z3732⟩,⟨⟨Z887,(R (R Z5425 u27 27) u91 91),Z887,Z887⟩,⟨(R u68 Z1857 68),Z6833,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z944,(R (R Z5474 u27 27) u91 91),Z944,Z944⟩,⟨Z1935,(R Z6880 u64 64),Z1935,Z1935⟩,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z206 65),Z4520,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,Z6030,Z1126,Z1126⟩,⟨(R u106 Z2177 106),(R Z7131 u30 30),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3197⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1338,Z6394,Z1338,Z1338⟩,⟨Z2419,(R Z7511 u64 64),Z2419,Z2419⟩,Z3488⟩,⟨⟨(R u16 Z711 16),(R (R Z5097 u27 27) u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u65 Z1689 65),(R Z6678 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2705 120),(R (R Z7740 u30 30) u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4246,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5502 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,(R Z6958 u64 64),Z1970,Z1970⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z276 u78 78),Z4654,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,Z6106,Z1169,Z1169⟩,⟨Z2223,(R Z7178 u30 30),Z2223,Z2223⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z543 u91 91),(R Z4875 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1470 u30 30),Z6470,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2494,(R Z7646 u30 30),Z2494,Z2494⟩,Z3594⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5220 u27 27) u91 91),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1788,Z6739,Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4324 u27 27) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z5692,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,Z7018,Z2009,Z2009⟩,(R u121 Z2977 121)⟩,⟨⟨Z333,(R (R (R Z4736 u27 27) u78 78) u91 91),Z333,Z333⟩,⟨(R u120 Z1221 120),Z6190,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2273,(R (R Z7254 u30 30) u111 111),Z2273,Z2273⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R (R Z4954 u27 27) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1535,Z6526,Z1535,Z1535⟩,⟨Z2585,(R Z7687 u64 64),Z2585,Z2585⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R Z5318 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R Z6778 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z7835,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4410 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1104,Z5958,Z1104,Z1104⟩,⟨(R Z2055 u56 56),Z7064,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u68 Z379 68),(R Z4767 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1310 u30 30),Z6266,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2370 u42 42) u45 45),Z7349,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3420⟩,⟨⟨(R Z646 u78 78),Z5036,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1593,Z6614,Z1593,Z1593⟩,⟨Z2660,Z7719,Z2660,Z2660⟩,Z3754⟩,⟨⟨Z895,(R (R Z5430 u27 27) u91 91),Z895,Z895⟩,⟨(R u68 Z1863 68),(R Z6839 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2845 117),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R (R Z5479 u27 27) u91 91),Z966,Z966⟩,⟨Z1942,(R Z6898 u111 111),Z1942,Z1942⟩,(R u120 Z2909 120)⟩,⟨⟨(R u65 Z213 65),Z4550,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,Z6050,Z1135,Z1135⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z7135 u30 30),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,Z3211⟩,⟨⟨(R u106 Z482 106),(R Z4815 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1407 32),(R Z6410 u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2426,(R (R Z7528 u30 30) u111 111),Z2426,Z2426⟩,Z3501⟩,⟨⟨(R u16 Z715 16),Z5113,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1734 u42 42),Z6694,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),(R Z7750 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4270,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z5525,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,(R Z6982 u30 30),Z1974,Z1974⟩,(R u121 Z2934 121)⟩,⟨⟨Z281,(R Z4682 u124 124),Z281,Z281⟩,⟨Z1177,Z6126,Z1177,Z1177⟩,⟨(R (R Z2236 u105 105) u111 111),Z7204,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,Z3317⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4888 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1475,(R Z6489 u64 64),Z1475,Z1475⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z7650 u30 30),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3615⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z5261,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1802,Z6744,Z1802,Z1802⟩,⟨Z2753,(R (R Z7795 u64 64) u111 111),Z2753,Z2753⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4344 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5724,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2022,(R Z7030 u64 64),Z2022,Z2022⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z341 4),(R Z4745 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z6210,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u124 124),(R Z7264 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3378⟩,⟨⟨Z602,(R (R Z4960 u27 27) u91 91),Z602,Z602⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6546 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,(R Z7692 u30 30),Z2608,Z2608⟩,Z3689⟩,⟨⟨(R u65 Z854 65),Z5356,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),Z6801,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4472,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5978,Z1113,Z1113⟩,⟨(R u120 Z2064 120),Z7107,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z6286,Z1317,Z1317⟩,⟨(R u109 Z2377 109),(R Z7353 u30 30),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3427⟩,⟨⟨Z657,(R Z5054 u124 124),Z657,Z657⟩,⟨(R (R Z1600 u91 91) u96 96),Z6630,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2666,(R Z7726 u64 64),Z2666,Z2666⟩,Z3776⟩,⟨⟨Z905,(R (R Z5448 u27 27) u91 91),Z905,Z905⟩,⟨(R u117 Z1900 117),(R (R Z6845 u30 30) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2890 120),Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26869 ok26869)
