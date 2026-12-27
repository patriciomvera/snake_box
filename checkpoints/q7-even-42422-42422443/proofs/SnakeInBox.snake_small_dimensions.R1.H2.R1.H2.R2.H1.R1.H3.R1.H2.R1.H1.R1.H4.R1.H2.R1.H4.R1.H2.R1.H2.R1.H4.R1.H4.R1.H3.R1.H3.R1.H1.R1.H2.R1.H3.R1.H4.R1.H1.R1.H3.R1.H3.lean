import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s17149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026932871938080844) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 7969822190140798730272) (lf 33538124849165) (lf 33538124849165)) (lf 13134604257418382426148) (lf 3506553)) (node (node (lf 10403045515) (lf 127558583697422) (lf 10403045515) (lf 10403045515)) (lf 9002857885867424759972) (lf 8523735143) (lf 9060401236)) (node (node (lf 83572884127876) (lf 6124985642184786214924) (lf 83572884127876) (lf 83572884127876)) (lf 1450145) (lf 1720444884832141374) (lf 8456421404)) (node (node (lf 1319057) (lf 7969732111551181389844) (lf 1319057) (lf 1319057)) (lf 1712271) (lf 3178821) (lf 95665968037934))) (node (node (node (lf 1335443) (lf 126450683002964) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 7969840206738331500580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128108608413863) (lf 5637373957)) (node (node (lf 1171471) (lf 1022405086678351898) (lf 1171471) (lf 1171471)) (lf 66524279119913) (lf 974899) (lf 125353386082394)) (node (node (lf 5972959257) (lf 7010483400919983849484) (lf 5972959257) (lf 5972959257)) (lf 1026930679425286276) (lf 3211535) (lf 810742497369554988)) (node (node (lf 6641602578041397330052) (lf 990910675210141716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6107619411) (lf 3424597) (lf 918833286473154612))) (node (node (node (lf 1171591) (lf 126450683035734) (lf 1171591) (lf 1171591)) (node (lf 11215841098488869093392) (lf 1044938479454617648) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 909355) (lf 94566926204972)) (node (node (lf 3288604689) (lf 1022420480646676518) (lf 3288604689) (lf 3288604689)) (lf 33539064504349) (lf 7852564565) (lf 810742494416699420)) (node (node (lf 102264984453258) (lf 990895281510252556) (lf 102264984453258) (lf 102264984453258)) (lf 13490512069) (lf 3211553) (lf 94564443144236)) (node (node (lf 3825541159) (lf 6936696432321592819738) (lf 3825541159) (lf 3825541159)) (lf 53332287348821) (lf 3408225) (lf 1026919677798645812))) (node (node (node (lf 1646725) (lf 126452293746784) (lf 1646725) (lf 1646725)) (lf 31339638579221) (lf 893029) (lf 98965106982964)) (node (node (lf 10403094675) (lf 127558584041528) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 2023654) (lf 98964502642716)) (node (node (lf 12819112087) (lf 7010456383720266088468) (lf 12819112087) (lf 12819112087)) (lf 1663115) (lf 3522869) (lf 810743596881182766)) (node (node (lf 3959808043) (lf 7231970438291049119770) (lf 3959808043) (lf 3959808043)) (lf 1558312547386998810) (lf 3408241) (lf 102262635135034)))) (node (node (node (node (lf 286731) (lf 1026932871938097228) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 7969840204539308245024) (lf 95119232770189) (lf 95119232770189)) (lf 134705812644005) (lf 3359103)) (node (node (lf 7453250302387237781643) (lf 846758100450377748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9002857885867424645268) (lf 16040911023) (lf 9060434004)) (node (node (lf 1237015) (lf 7010438364923710062604) (lf 1237015) (lf 1237015)) (lf 13356277955) (lf 3514795) (lf 8456454172)) (node (node (lf 12013887651) (lf 6936768486617095995412) (lf 12013887651) (lf 12013887651)) (lf 1071971074081079438) (lf 3342661) (lf 95665565466670))) (node (node (node (lf 106501) (lf 125351037190228) (lf 106501) (lf 106501)) (node (lf 105015105872015) (lf 6936768496512700645414) (lf 105015105872015) (lf 105015105872015)) (lf 8781695141208057757862) (lf 9060433948)) (node (node (lf 11745239183) (lf 1022413883174158368) (lf 11745239183) (lf 11745239183)) (lf 101716906541208) (lf 111830139851395718072385586) (lf 8926462048)) (node (node (lf 12416393367) (lf 6493992581253686394892) (lf 12416393367) (lf 12416393367)) (lf 12027736542807803314182) (lf 3195157) (lf 837764097147093036)) (node (node (lf 1368103) (lf 7969714098252183502870) (lf 1368103) (lf 1368103)) (lf 48933972369429) (lf 3408215) (lf 98962086985780))) (node (node (node (lf 335889) (lf 125352379449430) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 1044938479991488568) (lf 1466419) (lf 1466419)) (lf 109412288176133264657432618) (lf 810743599364210734)) (node (node (lf 10805715087) (lf 127558583894054) (lf 10805715087) (lf 10805715087)) (lf 12685107381) (lf 2007221) (lf 95663149137948)) (node (node (lf 15944730714125) (lf 6124994650483552600078) (lf 15944730714125) (lf 15944730714125)) (lf 14027399365) (lf 3260709) (lf 1026915279752085548)) (node (node (lf 11342766245) (lf 990879889286758426) (lf 11342766245) (lf 11342766245)) (lf 66526963769417) (lf 3391845) (lf 1026919679543509044))) (node (node (node (lf 1384601) (lf 126452293894246) (lf 1384601) (lf 1384601)) (lf 33538661720085) (lf 7315693613) (lf 98965107228724)) (node (node (lf 12013723795) (lf 1022431477373730878) (lf 12013723795) (lf 12013723795)) (lf 1564859) (lf 13872496543863466033208) (lf 102263037575196)) (node (node (lf 1237135) (lf 6125039689778361270292) (lf 1237135) (lf 1237135)) (lf 12249124496039062568972) (lf 3359035) (lf 837765194242801710)) (node (node (lf 11611234443) (lf 1044938477978222618) (lf 11611234443) (lf 11611234443)) (lf 193520556769360) (lf 3359091) (lf 1035930175722405946)))) (node (node (node (node (lf 1138821) (lf 112158642487372) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 990896382364074016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9003074083391570215076) (lf 3473791)) (node (node (lf 80999653353768227677749252) (lf 1022424877485293588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 7986470969) (lf 202317522370608) (lf 9060679764)) (node (node (lf 1677910037) (lf 6936669403027247153164) (lf 1677910037) (lf 1677910037)) (lf 55530505183301) (lf 3260681) (lf 125352379449372)) (node (node (lf 55528894341157) (lf 1044936278552281108) (lf 55528894341157) (lf 55528894341157)) (lf 6510223377) (lf 3342663) (lf 837768492375031860))) (node (node (node (lf 1155205) (lf 8053850196) (lf 1155205) (lf 1155205)) (node (lf 8781442908838841073806) (lf 7969840207837843128358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 128108541542568) (lf 9060679708)) (node (node (lf 1187857) (lf 127558583844896) (lf 1187857) (lf 1187857)) (lf 94905178115550791936065562) (lf 2023603) (lf 1035953267681312868)) (node (node (lf 14563877013) (lf 6789194529629104635916) (lf 14563877013) (lf 14563877013)) (lf 1035937878814244998) (lf 3162391) (lf 918828890037256236)) (node (node (lf 783718705347707014) (lf 7969822184643240591382) (lf 783718705347707014) (lf 783718705347707014)) (lf 12544182333624451366932) (lf 3359067) (lf 98962087002164))) (node (node (node (lf 79791760605869320014184452) (lf 8053850202) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 1044949475376365628) (lf 12550840499) (lf 12550840499)) (lf 1941675) (lf 95666572050478)) (node (node (lf 14026940557) (lf 127558583975984) (lf 14026940557) (lf 14026940557)) (lf 12685107381) (lf 8121147495) (lf 837768490630152220)) (node (node (lf 33537319477269) (lf 7674566188674247294990) (lf 33537319477269) (lf 33537319477269)) (lf 15638077641) (lf 3457325) (lf 94566053838892)) (node (node (lf 11879653541) (lf 6936768489915630878746) (lf 11879653541) (lf 11879653541)) (lf 103972048137830297449857048) (lf 3359079) (lf 918836584336949306))) (node (node (node (lf 1138699) (lf 1022407284762116108) (lf 1138699) (lf 1138699)) (lf 93091568025196665124454420) (lf 15906676909) (lf 102263641817146)) (node (node (lf 7748434236364146507923) (lf 1022431477910601798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564857) (lf 1007707) (lf 6040485916)) (node (node (lf 1318945) (lf 7010483405318030360596) (lf 1318945) (lf 1318945)) (lf 114912724033677) (lf 3506491) (lf 918829987267182638)) (node (node (lf 12550758563) (lf 990906277566218266) (lf 12550758563) (lf 12550758563)) (lf 843875) (lf 3506547) (lf 102262635184186)))) (node (node (node (node (lf 1597575) (lf 112158642733132) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1044931881579446308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 131407277777095) (lf 98965106622492)) (node (node (lf 918813498284261508) (lf 1022420479572934678) (lf 918813498284261508) (lf 918813498284261508)) (lf 1515577) (lf 958547) (lf 9060679766)) (node (node (lf 2214797333) (lf 990876589812301836) (lf 2214797333) (lf 2214797333)) (lf 97926681115943860034904068) (lf 3244301) (lf 783720899605282860)) (node (node (lf 99517413531813) (lf 990895282047123476) (lf 99517413531813) (lf 99517413531813)) (lf 114912656949392) (lf 3244369) (lf 837768495193604148))) (node (node (node (lf 122887) (lf 126452293746772) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 7305757426680649449520) (lf 1450033) (lf 1450033)) (lf 893003) (lf 810742499852582956)) (node (node (lf 5435957263) (lf 1022424878559035428) (lf 5435957263) (lf 5435957263)) (lf 855787295844155546) (lf 1108019663920054450) (lf 126451891093511)) (node (node (lf 1269787) (lf 7010609501709550452748) (lf 1269787) (lf 1269787)) (lf 5973286983) (lf 3326231) (lf 1035922479140995116)) (node (node (lf 1035923583015338118) (lf 7969840199041750106134) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106488855) (lf 3490139) (lf 98962489688116))) (node (node (node (lf 1646727) (lf 8456699994) (lf 1646727) (lf 1646727)) (lf 12550824083) (lf 1859787) (lf 95666438127662)) (node (node (lf 1543675923) (lf 1022424879901212728) (lf 1543675923) (lf 1543675923)) (lf 1548461) (lf 8523800663) (lf 98962489376796)) (node (node (lf 10478020867438799962132) (lf 5903651739295679725588) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1679563) (lf 3375413) (lf 1035922480751755308)) (node (node (lf 15637881001) (lf 7010591495007622332442) (lf 15637881001) (lf 15637881001)) (lf 14564262040) (lf 3457387) (lf 102260621869114))) (node (node (node (lf 9597722763) (lf 1022431474018287628) (lf 9597722763) (lf 9597722763)) (lf 134702591025301) (lf 1957999) (lf 102263642062906)) (node (node (lf 83417800140907063963435012) (lf 127558584303704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548465) (lf 1810621) (lf 8456405020)) (node (node (lf 10625756950164750401552) (lf 990879888884105236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 8707800064226900869260) (lf 3277117) (lf 95665968021550)) (node (node (lf 26941055131685) (lf 6936723457217891975200) (lf 26941055131685) (lf 26941055131685)) (lf 1859747) (lf 3408249) (lf 102263037886522))))) (node (node (node (node (node (lf 90119) (lf 112158239785036) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 990893083829141536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 13624270987) (lf 1022405086275698708) (lf 13624270987) (lf 13624270987)) (lf 9002857885867424759956) (lf 7449927727) (lf 6040485893)) (node (node (lf 810731505810817156) (lf 6936642381429482881036) (lf 810731505810817156) (lf 810731505810817156)) (lf 855787295642878112) (lf 1720444884832075838) (lf 6443188252)) (node (node (lf 2617548835) (lf 1044925283435839508) (lf 2617548835) (lf 2617548835)) (lf 1663119) (lf 3195205) (lf 95663954804782))) (node (node (node (lf 1597587) (lf 8053768276) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 7674701308757696561188) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 135805189808295) (lf 8926167068)) (node (node (lf 1215980696489771014) (lf 1022420479841370138) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11511308765289616048152) (lf 811091) (lf 8926462042)) (node (node (lf 5973155865) (lf 7674566187574735667212) (lf 5973155865) (lf 5973155865)) (lf 1026932878448541828) (lf 3244303) (lf 810742499382820908)) (node (node (lf 8412490009117514285188) (lf 7010456384819777716246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6107586627) (lf 3473749) (lf 918833288083767348))) (node (node (node (lf 1237127) (lf 8053801046) (lf 1237127) (lf 1237127)) (node (lf 11879702701) (lf 7010609525898806263864) (lf 11879702701) (lf 11879702701)) (lf 811083) (lf 1026915281966759980)) (node (node (lf 5436088337) (lf 1022421580158320678) (lf 5436088337) (lf 5436088337)) (lf 33539064438813) (lf 7852564533) (lf 94564040146972)) (node (node (lf 18143888236565) (lf 1044938477038698508) (lf 18143888236565) (lf 18143888236565)) (lf 14027399367) (lf 3244321) (lf 94566053756972)) (node (node (lf 3288670245) (lf 7010483408616565243930) (lf 3288670245) (lf 3288670245)) (lf 66526426882133) (lf 3490145) (lf 98964100350004))) (node (node (node (lf 1253521) (lf 8456700000) (lf 1253521) (lf 1253521)) (lf 33538930286629) (lf 893005) (lf 1026919680013271092)) (node (node (lf 12013707411) (lf 1022421581634715708) (lf 12013707411) (lf 12013707411)) (lf 69823216705583) (lf 66528440164409) (lf 102260219002908)) (node (node (lf 1319063) (lf 7674539170375017906196) (lf 1319063) (lf 1319063)) (lf 1679437) (lf 3522871) (lf 810743598894448686)) (node (node (lf 11745468587) (lf 7674692296060883664922) (lf 11745468587) (lf 11745468587)) (lf 12765696388194831515674) (lf 3441009) (lf 102263037788218)))) (node (node (node (node (lf 548875) (lf 112158239801420) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 990895282852429856) (lf 97318390243469) (lf 97318390243469)) (lf 128108474179749) (lf 3383707)) (node (node (lf 1155085) (lf 1022420479438716948) (lf 1155085) (lf 1155085)) (lf 4228325427) (lf 1958063) (lf 125353251864660)) (node (node (lf 10256777027746147745798) (lf 5903651734897633214476) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8338874188302428700867) (lf 3178761) (lf 125351037239324)) (node (node (lf 1351717) (lf 6936804515414115024916) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 3162439) (lf 95665968119854))) (node (node (node (lf 172037) (lf 8053801044) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 6936804525309719674918) (lf 131403384938639) (lf 131403384938639)) (lf 9076870067985174806694) (lf 6442680327)) (node (node (lf 1171595) (lf 1022418281220735008) (lf 1171595) (lf 1171595)) (lf 34638710399003) (lf 2023669) (lf 9060679776)) (node (node (lf 14563877015) (lf 6936714439023520940044) (lf 14563877015) (lf 14563877015)) (lf 98531217821732469624815622) (lf 3227925) (lf 918828887621337132)) (node (node (lf 3154452519) (lf 6936723451720333836310) (lf 3154452519) (lf 3154452519)) (lf 46734814781461) (lf 3424599) (lf 98962489638964))) (node (node (node (lf 598033) (lf 125352782102614) (lf 598033) (lf 598033)) (node (lf 434227) (lf 7674701321951836094524) (lf 434227) (lf 434227)) (lf 1958125) (lf 837765197128482862)) (node (node (lf 14026940559) (lf 1022420481317765168) (lf 14026940559) (lf 14026940559)) (lf 12685107373) (lf 16443547829) (lf 95663954444316)) (node (node (lf 33537051025429) (lf 7969669057857863204878) (lf 33537051025429) (lf 33537051025429)) (lf 14564270277) (lf 3309861) (lf 94566053789740)) (node (node (lf 11879653543) (lf 1044923084815204378) (lf 11879653543) (lf 11879653543)) (lf 66526963769369) (lf 3424613) (lf 1035926878798266420))) (node (node (node (lf 1646745) (lf 1022398488668962828) (lf 1646745) (lf 1646745)) (lf 93091568025198314593337380) (lf 7315497005) (lf 102263507550266)) (node (node (lf 14161207443) (lf 972881979761164350) (lf 14161207443) (lf 14161207443)) (lf 1564847) (lf 1693419988264353848) (lf 112155823800348)) (node (node (lf 1564823) (lf 6493974571253223391252) (lf 1564823) (lf 1564823)) (lf 121509793849541) (lf 3391803) (lf 837765196256067630)) (node (node (lf 11745452195) (lf 7969849208440028119066) (lf 11745452195) (lf 11745452195)) (lf 193520556769312) (lf 3391859) (lf 102262635151418)))) (node (node (node (node (lf 1204357) (lf 1026932871938179148) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 990906277968871456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1892455) (lf 3506559)) (node (node (lf 81000833945388945089052676) (lf 1022431474555158548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3825524759) (lf 1657385143260282928) (lf 8926511188)) (node (node (lf 2214797335) (lf 7231817308207136849932) (lf 2214797335) (lf 2214797335)) (lf 55531042086981) (lf 3293449) (lf 125352782102556)) (node (node (lf 88253503491431971867082756) (lf 7010609506107596963860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12396644407632368042000) (lf 3391821) (lf 837768492509249588))) (node (node (node (lf 1220741) (lf 8456503380) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651726) (lf 6936804530807277813808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1049465172316979368) (lf 8926511132)) (node (node (lf 1140973581) (lf 1022418281489170468) (lf 1140973581) (lf 1140973581)) (lf 94905178124557991190806554) (lf 1859795) (lf 125353252028516)) (node (node (lf 12416458905) (lf 6936768482219049484300) (lf 12416458905) (lf 12416458905)) (lf 1646665) (lf 3211543) (lf 94563772039212)) (node (node (lf 8486285992611741450374) (lf 7010609507207108591638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12544308436063486623764) (lf 3391835) (lf 1026919677798563892))) (node (node (node (lf 1187975) (lf 8456503386) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 990910677894496316) (lf 12148170915) (lf 12148170915)) (lf 1958115) (lf 95666572099630)) (node (node (lf 14027071633) (lf 846777891659677752) (lf 14027071633) (lf 14027071633)) (lf 12685107373) (lf 8121147479) (lf 918833285130780700)) (node (node (lf 33537319477261) (lf 6936768483318561112078) (lf 33537319477261) (lf 33537319477261)) (lf 15638143177) (lf 3359023) (lf 94566456492076)) (node (node (lf 12416524453) (lf 7674638252865355120666) (lf 12416524453) (lf 12416524453)) (lf 1777864) (lf 3457383) (lf 918836586618650682))) (node (node (node (lf 1006739467) (lf 1022413881831981068) (lf 1006739467) (lf 1006739467)) (lf 101716973740197) (lf 1941709) (lf 1026922978548154426)) (node (node (lf 1220629) (lf 127558584156230) (lf 1220629) (lf 1220629)) (lf 1564849) (lf 1007675) (lf 6443139100)) (node (node (lf 53328528777241) (lf 7231844334202947633172) (lf 53328528777241) (lf 53328528777241)) (lf 121510062301325) (lf 3522875) (lf 95663283666990)) (node (node (lf 12550758539) (lf 6493992592248802672672) (lf 12550758539) (lf 12550758539)) (lf 1876195) (lf 3539315) (lf 102263037837370)))) (node (node (node (node (lf 1204363) (lf 6040502356) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 7969822192339821985828) (lf 1433647) (lf 1433647)) (lf 131407277777063) (lf 102263507337244)) (node (node (lf 7527046280383705464964) (lf 1022421579084578838) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8120639541) (lf 958515) (lf 8926511190)) (node (node (lf 3825410069) (lf 6493974566855176880140) (lf 3825410069) (lf 3825410069)) (lf 125907840311491) (lf 3260685) (lf 783720901618548780)) (node (node (lf 125905692598437) (lf 1044938477575569428) (lf 125905692598437) (lf 125905692598437)) (lf 1728595) (lf 3342673) (lf 918833285667848244))) (node (node (node (lf 188423) (lf 8456699988) (lf 188423) (lf 188423)) (node (lf 3288719405) (lf 7674692308155511570480) (lf 3288719405) (lf 3288719405)) (lf 892971) (lf 837764097616855084)) (node (node (lf 2214731789) (lf 1022431475628900388) (lf 2214731789) (lf 2214731789)) (lf 846779546229620890) (lf 8121131109) (lf 126452897923174)) (node (node (lf 50031738724379) (lf 7231970430594467725324) (lf 50031738724379) (lf 50031738724379)) (lf 5436416069) (lf 3391773) (lf 94566053740588)) (node (node (lf 1384489) (lf 1044953870872805398) (lf 1384489) (lf 1384489)) (lf 47834326425623) (lf 3539291) (lf 1026919677798596660))) (node (node (node (lf 1187973) (lf 125352379449440) (lf 1187973) (lf 1187973)) (lf 1482805) (lf 1859755) (lf 95666572345390)) (node (node (lf 1812111379) (lf 1022431476971077688) (lf 1812111379) (lf 1812111379)) (lf 12685058221) (lf 1040503) (lf 1026919677798285340)) (node (node (lf 10805797007) (lf 6493947549655459119124) (lf 10805797007) (lf 10805797007)) (lf 13758980291) (lf 3391797) (lf 94566456688684)) (node (node (lf 1400875) (lf 7674674281662374150170) (lf 1400875) (lf 1400875)) (lf 14564262040) (lf 3539307) (lf 102261024522298))) (node (node (node (lf 10403029131) (lf 127558583681036) (lf 10403029131) (lf 10403029131)) (lf 103915996881045) (lf 909415) (lf 102263507894330)) (node (node (lf 83418980732527781374738436) (lf 15571116252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1548449) (lf 134156258083004) (lf 6040502300)) (node (node (lf 1297089471455625232) (lf 1044923084412551188) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 1712327) (lf 3309885) (lf 95663552118830)) (node (node (lf 33538393350181) (lf 6936768493214165762080) (lf 33538393350181) (lf 33538393350181)) (lf 1876069) (lf 3424633) (lf 1035930176930496570))))) (node (node (node (node (node (lf 548871) (lf 112158642438220) (lf 548871) (lf 548871)) (node (lf 90673421238059478307651596) (lf 7010609512704666730528) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130307766132901) (lf 3219847)) (node (node (lf 11476885643) (lf 1022407285298987028) (lf 11476885643) (lf 11476885643)) (lf 9002839869819446395028) (lf 8523735087) (lf 8926216276)) (node (node (lf 98966046916740) (lf 7010429357724455305228) (lf 98966046916740) (lf 98966046916740)) (lf 4765294659) (lf 3195139) (lf 125351037190172)) (node (node (lf 11208532131) (lf 6789149498030877360148) (lf 11208532131) (lf 11208532131)) (lf 1630351) (lf 3227973) (lf 95665565417518))) (node (node (node (lf 1597603) (lf 8456421460) (lf 1597603) (lf 1597603)) (node (lf 91277957943849737030778894) (lf 1044942876695887908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 9076870068535266394310) (lf 5637373959)) (node (node (lf 1215997189231337478) (lf 1022431474957811738) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12416622761) (lf 811059) (lf 9060679770)) (node (node (lf 10268893333) (lf 7969714092754625363980) (lf 10268893333) (lf 10268893333)) (lf 1630279) (lf 3326223) (lf 837764094328520748)) (node (node (lf 8412526037914533249156) (lf 6789122477532624715798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161559698) (lf 3490133) (lf 918833288486420532))) (node (node (node (lf 1368199) (lf 8456454230) (lf 1368199) (lf 1368199)) (node (lf 11879686313) (lf 7674692312553558081592) (lf 11879686313) (lf 11879686313)) (lf 811051) (lf 94566926450732)) (node (node (lf 5436219409) (lf 1022425978204897318) (lf 5436219409) (lf 5436219409)) (lf 33538661785629) (lf 7852433461) (lf 1026915279751708700)) (node (node (lf 18143888236557) (lf 990906276626694156) (lf 18143888236557) (lf 18143888236557)) (lf 14564270279) (lf 3277089) (lf 94566456410156)) (node (node (lf 3825541157) (lf 7674566195271317061658) (lf 3825541157) (lf 3825541157)) (lf 66526963769431) (lf 3514795) (lf 98964503003188))) (node (node (node (lf 1384593) (lf 1035953267077333092) (lf 1384593) (lf 1384593)) (lf 33538930286613) (lf 892973) (lf 98964972961844)) (node (node (lf 14161191059) (lf 972880880249536572) (lf 14161191059) (lf 14161191059)) (lf 8523341871) (lf 1693419988264583256) (lf 102260353220636)) (node (node (lf 1564833) (lf 990876590349172756) (lf 1564833) (lf 1564833)) (lf 44535388872717) (lf 3227961) (lf 837765193840148526)) (node (node (lf 11611234467) (lf 7969840201240773361690) (lf 11611234467) (lf 11611234467)) (lf 1810636) (lf 3457393) (lf 102260621885498)))) (node (node (node (node (lf 548899) (lf 112158642454604) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1044938478380875808) (lf 130304007577741) (lf 130304007577741)) (lf 9003074085041039229124) (lf 3408255)) (node (node (lf 24740957921293) (lf 846758102060990484) (lf 24740957921293) (lf 24740957921293)) (lf 4228325415) (lf 7449747505) (lf 8053751813)) (node (node (lf 10268893331) (lf 6493947545257412608012) (lf 10268893331) (lf 10268893331)) (lf 1613893) (lf 3211529) (lf 8053850140)) (node (node (lf 55528357437477) (lf 7969822183543728963604) (lf 55528357437477) (lf 55528357437477)) (lf 6510223437) (lf 3211591) (lf 95665968316462))) (node (node (node (lf 303109) (lf 8456454228) (lf 303109) (lf 303109)) (node (lf 7010555477762724118670) (lf 7010609516003201613862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 128108608659657) (lf 126450682527751)) (node (node (lf 11745222795) (lf 1022420480244023328) (lf 11745222795) (lf 11745222795)) (lf 33539064422427) (lf 2007267) (lf 8926511200)) (node (node (lf 10805780629) (lf 7674584201973245181964) (lf 10805780629) (lf 10805780629)) (lf 12027736550504451858438) (lf 3277077) (lf 918828887755554860)) (node (node (lf 6912548903) (lf 6936768487716607623190) (lf 6912548903) (lf 6912548903)) (lf 48933972254741) (lf 3277145) (lf 98964100251700))) (node (node (node (lf 335897) (lf 8456699990) (lf 335897) (lf 335897)) (node (lf 3959857203) (lf 7969849227131725791292) (lf 3959857203) (lf 3959857203)) (lf 1941731) (lf 837765197262700590)) (node (node (lf 10805715085) (lf 1022431476434206768) (lf 10805715085) (lf 10805715085)) (lf 1548475) (lf 2023543) (lf 95665565057052)) (node (node (lf 33537051025421) (lf 7674539167076483022862) (lf 33537051025421) (lf 33537051025421)) (lf 15638012101) (lf 3391789) (lf 94566456442924)) (node (node (lf 12416524455) (lf 6789149501329412243482) (lf 12416524455) (lf 12416524455)) (lf 103971162662587912732344344) (lf 3457381) (lf 98964503199796))) (node (node (node (lf 1646761) (lf 1022401787203895308) (lf 1646761) (lf 1646761)) (lf 93091568025198314593337364) (lf 1941733) (lf 102263641767994)) (node (node (lf 12013756563) (lf 127558584090686) (lf 12013756563) (lf 12013756563)) (lf 12819325103) (lf 1693419988130136120) (lf 112158239719452)) (node (node (lf 1564815) (lf 6789122476433113088020) (lf 1564815) (lf 1564815)) (lf 121509793849485) (lf 3440955) (lf 837765196658720814)) (node (node (lf 12550791339) (lf 7674728324857902694426) (lf 12550791339) (lf 12550791339)) (lf 193520556703776) (lf 3424627) (lf 102263037804602)))) (node (node (node (node (lf 1138823) (lf 112158239883340) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 6789194542823244169252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 13208400242012121219110) (lf 3539327)) (node (node (lf 112711552835723) (lf 1022435872601735188) (lf 112711552835723) (lf 112711552835723)) (lf 4228177943) (lf 202317387923504) (lf 8456404999)) (node (node (lf 3825410071) (lf 7674539165976971395084) (lf 3825410071) (lf 3825410071)) (lf 97926090784102505085681668) (lf 3326217) (lf 8456699932)) (node (node (lf 88255274414891845003001860) (lf 7674692292762348781588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14027432137) (lf 3457357) (lf 837768493180338228))) (node (node (node (lf 1351813) (lf 125352379449428) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715618958) (lf 7010609521500759752752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 128108541313192) (lf 9060728860)) (node (node (lf 2214731791) (lf 1022420480512458788) (lf 2214731791) (lf 2214731791)) (lf 855787295844221098) (lf 1859763) (lf 125353252077668)) (node (node (lf 14563942553) (lf 6936804511016068513804) (lf 14563942553) (lf 14563942553)) (lf 4899528773) (lf 3227927) (lf 94564040474668)) (node (node (lf 1035920284480454790) (lf 7231970436092025864214) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12544308434414017740820) (lf 3440987) (lf 98964100268084))) (node (node (node (lf 1253511) (lf 125352379449434) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 1044953874094030918) (lf 12148170899) (lf 12148170899)) (lf 1958091) (lf 1026916381478387758)) (node (node (lf 14027202705) (lf 1022420481854636088) (lf 14027202705) (lf 14027202705)) (lf 12685058221) (lf 991351) (lf 98961684070428)) (node (node (lf 33537050976269) (lf 7674638246268285353998) (lf 33537050976269) (lf 33537050976269)) (lf 6107537483) (lf 3457327) (lf 1026915281094344748)) (node (node (lf 15637749925) (lf 7969786158045244817434) (lf 15637749925) (lf 15637749925)) (lf 1777816) (lf 3539303) (lf 918836587021303866))) (node (node (node (lf 1812045835) (lf 1022418279878557708) (lf 1812045835) (lf 1812045835)) (lf 103916265447589) (lf 1941677) (lf 1026922978682372154)) (node (node (lf 46731190542357) (lf 127558584238160) (lf 46731190542357) (lf 46731190542357)) (lf 1564833) (lf 2007261) (lf 125351037141020)) (node (node (lf 53328528777233) (lf 7674566191972782178324) (lf 53328528777233) (lf 53328528777233)) (lf 121509793800333) (lf 3195197) (lf 95663552102446)) (node (node (lf 6862972516324592599178) (lf 6494001599448057430048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1892579) (lf 3252619) (lf 1035930175722487866)))) (node (node (node (node (lf 1335435) (lf 6443155540) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 7010609514903689986084) (lf 34637904994343) (lf 34637904994343)) (lf 135805324288199) (lf 102258473926663)) (node (node (lf 918828891447050372) (lf 1022431474689376278) (lf 918828891447050372) (lf 918828891447050372)) (lf 8120639529) (lf 974947) (lf 9060728918)) (node (node (lf 5972893717) (lf 6789122472035066576908) (lf 5972893717) (lf 5972893717)) (lf 918844288368394372) (lf 3326221) (lf 810742496564248620)) (node (node (lf 125906229469349) (lf 7969849205141493235732) (lf 125906229469349) (lf 125906229469349)) (lf 5839167571) (lf 3375445) (lf 918833285802065972))) (node (node (node (lf 319495) (lf 6443188310) (lf 319495) (lf 319495)) (node (lf 3288719401) (lf 7969840213335401267248) (lf 3288719401) (lf 3288719401)) (lf 909411) (lf 94566926155820)) (node (node (lf 3288473613) (lf 127558583877668) (lf 3288473613) (lf 3288473613)) (lf 855786745484361882) (lf 8121131093) (lf 8926511224)) (node (node (lf 12550627475) (lf 7674692288364302270476) (lf 12550627475) (lf 12550627475)) (lf 5973286981) (lf 3490077) (lf 94566456393772)) (node (node (lf 2751782949) (lf 6493974574551758274586) (lf 2751782949) (lf 2751782949)) (lf 12618104419557713788998) (lf 3318163) (lf 98964100300852))) (node (node (node (lf 1253509) (lf 125352782102624) (lf 1253509) (lf 1253509)) (lf 33538930286643) (lf 1663147) (lf 837768495663366196)) (node (node (lf 1812127763) (lf 972878681226281016) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 974951) (lf 1035926877187244060)) (node (node (lf 1319067) (lf 6789095454835348815892) (lf 1319067) (lf 1319067)) (lf 13758980235) (lf 3424565) (lf 810743596075876398)) (node (node (lf 3154485291) (lf 7969822186842263846938) (lf 3154485291) (lf 3154485291)) (lf 1558312547387064394) (lf 3285391) (lf 1026922976333430842))) (node (node (node (lf 11476770955) (lf 1022413881966198798) (lf 11476770955) (lf 11476770955)) (lf 134702322458773) (lf 1040495) (lf 102263642112058)) (node (node (lf 83418980840614172431630340) (lf 5682263784414951669772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1515697) (lf 1720444884832141422) (lf 6443155484)) (node (node (lf 10625756950164750401552) (lf 6493992585651732906004) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14027382927) (lf 3350935) (lf 95663954772014)) (node (node (lf 26941055082509) (lf 7674638256163890004000) (lf 26941055082509) (lf 26941055082509)) (lf 64328208785445) (lf 3449251) (lf 1035930177333149754))))) (node (node (node (node (node (lf 155659) (lf 112156226535500) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 7674692299359418548256) (lf 97318390292621) (lf 97318390292621)) (lf 134705812644037) (lf 3416479)) (node (node (lf 13624369291) (lf 1022418280415428628) (lf 13624369291) (lf 13624369291)) (lf 9002857884217955877012) (lf 1958119) (lf 6040485895)) (node (node (lf 98966248267908) (lf 990873291277369356) (lf 98966248267908) (lf 98966248267908)) (lf 5570601027) (lf 3416479) (lf 8053800988)) (node (node (lf 11476967587) (lf 6936723450620822208532) (lf 11476967587) (lf 11476967587)) (lf 1958031) (lf 3260741) (lf 1026916379263762478))) (node (node (node (lf 7158066364012550996100) (lf 6443188308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 990906278237306916) (lf 97318524477583) (lf 97318524477583)) (lf 9076870068535266394278) (lf 9060401180)) (node (node (lf 1215997189164187654) (lf 127558583795738) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 12416622745) (lf 679987) (lf 9060728922)) (node (node (lf 10805780631) (lf 990879888347234316) (lf 10805780631) (lf 10805780631)) (lf 12027664485213765386246) (lf 3178773) (lf 837764094731173932)) (node (node (lf 8412526040113556504708) (lf 6936696430122569564182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48933972369477) (lf 3539285) (lf 98961818550324))) (node (node (node (lf 1630343) (lf 8456503382) (lf 1630343) (lf 1630343)) (node (lf 797232803100295312) (lf 7969840217733447778360) (lf 797232803100295312) (lf 797232803100295312)) (lf 614443) (lf 94566926499884)) (node (node (lf 9731956877) (lf 1022431475763118118) (lf 9731956877) (lf 9731956877)) (lf 1423171020843745308) (lf 2007269) (lf 94566053412892)) (node (node (lf 33537319477275) (lf 990910674673270796) (lf 33537319477275) (lf 33537319477275)) (lf 15638012103) (lf 3195173) (lf 94564443177004)) (node (node (lf 3825606697) (lf 7969714100451206758426) (lf 3825606697) (lf 3825606697)) (lf 66526963769429) (lf 3375461) (lf 1026919679140855860))) (node (node (node (lf 1646737) (lf 125352782266468) (lf 1646737) (lf 1646737)) (lf 31339638464533) (lf 7315693645) (lf 98964973010996)) (node (node (lf 10403111059) (lf 127558584074300) (lf 10403111059) (lf 10403111059)) (lf 12819325103) (lf 1693419988264583224) (lf 102262634922012)) (node (node (lf 1564827) (lf 1044919785877618708) (lf 1564827) (lf 1564827)) (lf 12249124497688531386380) (lf 3277113) (lf 837765193974366254)) (node (node (lf 12550774955) (lf 990895282449776666) (lf 12550774955) (lf 12550774955)) (lf 53332287299617) (lf 3482023) (lf 102261024538682)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158239834188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7969849211738563002400) (lf 130303739076749) (lf 130303739076749)) (lf 9003074085041039229092) (lf 3441023)) (node (node (lf 42334217805837) (lf 1022421578950361108) (lf 42334217805837) (lf 42334217805837)) (lf 4228325399) (lf 202317522370640) (lf 8926462036)) (node (node (lf 83573018345606) (lf 6789095450437302304780) (lf 83573018345606) (lf 83573018345606)) (lf 46734412161093) (lf 3227913) (lf 8456503324)) (node (node (lf 55528894308389) (lf 990893083023835156) (lf 55528894308389) (lf 55528894308389)) (lf 6510223433) (lf 3260743) (lf 7527109350565335220276))) (node (node (node (lf 565253) (lf 125351037239380) (lf 565253) (lf 565253)) (node (lf 8781505959783715651750) (lf 7674692302657953431590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128108541542600) (lf 8926461980)) (node (node (lf 1433743) (lf 1022435873407041568) (lf 1433743) (lf 1433743)) (lf 94905178124558541550665770) (lf 2007219) (lf 9060728928)) (node (node (lf 12416393365) (lf 7010510422517748121612) (lf 12416393365) (lf 12416393365)) (lf 15503777987) (lf 3326229) (lf 918828888426643500)) (node (node (lf 6912598055) (lf 6936804516513626652694) (lf 6912598055) (lf 6912598055)) (lf 12544308436063486623812) (lf 3342681) (lf 98964502904884))) (node (node (node (lf 598057) (lf 125351037239386) (lf 598057) (lf 598057)) (node (lf 483379) (lf 1044942878306500668) (lf 483379) (lf 483379)) (lf 1941707) (lf 95666437783598)) (node (node (lf 11879456909) (lf 124809335144496) (lf 11879456909) (lf 11879456909)) (lf 103916399665325) (lf 8523817079) (lf 95665967710236)) (node (node (lf 18143888187405) (lf 6493974567954688507918) (lf 18143888187405) (lf 18143888187405)) (lf 14564335817) (lf 3440941) (lf 1026915279752134700)) (node (node (lf 15637749927) (lf 7010510430214329516058) (lf 15637749927) (lf 15637749927)) (lf 103972048106303450790821912) (lf 3506533) (lf 918836584202731578))) (node (node (node (lf 7379454317793767374980) (lf 1022405085738827788) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 93091568007182266614972436) (lf 15906676941) (lf 102263641784378)) (node (node (lf 14161240211) (lf 127558584139844) (lf 14161240211) (lf 14161240211)) (lf 1564861) (lf 1040507) (lf 5772050460)) (node (node (lf 855771900466610318) (lf 6936696429023057936404) (lf 855771900466610318) (lf 855771900466610318)) (lf 121510062301381) (lf 3473723) (lf 918829987132964910)) (node (node (lf 11745452171) (lf 7969876230037792391194) (lf 11745452171) (lf 11745452171)) (lf 827491) (lf 3473779) (lf 1026922976333479994)))) (node (node (node (node (lf 1204359) (lf 1026932873280389196) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 6936768495413189017636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 108203214782563297027211302) (lf 98964972404764)) (node (node (lf 774698310208405636) (lf 127558583746580) (lf 774698310208405636) (lf 774698310208405636)) (lf 11437512784544167936022) (lf 958563) (lf 9060728916)) (node (node (lf 5972893719) (lf 7969687071156861091852) (lf 5972893719) (lf 5972893719)) (lf 97926681115941660810297348) (lf 3195149) (lf 6862972516317008347180)) (node (node (lf 125906229436579) (lf 7969840197942238478356) (lf 125906229436579) (lf 125906229436579)) (lf 14027432081) (lf 3490125) (lf 837768494790950964))) (node (node (node (lf 1613957) (lf 125352782102612) (lf 1613957) (lf 1613957)) (node (lf 8781505959233624260750) (lf 7231970450385677025328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 128108407095464) (lf 783720902088310828)) (node (node (lf 3288473615) (lf 1022421580024102948) (lf 3288473615) (lf 3288473615)) (lf 855787295844221082) (lf 1728691) (lf 125353386295396)) (node (node (lf 14564139161) (lf 7010591487311040937996) (lf 14564139161) (lf 14564139161)) (lf 5436416071) (lf 3277079) (lf 1026915279752036396)) (node (node (lf 1035923583082487942) (lf 7674692293861860409366) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12544308436063486509076) (lf 3473755) (lf 98964502921268))) (node (node (node (lf 1384583) (lf 125352782102618) (lf 1384583) (lf 1384583)) (lf 12550824099) (lf 1958059) (lf 95666438078510)) (node (node (lf 1204243) (lf 1022421581366280248) (lf 1204243) (lf 1204243)) (lf 1548469) (lf 8523800679) (lf 98962086723612)) (node (node (lf 10477894764999764770828) (lf 7674692289463813898254) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 6107521091) (lf 3260721) (lf 1026915281496997932)) (node (node (lf 15637815465) (lf 6936804518712649908250) (lf 15637815465) (lf 15637815465)) (lf 14564262040) (lf 3391851) (lf 102260353433658))) (node (node (node (lf 1812062219) (lf 1022420478901846028) (lf 1812062219) (lf 1812062219)) (lf 101716973625493) (lf 15906480301) (lf 102263507845178)) (node (node (lf 46732801187861) (lf 120960775381080) (lf 46732801187861) (lf 46732801187861)) (lf 1548473) (lf 1941725) (lf 8053751836)) (node (node (lf 1297054836503805968) (lf 7969714097152671875092) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 130306960629901) (lf 3244349) (lf 95665565368366)) (node (node (lf 1417261) (lf 6789149504627947126816) (lf 1417261) (lf 1417261)) (lf 1859779) (lf 3375481) (lf 102262635233338)))) (node (node (node (node (lf 1597579) (lf 125351037157460) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 7674692301558441803812) (lf 34637770711055) (lf 34637770711055)) (lf 135805324288167) (lf 102263641554972)) (node (node (lf 918828891648401540) (lf 127558583762966) (lf 918828891648401540) (lf 918828891648401540)) (lf 8120639513) (lf 974931) (lf 125353251864666)) (node (node (lf 3825475609) (lf 6936696424625011425292) (lf 3825475609) (lf 3825475609)) (lf 8412634141899923931268) (lf 3162383) (lf 810742496698466348)) (node (node (lf 125906229502117) (lf 990906277163565076) (lf 125906229502117) (lf 125906229502117)) (lf 6107603027) (lf 3391829) (lf 918833286070501428))) (node (node (node (lf 581639) (lf 125351037190230) (lf 581639) (lf 581639)) (node (lf 3288719377) (lf 990895283926171696) (lf 3288719377) (lf 3288719377)) (lf 909387) (lf 94563637493767)) (node (node (lf 5435957261) (lf 1022418281623388198) (lf 5435957261) (lf 5435957261)) (lf 1548349) (lf 8121131061) (lf 9060728952)) (node (node (lf 12550627467) (lf 7969840193544191967244) (lf 12550627467) (lf 12550627467)) (lf 5973352521) (lf 3178785) (lf 94564040491052)) (node (node (lf 3288670247) (lf 6789122479731647971354) (lf 3288670247) (lf 3288670247)) (lf 12618104419557713788950) (lf 3375457) (lf 98964502954036))) (node (node (node (lf 1384581) (lf 126451891093600) (lf 1384581) (lf 1384581)) (lf 31339638579237) (lf 1071986468854513834) (lf 98964972666932)) (node (node (lf 10134659219) (lf 1022435875017654328) (lf 10134659219) (lf 10134659219)) (lf 4228341807) (lf 974935) (lf 98964099989532)) (node (node (lf 10805764239) (lf 6936669407425293664276) (lf 10805764239) (lf 10805764239)) (lf 1663171) (lf 3473717) (lf 810743596210094126)) (node (node (lf 3959791659) (lf 7010609509406131847194) (lf 3959791659) (lf 3959791659)) (lf 1558312547387064346) (lf 3375473) (lf 1035930175722389562))) (node (node (node (lf 13624254603) (lf 1022431474152505358) (lf 13624254603) (lf 13624254603)) (lf 6936804533563976614036) (lf 909359) (lf 5772050439)) (node (node (lf 810731505810817156) (lf 5903624713299868942348) (lf 810731505810817156) (lf 810731505810817156)) (lf 1515681) (lf 14093884496544902529086) (lf 8053768220)) (node (node (lf 1319065) (lf 6936714443421567451156) (lf 1319065) (lf 1319065)) (lf 1958097) (lf 3547567) (lf 95665565384750)) (node (node (lf 33538393350157) (lf 6936804522011184791584) (lf 33538393350157) (lf 33538393350157)) (lf 13134604257418382426180) (lf 3473785) (lf 102263038083130))))))
set_option maxRecDepth 524288 in
private def p17149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e22183dc85cf0b9c56b4af187860eba577c251056d2bb60f982b895af07b456b452b8aee14ac07c4ab3956605da575c50f0a452ba622e8214836f07340db4ae780c60e62572c25105052b8e0cf847108212b8626c83c1153e297c1f54adf83ce0ad256ec25109712b6e0f38ad695b301f404b4ad785922a2a56ac2e714e52b4e21883dd087e13f2568c5b907bd2b3e0e781b0959316cc1ee4ab9862a15f40284a978b1e17da543c5b90a29273623689cc94ef08cc11a81eb036929ce0f682b494d7067c14049cd898e10324e0c3550bb524461d785a50b9d18562d085b48c1712f41e384e48c130f14272460783c20aca302c1d708690ef62d583bc8bfb0c2419845fb878613922fac35514e5154e11d85528be700d454345f1806229da2f7c2e114d517a60a889108bcf13cc4e645e580762b222eec4ef1381176e2788ab8844311fc11045d185be2a5a280c4ef0a0103fe09780fe87ff0fbc1ff40f9805603e20cac02d0329064e0168192862b00bc18a4317805e0c5a048c0290121024e0148092821700ec08540fd805603f2053c039014d029601c80a4863300bc18c40fb805603ea2e4c4f30c110ca601f8328865700fc1954327807e0c9a196c03f06591536303854c8a77181c29d45938c0e164a2cfc6070b3d171630385c88a1b182c286458f8c1617422c3c5dd0b0d15262ee85488a37177428d45578bba155a2c2c5dd0b1d15fe2fa85848a6b17d429a452b8bea14aa2b1c57f0ac515862bf85608b4b17142d245978b8a165a29ec5c50a7917662f385d88b97179c2f245bd8bfa17ea2aec5fd0ab916862fe85a08b1317f42e5457d8afa16222d7c57d0b5d166e2be859a8b2315f42c8457b8b7a15ea2a5c5bd0a95003e302800e8b0718142c145758c0a15d2254c5f3095114562f884a88a2717bc254450d8bd212a2224c5db0891014628a80508a17144c02845058a1a0142201c50b00a1003e282800e86d30c4c23384c106d2022c10b818b080515ce2b9857f0c2a2a7220ac3f108290abe27982ae856713cc15942b189e60ac21f0c4f107c10f7627883dc87bf13c41ef43e389e20f8a200c3ef0801100e1f78402952707245494aa787e62a9a552c1e715492a160e48a8494f7073c53d41b1808a06c20dac045036906e602281b88663011c19841b7808a06da0d1c03503450276018809c813300c404c430b87ee0c2a082c03302090406019810088570fd42154a6d806629b2087c043021d026e018809a813f00c404f41038066040a083c033020d103e1f9840e88530fd4214442787ea109a212c3f50849068601a81a0834b00d40d241a7806a069a18fc037063d0c7601b831c864700dc1914321806e0c82208c3f3082106ce02281b28107020c22f4a57945228cc14989ac840711a40c882029233050c0a7891893ef10c42e3448387e2120c26e81af082915462f38550939b078452b4985939a26140a189f693830e841ef491f9222247c0a489c09223050c0a789108b9b09ac2afc5cd0bce157a2a7c5cb0bfa153a538ca7109512b360de88c8958b179c2e640a38072028a287c5f50a1e0142301c051158a064a298c6030a6117ae30385eb095114a630285289597150c0be4ac981b2042a2f6c5fd0bda12a22adc6070ab5147e301851e8d43174c2b745178c0a145a34fc6a10d3e01ba563c59d07652b162a3850c9587010411b4ac184b2095c1ae4abf8ae615fc2dd4abd89e60b8428045ab8bfa16aa539c4f3027629ca55dc57f0ae5174e2f385d2953313cc1708a9895730e841ee4ab78916117a55ac34d00dd2ace2a285118a2201422b2c5f50ac92ac60ea8434955f10842194aad88fa13f22ecc5d90891170e0f682e7057116c630585b08a0713bc281450189b61402284c5090b852a460288a9105452aae23e83d589b613f21e9c3d300d60f5227fc48509de136c17284fe86bf0d841af8026882f0fc420b4aa986b229fa553c1cf0392103a0d9c3f507f206ca2dcc5090b7116ce30385b286bb0d741ad80268a0f141c2d94aa585a611d41094aa387ee0fe401345958bce1652550c4310bbd154e23282210922154c30585de94ff11dc53f4a9f88fa2a7627784fe8443077411d82209537115c16682b48baf175c2244a99849e0aba54bc1e1049e0aca54ac45308962a5227ec4ef09f92a56263840e8aab179c2aa4a93808a06c42448a749523159c288c5dd0a210a2601a81c9030a069213fc27f095e0a22547c5290c0a1502546c0e501c612e2545c25105692a26019812f00dd29ee210834714f52a1e0c281a30342132c1414a85830a068a541c28304fe132c0ea84329503072c0e4821294ff079c22f4a7d890e0d6422f4a7b808a06d4012833094f3011c1a3806e81ff038413b80fe94ef025c04c84770425025e01880968a8f18142a34a75839201140c281b48003002c001800100a20c9c285858b8c06162a539c2b1094e0f8a538c5ed0bfa15b2537c2e914cd29b606f81048ad3182c2b44a6b89de093c26d82b314b613fa534ca5f07d1141e283860c94cf079c16582b88ad713bc2b585710a0e142430685b909fa10fc1f04a6588ea0b6410a4a6384a20a1a206c3f308192986162819101ee25fa52fc4310b7d297618d802694b7183452cc6070ad5295e12682ae8baf181c2eb4609849e0ac2218c60b0c1110be217806d0861) (ReplayFast.packedGroup 6 0x15e4473457b806a00c410b4241978a222c1988475095a0b6422d84b507e60fe402c806100d601b412085770af614ac10b81a5166a0a0a2bcc2c70af2146c43d80bb012114ae0fb820b00f62e6455180d711ce18744708119033214ac163457b91ce054430e8b350af518765cc88968aef116c25a83f307f212b410a821317322f22120cbc511160b6412085578aae239a2b2c01b0201155e0a388a6848301b45e283310482238414bc2d9178a222c19881f7096a116c15d83f307f2239c4538297034a22f413186d105e60aac476429791ce12d41f983f9095a096c14082c7162a15e443d851b017601d40484241896a116c16c82bb066601b45e2888b066211d425684fb07e60fd41fc81f704262f1c0d2825b11c2047c47388ef11a2229c01781c701820b1c2bb85790aca143c2ab82a300761874316824109a2093c1558296979b04c41ed4bcb82020a0a5e4c28303492f1e22d83f307ee2ed410a488b910a0c0417a84b508b60b6423a821307ea0fcc2178331095a222c141828907ea0fcc21788bf91c20fd41f9842f11da22d614688c8911711d422d82d904260cc41fa83f9020e04940da889f111622fc14a88d691170a4c4644125824a037c080488587ea0fcc21788b08333066444582631109066613282671169041e0348199020d0cc61988bc587ea0fcc2174bc386e60262301c1830c050cc617f8330978302ec0618878966f14a459b433188ea0b6422d833105fa084a5dac37506450cc623a84ad05b213ec1988bb506e60f92448c02b005e22425dac45b05fa0852198c2fd06612ece2bd8877029e222a2bdc15117690cc646d827704b6074c19882d907ea0fe40fb81b511622edc47a88c9112e00f408c802b018623cc5d983370af6142a1a2c01500a60262198c47505b2116c198834505fa084c5dfc27711b52ef609d884e86630fd41fb834306610d1623a82d908b60fd41fc8345150206d21a2c2fd06892ed60a9886a96ef2ddc248434588ea0b6422d81f70426236c12d834517722ed25ddc8f507ce23e25dcc8f5067e23e25dac619176e22c45da88f4976f23440df88c8976b030c44b802b0232143c2bb8bb39766239a30cc03d11910d161a28618976705441634895912a0f9c4494b95826e2e525d8c5d90ade0ac22b1c4610ac52ebe37b882b02761f825d6c12d020d2e6e070810491b70fcc1fc8b9a8ad315a42ac48d991b623641b288749757006c04c4ba98226042a5d3c44707c52e9609d8ba387420f7a5d0c3f307ee0c8230cc3f507ee0cc230bc6170c3201ba5cfc36f06920c7a5ccc03317312e7609781069737074c0d24b9981c201ec5514aaf898e13ea2d6c47d099e2a722c2c347155d0f3e19c8305075a0cac1e785850b5911c6238840c972f04ac5cac34507ad2abe0e78aae97270c241904b91839a06d2567c1850341109e067809684af069414481d5084d07c612b81f1056910962158acf08492e3e20881d508192e36237831b08212e2e23b8216971312ec1ff4b87878e297e2678a5f07d510c621885f6970b17dc2744aef85d22bba5b8c5cb091d2b2e26c84fc8d97143c56546c98d9a1b3c267847d09fa183c2de84cf0d962dc436484e4970701ec15c4a7d87ea29f25c0c60f0b7a13925bfcb6508011b261e386c896fb156c2fc4b7b953a110415743a98aba16f42f6826d075213a25bcc4e716ef16f42f145138a262b1420045cf958a16da2cbc5970b9d0986130850c96eb092c2864b7388c60e342474b718d9212f4366456388fa133c2b18a9c96df12c41404b6d96c618425b5c25114c60a04097810096d3067c23882128b8b17142f04b27964e183a5b3c40109ce2d962e285f896c7172c2484431886213f252fca5f09f92a8655084fc8bab0b843b245639542123a14bc483035e17542b1829696c32a345ac4b5f94fa0cc25aec0eb01d212e25a3c35909162d1a292c3270b22149206cc3ad01b203f21bbc37706da117a5adc25703e20aea297c335060a03ec297831496b304b40804b578b320e4a5aac029017e100a5a9c41d06612d4605d8029007603642828529169d2ad609980c915692d3e0a780fa831f063c18b4b4d8b2214e25a5c3ad060a0c525a4cb49078e0f143994b498e760f043a14b4788ee2bea297c57d0a5d2d1609a83d88bcb14c42f242a5854a0c0a5a1c4751683132427d4b0183b22c0259fc5d30a25102e2058320967b03b425c427d83aa0084546827d167710240d24b39839206c259bc0f9000e024259ac0e102012cce27c8a04966301ec04c4b2f80e6028c04985170a412cb62038320965712742528b29953a296c1574b0781a202621afc35f160d14d60e981a281bb044c58f80dd0a4614d40854ab5806e2ad2593c5bd09cd2c9626084c309761eb2591c4f109de2162590c50d0bed27f605b80b513f92c7e03b80a2929f030c05c894e963b0e841ce882c96372c6c3e684c510752c6e25e84bf0f5d17f61a085fc963316f43074b178306064a58ac20b03452c4e44b82691179140e2818b1194be0fb2587c131020d2c3612c82ba96170f0407b839d07652c26066809e960f121c22f4b058616009a581c18b061a1042580c353086d2bfe0c884c308012b7e12585ec85970b2c56f4afd83c608ca57dc1e308bd2be61cf83de95ef067c1434a6b899629aa57ac21706ea1042579c4cb0819)) (q (ReplayFast.packedGroup 6 0x4c06b833b14760d1c20289fb07a20cec51d804b0222032c0688953126601cc187852101450c3e0a7804b0a2e14a4049830f169d101609a80d3179d036618b8a3901b206962f981a487a329e41e7c137034b042453d8a5681b30c5c51c827d146e0d1c4c48021147a0eb40d283fb081206841e78a3301b210141fd83ad068e044401d802b009e006c01188cb07a20c642c185050afa08245af80988afb24cc05f80b317a90f4600d8363013224cc1b28acd147503661d68111007600ac02780d7002e02c40288511048a16bc2be852d0632036444589fb029e24cc0688a3b07ce0a6c1e843cf87f6044401d802b009e0f3c028857d06320d8c2c080630551222e03188b301a624cc1b28a3a8b030444027801b002629e404c813312662d444fd4409834a10241fd8989062e28e413e8a37075a044401d802b009e006c009825b04aa067c06c82830a5a161c288831901620d8c53c809b026624cc05d89fa834b0c5c51c827d146e0d1c4c4811100760424015804f0042069412d825501b214b428883cf1506108452b43cf802602c453c8133065327ec06180b517a90c5e4c48023079e0ca451e83170359106e05f8a3a862f0ee40888021060a0eb42a080d904b606941fd8317083616022a0c3b90a4e106e2c5832686530f3c4c4835304fa28dc19484138212005c0098021016201bc09b81351466295c4fd828f036202d45e94329860a0d4c088803b0056013c01084030b160f6c084813714ae06d42098328879f0cd413e8a368657030c05a8a3b0702254a150c373147d09f6011840a835b102c51b4129822200ec027801b06a20d3451d8a3716aa222c499404f809e28cc52081c5142e070451481bb0042232c094832b04f904a60278a33038228a40dd8021036a008c0278a33038a285c520840b146e26240e08a29025226b40268413084228e41e98a3d035a0ee415083ce84f304d4459427789920a0a0d5c41b0869013e09489ad004606ac51c804f04b609545208277131209e4143840b146e06b42f98a3c84f309dc4c48a41009e096c0d58a39025226b401184cb17d628dc0d68b01147909de520804f04aa06ec01088cb01ca09e413b84b9065b28a4195c41f036906b61dc804d01b2149c2c58bf082fb05f459b8540831f0dd451f404f9482228c0d58a39025226b402781bb0042008c59d8a3d0772063c1fd832d036a28a40de8a17081628dc1828be713120eb418b85810b1606b41954be7825e0aa2196c129135a28e40dd8b3b147a0ee4027804d01ae104c19685910a72042a546c2f11469063e09489ad0376008401188cb034a285c0de8a29036a104c20f8a8d1312063c5f64b3b826e0aa20c7c305009e0ee4195858d0a52160c0c748a3835628e409489ad009e06ec0108a41055201ac09b812f147a26241dc8b3b142e06f451481b5082610dc1fd8407146e0c141d6832b11460c5a5cac421036906ae5f38b95035628f229fc3e706f628ea0d5c04d009206ec010838506f6254c51d83e702f614fc28f80a5043606ac5f9c1b114512fc60278305064d063e027804d01b20eb40c74bef82922f6a5f6ca3717d70d341904471834211c40d24be9829224cc0668be586ea02622f9c13702ef0d4c1eb4129837617cc519812902ed17ce52081bb0042070451481b5038a285c0d8829901be03a42f9841b02d605a457e4181828627ea0bbc2a90252290412d80df1312039c4e881bb01ae005c0098be502ee01bc0c089fa97a72f4c4a94be785fe27ea0bbc04d0092050c07c852902ed2f96027804d01ae006c033834706a20d4c1a68a39147628f451b83ad01fa14b42c38b4b06c60d945f1c09912652f861d68bdf863a28da5eec30906820c725edc07501252f6617f8a3297af0cdc1934bd594760df44a94bd3845228d25e8c079018e026213bc1c1037a28cc13b8a1690ef038443b4bcf8026005c0374bc9802200540374b378a2e2cda5abc03b15652d0e1ba831c959f00fc1828ab8959b0d441cc427384e6069203fc07d00fe117a205c34d08152a3e0e48ace848b00ac1224a818056047419f824491fb031c04b48b38062033403748a38b061632448c2db1685222e19980670b022d2c1b1809882170ee408540db81b6099c07c4877826204020c1c1bd03060652436c179151e03ea30ec02f067a14422f4c3490bcb0dbc18e45778bd223f40a38902848309040a9814710d915d61dc889e8a57020455140dd816a03720ccc199116623541348886866302d443f42c791de0cec47a4297959a22f2122c5110a5a03ea038c47505b2116c0fb833111162f14038824504260a5c470811f11ce2344060852b113e15dc163857502ef15040bb457784b6099453688968a570fd41498a7511910a5e16c8556848b0b640388bc51116155c1988071178a238412282968483228c0a2887680e30b6422d847500e2090410b81d10429090623a845b05b201c454081bb00d2019402b83f707e612b427d824106422f144458b3117320d8c1b9889107b623d44648bb91776030c01e88970232143c5ab407185b2116c25a8071002a005c0a08167056901c623a82d9066215dc5e2888b08b615ec038852b11ce054430e45798bca100a038c47505b20cc41f984ad178a222c22d857b096a0fe40fb8217034a096c14180e1154601c42bc8bc791ce18b60a9887a8af3) (ReplayFast.packedGroup 6 0x32451c4193828a00a406180d382262d5a064c8cb0676032451b40a38012039407180170046232c09680d31476064c5e788b31266028c19d8337148228dc51c80c9965a2d4c25c40a381c2274406f89ad0192254c03a8029016200ec02780a30a46143c08b8bcd1479064e0c98a3d06a629020c9c19314720d1c52041938012034c51d8193146e0d345204193860a037c4d683b9022e035c0858b4d17ad034e004812d002e004c069806f06a22902004c0091481063e1b18bda830300fc36541638a3a166c1c9413782c627ea09ac3ad146e28fc1a08bdd021a0dbc20d893282670dbc51f412b86e20262094cbe5147d049e1bd8385147602e44a9411192a600e407dcaeb163d03e618e836306e22cbc49940d9829e24cc51f80a581a22f0a046c295151900264c480170012023408c811d13f6060451e408d811a036450b898901f628f41a983d706a6035c010812b026e26b4519826701f2149c28f828f146a295c20981b1043608a4052895281f700240d6808d1312013c06b8013004603d407d852d0b0e04440948363031e28dc19e861d16960c6451c83fb14f2161419481270266295a094c989011a06b4004802301ea2eac088c04f01ae02c40688a81147503d61d68a37147e0d345a14009931202340d6893301ea00240888a3d023a065406b80fb0a5a013c0c98135179e28f408e80bb017e02cc4fd8a3b0252254a0cac04f01ae0ccc1a8841b0489064e06b811d01f614b40d6804f016204d630e8a37080e10da088c02306a62cb451b8193135a0f5c088804f026a0f3c4fd8a39066a2d420c9c353035a013c06b8017002604ac03780b10326091419a8b971471064e08d840880132624290893301ea02344c480d7002e004c07d8009016202ec05f80b313f628ec4a98351080a01bc51e8129824e04a44d685270a62035c0854009926603d404680d7131206b406c8a17009e008c122833300120d8c0c9833d17bd064e4c480d9142e023449980f500120d8c0d680d7009e09141998023147a2f7c199802311960cd451c8b5316ba06944d6417b86c60ccc1fd8311063e28da004c1ad01ae013c122833301f614b42a4851b002e004c01188cb01260024005807500e627444a980e701de03b44d684b902f628f45a98a39066e28ec065806f026e28cc133819507f610da0bdc0d7009e03ec5408219147604a61be8a3881eb06b404680d9142e2624015804f01ae005c01180f5147a04741d68a37147e0d3418e836306de28ec05f833f0a221414287852d0a2e166407c809304ce01cc5198953156a27ec1f3839281eb023406c8a17131228fc1a980f5061e26b207ac11106a600ac06b8b4513f602ec07a80f904ce28cc09b83da81eb00ec1a9804f004614b428883d7079e28e419a8337146e179451d408d81b2285c4c4808d01ea03dc0bd8193126605244e88a3f01ce03bc07689ad025209e45a28a3c84f304a401d802b009e008401188cb075a2f8451b836f064228ec1fd8407017e0cfc25c85050a8e060c19641938036005c0668099030228f41d6818f146d06061a9827882f7008c4fd8143029e27444998a3f01ce26b4094810d07a628f2086c3ad17c20dd451b408d931200ac02780d7003604340c089ad022202344fd8143029e27444998a3f032628f413e8a39062e05ec19f833d147628dc1b78b0682f7044401d802b009e14442a2853f02f50c5e05880c316620dcc51d427d80760ce41dc810b0a6e14e428885af02ea0f320c9c9fb022200ac027801b00462d0c51b8193147209f404c806307b509f619a836306e62b3c0618a3a83270f3c1ed408d931204340c089ad01b2285c0468bcf07a2034c51d80b1022200ec015804f01ae0cfc288852d01fa099c5ec408d931203640868181135a09f44998a3f022200ec50b802b009e035c0108135026628f4519827f04ce03f42968549011a064c58b800d145208645ca8a3884330ce42a0408d809e023404785110c3a0cfc51b8a3b06de1e841e487a284230844228821884fb044450b804f01ae006c00b80211166033404b81330be207dc51981e304ce03f42968549162e2fca0c0c01701ce27440a1814913f624cc09388b2821b019c199834706a20d4c1a68a39147628f451b811d025226b4073810d03022742094c353147a0d3451b834714720c141a88a3b06660ee4094858b17ad0436015804f0036039c4e881491266057c04c895306c615f206cc9890056013c00d801701b226b407389d1062e04344fd81270a4214bc13e8149126628fc45980cd02be02641b98be9068e254c1b18a3b146e28e42bec0b9159d14be0938023081628dc1d68177147909f64c480d9135a14840d6810d13f6049c18b804f01ae006c00b801304fa091451b80b100de29e41a88a39147614bc05f836317c5148608e811b147a10262f98a32835b00842be410d804606b406c89ad002e004c204852114760d44086806e8afb00fc01e8a39172a28a2290c0d9135a039c4e889890a4228f409581768a43030c0a1811901ae1482204c98901b226b407389d10286046418b80d700ce018c058840914760f5c51e8521875a0f9c43644098162018c03380e713a2050c08c804f01ae032c4a98039048a0eb41e8c3db14790c5e06c89ad066609f451b833d147a0c3e09583d881b3262418b8a3904fa28dc06c833d147a))) (q (q (ReplayFast.packedGroup 6 0x246a196c933028a2742195c4d3078613a2194c58f0bbd0c7e10a8bd101350c7610a8bd115f90c661a3831481cb131c23683110c0a039454a40818102026a18bc435081d0c565c78435081905de547817715290c4615e806d069a0684207430f89a211ec20a8a9709cd0c16278839f0bd5065e0cb8a5c857b10445c781a0854307b417682bc84fb0d5422485d9157616dc2fa427995960e84564860c84e701ec04e424584a209140708a630a6a0a0a122c25116d6068c03481d3179508d62558b6e845b07b4545422b964e16b2114c4f31761088e23e846116da16b210fc1dd040508662618194841313bc24281e105c617642b785b70566129c1f141d996f212420eac469098606545b28afe835b023c162892a80fb027403e8b8283570b940ca81a5963216b20cac29b09aa139a0c7c3f506bd06162378af4830712bc165410989b6042207dc4cb01f505ee21e8b2a82f311fc2a940fd849e03f20bbc1cf0355059608c8b4e80970b44025416383a609ca0b0c461171104de0e88b14817302e44fe4135818a253a099c4f30ba103fe01980fe825b01e447e412b825a2cd2094c3411725049e1a58ba08223132c571410d830a2a4a085c035150904261708573153103f60ef82e1055d02ce12a80b281f7067c5718375171503d609d83e081df2afc15840eb87c2141c54e40e9827617ba072c1d103410346068809e81c7068457981a281bf07bc115808281b7122c1c440d98246143a002c02f0afe143c002831481af033c00740d58896115c1094085810e021422f40c981aa075c12340b384a6009a053c1851671026e11a84570459023623f822280ef11b4557404f895e13ea025ca8b0992114427d400f80f6025a006c1e10bdd0026004806d00d20f44006808d135a037c4c480e713a2002403680230096003c0948be1078228ec1b18a3f021a24cc05f816317dd012e19c804b1471003e06c808d135a037c4c4804f01ae003c51c803f00ee0914195813680ef02344d680df1312039c4e88143026d003e06c808d135a037c4c4802b01ce274402781270222049c00480d9011a26b406f8989009e035c0078245007a038a007c08d135a037c4c480e713a2050c0af89fa801b036404689ad01be26240158009009e035c0068a39009629040e781d503b228a450b8a33007a099c00780fd0a5a049c288400f801229040e78a29007a003451c800f147a012c06c808d135a037c4c4802b01ce2744036804f004604d407a8be10a0a24cc1b1851717dd012e5208023011a26b407580e9019228ec02580d901be262407389d10012019402780d70036073c0ea81d91452285c5198267001e28f409480fd0a5a146c2a48b17030607dc0bd8bef067a24cc51b83710135003e0468b9713590036004806900da003419c83d0801b0024071800d12a602340b489ac801b02344d680e713a201dc05980b513f6058451a821f001e029c0068524816702344d680e713a200fc06c80df131200ac02780fa801f00fc06c808d135a037c4c4802b01ce27440048065009e006c0078327060a290451b81d503b2285c51980b30a22142c296854b01b603940a4893281670024032801b017202cc077400f811a26b407389d100ee00fc06c80df131200ac0048065009e035c00d858d0b16003c2018305017202cc51b80ef947604ac49940d9811a26b406f8989001201a4036811d07a10236004806900da023408b83d0811b00240368069011a0f42051c0ef1679023600480a3039a0234514407380e6042a051ca330146274414781671469028e05183b9147200241bd8a3b067e0e144a98127007604240278b1f0a46143c0168a1703a6072452b40a381b2028c4fd8165051e28d2094c00900da008c1d68be1026628da085c0b30125036651980d9001103e6104845e81c7038c51440e584ce2c5c0fb809681c7073c52040d983b22902051c03b009e008c08980a313a203bc07680e1131200ac06c8a3b018603242bc40d981462744070898901ae2ea4089801b01b214dc015803b001201a4036804f00460e044a980b501f2144451b833d07a1028e06e895301460e0451d40a38076044c06b8ba90a6e028c2998517001201b40278023018628fc0658a37168624cc0c7831c819700bc19d851081470024032804f0036008c0a18145131224cc51f80e301ca04a404c8a3706e600bc51d80c301921442004c009014628f4098810b07ad028e05189fb0196254c05a81771476002406f89ad022603844e8803b009e008c51f85e9146e00bc19e80fa8217028c4fd80cb12a602d40bb8a3b0012037c4d681130076013c06b8343069e0d2451c8a3d146e042c30e8536819705dc51d80cb02f224cc1508bd082f300240bb8a3b035a28f40ca8a3701be26b405189fb022603844e8803b009e035c05d8145034a05e430e8537021614fc51c41ad802e004c098834f00dd06960ca8a37005e002406f89ad014627ec089803b009e150c2a2850f0c3a0ccc51e8131179d06560bb8a3b004617a451f41779482008c00480e301ca032405189fb0186037c4d681130076013c06b81a5080614c40ca8a39021628f40988176834b008c017802d146e102c50b4195868e013c00480e113a2037c4d680a313f6008c07180e50192064c49980c3002e008428f8b9514ae2a2458f80c712a5032619983371482) (ReplayFast.packedGroup 6 0x58c3c5830f031e21820b1c2cb04b212dc0f382cd03e2066c0b1412b810203fc3e2824b0536112416684bd0ea61c3c2d780f7058a223413688890ab214941cf885281ff020422482cd03e2135425e84c905ce2b6c128878b0ea60adc232823b08fe091412f819d01fe2b9414c81d881ff038409580ff02020c0c144c063048d097e128828701c22daa040c5cf08920b3404084750596299c0c1824909f6097c1f2847509f604e40f381850316163426a84bd0c1e18342ae80e50f721c0c14d80f704dd066e23a84fb0af601c418e8243030a29940cd809506ee0dd41b6847109120c5402c83471609097e22482cb0492299c09c84d50b1a05de25e860d074e039442741638596299c16681f104862a9414481630136056c18140818892173c16681f104be131c236807701020ae415b845703e612c412c83e508220094285408188920b342e7825f00ee0f94224813f010103962d9839f07c6110c182408188920b342d7825f010211b4263841103e20094188817701ca1d1a0bbc4bd073e05da188c4d509c6194c09e802682ef04e4277860f0c1a16cc1f18443070a04f4330802681cb1ee43818783058a03dc172899281030b340f8807703da170c56a825907ca11b426382bd06220fcc1b5845f091203940bb80810b1d097e22482cd0b5e0cdc12f87610e3207543c3425f89aa0b94271825f0e161f042f4874e866f112416685c315aa04e412484b50c0a16ac1a6874f066e1cba1a6c4bd0d420d3419b85b50e161f042ae80f705360b1413646a18f420754409460583da11cc1ac8ab68bd303dc16289928b9f112416682e715b6094415b85e9073e04e426a8605090a138c283860d0b660f8c21c85cf0e81181612882b7027211f4283877c8bd313543c18747090a138c23285cf84762db22d5c84f0f7207543a3450b8b1e142c013458f88de104418b802500ae009a290c043008205ba271c2e50a6511262c7884707860f4c302839f0bd216ac12784d509e6112429088e511d61c3c16f84e30586173a290c4bd0a41173e3c587530486173a302c58f10a511261e1839d09aa12f416b82f70f8a0a6c46e84488bd316ac12784d50b1e13cc25e885d108e0fbc1ce8520863b11d418e458f8b560b842d6860d14b216cc307824f099e13cc1e985e90b1e20f42e686fc87530b040bdc29b05c2093c26784f30a5e05ec1d445fb854e04022fac2c301f90c76121831c821311f408445f18be21d3a2f9c70b0be30e9c2d645ef83be04222f4c39f073a20f22ccc0f70a1a16622f2c60f0b1916ae3fc83bf877e1f9c1ce858d0c1e16ac2de832a877f1fe42d6860f0b7a102c3f340a980ca02a453b432b89aa0f0c195828f077d177e09986a1090517462928b848b1f12f42c745cf83c62da22e6c13b174e0aca2e2cabd0a6a183c21e85ec8b5f2e6c0828259056d16662ac826c8b1f0e741e188eb0bd910560d784148b1b133c55645078bba141c56544e389e2211c3e284d309c5162e04281408a6b13c427e860f0a6a18321d6c2c303be11941d64523897a0e74291454f94b616b2101c46104762bfc2a782028b0f08ec46845858b7a12f4272455f834e2982138c19115fe157c1384569849a077c0c882b10ad209c22c1c191058a25fa2c0c4f911ed15e626985788aff0934267857d85c612140f08b288af312f41ce83c30a1a2b1a12fc46108fa184412f85cb0e421d842a9c23b0921097e23084cf097a097a2a5c23b0445097e308860f074e2b142de840104be139a2a4c5ed0a8f16d41ee43a787de133c27784bd0c22183c56285bd074e17b22a2c45d0465138e1cf80f7097a093409d82c109c60f8c223844314e20ac21dec3bd0c1d150e22b82148a8316841d9448186360c2a20bc481082d14560f082b089c7093425e85b50b7616e42d0855d15760ecc13682b109c6111428a431783420c4418b453f895a0fcc08582808a7300d401982868a6f02bc04d45358bda16cc56b453189de14c2299c485153914be2b6852e8a6305ec25485ed157614be3078b7a82f711140bd452d86b20de20d4c1a90829102604284088a4f0554485452589aa2dd2291c4d30a432c84205451f88ea01c457d451d878e12f4209851d158a127c2ff84e4882300dc01a84108a3b12f418989110825146e11c818b154913b625e85bd09d90ffe1ce83fe875b0eb415841498292249a288c0f70ccd0e9e27283a702c1143e0a183b28a170114023842a875313541d444cb86aa0d9a1d4c24b075111ee2658adc844306bc110441588f6134420a432986521242255c0f3076512862d2851488932c841954025804a0c6c15e440b897a102a195c4bd0655106e1ce8af088270c4c0b0440f80f60502205c4d30bf510260518140880f11940c88343080212842e644058b8a123a201c3d1063f15b41f184430bd90c760f1831f063a0434109421988c22ddc10c43ff87860eca1e8c4f30b6a16ec2f68abb088a0aca1d4c4bd07510f3e01a803104210f362658af6875b12942ec438589aa2b7a102c08f08d608121bec12f16690dc60a589be86d3079c12882cf05750c3e0d7830e832f132c0cb435f87e214321a6c39f06810d2e562859506d10d0e2308b6686830d541f1409980fe026219fc0cf013d0cde2608461073e0c4c1aa83ff0b9e0f8a0cbc46f081a065c207432d865a27ea19ac9bd029a)) (q (ReplayFast.packedGroup 6 0x22c44768621043a1db432c82ab052a229c44f80e7154601ec31686ce8ca721a40d7878c8c670fcc1fb8b9e8c4b0fd41fc8b908543182415046218d7606bc32d4609827a04fc551460782ce0aea302c805103204ac3ea41d783ae0f320e8c3f307f20742301c8bb10e20d9445c45f5839606ca2f8c44d08b6084c2f888d08be722dc46b8267111d17c625684b50502238445e88e704c607ec39141d183a2068a295c0e70a5515062a0807c8a231444319420383ba080a2ccc7150f9a03dc41d4541810220ca29fc08100f910ee26784bd0b0a163c5c2442596662842209c05500b20f6a1b4c4d108250ab6128853e84af13c41cf84c50b3104260a7893881d303dc2a0407d90a2218c23e807d0fee042412b80e90e19095e431807d0fee10ec22381df055a095c3a8410980fa1fdc08481e103be1e241c28750821301f408487f684af095c2dc807d0fee0f8c251820906d10f361fa83f308650426084886286132b14233425790c601f43fb82e110c608b6309850080fb08b41668aef04ae0ba43e1822d059a170c3c4885f035e2d6c0dc807d079a1d442128a2c84af0ba4184885b045a0b345ad807d079a1d4415b82b90962094422b82570f86064450e8425858a1c32184c22d059a170c1e686ab0d520ba415b825116b60adc15c84af09620964228845703e60af42128309004d157e0d18280845b2144431807d0a0218342d9813915f220c203ec86300fa0b943c4407d85ba0b340f883cd0ea21aac35481ed045a29cc2e187c3095e096409f870d004e0b142af881500fa023c1f289408abf1c343e183cd0ea2009441881050abe216a1e6c3cd10c60b941b443cd85a6079c17482b902720ad412485eb0f86218c26d8a9f0c1a20c442884c501c904160828b9b16190da61c28788859f0b3c1b48251079a0df453545eb85d22b6a2b9c4a7093e0b8c2b986068bd3161443183c110991796264803500660a122edc12b0ed106f601e81bc8aa711fc2a945cf89a618220c3c18703e9173617e827e834b133c0d283a88b8b0b9411145ab81fa1f6a0acc17502b116a62c285628b1f16c45694585878e020213cc35504f1158e267858d16320ea22aec2e10ed50c4e1cf831307691566171877e877f136c1df408d847602322a7c32f0849105e01f803d082d14fe16482b68a630fa4307452f899e2c9c2c645238b1a0e34534450b8a161fd228fc4d91559142e3f487df07821ff43fd84d90b0a1792275c5cb16e5138e12584c50bd506f60de860289af0f0c2fc86010b66167c2848af901fe050c1f5448983da2ada23dc4b50a7d0096237802488e30fcc23d441789ae105a233c46915fd1116032843688230b041618722865716d42dd85ed1576111415840fb85aa03ea182c13b15f104ae09580fd0891063e239840282570cac04083c707a623dc1f283d301020f1c47b84f911ca13d427b8443060a03f426a818f07d210442da85db0d4e1c2409582c30f7e03ec3a6418f8102110c1f7830501fa063c42b85b30bb50cae182824f09e6148a0c7c3c7097a13542fc85a901fa093c279830f0e26215c195818e860b020407e84d5049e1c041828844868312f42f5834088930e7c1ce8844888311b4208441388262d94305440385ae2d02095c4bd09aa0a6c0958b7d09d10c1609d839f07d216d41f1844306090ffe26a8415152e182a1f4c5bd0c150c1625e830506810f4607285f8868317e4305430f87de2c841d44307904e0f1440d42b3871a118c249422b88fa123a0bcc4bd060903f617082b30b5a183c30985bd0a1203f40bc86210c4a1bcc115829d878a1bba115c4d507d60fa41c8838f09d60a7c14e8ab282f30b8426a80eb849e03aa07ec2e10b5a183452c82b301fa1bc434286830d0e209c34485f50e6a05e4264889107ca0d8c11580fb105108ae17085ad0c222b1430784d5049e13cc1f784bb044608ac2b181610bda031414f829d071e0c1c55c417986821ea2075c13b0ad603aa07dc0fb033e0c3c0f48b8d05fa05e21dfc24f09e60efa0c7c13b031d0efe1cf85c4875312ec272434185c2135412784bf05820d02159c081078e12f417084d5170216b20c7c4f3097a0e7c0c740eb8566110422380ea874f12ec2338400832b12fc0ca4385815e0bac121848b15f90d361e283e8868f02bc11840fd857e03f416c82d7068e12fc1a64347857e0b5c16c80fd068e0d3618f871c868f0afc26a82e1049e0d0629785bd03290cde25183e282f704ec1a040fd89aa12f415f82e1049e14c41ce817b05b20b5c2d6860d14b203f438f431f83be0422095c4bd049e04aa188c93513fe05144eb419b87e22cfc2414179816629aa006c485001905de0d781788103020417484bd01020b7426a81770ff21c3c42984f3049e0e7c09d818f87a20c7c2e641838916147a0bbc08105d20efc0c784ef09aa020416e84bd05de0bcc17585ad0c1a29640cd83a90bea060c26484fb07ca05dc18787190e8e04ec099430f833e04441ba821082ef020416e85ad049e13541d38bbd02ed066e04082dd0b5a183412784d5097a1c0c182847d088609e437e418f849e020416e847508da17c42f9854f0be9060e12787b90ec20e7c09d84030265058e161820482570a6c07b82c104d903fe25e83fe8103112425e82cd03e2020435686af01fe1f1414d812b08ea079c165818304b2) (ReplayFast.packedGroup 6 0xcc018803500be018405a863705b2084411c8657086e00dc26781d9009b098c02640b5802201e432a8191006f004403c865508c2130c1f784ef006600d401b805f00c2195c21b84cf068610044c18a250b8e0eac1304091806600d426482c914c501ce30885cb0455004e23e84908023004400980730c89004e03c8011012213bc26780730c7a190c25e8641073e004c31c84c905ae14e41248585061d004e039863d0c820e7c048829b0875004600880790d6601e434580130cc6024402e805b00be018414d869f01630e7c21d401385ce056a008c0910022004c05880b50b52024205ac4bb006600d432f827f053214ba058c013002200cc01a80b10b0603dc05a40b18c46004c0c8825b0022017402f82a900ba00cc01a806107b616144c08a2104ca286a009c01101220b34058801301fa186a058c2cd05ae004404881910161004e16682d70022024400980b181fa1972009c2cd002201e402f8061002619ac07b8437006600d44c1401381fa0242008c68f09820044332819100260b34317867701ee02c4351401380221994009819b858a18ba009c68f006600d40cd897e802302440198013002200d416b82e70c5e09fc33b81410d460b0c17882e10276277a0d6c2c30c5d02d604880fd0cd601e434580b503aa18f20cdc0f70c5d060624f8aac82fb06440d6414992f205244e4407385b201ca058c2c5027615a2048c0b1012105ae481896f028a257a0b4c11f1319059635e869300ba018427c83db0b0a144401989a082b704ac097c0790ce5049e268860a816b0b4c03940b18d7a1a4c02e803300be018417382a90cce0a6c34d83d7078614444c640918d261af4095867a80f3131c220407383c611d42bd406d808a010422e8455046d01461038ad8809b099c4cd404989ba066a003c049042a05a40618049113a001c10a8091118e05b414a88e8809302d4003838111020d440eb40078182030c0b58331119a01e405288ce8003086c093821b07e60fdc5f580510002013402481bb0302086c155863300da0fcc1fc8bbb112e001c46d81a304b609d40fb88e702a201cc0be887a80e70604000800707e60fe409b8625176d01460008181177e001e3128296800323e410d82ab0c6601b4058806d0002060410d82ab0c662ee415781b502420fcc1fb80730056141402885170a521644191821b055618cc157806d07ce23c41b1837510f2053c0498007001605941e0832680e701b400083e70302086c155863317720abc0da812105320fcc1fb8895176a04bc1918349054221e41b185050a2e0bb2000c21b07e60fdc0ad82ab043618cc5dc8181055e06d403681210532086c319803707e60fdc5d0832300b201ac1ba8bc10542141402885170b360e4c478887905da0d24452814f012601cc000887f077214ac44e42ed828a2f6a150c02b005a00a419c886a836b189417c40b1816208545e0807917c9060610d82ab07e60fdc0da8181176a21ea0dac1bb07ea0fe447081c1036a23220c0c34700da0bb410d82ab0c662ee4150806d017600a410d83f30252060447942a180da086c0a78145112e0a84453434991262cd4452434780da086c155863317750abe157821a8387070c0e388bd177e238219cc871177e21d2155c2ab11f509c626182708663030405d887285f300fc01e88c485db0484141c11f11bd0856061833082bf23e42ba88f280db0aac03688fa81e303f4372406d82be0bb4155821b05f60bfc18084ad006e116c25a83f3089a0fe41fb80f1176a2e845d6821500da157a078c4b5095a0a0c078819905f2225a078c45b07e611341fc81a701e2085217cc8e711a2116c2268213117a04b40fd887b02aa1b02176c2ab05da2202155c2ab0435057e10d83f707e62fac458415b86c60c8a078c3f907ee010403c8027096612d40af815b01e10bde30f80fd0c61036619c80d885db086c050845908a60abc1c4834917410abe1fa85fc85570fcc1fb8bea854303845d0806b020108be1a783d8844f159404b41cb86e60342066c0cd012e006c5ac41b3869e2f32048c1cb044e06ca03ac075017a024210ec2010d81086e5e288ee839f238445e826311cd05ae05a80c110f9039e038816b01ce0fcc1fa81cf05ae10bc23d88b511c1073e1fc807107e6069c0b580e707ea10bc470828d119206bc2f884f911f506be1fa83f9039606d20d4c1a9008a114c22d82ed158606a625a82a082d705ac16b81a901ce05ac17788d6835306bc0e7876300e21c8c10d816b057e0b343cc824f03be0abc2b785d307ea1f2c229845b05f208bc0d487cc839f0fe403883f3034e086c07385f314da226c14988c3039e23b210dc2ef02d5073e1fa83f9039e06d20b5c21b11c608740b58898843b039c46a83f507f20a4c46081b5039e239a10dc21b01ce0fcc1fa83f900e2069c21788ed05e617c210dc1af01ce12d4256828104360fd425680e7096a0a0453a807103a20aac17b82c3043a1c6a17bc0e7096a179422d82f70eda182415d42f7895a039c25a828103a20fd453a821c855701c425680e7096a0a040e883f514ea1b3c10ec45308b60d1a10dc3f514ea114c22d83f307f2015c020865b0346090c11841af87ea0fe410d81b907e601c421788c911da06bc17985870eb1039e25a82f708b60bc415a845305fa189411782ff178a0fd446488e711a2)))) (q (q (q (ReplayFast.packedGroup 6 0x10b404480c9072e01bc0bf82a7060502261bc812d065e0e22007c185004e065c18d843501120d440078378830b1a5c32d810587fe1aea04ac4bb0b1216f420084e703160a640d5400585d20012024c07d071a2062004c35504c5001616681f1000a01dc263846d04b62c6c1f285af00122164591883b0e2a16641cf804905fa0c0404a81e7048606140d8820b020a075c53e865283db25c40a9890483af25a40a98900820b264c4c5828d130d0256125825b057a1d6c18682c5076a264c444898b0b3a0a442864049859a0014004885910760e7c12d85990e2a131c59186bf0b5e01dc1f28b1b03e211b40738049059a07c4263807708da0252024c24b04b60af43ad830d06ea0b141da899311122624481859d0b4e14340fe8561052209aa004c2cd04b6001458d81f1098e11b40828009073e161402482bd061a0ebc2d28601035b0a6c26a84e880930024082825b1636299c1658139049213541e8819480130b340f88049000a01dc1f284c708da039c34b86f9001202560f382cb14ca12dc12c8207012a0ddc1ba8027081a0c2c0a7c4190631002634b81f100ee11b4263825b057a009439e836b058a002415a82b904b2043609f802680131a5c073845703da086c0048778820b0014263846d0209002611d80088093001423684c70092041641687090b0a03dc1304049859a001418082fd00ee0f942a0825b163607c4263846d00921be4125829b020a156c08682bd0e7a0dd416289ff04da053c49a410d83ce06140c5820b04de09ac0a88155123904162fc8194809316141cf84f104960a6c26a834109da110c2a3403588c60e3424a4005800a20dc002804910ce043414d847503ce096c166871307ca041407b84fb131e12bc01a4049800a219c08684d5049612fc42b84f108ea079c41b85850e260e7c07b83b314fa16741af8864800b043423a81e704b6130c00288591646092c0d6883b073e075c55282430f1a29f4024886883af11841cf824b0986062c0eb8a7d10d1075e1f784dd0a2506b640c885906aa11d40f382cd10760d2c2d1859903590016086800503162a9411c8475059a079c10b80e703ae12bc27d821907ca11e41bb41d7954a0bcc165410d84ca075c42b8859021a1c220ebc2650496075c433829b09aa0b3438982c50e26096c41b80f704ae22245ce88d283af130c1f784f104d20e7c0eb8585053613542e841d784ca092c12d87150b320b140eb426984ca064441d80058536135400242678b2e0d9a132c75b0e9a13c43ab83ef00160e7c39e426388ca13c40ee847f0476124c2f085b3066e175a086c2c505360432130c4c504960a6c26a826083632a9c0d8426189d217e42cf855b009a2c0c137425f8a3a1f22123c06b15cd091626784fc846f0fb40a284ca845710fc21e854884472b44116421f89b608b42dc84ef073e0f7421f8443153a138c30641a1883e29d2077c9c1027603ba081c1030042068210dc46f08be29fc0f98025004d085605d84c5073a12820d4c4a70561004600881a881f7004407d41978022065a059c0110165081e0088ac083b300441ae40278022009a037c01100dd06f60ff81fb12590366172855c8017065400585f6807f00fc06c402d805a06f2040c0810b55075e2348270837712142b941b5897a106a0d6c4c10625016e1b0805a83571324140419b89920a1a0b2c4f3075904be2648244821b12fc20340938b0a0c1a019c4c904bd002e25f8524800b12ec1a1400386ca001428c80930006002c01940d586121842069c47314f902ee2628b0a816b16344fb8160815b0e1c1c1845e81231324142407583fe053403a408980ce019421a407989a60f141d44061871a27042d885bf0699008e1218afd0136043406a401f803e008c0a04029828a00a202fc4c904aa0a1a02dc1ef015a0222026c3b709320ec201ac2f1059500a601480bb01a500ce017836506762ae2018c23b043d0046018801105ae0592008c07900621ad435e84bb08c2004432c847f00be018421b80330122199c01a8647016a08e417e84910bc61624200804d149209a44c840358022016c01a805f03ee08ec0c882471431024603c80310d6a1af425d84610022196423f8033006a06d413f8647053208ec26a81d880bb13e4501403789e209f2018c03100ba024433282d908ea15ec0f38677006e0b043174037806e00c402e82d908ea15ec0f3867705c601e43598461079e08e40488665090a179c5b1856e8063017432280370476024402e866500ba191402e812f00b6004402f8247006a0644018819b142d00c601a8031125200cc4be82bf059a0bec0dd814f13e504be03c86b280bb024403c80370022017402d8031006a017c154812f048e075c16681ab0c86198c11d829b146628541008930835700dc25d81ad047606ac31c41ad8b8a00da097c0fd006e0b9423a82d9079e15ec11c81e7044604ba048c1b5012206b40ebc03705ca03f431d854b025d06b604881b5006e12143228677035a17ba0eac4bf035506ee01b861b0afe18ba0adc24d0af900de01b815b002211f40da863703aa0b440dd41d5802200dc0da863708fa056c2648033006a298c0ddc5ef0c9506d6019803505b617341e7415b899200440198035057e298c32580fd0cad00de00880370c9d02d616c83ce806f0044324801100f21954230847d0986) (ReplayFast.packedGroup 6 0x11d416982e907ca013c16540ef89b2147c30785a101761f84037877680c30204002838500c221343db8845101a1fb43c084bf0582093409d835508c6078423f82ad0451018607787cd0f7e01843d240ef86260b04077881110320e8409d84d3057a0f7a077c31305820b6407783c507a60f9452940ef849a0b0442c80ef0f190c4e3f987d500c21ffa00dc2731612006a007c6110c1a003c309430f849a077c09d82b1157e2e8a15cc2b9174509962308264821f0cd40a381531219006e04e809f025a006c031810e82f72114421877b03aa1ec20b2c46503be04ec0bd8355011e059217cc06f0ee500de1aa803705860be2184c12b10b10c1e07e882a841304ec1aa820905f3125c15642f788161d92176c2790fa50b7e26784d90fd50b6e267806e857f03f442a42ad8946127425282b907c503de12680f70af1008e17580228103150404082bf08fa0ba429f82ad027220742838826857f0afc04084ef004a01f429f882f0f56209c1f783a100150afe29f881c857b093425f82b989e60caa0bdc3a102f50abe1c0816e845708ac28342ab8556051c0a5897a8557259c0a889ca840f27a41038a0c85530ba41564149829213e40b541b580020c340da42a1896a07440cd429d8fc20f143eb429b85360f1c1e087b485371e9c1e287ac807700ec01c894a817301ec05c429785fa06aa14ac3c10dfd0a2614e86f6822f045c1444093812620aa148c56300650a2609189a48227047c08989b081e303c437f407380e61402143c0670889045608a89a8850b0a141e383c10efd0a163bb83c50ee506260c381f5031206aa140c45f00fe061a13ec4cf0862139a13ac47d0a0d09c62f48825078a0f0441d402783ca009a0dcc7150df204ac374419380020c3416388b111ea21ec4538193113d02fe29f86f2800702fc00141b7836e06e20b4c11902d1021e043814084df11942a9426d86b61202135c4bb061d03ee26480fa810301f4040854084d3122c2a280da84cb101420040d981b2099416f87fe84cb03643c6426185ee18d2129c25304c225e40a3896484c3094c0a8826084a72664505814313cd06e605381b904a606aa131caa1092502e60708140816702cc0cd40b7817202da103c1470286266a0a4c2070291049e0f8813d024d09860a589c884bf02cc13b42378f1e0e343ca409184a60242103c91912ca0514483416b846e05ac103852712b1096608f8a9084af248c0a689c4846326540a189e28437113c57442198896150a107ca1313e2050c4cf41eb88c212ec5bf83a881f326bc52182951455031610780f881870d4c558403d807600f2060c02f018607aa05cc0c1017102de05c80c5016d07ae19d86ca807b00f401c894883c711440f581e301c505a608e8168826b07044fa40b9817204d44aa408383de020c11840b7816e25420f9c02f157106d6226845906f10656492814d138d053e3c987b705c61d7a093caed004d03960ca84150eb9009600282cd00ee086410b84c708da009402b8041008e039415e831706de075a072c05905d211f40f38a67059604e4124814f03e614fc26784bd14fa0c54186858d0c1e18342d085bd01ca06d4093884083e71a6428386a4829f1a042838688804b0ba4166813d00ee086410b84c708da0fcc01281d903e6299c165813f096e009c240831b029e2732012c13d07e6009415e836b0436009c22b813f0571092e1cf8222846f05ac0a9857684330b341f28076842f0ba40f8420b8e0e1c24105860f0b7a1bec20586f08417147c37d42078296053447f416b923e05aa001c33b000508161cf822b0a69043e087816e8023004424441fd88c62dc20f9c1d914fd047608e8121024625b2034c06905110086010801b03e907b61e08a690a3d06a624581a882ff130426286da819303240bf40ef83c203ba0bfc17f0e51075e1ac8487071106f62df83ea82cb16dc2dd85950aa22aec1b38205091a05920d8c24b09b614d20d4c0af14ed003e2ca85b30a12003a0ceca690a0106160de8184809301244908a0502aa25c2024c04902a207b20c2ca1f03fa24f201bc2c3006d05fe172871681930b84064415b8276141a084c13b044503d65e48bcf028100de0ef846b006d032616f871a811329642d9813b01ea0f7c22381a880df0b040ad40498212264a019c6c50eae1d5423e874f0e920914307860d0b4216cc39b83c7073e2e1c57c84bd0a1d003e1aa8463071a08dc1f04009858a1ca2002c005059a003c1b1800900661f141f287af00ee097a019c00f06c60ba41f2804a80130d8c174803305ce0ab456d81390eb6216402480090f1900ce00287cc801f001400787cd001e0b34174813d03e20b9c128804b15160ab456d8a9b09ee11740f9875b10321afc3c68465047611fc019812f033a01bc43483290905003e00784d5059a0ba400287bf0f8a1e9427887af16360e7c2c280890f9205fc56a80c90ec505fe00287bf09e209241874089800a1efc16687af073e0ba409e81f10cd2076427880e7098e022410d87cb15360fc41248340827b096409e82b681930ea4230830f0bfe09242e582cb0aa61c8a044c66903b2039c26384870435003e26a82cd05d207c4173825100962a2c1568adb153613dc22e81f3027a0f942a0812f00660674007854100de18d43538697097a161434e84d709c901be01381970636)) (q (ReplayFast.packedGroup 6 0x494033822711a2070c0c940c1910a03042ab8b99178d030600088d111ea23e45dd81c3024218ac06040e389f201c41f983f5085e078425a83f307f2038c0d341e188b612d4226819b0426002446888e7117a2c4c0fd86c081c7038c13b4007800200bc00341c183a20a5a001c00111ea000c43d41bf85fa12d40cd81990da21b5409586de837b23840e088c8837712d458781ab00e2074208fc1fb03fe21c208cc119023e221a003c0070d9502f600388a9017a21ba071c001061a11341fc81d301c5048e0918283115d048e0918121115503fe12080ff10de053445041ad80b2014c1cc40c5818a0a020cac397072a03d209ac1c70269061e00b80550201060e2c2829c82fb016402b83cc82ab0b5c00441438136108c1344091830e02440fa40ed81da162a087c10f0659045e0be8310822b2ecc43788ad02aa220a06ac11501aa051c0a8895a822b27ec4c4814313a1044e08b8113022a28020bdc333086605ea077c0ef024f06540a98147122d043610c821b071103a6086812680f303a403c40f98c0e0ad2072c0f901c9033e3a5823b0f090266067809881f303e4147828d13550266028809882fb060c0be891c8307051c0a9890e81d303a40a8837082fb05344df417b867a293a0a2c1c7028905a64fc8293134d05160df8984823b00ac017897281ab03544de40938126051208dc169023a046a08bc121022d03be50480ef13c9056e4ce814b13d5046e500811b023e25da072c0e51485053e50289df0286264a0a2c231140d03fe12088ac8177291405d89b681ef291c4dc8293146103be0a2893e81d325740a3896c81cb26cc1498a2c81ab052c4b5406f80de095c0a38153122901be49e89e3028a01ba05dc293145d024e049814702a2258a049c9c5029625d2044c2ab040d01e64eb898b028627fa028c0cf00a20dda037ca1309f2281a02ec05d13fd013e2c781bc80630224306401181fa1f3a004c04f0062020400487b70e3e1ed43d8858d0c1a00443c9801b85860222008c7b5004a1ecc14d856280130204004801b00f20b140088093099e12fc05d806f08fa1634307860d0b4216cc07f87d681270c7c3f54011858a11cc1ac802505d20b3400882170b5e069c04980d5097e11f42c686110c1e183456285a10b66119c07f881e81ab20fc101877a81272124530882280f31d0c39f84bf08fa1634307860d0b4216cc07f87328037002404080790036024c26780bb00de08da05dc0fd0fc9024e42187eb101604ec23e8036803701e401282e9059a006c10b81a7012602ec15e880901aa163205dc80702fa20fa049c80b02fa212203cc7430e7e0af4396400981021d144268005001212fc3f6824d03be211409d80e9056100c602780790062020404984d901760e840a7858f078a039205dc0ef01270b0416284d901ee0e842c7859d01761cec26c83a10b1e17dc2df84ef078a12fc04940f78e961c9c1e28025052100c6018808100f2136407783a10b1e16fc0a783c507d605ec23e80f702b612f43c8417b85d20b341e985af132e050c13a414f89b213bc23e8275055a04e401282e9059a0adc3e38249164a08143d640ef89b2147c077860e8063020402780790062020425f83c50a3e183c2de81ac82130afc3f740f789b20f141d0858f0bee1392018c0310a3e183c2d080bb10562ebc13a4031804a0ba41668217034e147c308860f0aa2168405d80f706b211cc00888350e7600c43bb40f78a3e1844562847d003603dc13c873108ce205a07bc74b10aa05f440740e58b7e0fac0a3827481270fac274814704ba08aa03cc04f0102001403c87cd0f7e1c8c3cc8411011204ec0ef85f9174616ec55d82b10936173a03cc0050012020404984d3097e039403c84bf03c1039604080050012024c1e287f309e60f4c41680f70b022392049c8590ffe0c3c3ad40798742093409d82b880131044004406f858a077c126813b0ad60ac2027c209009e0d64040818300f2024c072847d00dd03963d887930ebe053c09d81bb044501be072806f093e0b7c2678559021101be27e860f0c1a16842d9806f097e03fc17c87d681ff0f1c1cf8af90a1e2e1a037c7eb00de1dfa072c7e50ef60b6c421409386b2060c038847703ce2aa45378a7d08f204e40bd83d50c22183c30685d30b7a16cc57c882301ca208203cc359030601e426c847d0a3e183c30985a10a12024c14d80ef04ea056c1f582ad0f22050c07f40ef8f520fa43de40938a3e183c2de822901dd01e626c807115520094537847902720f54307860d0b4216f42d985dd012602ec3dd80790f79024e049882b075220a2104c04f06b202040028183041221343db88450fda1e0425f813b0582093428a80e984e220942b6844901d1082616c8b1b04121e643e687bf0f5e134c18283e90b69082658e827107a6078427982c1049a239410484d30952085455d882d0ef204ec28a420990b220ec1828615017507863f987ff0fc6018626b85ce809f0204030804f070a078411b82090f6a1ec43ce82bd801e1632104c47d05820824267806f0ee21dec00782448413210c405877f08c6082211bc2df0fca1f440078aac83c311f428f86130a12078415683c5069a148c11b815b0f3d0ab63cb815b0f79078628f860f0b7a11f40f08229878a12fc0d641e189b20784037815b0f09078617687f0809f) (ReplayFast.packedGroup 6 0x1c4008401580da011c00a807500210056166806d000a085c04d80250232008c02384db155a18442e58555042e0b9c3bb873b05ca088400a4023808e136c556860d0b66009c1728022804f0b9c154813917461dca011c047155a18442e585d3042e105400ac2e9027a00541548023063604e40138223073609bc238830b083a1ce204dc6f501230ba40484075800a0204038c47d071a0d540fe812080db0014040806d004a046417382a90272136c23e817d09fa184430685cb0b662be43a5826f0f0901b604082cd05d207c40388075000a11f4004817f02fa01b408f407181020b3403882e903e21c1c048c00900eb2b6c09782a880e3001426782cd078e01c417481f1056e0b2c097800901d901c612880090415009e09f8027025d01b61cf81b10009019e3b3876b09a61db4556860f0b7a0bda02ec4bd09b613bc102828b0161016604081230511015e4e1814b12e1015602a87248023201402c876f1006015c173801080b301643e780fd1005016602c82c904a2136c27f86110c1e172c137872b059e20042308095100501663cd81d51005015e00486ea80ab03f439d4053905a012e0738047808e20ac0298775105a0b9402585ac80a71bc41738008809718442e5826f0e69011e2f580090de1005600a8066808b005412f4043802a02ca020c01501f5009e00a8196804700540ec4019802a2a2200bc01506b229f4098854f004d005609b8009002a094400c804700820b4406d80f8802b014c00a8023012e015400b804305ea059c08080748087010c17d80708087008c029804b026e005404b8045002e010c0a0807105fe039408a80c90586064c33e404b80320bac0364023826e0024020804b05aa008a025c13700120b54048809b05e2012c00c8045008602ec040805500b20f6407b83e702d20172025c13700120b54048809b02ce0bcc07182dd01020154023804300ae016405284f300961adc34e84df049e0f6421b86bf078a09ac52a83bb1375012e09b80510095038e09b80090032011c0208b6901b7115c22e8388814b04dc004808100a6005433e866f0826224433c83c50ac6049c33a8be50221026e0388091826e002416a82f505fe06d4180815d02e200640238041021a0d140eb8359071211e409b808100aa01641ec818702be056c06c8a5f01c604140b24075826e0104021816f05de05aa025c1990d4d006609b8009035a020400c804b031d01c602a80530082010c02b805901ea05ba025c1ad08e60d6409b8009035e0e2c0238045002e00540208043014a13e40a081870a420dfc0b8830105fe01d41f6809b036a09fc13b80910b8204540cf82490962060406c842b09aa05940c88178803304dc0d7808100120e2c00b801904a2012c03884cd02be001423e80da835f0154029805700b206bc17a818705de04dc0b5825306e60d120dac04301c906be17480f4834f11f413141998d4a03f4338419385ca193206dca6909f901b6023804100da036a0c8c3ef07e21ac20c0c6a70ce20b8c328417d8b1a133c29841658d2e03f4336415f82be1a441e2868082bf16141e08698826f098409b86290272001413a8626826f18c4166800500aa014c02b80590552170c30b81d50d9101c627a83a500e104c623b81e500e9048e2c28294824316dc308818107b9047e00486de80ff071c248405b80fe016a075c25b0011028e051840e81330b84028c4db01d5001e04c8051000d04661678024809f0e7c0274115822a04640a689a30526273a072c04501c904664848293125d045649b814d13b103fe26c8acb07420ef2076c6c30dae1c140c881ea804f07a401340e98bb61e12073c3070fb1038e3bc812b0ed9000600080ec80a30004028409980020262062c0010189037e00084088107000404140d78002162a056c001015902160008084819b00045a340c18002037a03fc00100fd028e00080a2817b00045b040758002117a038c001097100fe01f86f6806f04ec01b406783e203a201fc0fd0dc500ce17086e6800f083419f400385860592000c3f507e610bc47d800100b2001c5a284f90002015c1fc83f300e2068c00384b500060bfc0d58008800f000402a805907b201c40008053002a025c001800100aa014c02b805908b612d40aa80ff01f203d2001c17d008e010c0af8626800300cc18084f9178a00cc25a8001000601c40e881cb05fa06ac47388bd039e087443d4003978a00cc27c84b507e60fe40048067035604dc0e880ff048617d40b388be8003000c27c8bc50066000418682c7007e019c0dd8123116206bc0de86191776001a033c2fd006500fe27c8033096a002403881c0800713e45e28033007e000c03881d10542072c17e81990d82239c45e820110f5000e01984f9007e2f14000830d07e60fd403881d10542019c0da88b105fa066408c86d90dbe1b6c36e86d306d2236430181c50005019e03881d1007e116c25a80d7057606fa01fc4b507e60fe40048115026e066a019c03302e200fc1c580e709b6020423e8b1109f900fe0718071006603340da83e48067038c5e2806700e2072c05e837b036613e4000802f01ce00cc181816711a2239c47c88e110f623cc45381c3007e146403a403380020fcc14c8bbf11622344473811f006611f445e887b07fa054c13e86c680cf038c5e284f900e203045e6813110ee))) (q (q (ReplayFast.packedGroup 6 0xe34047846b006a17842c9854d09960d9c3f9844702c500360c581fb030a250c1438acc8017118c25d8265074e10fc133400780060d8c004801f000a0004394812b0e79000e0028605001600540008017002a000c16c800500ee010400340038006003437c873d02760b0c0ef85c90ae216e45d28824802f04ac41b4015800a1fcc00287f90dd200043f184bd00c21fb2005c00b000a1fcc27880010ff2009416b87e30b0a0e7c26a80188017002c002860480170054001800b05ae02040028001037204ac00b40198976182c13581eb0bf209240c5859f0956066a00bc13b0016118427984bb07de1a5439e81df0586093c26a85c90ade15b42b88ac50b7a17b429e81610802139c1d483a3067a062c0c68299053e09fc0f980f302b10056001800b05ae11840008005037204ec00684d5019a1de409985df0ada20e404a8255090e12c400b400d82560002003c0090371000e18480528003001c0018013000200ca003c0010e29000e00087150026000400187070002001c37386ed0dee087c1df811f098222440208710800f11f4003822d0b720e7c1ee84390a0218442e5848f0716124411c80010d8e08ec36682eb015e09a4192801500b203fa003c0010ded000e03e8463071a01ca000c0eb023e000c000800700260064006801f87ca224200cc80f00a21f4a006c007000601f4280800f00fa000c23e80070a0218442e582b3071a0004075811f05ae01fc3a580cf05d6023c161893901a2292a003c0130002000c03e800d000e003c555400d80060b8403f400785c21f4a000c013000601f401b800102e2036400380510fc22b843f5400780962b844214001806e004c001800701b2007c0008139003201fc00687848033014412587e0800301f40b9817501d6047c00982d701b2063c001816b00ae008c1b6838f07ce0bc417980010a0209fc03c80d5090e184430780a7028a174c2d082a3011200842b380c30032032c015804d0d19007e01b80eb023e004c16b800701b2063c001807d06b20f4c26d8a9f0c22174c0008487036e007c0b5805700460dd417882f300f204740108135071e0062010c4170d71007e075811f05ae001c009803701b20d64000848709c2132405181670091006602b802307220bc408d8a9100f10006009847305ae000417880230092007c03d80c50085000613f8277018a00040a4400787a600f401480eb023e063c01b801308e6000c16b807d00420db401780d9025a07dc06380a1011603cc23e811f02da0e1c0568501018a001c0ed861106060a942aa8019066600e4013828502ea05cc1f38225005a288a01cca4d141e051c4f5402f81d6047c0c7802106ea00f4014812501e6004c00182d700fa05bc16e82f105e6140405b860f0c2616842848039007606741f5838f008a27744ea89ef038e00ba022cbaf028e0134523806d005f00bc12c4039800603ac08f818f06ea022c01b801305ae01f401383e7050a01144a689db13a627b401c823d005e0cf412c4045975e051c0f689b701ba255a013c5010c1a14ec0ab8baf15c2210c04c87ea804300f4014803701d6047c0c7801308e60b5c03e806f01de0f9c296802100820364094802705e605b408640279386009c2124021824a011405580ad004217ec0c4404582de0bcc0878b4904760a1201ec02901d6047c0c78037002611cc16b801f01c20df459a80b9010e01ac1bc8321008201a40b383028053004c239802901c20dfc06b402981d6047c0c781b306e60dbc1c58125006e000c23e82d700fa03bc157839505ba0bc41798113022e043c0e382a30ace0a1411f823b1692010410c8211014e041c21b8381007a0dec30e8503085200a40a38153122500a64da817b13c200a449d403781d6047c0c7847305ae0bac01b8045008d015e0b583730125011e1ac80cd091602bc023816f024a05ac1b98427012e0e240448537084202a2022c2eb01d6047c0c7847305ae132418082ff019a02bc29b8057091602f4038827f04ee011453a810b096e0cbc1364057896208d427080d30286068403a836f03c500de075811f0026007c175847305ae132424580d7010a037c00080e100be011417e82a7015e06a40ca8142800703ac08f800310b2063c41d839f000a1ffc09d84f3049e00dc3ad804110ce0fbc260884d09be2a1c5d14037800a1ffc42c813b10760b0c0ef85c90ae216e457c4003800a1ffc001813b10b1000e40c80050ffe01f400182eb0f1a11fc04140039032216400287ff00fa000c01b875b00ae1e34041c13309d615ba001c819000a1ffc23f878d00ae1d6c001884c80ff004c3f8405f81c2017c0e9827680eb07340e481aa80e307bc04180c1046501b651e81c7148d016e19280fe8047008c0a7405785b20c72023c08500b5005e23b8016804f05340a389208047015c0a3815112c10056078870080170054011800b00121c52005c39f07de13c4005402580121ba2011c0090dc1005600486f88027005423080050046136c5568611158a172c01284bb0802146c009402580da0b3410b801507f6009a011c00500da011c040801507f60b3410b8023004a009e04886f6804b0d8c23083ef08fa13bc12284bb0ac602d4308860d0a5e0f141e583c9158a172c2d9807f0802123c0098391004a0d5c33f81f2804b17641ee81f9074618fc0f940238102) (ReplayFast.packedGroup 3 0x104003847d00aa014c2c684650c221554005805100ce077411d8177011a069c28580a10716075c3eb818300b5002e17285d4800f00040018081000e0324172806701d20b0c018858c800f000c003806700a203a2003c0010006133c2988532800b004c001803f000600040be80be8007000c00281b8800702040018007011e07dc1b18001071a00340058015002e091c068822f128e0f14425815500ed005e4a28a271612027c139809d00ca018c107801d0346040c13d8076802b000c1b183e4801b000c1b1800d08da00241f28402801b00140018007002a0e34047836302aa07ec0fb800d013e03441438a50802b)) (q (ReplayFast.packedGroup 2 0x33402a801b03061634007801108fa297c0b882eb008e04e413a87d680170004001817d0101001e0018081000a0004003800b0b0a003402e82e501d1003625e84cf001a0e7c027822d04961694287400d834a0422005c00100060204029800b00a21f740c181a4800f0004001808105ae0014267807707ca) (ReplayFast.packedGroup 1 0x80090009000600980010006020416b8005000e002c029858d001e18340088473031e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17149 : (runProg 6 (evenMask 217) (s17149,get4 s17149 0) p17149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h27 h46 h52 h56 h64 h78 h79 h91 h96 h103 h106 h111 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u103 (R u79 Z2436 79) 103) 111)
  have u109 := (R u111 (R u103 (R u79 Z2442 79) 103) 111)
  have u107 := (R u111 (R u103 (R u79 Z2445 79) 103) 111)
  have u127 := (R u111 (R u103 (R u79 Z2447 79) 103) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127) 128)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5666 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,Z7439,Z1093,Z1093⟩,(R Z2582 u52 52),Z3863⟩,⟨⟨(R u65 Z212 65),(R Z6094 u52 52),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1336,(R u53 Z2817 53),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6735,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u128 (R u96 Z1652 96) 128),(R (R Z3234 u47 47) u64 64),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z7090,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u111 (R u103 Z2012 103) 111),Z3632,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5756 u106 106) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z7526,Z1151,Z1151⟩,Z2649,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨Z281,Z6234,Z281,Z281⟩,Z1409,(R u57 Z2922 57),(R Z4628 u109 109)⟩,⟨⟨(R u4 Z564 4),Z6784,(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1762 u106 106),Z3384,(R Z5081 u112 112)⟩,⟨⟨Z911,(R Z7163 u46 46),Z911,Z911⟩,(R u57 Z2095 57),Z3710,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5791 u107 107) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1203 u32 32),(R Z7650 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u53 Z2729 53),(R Z4158 u109 109)⟩,⟨⟨(R u4 Z351 4),Z6410,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1506,(R u57 Z2954 57),(R Z4752 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6844 u46 46),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1848 68),Z3470,(R (R Z5158 u107 107) u112 112)⟩,⟨⟨(R u4 Z978 4),Z7297,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2243,Z3759,(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5846 u112 112) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1291,(R u56 (R u53 Z2754 53) 56),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z6526 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u27 Z1566 27),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R u79 Z737 79),Z7059,(R u79 Z737 79),(R u79 Z737 79)⟩,(R u117 (R u103 Z1913 103) 117),Z3570,(R Z5201 u112 112)⟩,⟨⟨(R u53 Z1038 53),Z7354,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2319 u46 46) u47 47),Z3827,(R (R Z5548 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5674 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,Z7448,Z1108,Z1108⟩,Z2601,Z3880⟩,⟨⟨Z225,Z6129,Z225,Z225⟩,Z1340,(R u117 Z2845 117),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨Z493,Z6755,Z493,Z493⟩,(R u65 Z1689 65),Z3337,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7108,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u103 Z2026 103),Z3641,(R (R Z5295 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5762 u106 106) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,Z7568,Z1172,Z1172⟩,Z2662,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u79 Z315 79),Z6302,(R u79 Z315 79),(R u79 Z315 79)⟩,(R (R Z1444 u91 91) u124 124),(R u57 Z2929 57),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u68 Z580 68),Z6794,(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1788 u39 39),Z3413,(R Z5114 u127 127)⟩,⟨⟨Z917,Z7197,Z917,Z917⟩,Z2140,Z3718,(R (R Z5374 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5804 u107 107) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,(R Z7695 u52 52),Z1235,Z1235⟩,(R u53 Z2736 53),Z4190⟩,⟨⟨(R u68 Z365 68),(R Z6442 u52 52),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u96 Z1527 96),(R u126 (R u121 Z2979 121) 126),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨Z657,Z6904,Z657,Z657⟩,(R u68 Z1857 68),Z3493,(R Z5166 u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z7303 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2259,Z3776,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5867 u124 124) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1305,(R u53 Z2760 53),(R Z4312 u127 127)⟩,⟨⟨(R u65 Z427 65),Z6578,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 (R u79 Z1582 79) 96),(R Z3075 u64 64),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z7069,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,(R Z1949 u46 46),Z3589,(R Z5227 u109 109)⟩,⟨⟨(R u117 Z1059 117),(R Z7360 u52 52),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3833,(R Z5554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5686 u109 109) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R Z7457 u46 46),Z1123,Z1123⟩,Z2611,Z3884⟩,⟨⟨Z249,Z6138,Z249,Z249⟩,(R u27 Z1348 27),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨(R u4 Z548 4),Z6769,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1724,Z3355,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨Z882,(R Z7126 u52 52),Z882,Z882⟩,(R u56 Z2050 56),Z3651,(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1178,Z7592,Z1178,Z1178⟩,(R (R Z2714 u120 120) u124 124),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z334,(R Z6342 u52 52),Z334,Z334⟩,Z1472,(R u121 Z2938 121),Z4676⟩,⟨⟨(R u68 Z587 68),Z6818,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1815 u107 107),Z3422,(R Z5135 u124 124)⟩,⟨⟨(R Z964 u91 91),Z7243,(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2158 u46 46),Z3733,(R (R Z5382 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R Z7757 u52 52),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u117 Z2741 117),(R Z4224 u109 109)⟩,⟨⟨(R u68 Z373 68),(R Z6486 u52 52),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u126 Z1533 126),(R u57 Z3001 57),(R Z4785 u78 78)⟩,⟨⟨Z664,Z6940,Z664,Z664⟩,(R u68 Z1863 68),Z3531,(R (R Z5175 u112 112) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z7333,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2268,Z3784,(R Z5523 u107 107)⟩⟩,⟨⟨⟨Z175,Z5974,Z175,Z175⟩,Z1313,(R u117 Z2786 117),(R Z4392 u109 109)⟩,⟨⟨Z436,Z6630,Z436,Z436⟩,(R u128 (R u96 Z1639 96) 128),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨Z758,Z7073,Z758,Z758⟩,Z1963,Z3595,(R Z5249 u107 107)⟩,⟨⟨(R u117 Z1067 117),(R Z7384 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 (R u53 Z2518 53) 57),Z3840,(R (R Z5563 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5706 u124 124) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R Z7510 u52 52),Z1128,Z1128⟩,Z2645,(R Z3988 u78 78)⟩,⟨⟨(R Z276 u78 78),Z6194,(R Z276 u78 78),(R Z276 u78 78)⟩,Z1394,(R u57 Z2917 57),(R (R Z4612 u107 107) u124 124)⟩,⟨⟨(R u4 Z557 4),(R Z6775 u46 46),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1738,Z3375,(R Z5066 u112 112)⟩,⟨⟨Z901,(R Z7133 u46 46),Z901,Z901⟩,(R (R Z2082 u112 112) u120 120),Z3691,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5782 u106 106) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,Z7645,Z1182,Z1182⟩,(R u53 Z2724 53),Z4126⟩,⟨⟨(R u4 Z341 4),Z6370,(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1497 u125 125),(R (R u121 Z2945 121) u125 125),(R Z4699 u124 124)⟩,⟨⟨Z599,Z6839,Z599,Z599⟩,(R u4 Z1827 4),Z3430,(R Z5152 u106 106)⟩,⟨⟨(R Z969 u91 91),Z7252,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2198,Z3739,(R (R Z5390 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5836 u109 109) u124 124) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u121 Z1280 121),(R u117 Z2747 117),(R Z4250 u127 127)⟩,⟨⟨(R u1 Z389 1),Z6502,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 (R u96 Z1541 96) 126),(R u57 Z3011 57),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R Z675 u46 46),Z7053,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u117 (R u103 Z1900 103) 117),Z3563,(R Z5186 u127 127)⟩,⟨⟨(R u68 Z1016 68),Z7344,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3806,(R (R Z5543 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6006,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1330,Z2806,(R Z4412 u124 124)⟩,⟨⟨Z461,(R Z6682 u52 52),Z461,Z461⟩,(R u128 (R u96 Z1647 96) 128),(R u128 (R u126 Z3200 126) 128),(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨(R Z780 u15 15),(R Z7078 u46 46),(R Z780 u15 15),(R Z780 u15 15)⟩,Z1973,Z3602,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨Z1077,Z7413,Z1077,Z1077⟩,(R u121 (R u117 Z2551 117) 121),Z3859,(R (R Z5571 u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5669 u106 106) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,(R Z7440 u46 46),Z1098,Z1098⟩,Z2585,Z3866⟩,⟨⟨(R u65 Z214 65),Z6110,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1337,(R u53 Z2819 53),(R (R Z4557 u106 106) u109 109)⟩,⟨⟨(R Z490 u106 106),Z6738,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u96 Z1653 96),(R (R Z3235 u47 47) u64 64),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z7093 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u111 (R u103 Z2018 103) 111),Z3633,(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5758 u106 106) u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,Z7533,Z1153,Z1153⟩,Z2659,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z6254,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,(R Z1420 u32 32),(R u57 Z2926 57),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R u4 Z566 4),Z6787,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1763 u106 106),Z3385,(R Z5087 u127 127)⟩,⟨⟨Z913,Z7179,Z913,Z913⟩,(R u57 Z2100 57),Z3712,(R Z5360 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1210 96),Z7688,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u53 Z2731 53),Z4166⟩,⟨⟨(R u4 Z352 4),Z6414,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1508,(R u57 Z2955 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z653,(R Z6846 u52 52),Z653,Z653⟩,(R u68 Z1851 68),Z3471,(R (R Z5162 u107 107) u124 124)⟩,⟨⟨(R u4 Z982 4),Z7298,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2245,Z3762,(R (R Z5400 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1299,(R u56 (R u53 Z2756 53) 56),Z4290⟩,⟨⟨(R u65 Z421 65),Z6534,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1568,Z3062,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z7062,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,Z1924,Z3579,(R Z5207 u127 127)⟩,⟨⟨(R u117 Z1053 117),Z7356,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2320 u46 46),Z3828,(R (R Z5550 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5677 u107 107) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z7449 u46 46),Z1114,Z1114⟩,Z2602,Z3881⟩,⟨⟨Z228,Z6130,Z228,Z228⟩,(R u27 Z1342 27),(R u117 (R u103 Z2848 103) 117),(R Z4566 u106 106)⟩,⟨⟨(R Z515 u15 15),Z6764,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1706,Z3351,(R (R Z4883 u78 78) u112 112)⟩,⟨⟨Z864,Z7118,Z864,Z864⟩,Z2030,Z3642,(R (R Z5297 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1174,Z7578,Z1174,Z1174⟩,Z2665,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z6306,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,Z1450,(R u121 Z2930 121),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u68 Z581 68),Z6796,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1789,Z3415,(R Z5128 u106 106)⟩,⟨⟨(R u27 Z922 27),Z7217,(R u27 Z922 27),(R u27 Z922 27)⟩,Z2145,Z3719,(R (R Z5375 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5806 u107 107) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7735,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u117 Z2737 117),Z4198⟩,⟨⟨(R u68 Z367 68),Z6454,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u96 Z1528 96),(R u121 Z2981 121),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨Z658,Z6912,Z658,Z658⟩,(R u68 Z1859 68),Z3495,(R (R Z5169 u109 109) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z7305 u52 52),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2261,Z3778,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5958,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1310,(R u53 Z2763 53),(R Z4382 u106 106)⟩,⟨⟨(R u65 Z428 65),Z6581,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 (R u79 Z1587 79) 96),(R (R Z3077 u52 52) u64 64),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z7070,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,Z1955,Z3591,(R Z5232 u124 124)⟩,⟨⟨(R u117 Z1062 117),Z7365,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3835,(R (R Z5556 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5687 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z7475 u46 46),Z1124,Z1124⟩,Z2613,Z3885⟩,⟨⟨Z250,Z6146,Z250,Z250⟩,(R u27 Z1349 27),(R (R u56 Z2883 56) u64 64),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u4 Z551 4),Z6771,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1729,Z3357,(R (R Z4893 u78 78) u127 127)⟩,⟨⟨Z885,Z7128,Z885,Z885⟩,(R Z2052 u39 39),Z3672,(R Z5331 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1179,Z7633,Z1179,Z1179⟩,(R Z2716 u124 124),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u4 Z335 4),Z6358,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1473,(R u121 Z2942 121),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z589 68),Z6819,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1818,Z3424,(R (R Z5148 u106 106) u107 107)⟩,⟨⟨Z966,Z7248,Z966,Z966⟩,(R Z2159 u46 46),Z3735,(R Z5384 u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R Z7759 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u117 Z2742 117),(R Z4228 u112 112)⟩,⟨⟨(R u68 Z378 68),Z6493,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u126 Z1535 126),(R u57 Z3002 57),(R Z4787 u78 78)⟩,⟨⟨Z666,Z6972,Z666,Z666⟩,(R u68 Z1864 68),Z3536,(R (R Z5177 u112 112) u127 127)⟩,⟨⟨(R u68 Z1010 68),Z7337,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z3789,(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5982,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1316,(R u126 (R u117 Z2787 117) 126),Z4398⟩,⟨⟨Z440,(R Z6646 u52 52),Z440,Z440⟩,(R u128 (R u96 Z1641 96) 128),(R u57 (R u53 Z3123 53) 57),(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨⟨Z771,Z7074,Z771,Z771⟩,Z1965,Z3596,(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u117 Z1069 117),Z7399,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 (R u117 Z2538 117) 121),Z3841,(R (R Z5565 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z7517,Z1129,Z1129⟩,Z2646,(R Z3994 u78 78)⟩,⟨⟨Z277,Z6198,Z277,Z277⟩,(R u27 Z1398 27),(R u57 Z2918 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u4 Z560 4),Z6781,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1744,Z3376,(R Z5072 u127 127)⟩,⟨⟨Z903,(R Z7135 u52 52),Z903,Z903⟩,Z2083,Z3696,(R Z5353 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u56 Z1186 56),Z7646,(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R u53 Z2725 53),Z4134⟩,⟨⟨(R u4 Z345 4),Z6378,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1498 u125 125),(R u57 Z2948 57),(R Z4708 u127 127)⟩,⟨⟨Z609,Z6840,Z609,Z609⟩,(R u4 Z1831 4),Z3452,(R (R Z5154 u106 106) u124 124)⟩,⟨⟨Z970,(R Z7285 u52 52),Z970,Z970⟩,Z2204,Z3741,(R Z5391 u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5840 u112 112) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1288,(R u117 Z2748 117),(R Z4252 u127 127)⟩,⟨⟨(R u1 Z392 1),Z6510,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1544 126),(R u57 (R u27 Z3012 27) 57),(R Z4793 u78 78)⟩,⟨⟨(R u79 Z733 79),Z7056,(R u79 Z733 79),(R u79 Z733 79)⟩,(R u117 Z1903 117),Z3564,(R (R Z5191 u124 124) u127 127)⟩,⟨⟨Z1023,Z7347,Z1023,Z1023⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3809,(R (R Z5544 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6022 u52 52),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1331,(R u56 (R u53 Z2807 53) 56),(R Z4418 u127 127)⟩,⟨⟨Z462,(R (R Z6694 u46 46) u52 52),Z462,Z462⟩,(R u128 (R u96 Z1648 96) 128),(R u126 (R Z3209 u125 125) 126),(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z7080 u52 52),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u111 (R u103 Z2008 103) 111),Z3603,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨Z1087,Z7424,Z1087,Z1087⟩,Z2560,Z3860,(R Z5578 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5671 u106 106) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1100,Z7444,Z1100,Z1100⟩,Z2599,Z3868⟩,⟨⟨(R u65 Z218 65),Z6114,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1338,(R u53 Z2821 53),(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6739,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u1 Z1663 1),Z3319,(R (R Z4877 u78 78) u109 109)⟩,⟨⟨(R u65 Z840 65),Z7096,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u111 (R u103 Z2021 103) 111),Z3635,(R (R Z5289 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1155,(R Z7544 u52 52),Z1155,Z1155⟩,Z2660,(R (R Z4011 u78 78) u106 106)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z6270,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,(R u96 Z1431 96),(R u57 Z2927 57),(R (R Z4640 u109 109) u124 124)⟩,⟨⟨(R u68 Z574 68),Z6788,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1765,Z3390,(R Z5105 u106 106)⟩,⟨⟨Z914,Z7191,Z914,Z914⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3713,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1219 96),Z7691,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u53 Z2732 53),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z353 4),Z6422,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1517,(R u57 Z2956 57),(R Z4762 u78 78)⟩,⟨⟨Z654,(R Z6870 u46 46),Z654,Z654⟩,(R u68 Z1853 68),Z3472,(R (R Z5164 u107 107) u127 127)⟩,⟨⟨(R u4 Z984 4),Z7301,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2248,Z3763,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5856 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1300,(R u56 (R u53 Z2757 53) 56),(R Z4302 u124 124)⟩,⟨⟨(R u65 Z422 65),Z6549,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u27 Z1571 27),(R (R Z3073 u52 52) u64 64),(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z7064 u46 46),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,Z1937,Z3583,(R Z5225 u106 106)⟩,⟨⟨(R u117 Z1056 117),Z7357,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),Z3829,(R (R Z5551 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5679 u107 107) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z7451 u52 52),Z1118,Z1118⟩,Z2607,Z3882⟩,⟨⟨Z242,Z6131,Z242,Z242⟩,(R u27 Z1346 27),(R u56 Z2869 56),(R (R Z4577 u106 106) u124 124)⟩,⟨⟨(R u79 Z520 79),Z6767,(R u79 Z520 79),(R u79 Z520 79)⟩,Z1712,Z3352,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨⟨Z877,Z7123,Z877,Z877⟩,(R u56 Z2044 56),Z3644,(R (R Z5311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1176,Z7588,Z1176,Z1176⟩,Z2695,(R Z4031 u78 78)⟩,⟨⟨(R u103 Z323 103),Z6310,(R u103 Z323 103),(R u103 Z323 103)⟩,Z1455,(R u121 Z2932 121),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u68 Z583 68),Z6800,(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1790 u39 39),Z3417,(R Z5129 u107 107)⟩,⟨⟨(R u27 Z926 27),Z7228,(R u27 Z926 27),(R u27 Z926 27)⟩,Z2151,Z3729,(R (R Z5379 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5815 u107 107) u124 124) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u57 Z1242 57),Z7736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u117 Z2738 117),Z4200⟩,⟨⟨(R u68 Z371 68),Z6470,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u126 (R u96 Z1530 96) 126),Z2999,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z660,Z6926,Z660,Z660⟩,(R u68 Z1860 68),Z3528,(R (R Z5171 u109 109) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z7321,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2264,Z3780,(R (R Z5416 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5966,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1311,(R u126 (R u117 Z2784 117) 126),(R Z4384 u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z6594 u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u79 Z1593 79),(R (R Z3078 u52 52) u64 64),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z7071,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,Z1959,Z3593,(R Z5234 u127 127)⟩,⟨⟨(R u117 Z1064 117),Z7371,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3837,(R (R Z5558 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5690 u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,Z7501,Z1126,Z1126⟩,(R Z2635 u52 52),Z3886⟩,⟨⟨Z264,Z6150,Z264,Z264⟩,(R u27 Z1358 27),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨(R u4 Z554 4),Z6773,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1734,Z3359,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨Z888,Z7131,Z888,Z888⟩,(R u103 Z2057 103),Z3675,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5776 u106 106) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1180,Z7643,Z1180,Z1180⟩,(R (R Z2717 u120 120) u124 124),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u4 Z339 4),Z6362,(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1495 u125 125),(R u121 Z2943 121),(R Z4690 u127 127)⟩,⟨⟨(R u68 Z590 68),Z6829,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1822 4),Z3425,(R (R Z5149 u106 106) u109 109)⟩,⟨⟨(R Z967 u91 91),Z7249,(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2161 u46 46),Z3737,(R (R Z5387 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5825 u109 109) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R Z7825 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u117 Z2744 117),Z4230⟩,⟨⟨(R u68 Z379 68),Z6494,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u96 Z1537 96),(R u57 (R u27 Z3003 27) 57),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨Z669,Z6976,Z669,Z669⟩,(R u53 Z1879 53),Z3540,(R Z5180 u124 124)⟩,⟨⟨(R u68 Z1012 68),Z7338,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z3792,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5986,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1325,(R u126 (R u117 Z2788 117) 126),Z4400⟩,⟨⟨Z453,(R Z6666 u52 52),Z453,Z453⟩,(R u128 (R u96 Z1642 96) 128),(R u128 (R u126 Z3196 126) 128),(R (R Z4862 u78 78) u106 106)⟩,⟨⟨Z773,Z7076,Z773,Z773⟩,Z1968,Z3599,(R (R Z5269 u106 106) u109 109)⟩,⟨⟨Z1070,Z7411,Z1070,Z1070⟩,(R u121 (R u117 Z2544 117) 121),Z3854,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z7522,Z1134,Z1134⟩,Z2647,(R Z3995 u78 78)⟩,⟨⟨(R Z279 u78 78),Z6210,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u27 Z1403 27),(R u57 Z2920 57),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u4 Z561 4),Z6782,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1760 u106 106),Z3380,(R Z5078 u106 106)⟩,⟨⟨Z905,Z7140,Z905,Z905⟩,(R u57 Z2086 57),Z3707,(R Z5354 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u56 Z1189 56),Z7647,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u53 Z2726 53),(R Z4150 u106 106)⟩,⟨⟨(R u4 Z346 4),(R Z6394 u52 52),(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1499 u125 125),(R u57 Z2949 57),(R (R Z4726 u124 124) u127 127)⟩,⟨⟨(R u79 Z637 79),Z6842,(R u79 Z637 79),(R u79 Z637 79)⟩,(R u4 Z1833 4),Z3456,(R (R Z5156 u106 106) u127 127)⟩,⟨⟨(R u4 Z973 4),Z7295,(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2210 u47 47),Z3756,(R (R Z5394 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5842 u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1289,(R u117 Z2751 117),Z4258⟩,⟨⟨(R u1 Z398 1),Z6513,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1553,(R u57 (R u27 Z3014 27) 57),(R Z4794 u78 78)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z7057,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,(R u117 Z1907 117),Z3566,(R Z5198 u106 106)⟩,⟨⟨(R u53 Z1027 53),Z7348,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2316 u46 46) u47 47),Z3823,(R Z5545 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6054,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1334,(R u56 (R u53 Z2808 53) 56),(R Z4420 u127 127)⟩,⟨⟨Z464,Z6732,Z464,Z464⟩,(R u128 (R u96 Z1650 96) 128),(R (R Z3232 u47 47) u64 64),(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨⟨(R Z784 u32 32),Z7083,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u103 Z2010 103),Z3613,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨Z1088,Z7428,Z1088,Z1088⟩,Z2580,Z3861,(R Z5580 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5672 u107 107) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z7447,Z1105,Z1105⟩,Z2600,Z3875⟩,⟨⟨(R u65 Z219 65),Z6126,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1339,(R u117 (R u103 Z2844 103) 117),(R (R Z4559 u106 106) u109 109)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z6744 u46 46),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u1 Z1668 1),Z3331,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7097,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u111 (R u103 Z2023 103) 111),Z3637,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R Z7553 u46 46),Z1161,Z1161⟩,Z2661,(R (R Z4016 u78 78) u107 107)⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z6286 u52 52),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,(R u96 Z1432 96),(R u57 Z2928 57),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u68 Z577 68),(R Z6789 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1787 u39 39),Z3412,(R Z5107 u109 109)⟩,⟨⟨Z915,Z7192,Z915,Z915⟩,Z2138,Z3715,(R (R Z5373 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1231 u120 120),Z7692,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u53 Z2735 53),(R Z4186 u127 127)⟩,⟨⟨(R u68 Z361 68),Z6426,(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1526 u32 32) u62 62),(R u126 (R u121 Z2977 121) 126),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨Z655,(R Z6874 u46 46),Z655,Z655⟩,(R u68 Z1854 68),Z3489,(R (R Z5165 u109 109) u112 112)⟩,⟨⟨(R u4 Z987 4),Z7302,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2254,Z3775,(R Z5405 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5861 u124 124) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1302,(R u53 Z2759 53),(R Z4310 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z6562 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1581 96),(R (R Z3074 u52 52) u64 64),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z7066 u52 52),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,(R Z1948 u46 46),Z3585,(R Z5226 u107 107)⟩,⟨⟨(R u117 Z1058 117),(R Z7358 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2472,Z3830,(R (R Z5552 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5684 u109 109) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z7456,Z1121,Z1121⟩,Z2608,Z3883⟩,⟨⟨Z248,Z6134,Z248,Z248⟩,(R u27 Z1347 27),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z6768,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1723,Z3353,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨Z879,(R Z7124 u46 46),Z879,Z879⟩,(R u56 Z2047 56),Z3647,Z5328⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5768 u106 106) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1177,Z7591,Z1177,Z1177⟩,(R (R Z2713 u120 120) u124 124),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z6330,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,Z1469,(R u121 Z2934 121),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u68 Z586 68),Z6809,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u103 Z1803 103),Z3420,(R Z5131 u112 112)⟩,⟨⟨(R u27 Z935 27),Z7238,(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z2157 u46 46),Z3732,(R (R Z5381 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5817 u109 109) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7746 u52 52),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u117 Z2740 117),(R Z4214 u106 106)⟩,⟨⟨(R u68 Z372 68),(R Z6478 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1531,(R u57 Z3000 57),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z663,Z6934,Z663,Z663⟩,(R u68 Z1862 68),Z3530,(R Z5172 u112 112)⟩,⟨⟨(R u68 Z1006 68),Z7323,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2266,Z3782,(R Z5522 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5970,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1312,(R u117 Z2785 117),(R Z4388 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z6622 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u128 (R u96 Z1636 96) 128),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R u79 Z752 79),Z7072,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1961,Z3594,(R Z5248 u106 106)⟩,⟨⟨(R u117 Z1065 117),Z7372,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u57 (R u53 Z2512 53) 57),Z3839,(R Z5560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5695 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z7502,Z1127,Z1127⟩,Z2639,(R Z3986 u78 78)⟩,⟨⟨(R Z275 u78 78),(R Z6162 u52 52),(R Z275 u78 78),(R Z275 u78 78)⟩,(R u27 Z1367 27),(R u57 Z2916 57),(R (R Z4588 u106 106) u127 127)⟩,⟨⟨(R u4 Z555 4),Z6774,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1736,Z3373,Z5059⟩,⟨⟨Z899,Z7132,Z899,Z899⟩,(R u103 Z2060 103),Z3677,(R Z5337 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5778 u106 106) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1181,Z7644,Z1181,Z1181⟩,(R (R Z2718 u120 120) u124 124),Z4122⟩,⟨⟨(R u4 Z340 4),Z6366,(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1496 u125 125),(R u121 Z2944 121),(R Z4692 u127 127)⟩,⟨⟨(R u68 Z592 68),Z6830,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1825 4),Z3427,(R Z5151 u106 106)⟩,⟨⟨(R Z968 u91 91),Z7251,(R Z968 u91 91),(R Z968 u91 91)⟩,(R Z2162 u46 46),Z3738,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5827 u109 109) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u121 Z1279 121),(R u117 Z2745 117),(R Z4242 u124 124)⟩,⟨⟨Z387,Z6498,Z387,Z387⟩,(R u126 (R u96 Z1539 96) 126),(R u57 Z3010 57),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R Z674 u46 46),Z6995,(R Z674 u46 46),(R Z674 u46 46)⟩,(R u53 Z1888 53),Z3548,(R Z5182 u127 127)⟩,⟨⟨(R u68 Z1015 68),Z7343,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3803,(R (R Z5542 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5990,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1328,(R u117 Z2789 117),(R Z4410 u124 124)⟩,⟨⟨Z459,(R Z6673 u46 46),Z459,Z459⟩,(R u128 (R u96 Z1645 96) 128),(R u128 (R u126 Z3198 126) 128),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z7077,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,Z1970,Z3601,(R (R Z5274 u106 106) u124 124)⟩,⟨⟨Z1076,Z7412,Z1076,Z1076⟩,(R u121 (R u117 Z2550 117) 121),Z3858,(R (R Z5569 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5755 u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z7525,Z1146,Z1146⟩,Z2648,(R Z3996 u78 78)⟩,⟨⟨(R Z280 u78 78),(R Z6226 u52 52),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u27 Z1404 27),(R u57 Z2921 57),(R Z4626 u109 109)⟩,⟨⟨(R u4 Z563 4),Z6783,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1761,Z3382,(R Z5079 u107 107)⟩,⟨⟨Z908,(R Z7159 u46 46),Z908,Z908⟩,(R u57 Z2089 57),Z3708,(R Z5355 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5790 u107 107) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u56 Z1192 56),(R Z7648 u46 46),(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u53 Z2728 53),(R Z4151 u106 106)⟩,⟨⟨(R u4 Z347 4),Z6406,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1500,(R u57 Z2950 57),(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u79 Z639 79),Z6843,(R u79 Z639 79),(R u79 Z639 79)⟩,(R u4 Z1836 4),Z3469,(R (R Z5157 u107 107) u109 109)⟩,⟨⟨(R u4 Z976 4),Z7296,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2212 u47 47),Z3758,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5844 u112 112) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1290,(R (R u117 Z2752 117) u125 125),(R Z4274 u106 106)⟩,⟨⟨(R u65 Z415 65),Z6514,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u27 Z1564 27),(R u57 (R u27 Z3015 27) 57),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨(R u79 Z736 79),Z7058,(R u79 Z736 79),(R u79 Z736 79)⟩,(R u117 (R u103 Z1909 103) 117),Z3568,(R Z5199 u107 107)⟩,⟨⟨(R u53 Z1032 53),Z7353,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2318 u46 46) u47 47),Z3826,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6078,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1335,(R u56 (R u53 Z2810 53) 56),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R Z487 u78 78),Z6733,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u128 (R u96 Z1651 96) 128),(R Z3233 u64 64),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z7085,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u111 (R u103 Z2011 103) 111),Z3620,(R (R Z5282 u107 107) u124 124)⟩,⟨⟨Z1090,Z7434,Z1090,Z1090⟩,(R Z2581 u52 52),Z3862,(R (R Z5585 u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17149 ok17149)
