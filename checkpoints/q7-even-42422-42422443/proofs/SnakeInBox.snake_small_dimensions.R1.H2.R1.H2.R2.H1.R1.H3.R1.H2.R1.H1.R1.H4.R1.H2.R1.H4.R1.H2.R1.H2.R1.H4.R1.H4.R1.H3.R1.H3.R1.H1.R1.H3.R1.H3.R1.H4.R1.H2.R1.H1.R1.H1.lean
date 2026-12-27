import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 8191147080333092323342) (lf 90117)) (node (lf 88255274378863047984037892) (lf 113258758094926) (lf 8191246189211708604484) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 9371783754641110941742) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568224772871192612) (lf 1022407284896333838) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1384581) (lf 3359067) (lf 1153025968144105492) (lf 1384581)) (node (lf 103915460059277) (lf 136348368306288) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 1022438072430329888) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 3383707) (lf 1153022670414479392) (lf 14027071633)) (node (lf 11289668610479358230546) (lf 112156226453532) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16443482309) (lf 9150512914241415659596) (lf 16443482309) (lf 16443482309)) (node (lf 13872496543863466033208) (lf 122058407960670) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738707979) (lf 94565516541957) (lf 7674737344151785357360) (lf 50031738707979)) (node (lf 32439015923739) (lf 7600896322462261133356) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 1144031961552830550) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 846761401736445964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597573) (lf 3309881) (lf 8191237152325639897102) (lf 1597573)) (node (lf 11745435815) (lf 117656670486614) (lf 140753059315792) (lf 11745435815)) (node (lf 5973286981) (lf 963865984614711342) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022413882368851988) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3514795) (lf 7305739397988488773654) (lf 10403029131)) (node (lf 34637904994347) (lf 783720896249823260) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 140752723410980) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 98965106622492) (lf 1044956070567182368) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 117654455762972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 1135019264605716556) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040507) (lf 1022435875822960708) (lf 1040507) (lf 1040507))) (node (node (lf 51129505521677) (lf 95666437914670) (lf 140753059053616) (lf 51129505521677)) (node (lf 139100905971885) (lf 7896134299634698403884) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145188270158) (lf 136347495825498) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293453) (lf 846773496364531724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3178821) (lf 8117261028144852451348) (lf 565253)) (node (lf 15637749925) (lf 6845841413) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1144009971320274990) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 124807187447830) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 3506539) (lf 1153009475872096282) (lf 918813498284261508)) (node (lf 105015240155279) (lf 927837185984806940) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 9371873833230728282170) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 1022431476434206768) (lf 1859763) (lf 1859763))) (node (node (lf 1253527) (lf 6845333509) (lf 1044931881713664038) (lf 1253527)) (node (lf 9002857885867424645268) (lf 139646433263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 113256409284686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 140752723771472) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966546583) (lf 1135006071070359604) (lf 1044956072177795128) (lf 14966546583)) (node (lf 17114325179) (lf 94565516918828) (lf 17114325179) (lf 17114325179)) (node (lf 17248805081) (lf 1144050653250650214) (lf 17248805081) (lf 17248805081)) (node (lf 3227927) (lf 999902480765272076) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204805) (lf 3457359) (lf 8117360107336654782484) (lf 204805)) (node (lf 12550791339) (lf 8926396516) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 7600977391653600460852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 1022425977399590938) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 3375481) (lf 7010555469509138186272) (lf 3288473615)) (node (lf 7583703085) (lf 98963563118620) (lf 7583703085) (lf 7583703085)) (node (lf 1728707) (lf 1135009369001066554) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1022438074040942648) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 139647037456412) (lf 1153022671488221232) (lf 10805780631)) (node (lf 1107989974287270038) (lf 783720899202629676) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136903762043081) (lf 1144027563506401358) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358953183) (lf 8117206980551277395980) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1297054836503805968) (lf 112159112249420) (lf 140752253845596) (lf 1297054836503805968)) (node (lf 13624713411) (lf 9372062976718496792620) (lf 13624713411) (lf 13624713411)) (node (lf 999920078052524192) (lf 1022418279878557708) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3326241) (lf 1153002877996924942) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 90119) (lf 3408175) (lf 7674674275065304383502) (lf 90119)) (node (lf 99517413531813) (lf 1117005966212005966) (lf 1044956072983101508) (lf 99517413531813)) (node (lf 118211393167559) (lf 918829988206706734) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208364209366475784230) (lf 103363623280654) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1646737) (lf 3490139) (lf 8191345242015231868948) (lf 1646737)) (node (lf 103915728511117) (lf 138547525812336) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139655) (lf 1116991671688183860) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662171728) (lf 1022408385884373028) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1543675923) (lf 3506559) (lf 127555966599200) (lf 1543675923)) (node (lf 12148170899) (lf 1117004865827602460) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 963882477154910284) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 136905641238713) (lf 17181409379) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10404369013426299748362) (lf 1144008871808172037) (lf 1153030368069730352) (lf 10404369013426299748362)) (node (lf 11585104749883086422042) (lf 837764095536480300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810637) (lf 9298276023513268551766) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 6493974566855176880140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3440955) (lf 8117504219226196017166) (lf 1597575)) (node (lf 2751782949) (lf 1117010364258517078) (lf 1044957174105358428) (lf 2751782949)) (node (lf 14564270279) (lf 9371909855430677545006) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1022424877485293588) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 3457381) (lf 972880883672088598) (lf 11476885643)) (node (lf 34637904994319) (lf 927836086473162780) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 918836585410691130) (lf 122609439662223) (lf 122609439662223)) (node (lf 111830139851395718072385586) (lf 124807187578918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182728842672787832836) (lf 113254932381701) (lf 140753058922528) (lf 10182728842672787832836)) (node (lf 103915996995749) (lf 1135024762163740700) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 1135019264605814860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 140752723673156) (lf 2089211) (lf 2089211))) (node (node (lf 10805797015) (lf 1116988374025961518) (lf 7674701319752812838968) (lf 10805797015)) (node (lf 138551150149804) (lf 9150512896649229615148) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114587343) (lf 1144050653250650202) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3293509) (lf 846764700808249364) (lf 1613957)) (node (lf 1400875) (lf 9060614234) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9298276001523035996206) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 1022435872735952918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3408241) (lf 1153018271965249562) (lf 1171471)) (node (lf 7010555477762724118670) (lf 95664357097500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 963872582355566650) (lf 14027448521) (lf 14027448521)) (node (lf 8389599349) (lf 999895880944042032) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 9060614172) (lf 140750106181670) (lf 1253401)) (node (lf 12819308695) (lf 139646433280028) (lf 12819308695) (lf 12819308695)) (node (lf 9076798001593970114710) (lf 1135020364117262414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 140752723837016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819030159) (lf 102263507599418) (lf 990896384243367998) (lf 12819030159)) (node (lf 17114325167) (lf 94564845912108) (lf 17114325167) (lf 17114325167)) (node (lf 17248805025) (lf 1144052852273938544) (lf 17248805025) (lf 17248805025)) (node (lf 3162395) (lf 8191210129628363997196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335889) (lf 3244369) (lf 846777894947979284) (lf 335889)) (node (lf 1417261) (lf 138547391594596) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9371864822732938641460) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1022439171539320858) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 3473785) (lf 8117360113933724549152) (lf 5435957261)) (node (lf 97318524526737) (lf 918836583665713180) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832836819) (lf 1135009369001082938) (lf 14832836819) (lf 14832836819)) (node (lf 8523800679) (lf 104466221916222) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 918828887084204037) (lf 990895283926433840) (lf 12416393365)) (node (lf 1515577) (lf 9150368781461153497132) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 117654455795798) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106302) (lf 5903624713299868942348) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2617548835) (lf 112159112347724) (lf 8191246185913173721150) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 810743596478529582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153042465383121056) (lf 1022425976460066828) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3260709) (lf 6493974567954688507918) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3309875) (lf 140750105985038) (lf 286731)) (node (lf 810742502000967812) (lf 1144027563506122757) (lf 8191345269503022563398) (lf 810742502000967812)) (node (lf 963880284776317062) (lf 7896134300734210031662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638003880) (lf 1022435872199081998) (lf 15638003880) (lf 15638003880))) (node (node (lf 7379454317793767374980) (lf 3244381) (lf 140753058824212) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1135043454465704056) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104534031) (lf 1144013269855141940) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657386792661942320) (lf 124807187562532) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 138547391594503) (lf 8117423164328507850784) (lf 10134659219)) (node (lf 12550824099) (lf 113255738097692) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269451923604) (lf 9298122895628379537484) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136904835801273) (lf 1022438074443595838) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236565) (lf 918829990421299246) (lf 1153035865627951152) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 7600977387255553949740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7517012058) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 7674566187574735667212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1044956069359222798) (lf 1335443)) (node (lf 3825541157) (lf 1135024762902249558) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1116988373153300526) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 1022438071625023508) (lf 1958125) (lf 1958125))) (node (node (lf 42333143932939) (lf 3408231) (lf 1153035863883120662) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 94564845453340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781587041621250719886) (lf 9371864826031473524794) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 127558583894054) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 117656670355484) (lf 1153018272636338212) (lf 12147925139)) (node (lf 103916265447573) (lf 7516930076) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 9372081008709192351820) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 1022439174492110918) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805764239) (lf 918833288956182580) (lf 1044939579503132728) (lf 10805764239)) (node (lf 8523341871) (lf 963864884968865836) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 136347495825508) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 1044931879968833548) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3260743) (lf 1044923084412551188) (lf 581639)) (node (lf 3959775267) (lf 136348502523994) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 7600896326860307644468) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 140752723296278) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593105863934074886) (lf 3506545) (lf 8191345245313766752282) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 1144009971319816220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 102261293006906) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 140752723509296) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 136348502523932) (lf 140753058971686) (lf 5972893719)) (node (lf 16577405079) (lf 1135043453861691420) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205854838808) (lf 1135020364117344334) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 69826975096895) (lf 140752723869788) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 999887088542466190) (lf 1116994970222804997) (lf 999907981544636486) (lf 999887088542466190)) (node (lf 3825606689) (lf 1144008871808630828) (lf 3825606689) (lf 3825606689)) (node (lf 17248788689) (lf 1022395190134030348) (lf 17248788689) (lf 17248788689)) (node (lf 3375389) (lf 1153035863212032012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598057) (lf 3473751) (lf 855787293226024980) (lf 598057)) (node (lf 11068262641749675245580) (lf 7517028357) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 9150512901047276126260) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1022413883174158368) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3375485) (lf 846777895753285664) (lf 9731956877)) (node (lf 97318457409680) (lf 102261292744732) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832787605) (lf 1144016568390123578) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 108864268427334) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 963864887183458348) (lf 7969849220534656024624) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 7600869300864496861228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357961290) (lf 1135024762163773526) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304359002361) (lf 846758103201513484) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11476983971) (lf 1135019265209892940) (lf 1153035866567475262) (lf 11476983971)) (node (lf 13758931139) (lf 7527109347266800336942) (lf 13758931139) (lf 13758931139)) (node (lf 811075) (lf 1022438071088152588) (lf 811075) (lf 811075)) (node (lf 3227943) (lf 1153009475066789902) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 8191210130727875624974) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 117656670388310) (lf 1153040265822011472) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 9150512897748741242926) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022401787740766228) (lf 909421) (lf 909421))) (node (node (lf 1812062219) (lf 3244383) (lf 1044923084546768918) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1144052852273938437) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 1135006070466281524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 1022431475628900388) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 94560953008135) (lf 1044942876427452448) (lf 10403111059)) (node (lf 31339638464533) (lf 1117005965339246620) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 112157702963276) (lf 48934106587207) (lf 48934106587207)) (node (lf 9187586568371679461560) (lf 140752723623998) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237069845) (lf 963865983540641799) (lf 1044956071640924208) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 918828889500385324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 7517028442) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 1153009474932572172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3440961) (lf 5903651739295679725588) (lf 1089541)) (node (lf 12416524455) (lf 1144031962157006934) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1135002771931299886) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 1022401787874983958) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 3539303) (lf 6789122479731647971354) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1144008871808172060) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 927843784665448506) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 855780692867924016) (lf 2023603) (lf 2023603))) (node (node (lf 1252013892092182534) (lf 6040027143) (lf 1153042461892509732) (lf 1252013892092182534)) (node (lf 9002857885867424759972) (lf 6845923356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 963883577471844430) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 1022438075651555408) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966595727) (lf 98962892029957) (lf 8191246182614638837816) (lf 14966595727)) (node (lf 1564859) (lf 9298122878036193493036) (lf 1564859) (lf 1564859)) (node (lf 14967087313) (lf 136347495825510) (lf 14967087313) (lf 14967087313)) (node (lf 3293461) (lf 8117396131735627300876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3490125) (lf 6789194534027151147028) (lf 1630343)) (node (lf 11611234467) (lf 139646903238746) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 837768493582991412) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 1022418280818081818) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 1044925284241145888) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 963869282075574300) (lf 3288719405) (lf 3288719405)) (node (lf 5839151123) (lf 1135009369000984634) (lf 5839151123) (lf 5839151123)) (node (lf 16712114357) (lf 1022424879901212728) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 138547525812252) (lf 7969822198936891752496) (lf 3825475609)) (node (lf 16577454231) (lf 6862972516317008347180) (lf 16577454231) (lf 16577454231)) (node (lf 1549304248486395928) (lf 1135020364117360718) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14093884496544902398014) (lf 5903597691702104670220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581216882830) (lf 927853682350473292) (lf 999917877149286488) (lf 999903581216882830)) (node (lf 175925618933792) (lf 1116987273641852972) (lf 175925618933792) (lf 175925618933792)) (node (lf 14564335777) (lf 1022405085738827788) (lf 14564335777) (lf 14564335777)) (node (lf 3178785) (lf 1153043559793541132) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3227993) (lf 7674701299961603538964) (lf 1384583)) (node (lf 11068532859376786243596) (lf 138546787434501) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 963869283149594676) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 1022424878290599968) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 3473789) (lf 7969822190140798730272) (lf 10805715085)) (node (lf 3959857203) (lf 1135009369000722460) (lf 3959857203) (lf 3959857203)) (node (lf 14832836757) (lf 927853679464792140) (lf 14832836757) (lf 14832836757)) (node (lf 2023639) (lf 118759873077336) (lf 2023639) (lf 2023639))) (node (node (lf 32437539397643) (lf 94566926286892) (lf 1153025970023153712) (lf 32437539397643)) (node (lf 16711622809) (lf 810742497772208172) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 1144031961552814166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304291885304) (lf 1044916486805815308) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 55528894275619) (lf 963883579015348302) (lf 1044957172092092478) (lf 55528894275619)) (node (lf 47834058006599) (lf 837765194913890350) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930162274341) (lf 1022398488803180558) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244331) (lf 1153012773601722382) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 1044931880103051278) (lf 155653)) (node (lf 88255274414891845003001860) (lf 113258623959118) (lf 1044943978355015748) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 7600977388355065577518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022408384407977998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646725) (lf 3391835) (lf 1044942875622146068) (lf 1646725)) (node (lf 103915728511141) (lf 136348502524016) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 98962758123572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 1022439171941974048) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 3408255) (lf 936852087324147744) (lf 14027202705)) (node (lf 1482931) (lf 112156897542172) (lf 1482931) (lf 1482931)) (node (lf 14832672917) (lf 9298086866831360507980) (lf 14832672917) (lf 14832672917)) (node (lf 1693419988264353848) (lf 124809469460574) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10404368996933625331722) (lf 94566926385196) (lf 8117459201921619902512) (lf 10404368996933625331722)) (node (lf 11585104751532957909034) (lf 7896044227642150830124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718491165) (lf 1117010363386036310) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 8117261023746805940236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138823) (lf 3326265) (lf 1153029266276384782) (lf 1138823)) (node (lf 11745419427) (lf 117656804704342) (lf 1153042465382170712) (lf 11745419427)) (node (lf 5973352521) (lf 963865985285799982) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 1022418280415428628) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3375461) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 26941189349391) (lf 810742494416699420) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945487) (lf 7896125300132025040954) (lf 122609573945487) (lf 122609573945487)) (node (lf 811091) (lf 1022413883576811558) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 102263641554972) (lf 1153042461624074272) (lf 1220629)) (node (lf 11363716797751741415444) (lf 117654589980700) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641372183) (lf 1144026463994675276) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 1022438074846249028) (lf 1007707) (lf 1007707))) (node (node (lf 51129237020685) (lf 95664357097477) (lf 855787295641944120) (lf 51129237020685)) (node (lf 103916332548268) (lf 927836087278747692) (lf 103916332548268) (lf 103916332548268)) (node (lf 14967038159) (lf 138546787516506) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 7010555458514021908492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8191048004439824875540) (lf 1155205)) (node (lf 12416589993) (lf 6845841415) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1116988373153480750) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 1022424877619511318) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 3539307) (lf 7010555466210603302938) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 963865983540641820) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540187664) (lf 963872580879171642) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 1022435874480783408) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 9060532252) (lf 1153018272770555942) (lf 1237139)) (node (lf 12819308723) (lf 7517028380) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571222) (lf 113256543502414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 1022438076188426328) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819062927) (lf 1144013270325116980) (lf 1153042463234687032) (lf 12819062927)) (node (lf 1564847) (lf 1116987273641672748) (lf 1564847) (lf 1564847)) (node (lf 14967054497) (lf 1144052852273938534) (lf 14967054497) (lf 14967054497)) (node (lf 3277079) (lf 140750105968652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335877) (lf 3490127) (lf 8191147083631627206676) (lf 335877)) (node (lf 11745452171) (lf 136347495727109) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 7896125296833490157620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 1022431474957811738) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 3408249) (lf 7305703374689027883040) (lf 5435957263)) (node (lf 7583703081) (lf 1116991671687872540) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 1144016568390025274) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 1022439173552586808) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 783720896249823237) (lf 855787295105073200) (lf 12416393367)) (node (lf 1107986675349635222) (lf 783720899873718316) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777865) (lf 9298276019115222040654) (lf 1777865) (lf 1777865)) (node (lf 141304358953151) (lf 8190993956846249820172) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319065) (lf 112156897542149) (lf 140752388063326) (lf 1319065)) (node (lf 14161584323) (lf 9372080991117006307372) (lf 14161584323) (lf 14161584323)) (node (lf 1153043565163249824) (lf 103363489062924) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3178789) (lf 7305586271203111387150) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 8191183109130111352846) (lf 155655)) (node (lf 6641602578041397330052) (lf 1135020364117164037) (lf 140753059217476) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 918829989012013102) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022424877082640398) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384601) (lf 3539291) (lf 1044956069761875988) (lf 1384601)) (node (lf 130304812916909) (lf 139646903238768) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 1135006070466101300) (lf 52232238784583) (lf 52232238784583)) (node (lf 1657386792662171696) (lf 1022413883442593828) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812111379) (lf 3539327) (lf 140750106132512) (lf 1812111379)) (node (lf 1532083) (lf 1135019264605519900) (lf 1532083) (lf 1532083)) (node (lf 990910679371776148) (lf 963882477289128012) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303956185305) (lf 17181409403) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 1144008872278605868) (lf 8117504237917893689392) (lf 12550627475)) (node (lf 105016045559963) (lf 837764096207568940) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072797) (lf 9372062999808240975958) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 6789122472035066576908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3473723) (lf 1153035863346249742) (lf 1204363)) (node (lf 3288670247) (lf 1117010364392734806) (lf 140753059414108) (lf 3288670247)) (node (lf 15638012103) (lf 95664223240238) (lf 15638012103) (lf 15638012103)) (node (lf 1007659) (lf 1022425976996937748) (lf 1007659) (lf 1007659))) (node (node (lf 13624369291) (lf 3506533) (lf 999902481436360726) (lf 13624369291)) (node (lf 25841409253391) (lf 963864884028997660) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 918836586081779770) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 1022424878693253158) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 113258623778844) (lf 6789194542823244169252) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 1144031961552699420) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 1144026463994773580) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 1022431477910601798) (lf 2056379) (lf 2056379))) (node (node (lf 10805797007) (lf 1135002772535476270) (lf 7969849224932702535736) (lf 10805797007)) (node (lf 1564735) (lf 9298086849239174463532) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1144052852273938522) (lf 1827023) (lf 1827023)) (node (lf 3260687) (lf 7969786150348663422988) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3342661) (lf 7010483405318030360596) (lf 122887)) (node (lf 3154485291) (lf 136347495645189) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 9372062977818008420398) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1022438071759241238) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 3441009) (lf 8117396139432208695322) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 95665028186140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 9150548933142830039098) (lf 14027448465) (lf 14027448465)) (node (lf 8121131109) (lf 1022439173015715888) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 136347495137285) (lf 1153025969352065062) (lf 1677910037)) (node (lf 16577454265) (lf 136347495825436) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 1144027563506221134) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 999920070199853148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966513807) (lf 102263641817146) (lf 140750240579646) (lf 14966513807)) (node (lf 4228325425) (lf 94565517000748) (lf 4228325425) (lf 4228325425)) (node (lf 14832836817) (lf 9372081032898448162936) (lf 14832836817) (lf 14832836817)) (node (lf 3195163) (lf 1153025967607234572) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598033) (lf 3260753) (lf 7010591491709087449108) (lf 598033)) (node (lf 26941055131661) (lf 139646433263621) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7896134304032744914996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 127558583795738) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 3539321) (lf 8191147090228696973344) (lf 3288604689)) (node (lf 797232803100295312) (lf 927843783054671900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352197) (lf 1144016568390041658) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 124807321976894) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 918828891043889196) (lf 127555966730288) (lf 14563877013)) (node (lf 8120639541) (lf 9297942734051098345516) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 117654590013526) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 6051198665889813790732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422855203) (lf 112157702848517) (lf 1044943977952362558) (lf 3422855203)) (node (lf 1613893) (lf 810743597954924590) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1022431474018287628) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 6789122473134578204686) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 7231979438893234110478) (lf 548875)) (node (lf 810742502202318980) (lf 1144027563976278094) (lf 1153042464174211142) (lf 810742502202318980)) (node (lf 963883583378350214) (lf 927837186790375470) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136355079848104) (lf 127558583697422) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1138699) (lf 3277149) (lf 6493974572352735019030) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1144050653250650117) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1135006070466199604) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792527724592) (lf 1022424878559035428) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10403094675) (lf 139646903238663) (lf 8191210140623480274976) (lf 10403094675)) (node (lf 12550824083) (lf 113256409186332) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854576788) (lf 9371909871923351961676) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9445854497302812360920) (lf 1022439173955239998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888236557) (lf 927837189676056622) (lf 8117540266714912718896) (lf 18143888236557)) (node (lf 9224227824150620029082) (lf 7896125292435443646508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 136347495727194) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 8117288045344570212364) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153042460416114702) (lf 1597587)) (node (lf 3825606697) (lf 1144031961552699397) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1135002771931217966) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 1022439171136667668) (lf 1941731) (lf 1941731))) (node (node (lf 42334217805837) (lf 3424615) (lf 1153042460952985622) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 94565516541980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 7896134307331279798330) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 1022418282294476848) (lf 2007219) (lf 2007219))) (node (node (lf 12147957909) (lf 117656804573212) (lf 1044936279626022948) (lf 12147957909)) (node (lf 101716973625493) (lf 136347495645212) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 963883575995449422) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756252) (lf 127558584156230) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12819112087) (lf 927840488210939956) (lf 1153025970560024632) (lf 12819112087)) (node (lf 69823216705583) (lf 963864885103083564) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 139646433362020) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 1153018271025725452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3342663) (lf 1153009475469443092) (lf 1171591)) (node (lf 3959775243) (lf 138546787336197) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 7896044232040197341236) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 1022405086678351898) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593105863866925062) (lf 3539313) (lf 1153042461221421082) (lf 9961593105863866925062)) (node (lf 8781505959233624260750) (lf 837768490630152220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 102261427224634) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 140754334122032) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 138546786828293) (lf 846777896827027504) (lf 2214797333)) (node (lf 12819259543) (lf 1144050653250650140) (lf 12819259543) (lf 12819259543)) (node (lf 1549304248486510616) (lf 1144027563506303054) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 69826438225983) (lf 127558584352862) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 999903581619568790) (lf 1116994971095728186) (lf 140750777450566) (lf 999903581619568790)) (node (lf 175926021652528) (lf 94565517017132) (lf 175926021652528) (lf 175926021652528)) (node (lf 14832771233) (lf 1022398488668962828) (lf 14832771233) (lf 14832771233)) (node (lf 3473693) (lf 8191345237617185357836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605869320014184452) (lf 3490135) (lf 990895282047385620) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 8926396518) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 9298086853637220974644) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 1022418281220735008) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 3391869) (lf 7010591498306157215776) (lf 10805715087)) (node (lf 97318457376912) (lf 102261426962460) (lf 97318457376912) (lf 97318457376912)) (node (lf 14161584277) (lf 9372062984415078187066) (lf 14161584277) (lf 14161584277)) (node (lf 2040055) (lf 124807858847814) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 94564040146949) (lf 8117423173124600873008) (lf 1269787)) (node (lf 12416622761) (lf 7896017206044386557996) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 1144031961552732246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067261) (lf 7010429357724455305228) (lf 17249067261) (lf 17249067261))) (node (node (lf 8338730055520019054755) (lf 1144026463994478597) (lf 8191345265104976052286) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 7600896323561772761134) (lf 13758963909) (lf 13758963909)) (node (lf 811043) (lf 1022439170599796748) (lf 811043) (lf 811043)) (node (lf 3260711) (lf 7674584203072756809742) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1153025967741452302) (lf 1138821)) (node (lf 10847144904496058220550) (lf 117656804606038) (lf 8191345275000580702288) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 9298086850338686091310) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1022405086275698708) (lf 893027) (lf 893027))) (node (node (lf 2885902347) (lf 3277151) (lf 7010555464011580047382) (lf 2885902347)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 1144013269855240244) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 936838890701586468) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 94567060045852) (lf 1044943975939096608) (lf 14161207443)) (node (lf 64324987297813) (lf 1135020364117164060) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775721031) (lf 1117004865827717196) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302006923448) (lf 140754334236734) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 963865986829303854) (lf 1153042462697816112) (lf 51129237069837)) (node (lf 103916399665325) (lf 9150503889449974857772) (lf 103916399665325) (lf 103916399665325)) (node (lf 1576312102422495310) (lf 136347495743578) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3195149) (lf 6493992581253686394892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3473729) (lf 6493947549655459119124) (lf 106501)) (node (lf 15637749927) (lf 6711623685) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1144009971320258606) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1022405086409916438) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017453136398098436) (lf 3359083) (lf 846764701210902554) (lf 81000834017453136398098436)) (node (lf 105015240155303) (lf 810743593928343580) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 927843785336537146) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 1022424879364341808) (lf 2056419) (lf 2056419))) (node (node (lf 10256777027746147745798) (lf 9060433948) (lf 1153043561404153892) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 7517011996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9150548944137946316878) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653501) (lf 1022439175163199568) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966841505) (lf 98964972896308) (lf 8191291218610912624696) (lf 14966841505)) (node (lf 17114325179) (lf 9371909854331165917228) (lf 17114325179) (lf 17114325179)) (node (lf 17248805085) (lf 138546787516518) (lf 17248805085) (lf 17248805085)) (node (lf 3326229) (lf 1044936278015410188) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3539277) (lf 846773496901402644) (lf 139271)) (node (lf 12550774955) (lf 139647037456474) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 837768494254080052) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 103364428587034) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3473779) (lf 6494001599448057430048) (lf 1187857)) (node (lf 62125695688749) (lf 98962086723612) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586627) (lf 1144016568389943354) (lf 6107586627) (lf 6107586627)) (node (lf 2072821) (lf 1022425979412856888) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 139646432673797) (lf 8117396151526836600880) (lf 5972959257)) (node (lf 16577257623) (lf 7527055302971760164908) (lf 16577257623) (lf 16577257623)) (node (lf 1777879) (lf 1144027563506319438) (lf 1777879) (lf 1777879)) (node (lf 14093884496544365527102) (lf 7010402336126691033100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 963882476215304197) (lf 140751985410136) (lf 1318945)) (node (lf 1597507) (lf 1135001672419770412) (lf 1597507) (lf 1597507)) (node (lf 17248755873) (lf 1022407284762116108) (lf 17248755873) (lf 17248755873)) (node (lf 3211553) (lf 140753058758668) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3277145) (lf 8117423157731438084116) (lf 1646727)) (node (lf 97318390292645) (lf 138547391594598) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 963869283820683316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1022425977802244128) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 3506557) (lf 8117396142730743578656) (lf 11879456909)) (node (lf 3557187603) (lf 1144016568389681180) (lf 3557187603) (lf 3557187603)) (node (lf 16443449541) (lf 927853680135880780) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 124809066807384) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442059) (lf 94564711235591) (lf 7674728336952530599984) (lf 50029725442059)) (node (lf 1116994424494424216) (lf 810742498443296812) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810525) (lf 117655261200470) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1153002877862707212) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 113255738097669) (lf 1153043563148984382) (lf 55528357437477)) (node (lf 56630151028807) (lf 837765195719196718) (lf 56630151028807) (lf 56630151028807)) (node (lf 64328208785445) (lf 1022399588314824718) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375405) (lf 6789194530728616263694) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 1153018271159943182) (lf 286725)) (node (lf 95119098552483) (lf 113256543404037) (lf 8191291225207982391364) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 7896125293534955274286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 1022413881966198798) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1253521) (lf 3440987) (lf 1153029266679037972) (lf 1253521)) (node (lf 97318390243469) (lf 138546787516421) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 98962892341300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017433774) (lf 127558583844896) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 990895282852692000) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 112157031759900) (lf 12550840499) (lf 12550840499)) (node (lf 16443482261) (lf 9371873843126332932172) (lf 16443482261) (lf 16443482261)) (node (lf 1693419988130136120) (lf 15570796643) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10404369013426366930962) (lf 1116987273641295877) (lf 8191246178216592326704) (lf 10404369013426366930962)) (node (lf 11585104751532957909018) (lf 837764094731173932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1567303803656044572) (lf 1135024762163953750) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3416479) (lf 8191048000041778364428) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3359035) (lf 8117459183229922230286) (lf 1204359)) (node (lf 783718705347707014) (lf 117656670568534) (lf 1044957173836922968) (lf 783718705347707014)) (node (lf 13490512069) (lf 9150548926545760272430) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 103364025933844) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3391845) (lf 8191183113528157863958) (lf 13624254603)) (node (lf 34637904994343) (lf 837764092583575580) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 918836584605384762) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 1022418281623388198) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 112159112134684) (lf 1044957170078826528) (lf 29139004497941)) (node (lf 103916265447603) (lf 117655261069340) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 1135019264605732940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 1022439174357893188) (lf 1007675) (lf 1007675))) (node (node (lf 10478164982626875817996) (lf 95666437931054) (lf 936852088934760504) (lf 10478164982626875817996)) (node (lf 138551150198964) (lf 927836087949836332) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587351) (lf 139646433362010) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 7231916387398939181068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3227973) (lf 6493974571253223391252) (lf 1220741)) (node (lf 15637815465) (lf 7516930053) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1135002771931398190) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 1022425977131155478) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 3285391) (lf 8117360110635189665818) (lf 918828891447050372)) (node (lf 105015105904783) (lf 95663551791132) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226405969936) (lf 963872581550260282) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056518695862450) (lf 990888681689284656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 7516422149) (lf 1044936279760240678) (lf 14429642899)) (node (lf 12416606359) (lf 136347495743516) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 113257214591054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 1022439175700070488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966546575) (lf 963872583764852794) (lf 140753059119160) (lf 14966546575)) (node (lf 17114325167) (lf 1135001672419590188) (lf 17114325167) (lf 17114325167)) (node (lf 17248805073) (lf 1135043453861691504) (lf 17248805073) (lf 17248805073)) (node (lf 3293463) (lf 7674701295563557027852) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598021) (lf 3178833) (lf 1044931880505704468) (lf 598021)) (node (lf 12550758563) (lf 136348368306276) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 918833286070501428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1022435873004388378) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 3424633) (lf 7674638256163890004000) (lf 2214731789)) (node (lf 7583703057) (lf 1135006070465789980) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 102262098411578) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 127558584041528) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 891816092124102704) (lf 14563877015)) (node (lf 1107989974287171734) (lf 783720900007936044) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2040025) (lf 9372062995410194464846) (lf 2040025) (lf 2040025)) (node (lf 141304358887615) (lf 1152999579327774732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1319057) (lf 112159112331340) (lf 17181769916) (lf 1319057)) (node (lf 13624729795) (lf 7600869301964008489006) (lf 13624729795) (lf 13624729795)) (node (lf 1153043565163184288) (lf 124807187365900) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3195173) (lf 1153003977508569102) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 1044936278149627918) (lf 548871)) (node (lf 774711505958748292) (lf 1135020364721520718) (lf 8117504250012521594950) (lf 774711505958748292)) (node (lf 7896134315035445444742) (lf 9298077843139431333934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16644907208) (lf 936826794463068174) (lf 16644907208) (lf 16644907208))) (node (node (lf 1646745) (lf 3178845) (lf 1044957169273520148) (lf 1646745)) (node (lf 103915460010125) (lf 139647037456496) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1144013269855060020) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 1022418281489170468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 94567060045829) (lf 7674701306558673305632) (lf 1812127763)) (node (lf 1466531) (lf 1144026463994478620) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691476) (lf 963882477960216652) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303956185273) (lf 17181925564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 810743599364210734) (lf 8191291214212866113584) (lf 12550627467)) (node (lf 103916399648923) (lf 9150422824656682041388) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 9372081014206750490710) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 846764700271378444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3506491) (lf 1153040261392826382) (lf 1335435)) (node (lf 3825541159) (lf 1135024762163740677) (lf 140753059430494) (lf 3825541159)) (node (lf 14027399365) (lf 95664357457966) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1022431474555158548) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 3539301) (lf 140750106050582) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 94564040146972) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 9150503897146556252218) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 1022425978204897318) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931263069331460) (lf 113258757996572) (lf 846773497975144484) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 6711623708) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 9298276018015710412876) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1022435875957178438) (lf 2072701) (lf 2072701))) (node (node (lf 12819112091) (lf 1144009971319816197) (lf 8117423177522647384120) (lf 12819112091)) (node (lf 4228341807) (lf 9371873825534146887724) (lf 4228341807) (lf 4228341807)) (node (lf 2089183) (lf 138546787434596) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 8117360102938608271372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3162439) (lf 8117288049742616723476) (lf 188423)) (node (lf 3959791659) (lf 136348368306266) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 9372080992216517935150) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 1022439171270885398) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 140750106083354) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 1116988373152940060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 9298122885732774887482) (lf 14027432137) (lf 14027432137)) (node (lf 8121131061) (lf 127558583975984) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 136348368306204) (lf 8191246172719034187814) (lf 2214797335)) (node (lf 12416508055) (lf 138546787516444) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882073) (lf 113256543584334) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 1022439175968505948) (lf 2089087) (lf 2089087))) (node (node (lf 14966841495) (lf 102263507681338) (lf 140750643232836) (lf 14966841495)) (node (lf 4228325409) (lf 1116987273641754668) (lf 4228325409) (lf 4228325409)) (node (lf 17248788697) (lf 16845865059) (lf 17248788697) (lf 17248788697)) (node (lf 3244315) (lf 8191237151226128269324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335897) (lf 3342673) (lf 8117396136133673811988) (lf 335897)) (node (lf 24741897609229) (lf 139646903238756) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 927840485325258804) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 1022407286104293408) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 3187075) (lf 1044931881311010848) (lf 5436088337)) (node (lf 97318457409704) (lf 963872580610506780) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564352149) (lf 1116994970223247418) (lf 14564352149) (lf 14564352149)) (node (lf 7986798679) (lf 107764756799556) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 927836086473162757) (lf 140750106263600) (lf 12416458905)) (node (lf 8120639529) (lf 9371729710346070769708) (lf 8120639529) (lf 8120639529)) (node (lf 52233044189211) (lf 117655261102166) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099197104318) (lf 6493920523659648335884) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3422871587) (lf 112159112429644) (lf 1153030369009254462) (lf 3422871587)) (node (lf 11953832472922519257092) (lf 9297969756748374245422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 1022435872064864268) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 7674566188674247294990) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 7674701296663068655630) (lf 286739)) (node (lf 1368103) (lf 1144027563506122759) (lf 1044957172628963398) (lf 1368103)) (node (lf 963883583311200390) (lf 927837187595681838) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355079848104) (lf 140752723230734) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1006739467) (lf 3342685) (lf 6789122477532624715798) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1144050653720461432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 1144013269855158324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 1022425978070679588) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 94560953008133) (lf 1044939577892519968) (lf 12013707411)) (node (lf 1482805) (lf 113256543404060) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 112156897656908) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 1130525565012131902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521691) (lf 963865983540641797) (lf 1153040263674527792) (lf 51129505521691)) (node (lf 9224227824150619963546) (lf 918828888023990316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 138546787418202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 8191075021639542636556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3375425) (lf 1153043559927758862) (lf 1597603)) (node (lf 11342766245) (lf 1144031962022789206) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1144009971320176686) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 127558583746580) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 1044957169407737878) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169870) (lf 1116987273641295900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 927843783860142138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 103365904982064) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 6040027141) (lf 7674701308757696561188) (lf 810731505810817156)) (node (lf 103915996881045) (lf 138546787336220) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 963883576666538062) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065690716) (lf 140752723689542) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14966595735) (lf 98965106933812) (lf 7674737348549831868472) (lf 14966595735)) (node (lf 1432213954964701230) (lf 963864885774172204) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17114587343) (lf 1144050653250650212) (lf 17114587343) (lf 17114587343)) (node (lf 3227925) (lf 846777894411108364) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3375437) (lf 6493992585651732906004) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 138547391594586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 837768492777685044) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 1022407285701640218) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706443) (lf 3359091) (lf 1044957169676173338) (lf 13892706443)) (node (lf 1450033) (lf 918833285130780700) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 102262098313274) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 103366441852984) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410069) (lf 138547391594524) (lf 7305739412282139934768) (lf 3825410069)) (node (lf 12013854871) (lf 1144052852273938460) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 113257214689358) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529118) (lf 140752723886174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619568782) (lf 1144016568860000314) (lf 127557309005904) (lf 999903581619568782)) (node (lf 175926021652512) (lf 1135001672419688492) (lf 175926021652512) (lf 175926021652512)) (node (lf 17248788641) (lf 1022399588180606988) (lf 17248788641) (lf 17248788641)) (node (lf 3490077) (lf 1044956069225005068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187975) (lf 3178841) (lf 127555966500884) (lf 1187975)) (node (lf 11068532859376786292748) (lf 136347495743493) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323533) (lf 9371873829932193398836) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 103364831240224) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 3416479) (lf 7305739403486046912544) (lf 11879456911)) (node (lf 97318323159184) (lf 102262098051100) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832836805) (lf 9372080998813587701818) (lf 14832836805) (lf 14832836805)) (node (lf 17114783959) (lf 114361826566224) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437539397651) (lf 94566926204972) (lf 8191210149419573297200) (lf 32437539397651)) (node (lf 16711622837) (lf 810742496966901804) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 117655261184086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067257) (lf 8117234002149041668108) (lf 17249067257) (lf 17249067257))) (node (node (lf 1351717) (lf 1144026464464650316) (lf 1044956072580448318) (lf 1351717)) (node (lf 918844288368394372) (lf 7896044228741662457902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 127558583681036) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 1153011674090078222) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 7305793436785970806798) (lf 1204357)) (node (lf 10847144907794593103878) (lf 117656670470230) (lf 1044956073788407888) (lf 10847144907794593103878)) (node (lf 5973286983) (lf 9371873826633658515502) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 1022407285298987028) (lf 1007725) (lf 1007725))) (node (node (lf 5033385995) (lf 3318163) (lf 1044931880639922198) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 1144052852273938439) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945543) (lf 9372062981116543303732) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 1022439172210409508) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 95666437472284) (lf 1044949473497317408) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 1144027563506122780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775720983) (lf 1135019264605634636) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854496202495295672) (lf 1022425980218163268) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888187405) (lf 95666437832750) (lf 1044957171152568368) (lf 18143888187405)) (node (lf 139100906021045) (lf 9298077842039919706156) (lf 139100906021045) (lf 139100906021045)) (node (lf 1576329145188302934) (lf 138546787434586) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3244301) (lf 1044925282898968588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3522881) (lf 6789095454835348815892) (lf 172037)) (node (lf 11879653541) (lf 8926298202) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 95665028644910) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1022413882503069718) (lf 1958091) (lf 1958091))) (node (node (lf 112711552835723) (lf 3391851) (lf 8117288053041151606810) (lf 112711552835723)) (node (lf 97318524477583) (lf 837765192095219740) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 9150512904345811009594) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 1022425978875985968) (lf 2056403) (lf 2056403))) (node (node (lf 1252047977019793414) (lf 6711115781) (lf 140753058955300) (lf 1252047977019793414)) (node (lf 9002839869819446395028) (lf 136347495727132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 9298122896727891165262) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 127558584238160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403111055) (lf 1116991671687872517) (lf 1044949475107930168) (lf 10403111055)) (node (lf 12819325103) (lf 94564711612460) (lf 12819325103) (lf 12819325103)) (node (lf 14967087265) (lf 139646433362022) (lf 14967087265) (lf 14967087265)) (node (lf 3162391) (lf 855787292689154060) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3359055) (lf 7010555462912068419604) (lf 204807)) (node (lf 11611234443) (lf 6845923333) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 9150422829054728552500) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 124807187480602) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 3539315) (lf 6789194540624220913696) (lf 1140973581)) (node (lf 7583703087) (lf 98962757812252) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 102261427306554) (lf 6107586579) (lf 6107586579)) (node (lf 16980549813) (lf 1022431476971077688) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 139646903238684) (lf 8191183127821809025072) (lf 5973155865)) (node (lf 855785096216887446) (lf 7600842279266732589100) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885015) (lf 1117005965339525198) (lf 16711885015) (lf 16711885015)) (node (lf 115457101795695841518534718) (lf 7305550241306580729868) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214830105) (lf 963882479369502796) (lf 999920076172542044) (lf 2214830105)) (node (lf 4765294659) (lf 1144008871808729132) (lf 4765294659) (lf 4765294659)) (node (lf 17248690337) (lf 1022408384273760268) (lf 17248690337) (lf 17248690337)) (node (lf 3244321) (lf 6493920524759159963662) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3293529) (lf 8191210134026410508308) (lf 1187973)) (node (lf 103915728511147) (lf 139646433280005) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 9150548929844295155764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 1022431475360464928) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 3539325) (lf 8191183119025716002848) (lf 14026940557)) (node (lf 3959840803) (lf 927853678659469340) (lf 3959840803) (lf 3959840803)) (node (lf 14564237461) (lf 927853680270098508) (lf 14564237461) (lf 14564237461)) (node (lf 1693419988264583256) (lf 120958896332892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 94567060504620) (lf 8117450194722365145136) (lf 50031738724379)) (node (lf 1531963) (lf 9371756731943835041836) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 1117010363385954390) (lf 68725718605901) (lf 68725718605901)) (node (lf 3187075) (lf 5903651734897633214476) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 113258623877198) (lf 140753059168318) (lf 55528894341157)) (node (lf 56630687899719) (lf 9150422825756193669166) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426180) (lf 1022401787338113038) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391789) (lf 846773496498749454) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 7305739393590442262542) (lf 548869)) (node (lf 99517413499043) (lf 113258624057422) (lf 8191345268403510935620) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 918829987535618094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219110) (lf 1022418280012775438) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1384593) (lf 3473755) (lf 1044949472692011028) (lf 1384593)) (node (lf 130304007577765) (lf 138547391594608) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 98963563429940) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 140752723378208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 3473791) (lf 999902482107449376) (lf 1204243)) (node (lf 12148170915) (lf 112157702848540) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 963882476483821644) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 15571116220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426366930954) (lf 1135001673023848492) (lf 1044943977012838448) (lf 10404369013426366930954)) (node (lf 11585104751532957843482) (lf 837764095402262572) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1567320846287601692) (lf 1144031961552912470) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3514795) (lf 1153006176397639692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1153030365788028942) (lf 1335431)) (node (lf 1384489) (lf 117656804786262) (lf 1153043564893814872) (lf 1384489)) (node (lf 14027399367) (lf 9298122879135705120814) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 124807187431444) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3424613) (lf 891816090379272214) (lf 10403045515)) (node (lf 26941189316623) (lf 918828887084204060) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 918836585276473402) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 103365233893414) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 112159246352412) (lf 1153043561135718432) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 1117010363385823260) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1144026463994691660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 127558584139844) (lf 2072827) (lf 2072827))) (node (node (lf 10478164980977407000588) (lf 95666438012974) (lf 140750106329144) (lf 10478164980977407000588)) (node (lf 138551150198956) (lf 927836088755142700) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827031) (lf 1135043453861691482) (lf 1827031) (lf 1827031)) (node (lf 3211535) (lf 7305703363693911605260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3260741) (lf 6789122476433113088020) (lf 1351813)) (node (lf 15637881001) (lf 8926396506) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1144009971320356910) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 1022431474689376278) (lf 1663147) (lf 1663147))) (node (node (lf 918828891648401540) (lf 3375473) (lf 8191147086930162090010) (lf 918828891648401540)) (node (lf 131404458745999) (lf 95664222879772) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 963872581684478010) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1022438073504071728) (lf 2007157) (lf 2007157))) (node (node (lf 1761431) (lf 8926396444) (lf 1153022670817132582) (lf 1761431)) (node (lf 12819308711) (lf 138546787434524) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061472918) (lf 1117005965339344974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 127558584303704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14966841499) (lf 963872583899070522) (lf 936853188714823742) (lf 14966841499)) (node (lf 2089151) (lf 1144008871808548908) (lf 2089151) (lf 2089151)) (node (lf 14966988961) (lf 1144050653250650224) (lf 14966988961) (lf 14966988961)) (node (lf 3326231) (lf 8117423153333391573004) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3211601) (lf 1153018271562596372) (lf 204817)) (node (lf 12550758539) (lf 138546787418117) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 918833287546896436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554371571884) (lf 1022438072027676698) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 3288473613) (lf 3449251) (lf 7969786161343779700768) (lf 3288473613)) (node (lf 97318524526761) (lf 1144013269854748700) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1116994970223165498) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 140752723574840) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 783720902222528556) (lf 936852088397889584) (lf 10805780629)) (node (lf 1107989973884518550) (lf 783720900679024684) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777817) (lf 9372081009808703979598) (lf 1777817) (lf 1777817)) (node (lf 9445881521099734106334) (lf 5682263784414951669772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 112157031759877) (lf 8191237178713918963774) (lf 1335331)) (node (lf 14161600707) (lf 7896017207143898185774) (lf 14161600707) (lf 14161600707)) (node (lf 1153043564894748832) (lf 1022424876948422668) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3227941) (lf 1153006176531857422) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 1153022669206519822) (lf 155659)) (node (lf 810740302977712260) (lf 1135020364855738446) (lf 1153035867104346182) (lf 810740302977712260)) (node (lf 927851487757353094) (lf 9371864819434403758126) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16644907176) (lf 1022431474152505358) (lf 16644907176) (lf 16644907176))) (node (node (lf 1646761) (lf 3195229) (lf 1153043560330412052) (lf 1646761)) (node (lf 130304812884133) (lf 1135043453861691397) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 1116991671688265780) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510795824) (lf 103365099675684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422773267) (lf 98964972404743) (lf 7969849211738563002400) (lf 3422773267)) (node (lf 1466515) (lf 963883575726948380) (lf 1466515) (lf 1466515)) (node (lf 1098997070428668052) (lf 9150548943038434689100) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956054201) (lf 1022424880303865918) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102264984453258) (lf 837765197128482862) (lf 1044949474571059248) (lf 102264984453258)) (node (lf 103916399583387) (lf 9371783753541599313964) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 6845923418) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7010483400919983849484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3522875) (lf 8191345238716696985614) (lf 1597579)) (node (lf 3288670245) (lf 1135024762768031830) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 95665028546606) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1022435872601735188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 3359079) (lf 1044939577221431318) (lf 1155085)) (node (lf 34637770711055) (lf 94564711235612) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 9298077849736501100602) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 1022431475763118118) (lf 2007267) (lf 2007267))) (node (node (lf 10268876947) (lf 117653515763717) (lf 1044931881579446308) (lf 10268876947)) (node (lf 103916265447589) (lf 6845841436) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 9372062994310682837068) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 1022438074980466758) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14966595739) (lf 1144009971790233646) (lf 8191210153817619808312) (lf 14966595739)) (node (lf 8523341883) (lf 963864884297777196) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579599) (lf 139646433280100) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326223) (lf 8191147079233580695564) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3227975) (lf 8191075026037589147668) (lf 319495)) (node (lf 3959808043) (lf 136347495645191) (lf 3959808043) (lf 3959808043)) (node (lf 927853687049044106) (lf 7527109350565335220276) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389533805) (lf 127558583762966) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 8191210137324945391642) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 1135002771930857500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 9371909862027747311674) (lf 14027432081) (lf 14027432081)) (node (lf 8389566565) (lf 140749300326448) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 136347495137287) (lf 1044956070969835558) (lf 3825410071)) (node (lf 16577405095) (lf 139646433361948) (lf 16577405095) (lf 16577405095)) (node (lf 1549304248486510664) (lf 113257214672974) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 69826975227999) (lf 127558584336476) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 855771900466610318) (lf 102263507779642) (lf 972886383780364358) (lf 855771900466610318)) (node (lf 4228259873) (lf 1135001672419672108) (lf 4228259873) (lf 4228259873)) (node (lf 14832836769) (lf 15571116155) (lf 14832836769) (lf 14832836769)) (node (lf 3277083) (lf 8191291194421656813580) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598041) (lf 3424599) (lf 1044936278552281108) (lf 598041)) (node (lf 26941055082509) (lf 139647037456484) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 927840486801653812) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 1022408385615937568) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 3219847) (lf 1153018272367902752) (lf 5436219409)) (node (lf 797232803100295312) (lf 102260621656092) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832787653) (lf 1135009369001164858) (lf 14832787653) (lf 14832787653)) (node (lf 17114800375) (lf 124807724630084) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563942553) (lf 963864884028997637) (lf 7674701315354766327856) (lf 14563942553)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 1117010363385856086) (lf 51133398212635) (lf 51133398212635)) (node (lf 9408965512754617893054) (lf 6789068428839538032652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 1117004866700378188) (lf 8117504245614475083838) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 9371756733043346669614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843875) (lf 990868890479984652) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 1044923084009897998) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 8117423154432903200782) (lf 548883)) (node (lf 56628003282983) (lf 1144027564110495822) (lf 1153043563685855302) (lf 56628003282983)) (node (lf 1646665) (lf 927837188266770478) (lf 1646665) (lf 1646665)) (node (lf 136355079848104) (lf 140754333843470) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1812045835) (lf 3162463) (lf 7010483406417541988374) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1144050653854679160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 1116991671688364084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 936838889090973732) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 94566925828124) (lf 1153025968949411872) (lf 14161191059)) (node (lf 31339638579237) (lf 113257214492700) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721043) (lf 112157031874636) (lf 52232775721043) (lf 52232775721043)) (node (lf 9445854497302812229816) (lf 127558584090686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15944730714125) (lf 963865986695086126) (lf 8191345257408394657840) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 918828888695078956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 139646433263706) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 1044923083875680268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 140753058775054) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1144031961552699399) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 95665028628526) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 140752723279892) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 3506535) (lf 6493974574551758274586) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 1135001672419213340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 927843784531230778) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 124807187660848) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 8926216220) (lf 1044949473765752868) (lf 1237015)) (node (lf 6936804533563976614036) (lf 139646433181724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 963883576800755790) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 1022435876628267088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819112079) (lf 98964972798004) (lf 7969885253729721565240) (lf 12819112079)) (node (lf 12819325103) (lf 9150548925446248644652) (lf 12819325103) (lf 12819325103)) (node (lf 14967087321) (lf 1144052852273938532) (lf 14967087321) (lf 14967087321)) (node (lf 3277077) (lf 7010591487311040937996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3457357) (lf 6494001592850987663380) (lf 1368199)) (node (lf 11745468587) (lf 138547525812314) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 837768493448773684) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 1022413882771505178) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892968591) (lf 3391859) (lf 846766900636844064) (lf 13892968591)) (node (lf 26941189365801) (lf 927840484519739420) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151171) (lf 1116994970223067194) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 124807187726392) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 138546786828295) (lf 7674674293757002055728) (lf 5972893717)) (node (lf 12819161239) (lf 6641611587432091074604) (lf 12819161239) (lf 12819161239)) (node (lf 12691900403601495359512) (lf 1117005965339443278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 17181769955) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581619536014) (lf 1144016568994218042) (lf 140751448539216) (lf 999903581619536014)) (node (lf 175926021586976) (lf 1144008871808647212) (lf 175926021586976) (lf 175926021586976)) (node (lf 17248755921) (lf 1022401787203895308) (lf 17248755921) (lf 17248755921)) (node (lf 3522845) (lf 1153042460281896972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253511) (lf 3211609) (lf 140750106034196) (lf 1253511)) (node (lf 11068532857727317475340) (lf 136348368306278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 963869282344288308) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 124807187529760) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 3441021) (lf 7674674284960909033504) (lf 14026940559)) (node (lf 1466419) (lf 1116994970222805020) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 7896134317226884448332) (lf 16443482329) (lf 16443482329)) (node (lf 2089207) (lf 124808529936464) (lf 2089207) (lf 2089207))) (node (node (lf 50029725442067) (lf 94564711235589) (lf 1044939578966261808) (lf 50029725442067)) (node (lf 16711622825) (lf 810742497637990444) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 1135024762163855446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249050873) (lf 8191020978444014092300) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528357404707) (lf 963883578881130574) (lf 1153042463637340222) (lf 55528357404707)) (node (lf 1630279) (lf 837765194242801710) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 140752723214348) (lf 1859747) (lf 1859747)) (node (lf 3326247) (lf 7969741115451901263886) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 7674728318260832927758) (lf 1335429)) (node (lf 11342766243) (lf 117654589980677) (lf 1153043564356943952) (lf 11342766243)) (node (lf 5436416069) (lf 963865983809404974) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022408384810631188) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3342687) (lf 1153018271696814102) (lf 9597722763)) (node (lf 1433647) (lf 1144052852877934716) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 9372080995515052818484) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 127558583877668) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 95666571690012) (lf 8191345248612301635616) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 117653784674332) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106488855) (lf 1144026463994593356) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 1022431477776384068) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521685) (lf 95663551791111) (lf 1153043562209460272) (lf 51129505521685)) (node (lf 139100906021037) (lf 9371864818334892130348) (lf 139100906021037) (lf 139100906021037)) (node (lf 1576329145188302926) (lf 139646433280090) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260685) (lf 6789194529629104635916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3547567) (lf 846761402273316884) (lf 303109)) (node (lf 12416524453) (lf 9060515930) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1135002771931316270) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 103364160151574) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3457387) (lf 1044923084815204378) (lf 774698310208405636)) (node (lf 131403519221927) (lf 918829986595848220) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 9298086856935755857978) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 936845486160740400) (lf 1859795) (lf 1859795))) (node (node (lf 1252047976952643590) (lf 8926298140) (lf 8191147093527231856678) (lf 1252047976952643590)) (node (lf 9002857884217955877012) (lf 138546787418140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 9371909873022863589454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 140751447810128) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12819062935) (lf 1116991672560844852) (lf 8191327247407931654200) (lf 12819062935)) (node (lf 140200551866543) (lf 94564845830188) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967054545) (lf 1135043453861691494) (lf 14967054545) (lf 14967054545)) (node (lf 3211543) (lf 990895281510514700) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139269) (lf 3440975) (lf 7674638249566820237332) (lf 139269)) (node (lf 11745452195) (lf 7517011973) (lf 11745452195) (lf 11745452195)) (node (lf 59929625468941) (lf 9371783757939645825076) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315497005) (lf 1022424877887946778) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 3252619) (lf 846773497706709024) (lf 2214731791)) (node (lf 62125695672361) (lf 98962892029980) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 1116994970223149114) (lf 1761491) (lf 1761491)) (node (lf 2007221) (lf 1022435875017654328) (lf 2007221) (lf 2007221))) (node (node (lf 10268893333) (lf 139646432673799) (lf 1044936280431329328) (lf 10268893333)) (node (lf 1107989974287270054) (lf 7895990184446622285868) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711885015) (lf 1135020364117442638) (lf 16711885015) (lf 16711885015)) (node (lf 141304358953199) (lf 7674485122781442850828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214830097) (lf 963882476215304199) (lf 127558114312284) (lf 2214830097)) (node (lf 13356277955) (lf 9298276000423524368428) (lf 13356277955) (lf 13356277955)) (node (lf 1153043565163249872) (lf 1022413881831981068) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 3277089) (lf 1044916486940033038) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3342681) (lf 1044939577087213588) (lf 1253509)) (node (lf 97318390292621) (lf 139646903238758) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 9298122882434240004148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1022435873407041568) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 3359103) (lf 1044936279357587488) (lf 11879587985)) (node (lf 3959840787) (lf 963882476215304220) (lf 3959840787) (lf 3959840787)) (node (lf 16443449493) (lf 927853680941187148) (lf 16443449493) (lf 16443449493)) (node (lf 1693419988264583224) (lf 124809335242844) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 50031738707987) (lf 94564845453317) (lf 1153029268558086192) (lf 50031738707987)) (node (lf 34638576115739) (lf 7527109346167288709164) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398229021) (lf 1135024762163871830) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 6493947545257412608012) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 113255738097671) (lf 7674737355146901635140) (lf 88253503491431971867082756)) (node (lf 56630687883331) (lf 9297996778346138517550) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604257418382426148) (lf 1022405085873045518) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440941) (lf 7674638246268285353998) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p40837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a9cec6bd0d5a143295bc073256e21ea9cdc33107494e6643c88df10d11e4e0398793118a21ec2ac539780a60b4a3f3c8df0fcd4e565368a6f01214e4e91c83d2a72305c4048538f8aba150a444c6eb0b2a13542b98889114220b448483870c4e1d729c6c5971a794e2e0a7815d0a4d4e261c392f30af1144e11781fe8a17142c3588512a70f0f9c1ef8508a70b197439a532b8e521a0499552f3905e20fc44552c98e4e4b22437c8e710dd22ee317868925e622ea431c8a110c54c9633685950dd64c929c1c103012149fe392817d0afe49fa9c0c83f105d22d646788b4a6ff0b6415a48ff91fe20943abc7210eae1a841c1537da4ee23c29bdc68b05aa0b2a31ac6350c620f1c91853798e561d14359839090bb240442e52d38bde4b4a9bbc6e90ce61d529bac4010c094c169409304a6e748bc9b8c24306f54dbe16c83d6a6db111423d536b886202429b4c7d90f9323b43e45367a56e01ca9b2c2410c29208644e8820a6c71354293534b8ab64d2a9b0c72b077e1db23c5c78b0ff54d7e9668754a6bb19b43aa48bf917e18ba479c6f50ecd1e163c288f2a6b702cc7e9535989761a3a966c5810e4623fc481878b0f0a23c444192cd0c3e1cd2984c26126114d5e0ca83d6a6ab05cc99f52ef8e4610f432d92eea6a7098432453518e5609841df86810ede1ae41cc534f81ae12ca440c72325022204982534d84b64b3a9a5c4df0a854a0e3958261077e1a041c886b90edd220644087550f161a54941534992022202982c7230aea15cc31293048eb71c843ad53478cf21d6a9a2c8f311ea20da940c71f11fe240c3c5878511e2220c940524d8e5649329a1c267031a4c061dc9300a6831b6c28652cf8e560c2c967533f8e560c2c1dc8392a67b13842718036a677051c0e942f1a576201a176c2f1010e0bb299cc72b077648c299bc72b07761dba99ac6f9028e0d9a999c6f906cd151e0a385418a8e1adc2a05331889a112c01b472f8e421cbc997d2dd265b1c8437486730ead182e2f7860aa6570efc3b45329878a1da2993c5f704494c969218754a6471e2c45d862ea6431cdc98fc62f11e2240445d531d90b2228440147878f0e222298dc581262d4c2618581730e564c2298cc65b0afa4c5e2cb8721262a1cbc478878b110223fc93153158b2e10fc33c87210d2a1a643aa92730ae14c4e47a8882a62311242238036a4e749cc441530f873e198c14a530d85760bca985c2e10d154c261de8398a60f4b6448253058d3e1d52981c5f50bee00da980c72b06160e6297fc6eb0b321d5242bc8cf10ad1d262c686610e914bf632984bb087602cc23252fb8d164be647988f511911df63be87a501994bde91b88c6a5eb137c2a252d58ca64b54345880725e7240446352f18cca4a6a977c9030f0a220c47f878b11e215f439786990ae14bb633692eb8e421d5a974c2e10d1d4b9e88b9081033a3f2a972c0d725c709841de82cea5c3098416752df8df2051c1b052dda57623fa96dc78b11e21cc2406c6c30a911e263c4880ca5b3239c45952d7849e0aca96ac24b05b60aca45ec8bd0c5d4b4e200860aa5a318bc44388cf117d4b3e1dc8390a4d749ac3ae52cd8e4616042b886990e651d563908754a59712e434452c98b161b6c3a152c78ae21194961d2c311014b1647f92c392022152960c17106f54afe12782dd05654af644092bb920223c2405c8cf10154ae640588cf120d4ade462879282370c3c362811b06c14ad61ef840e8683011c11a81ef041d0cde19b86b3068102fe0218289017d4ace3d9818791de1f6a0c2c187001e061208bc117022a1b12958c30507214abe1818360a55b0114181830f02694aae022816901214aa60f7820ca54f1b7c19d52a580b20f94222840ca54717d41fa52a1846e08d414a529f9cf6106c73e529d884a109c23d529b8e56096c324529980ae08e40485297822604d294ac11302d204d2949c05908560242948c28905e94a36021928ca51f0a34943528d82260ccc09a528b8cca0a52944c4350e1a1852943c043017d1f9647787e4a50b004400081ff0cb2080a426c8ed109913362668090a50723c439b52818ae615d434c861f0e6d49fe1c486a70aed49f621a8090a4f723c43c5882511aa0e0c31486a88c37186c31086a9070623644738828a4f31a0c25b45618de2158429f52779202209293ac1bd06cd49ce3c28902a4e3051c0ec526f881600da928c65f24a149b639083b30cf6093c3ad926ba4ae0e1a934c1470a85499e182833ea4cb1be436252638e4219e421f87550d3e15c2930c24d070d497e48583d7107b1e2441e525d86161b1292dc7350c420e0a92cc6d10cba1cc2929c72b06160e42413c72124a61e2c478924b104e1e1448187590eb61a5430c8730a4970e1434d924aa4af240c92ac8f5104d494e390882511fe0e143508758a4a302cc13b524f85f20e0a926c30b04c20e42925c3870c421cc2924c7211102220c3c5878511e2240c39786190ea9491e3d288ed10c91a8e390875912061e14441843d0cbe49143518570a48b1c8433d824b0eae490e3178903117b23d445e52418d92196c398523f8dce48f6366836b0e0148ee16c867b07620f4c3ab9239906a48de48088fea46b1b6c3a5523387ca1052918c6f70edd3536335866f1a9948be042808b05e9183e127824d16d11836306808f0c1d) (ReplayFast.packedGroup 6 0x4aea45fc72524c1144e01f8512915f1c7c9c248a581f64a42304c5ef0c110e1e39283868bfb17b42fe4127807a049a302c5ef0c09080601f8200840700fc10141ff807e07fa1f6c04107d90fbe02083ee817300ec05c40b5807602d205bc03b016d02ee01d80ba8277013409d413f809a04fa09ec04d027904e60268138825700f409540cb8096032a067c04b019d034e02580d281a3012c068421b809e086a10cc04f04310876027821c825b00f40964129807a04a2202c0510809101e02884068807014420147598e421d623fec8f50ff9228647a88a48ff324043fc486b920222ba423c8c5108d1fce46287f28fd323143f4479f918a1e7a3d5c8c50f552146462886a909f2314428479591be1e523c0c8df0f01211646f88448fe3237c3f847c191be1f023dac8df0f6920fe46f884e903720fc40d4805907e20123ebc83f0fad21ce450887290b3228442c47d591421f52453c8cf117d227e46788cc913b239c472481791ce205a44bc8e7114d20ce419889e912b20cc44a484b9066212a43fc83310fd21b6419886c90a720cc4294301913a0c023fac89d0fe91fae44e87ea8eff23bc3bf488f91de223a421c8ef10851f2e47787ca8ef723b43bd481191da225a3f6c8ed0fd91aa646e86a8901f236c35447f991aa1aa2317c8c30c5d1e5e460862e860320441804795901e0c0212ac7f904a901ce3cb80728f1f1e54039478d8f1e01ca3c1c78d00e500663c180188f031e0400c477f8efe0062935c3b30cf61c840be824f24d550d633586078bde181a441c90311ea220c2bc53478e424d1a1c1c72507050e16392838487131c941c447378e3e1cda39ac71f0e69490638f92408ebb1c843ae45758e4615d22bcc7230af115c639185708ae71c8c2b945778e4615da2ffc5ed0bfd18062f686008c0717b430143e580b20f92a0cc5f528314d86340936091e71ca447940bf81f602fa91ac72724694ad602c92b4a61f096c98752e58d064b923a4c7270e914bfe33c92fea5631cac95852a9846a4aa294ac04525294a5e0229296a51b05a49465289848e4a22a19c0a1251d089602b822488230164208441580b21052207c059081d103602c840c88270164209523380b248ca3b5c7290ed51da639487688edb1ca43b647678e521d9a3b7c7290edd48c63949230841b011c10643998e560e623a3c7270e8d031602180c48183010c06041f38bee07ca1f4c5f507d104d6022813481b3014c06c40c38086030a063c043018d082e023820a8427011c109420f808e083a108c04704210fd602483f487231cac1c843938e560e4a1cac72b07290e5e3958396a4b31c7c92c474b8e4e1d2a3a2c7270e891d0e3938742a8431c7ca10532780ae4c9a951c04925451dee3bd8018a86350c416e82e116d550c662282d917b550be20885f507ce1b12a16c6c5024202b2a15c64304ce099436284e589ca139c01b40ad8c8602b29e0c15700824f02056c641015a4c0a227c0330056113aa14c6730c0d0f961f2840ea84f1abc35a8712a84b19640fe8272a8470c2c1dc9334a8431c8c3908daaa83f01642a0541d8bee190c1078296a4d31ba43758d7ea297169c934501ba0360a9c8a5541586f25052a0dc6f10dae157438b53d18cf619cc61f507b89be143a38ec6d727a11c6e38d86ab0e393f1e7e3907b033a4442a0cc429085e0fa22b5c5690ad5505e0c8819d1f0550561bb8090a827504c0cf81a11eed504e844819d1fa550467c7904b03464442a07c5e9035e177a9f9c6f306f205041b0482f905e20fc9f952db8e3e4b6aa06d2371145502e12793ff87664ffaa04c57b1049501e1b4831ca7ff19ec47fc71f11fd2096022804927fd1e2e3c58824a80b1b3c32a87318e3e1cc2a01c6ef2655500640c8801919e20029ffc5650a154ff60cb8e52a7f71b3c32a932ea7f348e41ea47338e3e1cca927c24f249d09f613e8648a57713542ca857291ff1cc495d88fe90c3233c43050bb8b2a1d527c0cf811f1a065c85d4f81832206747c052dba5b620929fbc8fd107a0f4a997c71f265e1cc2295c52b0d894fbe0fe93eea7eb0be418e53f392164cb29f8c31d115322a44678818a7df1b4c2f6865905b2092c2ff8273114e239c3ff53eb8db24faa9edc2d927b54fb61d2829aa7d70114023830327d5201e4808806a7d70dd419e53e983fa3a429f3c2291d614efe9df8072a7cb01cc9df80baa7c709841db82d2a7c301f404082eaa7bf18fc14b53dda4ee20d29edc24b05654f662af871291671594389485f9166239c42f53d786160d7a9eac55d0a7d4f4e46788a8a7a31594287477d80961df2066c04b01994f3e33986048f23237c3c880728fc321b40f088330fc14e7e039939f03fd4f3645388e711ed4f2e0b1809085770aec11253c990ea1ef647687bc8ad715ac04853c7916a221a9d4c16d2751235e47a88d70d514f16246851f13f14ece0f093b30f814f069e08129278721dc3d9c8ef0f654f062108558a77f4ebc3c7479b821204ea0c3c1870f354ef602a805706cd4eee36988d991ce2364354481591ea20529dcc7a910f3237c43c53b78fb21e9647687a4a76b21e49d9c8df0fb94e369d9938d1ae14ece2ca85991a914ec643393af91de1e6a9d6c14706c54eae0b793a981fe02429d3c3ab06bd4e9602a805706c54e8e2198712a7430404048539f8fca)) (q (ReplayFast.packedGroup 6 0x138ca21871690372b1cae683eb2b96180c28688ad0246206c19082f72b3157363638ac70d9e1b2c3698acf159a2aec2b28777296d572e35b84e10e26572621883f4ab8f142428586b706621c5aae2c66d075e54c2ae1c3af049a54b2ae0c40125fe16644838861092956fe26f88daab7b1e1c47d8734a7bb4f741e955bb8e521bdcaa748d190b22342adcc24d070556de1268aa0ab6b1dcc96455b38cda1b8cacb92eaa6db131c9b655afa80a56baa2ac907120a4f4c44e85ff0dfe07d4a2a55b1ab42241aad7d5ad0b0230aaad6c64f0e6956ae45088c8aa4b549448255a98bfe1bfcad3c8a111c553069e994c0ab4b48dc97555a3900a234aad0c89f0d15567e35b8718ab3b1bcc1ba92aeab3748dc3aa55998de61b12a55c72b2955565e97b8688ab2b11143419574ab27005c007848d019a100c42987aeab2356243c14485821204aa23ec4850c6e11f23f0c0ed0fc21302ac7c0ed0fba0782ac6c0e50076054c09687b70f3e4d9c00480b6ab17214c3fb55898f7a04e2237c46f07e9561e31c8647090156160ce8128896b042c0c88128895f12bc25a558387da212c3d155818dee0f1c3b554db8116536aabfc139002a0862abec2f30486091438d557b8856104aabcc6ab0d6e1432abbc6310c7a1202abac665296155ce41a83d4aae31fb410c556f8e221852ab6c0990ef954a63279528aad7193cab4c6d10e61559e1819526aacb1bdc3b9876a901b1be40a3880d2669558e1ec868b113e20eaab0c6630dba1d2aaafc46908ea19221b2c231007e01340a7936686bb0d9435c835caabb147c09d555b89d613ec36255598942036208ec11d01420e340c75557823a1b12aaac55b28cd554e0848128aaa304a4a73879aaa9f0c0c362554d865a04d23d0c06f00d601c40ff87eb0f721e84093800f0169552e1a883450d895526a6e8128aa8f1eac44d554581420302aa1c7bd0275550604a80cd016e54fe9d787a6aa7b049ca73813aaa770c3c01b5539812a033aa9bd5130f511f36086818302761f043e6553583061f243cc4757a46e49dc3ab4837906e20d492a92370ead54ce36086b506c554c6392952f114e20ac4838756aa5f1a74352952da5d649be92b8382828b1394a83853f028a49baa95c23d041d54a697d8736aa4f1bcc1af536b80924daaa92c89d0dfd52062ca9480aa471b7c99e850eaa434f342fe551f8d420e0aa8ec10d0271546e07080df21c954660b4833106f5545e04c80ccaa2b03b40718fe8aa271f0409c55118b2a49aaa87c4231e7954360f4821aaa1710ac30955098b121782a83c4e50a855416374932d260e2312a81c6c30a8554060908036a9ff093c15a54fd884a493aa7dd44b29f3227448254f783d207faa7ac285041953ce395830b24c953c696e8734a9df0c2ca6c54eda5ba1ccaa75c0f9018d53a609394e78f661efaa72c67b0eb9538e36e839d060a1d1431c8396a9c30c2c1b0532b877e098499586b90731537e3648732a9970c2c1dd94cb299953763cf87b6a9b7021417954d9876e09841cc54d7887a119aa69d36729a553569e48554a9a721ec2aa54d18cc60e7c3a254cf8cb61cd2a66c6f707761da2a65c63f07315326127923aa98f198c3a254c58dbe52de37994b6a9871b7c36254c183ea17faa5fc1fd0da617faa5ec67b0eb552ee36e874491ab1bdc34088d4a9731b9446c54b786ea1c5aa5ac30306ea0ce2a59c257059d52c612b8648a95f07f418e549b8cb6526aa56c6550cba2f2a459c6ef116552ae182942b256152a621f867d093152463b5876d0d725242a53c6ef0ed5529632e8736987b19ec61e54a382fa2222a50c6d10e6d527e1f58466a93b197413953298cb64ca2a4dc65d173152661828392a5034a043ac525b8cfa496aa4bc43f087a33faa4ac6d10e65524e3fc88f0a92318fc1c8548f81120fd2a46c3f10a11522e1ce874aa9131a0c3245487913a20a2a42c25b0721520e18286c4a9031b8c364946ea8ff19543678736a8fb096c958547b84ca099c99e547981464a1aa3bc207052951d60b68090a8e71f540d254718cba1cc2a37d2490ae2187c312873725ba1d52a36c83f10d151ae91b85710c4a1d52a34d2dd0e61199e3338648a8cf0f7c206546589be1422a31c3f50a11518608b83270269517e9898570a8bb0fb44258072a8b710a42158712a8b321ac470545791ae240aa2ac3690671514e3c288e2a52310ec9485451898e16242ef544f8996179aa26c2470c21512e36586fea893091c30a54478f1e1fd410c54458b161432a21c169026951061308390a87f0be41c2543d822e04d2a1dc77f0f4d50e63de8782a86f19843a15429898e111425654178dde1d9a9f2c23b05954f3e34088f2a753196c39b5389a57a1cca9c2c6c926eb196c2be92d526534af439b532590c2221a990c6610b1e1d0a96ac4d50afa4b1e21e8570a57716a43b352918e3e093c990527f848a1842931c43f0ae149861228614a4b7092c45344af8c7a12ba927c3df0821492e01d93e4a4771c949c4514b8e424c92480c723258d23d638f925a91df10f493f48898e4a222230ec2db25a9186e30e861a91db1c7c92548e78e4248ea472c6ed26e9237e2cb926291bb17bca1448db8df2452a46ac7292651233e0cf9416919b1c94927479b809a1e6a462c5ef279d0aee02b82ba9187090c9d448c18e42) (q (ReplayFast.packedGroup 6 0x104404080792ce61afc35792a3017a4c0c28681070226044479e84231c9a054409c87c710fe5a042a852a382da0dec04786bf0d5e4a8c28456798d5e198cb3c967d2d07176c2e78742acfb198c35796792cfe59f4b3a87770c1a3cf2b3fc5dd0ba61d0ab3ec663259259f4b3c83a10d6a1afc357873d0eee1724306850d0a12059cb159297026a150c08394fd2cfe057472684232d061f1c43f85510a3a3d4a726c63b0c8212e42568e4d1c8a122c28d8d331c7215b4725568382765a0628e851f1e6159fe31d8641097212b435a86bf0a863d0c7a28e491cca3cb42b6848b0a4634ca9e4c13b27921542a36c51b28d959e6b3c967d9dce1ddc3068ee4acf703749b35679acf23d5cb3c8e8502b20e84331873d0ee659ec022964d2cfa59fc1449646acff190c13482972cfe37d2b15c15f2c5559fe07280452cfe39ac94b811300ee536c981829f0126029c05a8e130f321e94065567f81ca025c05a8187830e0782b3ec5f70682083c045962b2a6559ee7a78e850bee38d40cf967b2caa083c11e9646acf72b8456f8add15ce0f441e6866b265a1934ad85679acea59de3bb860caceb198c9645673848e184c046837aace317dcb20566fa4ee204ab36cedd1db211646f0566b8d7e1abc284566989fa04d423d966780560302b32c3412a65598e028804d1c8959860158134acbf1ad435f85f50a8a150c24e840eacbb17dcb2dc241041d5966a26927f1da114be2fa852f0821247648e891f012111b62369657885a0fd29d2c6b50d824e92b1bc0452c6d595674f8e3506323b92b29c9032ca349541c2564f80f601e4308564d9e9e3a140ca819f2c7239ac71a8077252d592e30884310a115926b248df1033a38c2b24c19f0342374ab23cee507a23b32b22ce811dc20f4476356399e9e0654b1c564382e20244121823f052d4e8e35a86af086a4e8aa2dc6b50d5e516ab20c23f041d58fe7398e6d0632386a768ce871dce0f44768563d9e623d1428f8e4cac771afc357850cac7339ac7a7819f034238d46fa9637822658d60509302ac6702340458610ac6319fc2da9230ac5f19b437192eaa9ab0dec37d94d50275385e0268e171fc94ade95b8550a8db108c245840328da1302b16c6310c720b3ab14c84f10f5542e18c81351fc1385e0278ff900a2409c02a835b06aa0d3470b941b2a15385e0278ff900a2409c70b86d72a1740dc11d950a9c2f01448138e172c5250bab15c111026958a62159036ac4f0dc4411887f0ab114f6423887a8a7314e429e86c4ac4b1f6c3d98126ac4707bc10556218db64c82b0fc31104ca0e42b0ec1670269586e0b59296ac331b2c2fe561780aa014c0ec561589aa15e2acdd59b11c1084e11f8212ac271e14a0254d18daa5342b08c50f08ee14323e7c7ab0f9d58361ce94baa987137ca6156098de60d82b00c1732bf715e43c3890925fd57be4818785280a2b1aa11d423159523962f788e4a8472b14b0095fb2bde508c568867f1582164cb065605a57a15dab00d5fb0b225822afdd5ef0d6e508c56896052bf623c49a495ef0d86134ca118ad1123a247c21f857902e651ecb00560f8e6e4af4931560d89be2b0ab05c89f26155826af786b728464cdc56855efabde2b22afdc81b159e193cae68730abeb51c497c930aabdf206c56795fb1586508c56885ad2c1257d433585ef2bde2392b04d4230dee2b42b03c73728a61bf2b02cac12c0719fc2d49336a57719fc3ba92baac030eec1cc55ff8dee4972afdd42315a21694a118ad12bfe0eec37a95faabff508c56886f52b9a2b34aff8ac90cd60c2c1dd876f0ed618fc31d839129e61ce4567864f0e6223e447b88b5113a181437e83f70a9614faaffc6e5159157f6872910d079643daafdc7750ed557e643588f0abef23e444f8688abeb2b0433f9336a8472b1440d8acf0c9e5734398866d11f223c445a923721762b0c56486e9284542ee37590baabe71bcc92e55ef8c9e5734af788b0a847237410a9422abe351a43aa55ef8f0a1cc2af6c6610b1e48d2af5c6d72bd3137ca79525d8e564972af3c905113a1bf2af2d38112164baaaf1cac30b2a2b12af0c6df0671577ead385feabbb19ac98555db90362b3a2a3c5b10a8d576618186f906c1575ead386fcaba31bf4a2c860490371b6c40d55b7a5d6189c1c1481b90362b12a55c6ff27eb22744654abb85c209ca550c36b27e9206e40d8acd2ba21dcc5688acb2b6e2af4aeb866d15764c2c550839f2ba94c2e329930a95771b8cae6891d123e232c463889d246e1bfc3aa92eb06d616541d58abb15860e7437c94aaabaf19b437195cd0c72192c331873b15422b1c170868b1196231c44b92370bfe4bac0fe83ab25622aeaadbd5d115961dcc568866d10362b3437183af25d6241c44f95b70c96198c9858aa0ab6f57443b98ad110362b343718acb0cda0ebc975890324aa241444e8907113e573437f836b1576575cadb95d58b161d2aadbd5d5074256daaebd5d115961dcc568866d0c3e10f43458abf05c2163455083a10e9557561d795c50706194c17c8aa107422aea1c0c6290702235aae8cacb10364b24331860d2ba1574e99187faaba32a8417682e12341573ea7c92eaa96f0dac17c88d711c61bfaa27c1e5289d206e3bb93210e4e162c2b292c90c66192c3318aa1158e52dc55d81fd10365666284850b0d6e) (ReplayFast.packedGroup 6 0x1884a96539184864e422a9c23d050a0bd22a7c54f00de154abd6c42301de1e0abd5c0fd018d5ea6330874aaf4f109c24e84128a0f10c430944f389e6141c36256298a365e94b148550af4b146c2458402af47023c04482f2af4301340a88790af3f023c04482f4af3b07a410040d1891e0342bcdc63709655e662af8540af2f042c0ab819902515e5624784c0af2705743c8400d808221143c8800d07d95e4607d9754af1f037404a848f2dce5e3692384c0af1718fc32384b6af130c64096578781fa11ccaa2578588ba5502bc1c7b702555e0607b80d8818703f4061527d848a49f2bbfc0ab0152192224fc49f081d5cce07e9732860f0c1c01b44618cb610f42be8460a74305849d0453d8a7a0fb2a41c72b29055df61b5940528a6512abbdc30706124cc2bbcc43b08c15dde97c868eaeeb0b7434557738daa4c82bb8c6b10d6e1c5abb7c5f50d7e1ad429f976d884e103abb5c50b0a121b7c94b5537aa2e0434a9b42d18f4a1ef4066800f02710b26168863f05915da633882b4aecf19fc3408c14aecb17bc3359322aec74ac436e97618c721d2abafc90b0eb55d46ba8847aaebb23e49e98602aeb719342fe57598a3e474ababc0f92eab028494357538d9257c2ba8c665250e11f2ba7c1830f921ec2b4fc1092d3d0d2e20f83dd09160d2aba6c14b2aa520feb7a848b107d030e23880c2ad770dc4b5d8138aaaf047caab574b88b6068cba4c09501ba02daba3c56d0b355d160f48218ae87121ca8b5741830e02dab9fc5ab08195cf62148090ae770264b715739884e1284206573788a21302b9ac85300e55cce23880c0ad1703f4b4555838322078214ec4592b065c72149c2930c720a72b98c153020e5ad2b97c7db03c1548e28a813a803b00ac012801d0062548ab96c1912d895cae0b784a4ae5300c4112453d8a7a1542b12d62503c15bfe0b896feae4f21fc2a85725832e5c32b91c42b08215c8623b80c0ae3f03e4060554781f24a1a2cfc0e3091e15b406695470b3d5c760748459016d5c3604b80b6adf7054cb8645af8dea16bcb6a483f90d2219c41f93af2df6106c201571b829a4ecc09d5719848e0242b5dc8210f895a7e0a596bb2d3d5c5e31b84b6ae2b037422c848f2a815c4e04a971181ba03321a9c35306b21b12b87c42908195c3608496b6ae13027cb84570b883e11640ce8b010fc2164c57f570981e203021a5c52308050d0e1a583430d895c1e1209292adfb4ebc42196fcae0b13044348865108a1e941f6801301995c0e27684ff2a955c0633f876cadff091c1bd56fd88ba06841f696fb802602dab7cc01d004a0242b7bc01b00460242b7ac41b091613021f0c3e107e95bce00780b6ade304d436b8116addf01441ee945caddb0cc4a2144b582a612d2b75c11f031d5ba619892948147028c0528648adcf123c06656e5855e032ab11c2352c455b8e24680ccadc30a9c0655699807a5a62b6fc03d02ae108cb4c56dd812a116405c56db8b165b6636d8746adaf03c494344a5808603e4048449b8936129432456d58cfe1dbab69c3ad11995b463648730aac30ebc126875689570e84ab042c3894e12ac32442b985720b0c32456cf82160c6409356cd84de02e213cc035044909c6138862104f14ed60f093b50aa15b260f487f50fd65b22b65c1e9009e1e343c787e50fea5b260ff82d904315b1e3fa821aad8b053408693b302714f0e0ab812927861542b61c413082a022401780d8ad8308a40f48202ad7f137c2ae86d70a1d5af60a5810903325542b5dd4e702515ae64279367000e100ab5bc19f2d6b07849598128895310942549466a4fb040c93e56b3808210849b356b18132032a7dacfb5079a3ef2775c3cd1dd55abe14a829b01f60302b56c51f1c9d228645088b0a5434a8415d83609d6f3adc1e88ed6ad57029c9815635acd258d2b54c05300ea0b4c179568fad1e3b5ab53c0df1c1d5a961ba9670ad471afc35783eb0a1d5a860a5969f821204e2b4ec89f110d5a6e793841f1e794f9e9f38e9ead334d9c3db8128ad2f39740c98de4ad2b011c021829aaa5717dca9556938b1e0fd2b48c1b905a55a3e71383191d215a3607b809f2d1711cc0605679808200fc749539f83d24e7ab39c0e501da37aab34c02300ea0302aeac3332ce139363318e4d0d5e5752701c04f0096380ab21c09f01b153ee766822b1d6114be214852e9c9b190432185f50cc60e84b3c8e4d29f605c4b3a873d0e1e175cb3995b32d020dec03c8081044e090cb2196692d16156c208568b9c6a00f479980511d0a593479e8ecd02a603acb44c41b2d0f4d9c3ef81e0ad0b1f0c09d566982e259a2b41ce790322397aa7dc66329f64b229e0c19102164f02b40c087010a0deab3ec2a71c2553eeb3c83a10d7e17d43bb94fb2b66236c20855b3811a023c1bd54fb874259e4726873d0eee1dccad985910b4e59cc7a383692d023ccc28f967d164e2c8c5908b2b0dca53ec9bb567dace658ec091967cad0359cc35f86af1c9e58ac28655b3873e1ddc3b983a12cf259cc726873d1e8e1ad435f853f0bc212e4ad98e852cf20e843bb96730e7a39347a7873d033e59f6b2680451c6956ce7a98f330a362c9c5908aed16562c941d792a38c9a56ca726d67907421afc35786632cfe5a0cb3a873d0eee1724b3988db1e8e190cb38816d06f6090c14b85f5011e)))) (q (q (ReplayFast.packedGroup 6 0x1acc35c8718b13b16b41e2589b8876229a948c65b0cfa4a42c4cc67d114d625e2458604aae319acab857cf849a0b8445f97cf2fcd55c6c3d83cb0d151fce10c87f30f8507b60f695712f59625617098938cd61a2ac48c1f503e5623e0478224b11b05cc99d588b82e615cac44cbc105b230bac43c3f70c1562161259104b0cf619c8b953b1a7621302566c3c51599620e0f78224b10319ac3728606b0ff0eeca3e587da76e0782ba0c09701ca064cba0511187960f4488854e9a9d204e2b12c10b02a65892959d2b303c161ee37286feb0f305ccc0ac30b30295fb61dd97ecb0ef23948df868ab0eb19bc345583f8bde60fac39c17d1b5100663fa801884bf0c3412f587189765de2c37c2232acd52d636c94b4b0db05f4c32586b83220f52c34c3c325bd619e1e690e8b0cb0eb41278386b0c716ac9a758618cb24f4c400986104ea0fac057847cb0c319642fe585f849a441405988bf079e069299dc5a726754fd69fa930ab0bb4c4c92a985b8aee61663168386b0af19bcc2358558786074ac29d6d7059a0d1e1a382ceb0a3568c347584f8d420c7ac26c0ed2df9612eaab818e915b194c2ff88ad112e201446582730c4e1a2aad4c80104e94fc632981fd2b5217fc35093f0b09345a4c048fbeb08f12ec34455abac3256ac344584584ea06943ea8802b087093445f82e1105649dc40088352fce06841eb584184720b22865c191219560fe37688d8b07b5fa4c1dc2152f754dee335864d28965fa44748215113e4deac1cc82b24ee202c41a82b307a660de10a836906bd60d63f58018b06719fcc0b56d58b525b52c18c6370c8e0a6ac0bc445302d60be21f923ab05b011c0218292878b1a041e29230b057114c3475829885e1782690c6510c9a3482c13c4c7088a1202c12c6a5114d608e1cd924ca20b02cc32f8274a0e741cc7df819d2209608632f88a6b03f090c175581d83464412c0dc25b060a0e6c1cb547d873651f2c0cc43f0af14d663379358b02f131c259581587760e6431f933888f311ac23c8648b02745d42b690c2ab531934ad45811887a15dac07c0a301815abeb5780a105354d361cf934cb01b1934b0c95ab0d15602e222934eb01303ec06358078c6218f423d57f38cc24db2bb0d24d186940eebb083969f8f5fcc81d819f1f8d6016338868aa49b0edc9265803877a5f5aa08c07310da13027e3d03b033242da7b9cfc72822067c0d08f72a07740ec0ca9044afe743a48308191218943e687c97f317b9600611c8224afff536c9b857fd81fa5d52bfdc64d2bba56aca5f51bf90d6231a8dbd0030926461a8acc24505e943e617082d9188d439e87c83cb079a439a851d1bf2146148c8db40ab8156028424050f9a2b20f3c87c57f980aa014c0eb57f782060bd2bfacda91aca164c6c557f385ba2db2bf8cd9f1b02164c6ad57ef84460b22bf6d2532fd718fc91857e98dca19ac30394590dfd5f9e3298274a7eb4fd437e57e585a603d417a57e38b56035c0ea57e1916a182a9a7c683269d18be21e862f114e4e0444388eea8bf42ec26a859528be240abefc0a101895f769859323118d5ea62c697a8afb719349e98801113e586413a84590d255306365864d2b6258bc16a890729820a52a3bc25928ed5f66181820704bd5f5e13092b0afab0b74ad853cf8b4a4f3a12fc25f044607cabe9c6550d9e17fabe8c65905b209d4be7c19307ad5c6e338971a899b133c266566faa4a58baad8c66d0c9a56c4b174aa183fa56e4b378aa0af9b0b6412594248caf195c2f681fd04964c8c3fd92508ed31dd43778768af6f23c431397b6af97096c92957c988561032be3c6772e355f1633d82dd24be1d6abe1c2db0496574c13a54aba9561a2a9bcc66304b64de2be0d4f92c5d5efea12880511f951a6a3492eaaf2b55a49be88ccab730be4adc41458b620512921c721248514f6210853cad9308c4b6456b582a65ad241fc0e9107d5bbe20c96eead77053cb5d56a980f25aa2b5cc0512d715ade0a996b6ab9713acae5558d833a5632ae3c6d92b8d50ae395942aa85f0164a174901887a2402bc2c4232f295d4e06e9784ae37193cbba56fd821a5c6a2cfc0990b3d5b863719752ab830394b7e559381325b82ac1c14d2b05555607195928c5719e4ae043818c560e02a97c42d2aa9188e311952ea83b18cca0e461d8ce21872bd2c41d2f495e260aa9788a74301549d056cf82aa5b3ab9dc0e32e755b3607396ccadc7038cb7156e781c65b9aaaec1512ab95b7607196dcac6b010cb1a558582a65612aa0c0dd2a8155be123956ea89f16aca27544b8dca512a459c7751165154e07d8552af7b10ac207446f886a11ba24fc42b093d5d8e1ce9762803b04c400e54f7845253dab0cc64d2c31559e1ba956691cb19d4472553981ba54e2a7ac23d29e9546e071951aaa2b03bca8a549b8c9e526aa56c64f2959237637488dc8f37052c3cd48c58dd2231215dc2370575229612188a4957b508c55e57738eee5dcab6bc09f2dad385e0258e16ac8703c4b215631878e58c2a33c42528cd4ad621292b4a553011c95457bb8d06035c16952438bde490c99653dd85ba4f72bdcc2dd27ee55aa184c3bb24a50c1e184830695431b3455053dd875a4f74b6957b7a4ee0e0aa5dc3a129755ed62cb8574abcb0ebc0be95e5070d5ece37b8768af6349cc3ae57af8c32) (q (ReplayFast.packedGroup 6 0x151e67299ad198e334c2a38ceb0dd619b485d8907120a227c44e8b89195210f4a2f8af38afe2bca2a3c54718b31dccac04b898a8e3394bb995ed19ce4c2c5c483a118b266e61b586cd0dfd66decd68cc70b5a16ac67592ff197166d6cd68cc70b5a16ac6758cb9336719e4a2f59b18cda517acd7c65f01662402cd5c2e126b16476375935caf8b0ec4be24ce98de61c622a3c54719d1541e2c099908a8f541c2a38ceb19ca1dd4673864f2c6232e436499ad198e334c26a85933356583aa83c54719d64cd62d6958099bb035c9a79279099210422a3ccd3335a331c2ca84d519ba1b3c37599ab28dd102e371875484c70b741eb40a9828e1be42d8868301ae0f0c93881d7323a098c11182210816541c2a385430152102436182cf11860d82205c16f012210a421984ae84c70f0c2d8880d266a5eec20582632a75647606b8683020203fcc8e59ad8ab656fa9c7c4df271d66ae2c08af2b35300b4018818ea73f08a49cf557f8f821fc4abf59a7812a032acd2c2892f21668e0279366b34310bc024805301ea4e42ac1c0df2b064edcb58599f873e6602ccec167252d666e1e791b2a9d7031406397df301253ac0158085026a3f1acccc0fb05e93e2e7c581a3208d665e06297df04ce0e5accac8f70e61664e3379528a9130984a44599189aa164c931598fa79a51facc6c17329b1535e2bf94d6b0d761ac18f598ba792000c95b59898b264dd2cc3c1092d31661621e88a6b03b0674c0e57d587625f52bc2c0e32f09034607180d0ab270384ac9555588365552c9fc6eb327d182e374860a8b671bd42d958bb8c8662ea690c64f1a4152fe32c94bea6f30e7c9bc556f886e55ba459c6d7116556460279590a9ab0544a6a54558d965152b65c03f2d95660e0438616b303198c91a55a78cb252fcad3944aa827054cb4c511f984e30fc2008c1aa09f639407a81d69f2b504c88f904f03463e52479c5a511e518a6442888b11b24e043148388a86f12e424046dd8dba50dacbdc08d32f565fe36e9320b2fb035c93c597b810a1342cbcc66b0d111f3604c87ccb2ef168cc58553d821254f2cbac24f07054d663289358b2e74f3439b597187be0fd2cb7c7b52e995a460dd9690b2db19b4344596b8cb6195458153c982a24f22c1ac03f306a5b02cabc6df0a1214341f99956b2d305f41c259678a1a14442b183f4b137196cc4d59658c7a120acb1c7250cf6093c45359618dba1d1acafc725049a194c453595dac32656c1f5854b0a11656e36586fcb2b32274c7354b18e4e52c2c74d9410b2e63a2cabc133012165562ad85a30bbd52ee33194bab2a71a0ca595951a702242c416878709aa16543ae994f8c4a15e2ca6c4df0ab615042a186ab32974ad42875949978205f4559594782fa60462bf9810b28b0df41d159438cf231baca0c6790b2e1d72c9fc6790b321d72c9cc67b327164f612b82cca8e751cc416593b84f60a1c32459398cf2306ac9bc24b05b64412c10d821120d1e2e3c597e6b26b5ebca3454b18d0652c2c99c64f0e6d5f8602a8053039d21c6bf08870b263093cc8c55d7abae5862b06c39d256218e4b06582188766082c97c6e326b964b6460992ba4e642eac94c66d2175649e32c8796b24b5dfc0c75825849a194cc125923a4ae58bab8fc60d1ead22a6050971e864307f4a5f88a9064164862c881d4aa5b0ecc33d824f2a590c5e2ff83170dfd647e06b8683323b4d3c32382ceb237032416959198cfa10ec9915899887e6262c8bc63f053156de91b92772b6d182e339860aa7ff093432e93feb22b496c47c591391f65252c88c24f0711524e17c94932ad1643e32688a6aa770c34a9d4827875e209ac86c6f50d89642eab087fab2130dac37188e6b20f197cc7f51aba1ce46aa194c3290d89641691b87fab2071b8cc7d5901808e011419f58ff8cf210eca9858fd8ce26032c7dc3b131e563e63399242b1ef0314bef82672601405e1e180d3202d49c61e19270b1eb0f0c06b82c88d531c8435452e98ca64ba2c79c67b25d563c633d94feb1df08d411258ed8cda193ca3458eb84965f42957c3c3255d63a69399262b1cf20a4c7346a98c461aa446c938131cf2414adb46238c52188ac72c1d703a6029c06c54ed8cf60ec4a7692eab1c7025406e80b8b1c310ac2a042eb846e0baa9a9c7290d024d4ac6fc2dd2a516376176916c8b6716cc3b558db82fa48eabd9c3c72f6562b6c568398b1b30e3c32458d7878e48c2c6ac39f2f95634e2008b42a9d304240a594e8b0975dfcc2558d186160eecc67c39f29096336b188b16b197201444553f186d64fc2a58c6631c9a52c2c64c2dd3009630637a868131814fd633586e527e9631e16e98c6a7bb0dac9ee58c18b666302c63c6710d1d631637a853eb1871a04c60c3c90edd58960c89624b17f07bc14b55a98cba51c416c824b2b5223e2c5ec123063d52e62f794b8a75b1be49d658bb8d6a0c2c1dc9301031a4ef40c59302a8571be4a1558b9815e0692c5bc16326e162d612582d9220962ce93b86a4b163131c2f058afa6024cfcc56c25b07516096c128388b1571bb4a1a580b8b56602a352c6290d4a0e0ac54c137042a0d9ac53c0af04e91b6637986d906ea1c62c52c84310cd0e561cc8395060a0ea2c51d86722b5567e358959e9f27065c7c958a18842534ac05c4c73015627e1de97e28d73) (ReplayFast.packedGroup 6 0x59c464d8e9f03fa68ee5ee9a399c9a0e92c29cecd0c76190c1ba832f1d3e68dc7268bdd21f209bcc298df4b46f1de4b8f53e9a7d268d61ba9a338c1a3c1a9f4cdb30c8618ccb388c9b052a4fa45ee56ab82325aaaa5ac6b50d5e183411d8717086e1842190cdb30bee2f74d0a8659296a326c369968f05f2048c190567d8c76190c11082cca88b59f475850c1886a184a7ccc4df0ab61b6ca224f879f0e43040cd8f989f0f06540d08f86a0a768cc82981a11ef568ce0cf9a32b03f03fcc0f5a3383463e62d16c65d2da168a63bc85e6b15b62b41c95a25806a103abcdc6312f3567b61d4924cb3cf0b6417089a6b2d31ddc9645265aa764992a40c4d529015c5e32d86c92bee4ea2908c6312e2d40be90d902f091a4842ca8c4c7095d483e8158493241d581e3649606a42f487c90b848d2069646e9bb85468c5710ec315440b8cf2102ac6ac43f28bd624632786c933da5b42c2ec65d33cd5c1e0239706b02704ac00a8202a6ff092c9bf573d8cba0ec4c7982d904965694483890310021e1413a81a10e6951ce36a95f2a877015402c8548a59b0854c485243898e11f26e3d43b01993716332936c9b7311042bc4db188b6368624795409b070f3c8e54d5d80b25cf2676c6630e95325e0599473117d310e17c996896970854c8d42b78d3e15e2158c2b70c4e0ac20a2c14516952f6633d88fe95071bacca8476b8ce6093432f9242828b05146768da102fa1dac1d78a831b8a2f649c0890b1b712f661d78387287e0e1445f8627192e1a9c3508bd9095615ec975985d12052a0e1d7817d0b0264d4d1288f1269249dcc2d476b9b8e0f1c3b5414587721dacd168b4b1b8e36840a28d5d0b2e310c33d83b115062f64c6a8dc5259a1d6a541da2d18860ee43b58dc7076236840a28d5d0b2e10fc391826905b20bb48ba85a71b0664fc48399eb1b612a0616c9178828b2d2cd14930104b62f6413383b9062216acd168c430ed6371c6d08a8315020bb41d882d922ea604c2ca91731b061be499d85cf028968a62d583b90ed6371cd168c430cf636840b99a331b8a1604c969a28b46768b462183b90ed6371c1d88da131aa2f6417682d922ea1654d145a2da9de2d2c0b983b90ed6371c6d08a83150268b46e298d5346635740b983b90ed6371c6d08597346a1e1c4848679335a42ec6c15a359b4210fc2bc84d5345168cea77818b04c20ee497285ab2f76088c110933105ea040c9a75a2d95062a042c09a2d11825ed46c180a91ab968c61ce97d6b45f15f49d45a2b86be06fc1b1476b8b5a1d3437b876b0f0e23ecab29a2b1b8968b63c388fb344b68943995325887e664499284989f7b06747de5a258d9e36c26dcd32d1b711dae6e39a2519da16b46e396d51aba1dac3b787730d02371462183ad345623c493b99750d3636846d88655316568aea028db0b44b371cb6a8d5d344e05ccd12876b0ee637146d08b4b0b026644d14d9ad1b05689e2d69814b44b16442d296d51b0636846ae981989aa6062c28c6510ce20b6cc289104b4474cb498388dcb44309341709104b43f109c2085a1d8d361cc2969c6ed25a5686e12695e4b0b30ebc2ca86eb09aa05f42bc995130b1643e2f6990eb3c703d417957dd8ca65f72c59c7250e6223e447898b333c54c7e2f68655263e501296dd2db071149be1d788ff91fe686c34d926eb4374bac34a88feb38765f4ce197bab433193c39859278bda1c941269926b42f1e1c484888b2702547e1d7951eb42b09041064311862209941cc55a58cf64dbccfc88350d2a5692af4c6db2bd1653e91b934909aa1654ca790baa5a719d49695a1389aa1654375946eaf6b10fcbda5a11814200dad07c67b07621d72c9ac6a70d3e1a64bdbc3af2f5f5ebcc9a97b70e6168360e980a703ad682e36f8047008a0cf2d04c6df31ae18ecadd5a079abe62046ac5a058ffa09d2945c25b07364a2ad01c04f273d68062f69931118e615acffc5ad318567f62d483c4b3f71a9c2bc55d18dce100433a95d0b3f351c49a2936eb3ef19dc30259eb8bda67aac98c725326167d6323847a85d703d415e82eaaf831b8cbe059f387ee2312965d2cb269d67c61d79468af835f04cad59ef983e166460959ed8cda1b8c47c88f711e2227c44e92370d161bfc1e5962ea8d74d24a3559eb8cb2496aa7cc6e3325e53e4cad54bd876252f2cf4c6eb164d4b7696e875ab3cf092c45e551f8eb61d64313951e894f191c25382d2b3cb0b5416758a9b15214a2cf1c24f3131678612d839b259d49ae2cb926ab3bf16ac25759dd8b2e4d1acedc7e9103d676609b821510e321c429459d78c1a48b2ce3d9c728696756336875ab3a705cc2bc4cc7998e4ea2948c58325216746bd199cf82061342ce6c64d280a672e47c99c9913e6322c4bd8970d114df6c32937d2da1671e1529528ac0f1b943279606b38b193cc4095f90e6d670e1fb82150c15670633c85970ea95ec62ca97b1118166ce21f99b2b37f0f042d6876aaa4b1b8ca92992eb37b19bc3388c1cb37723e4cdbc89f2e3566d646592d9310166be2b286d70e2d5c6633f84ac99d710a42084ce785ba4d62672c3eb0a11334e07f82f4998f4be4c634cb986d60f4a654c4352e312e262bf99ae95e715fca2f4547b35a331c67285470b5a16accdb8ceb19a632e448389050dd619b421f889f113a66d45c48af31951))) (q (ReplayFast.packedGroup 6 0x30ec38ac63b0d7e1abc1d2871529dd29be6488db72ad623e444f93a6922707dc1b483212e3e1de4726891314da29bc6d78bd10cd6162c32982e12ac658e45a0491392261b2c190971f0ef239340fb83690c76190c319858b246a35349b98ecd05c243e45eb937b076e0e8a6a6c6330b1648d472686410d7e17d435783310a1a659c2a585d70b821204b6b9a3a92270c84b8f87791c9a07dc1b486331b6a37045f0864d2ff619ac2c5923505c23274766837306622d4cab182f501f659220fbc1f712263532750cea11dce0c6471b4d4d8c1a1ad4cd7491383ee592c775860d0df658cc190870b25c61ddc2e885d512263b0c7598e711d82057407684230ab221ec6a68611044e090411d8e8b1d4600fccd14d4d8b7617443bb863b0c8210ac2568d4c922717542e893a50bee59dcb1380eb05c60f4475b8edf1dba244c211965d342a090419a828d26d6388c6f0966d2b19589e73e8e731cfe108c119815d2c4d59de2ea85d1062a597417282e312260f44b1f8e772c564a5c1d2953329de3a3611d932692273a3476f8e731dba00fc0ad84230ab221ec9b38051009e244c76d8ea504764a4aa16c6b50d7e1b0435d86af036606b4a1652e383ee59dc971564b8112021c30853a797a257746d752e383ee3bac19085f725c668549d3860d0e161afc357964b0a115abe367967d8cd657d2b25d4ad0bee6854306870b0df60c8435a86c10bea10c41fa8611044e08ec1af83632c9643e40e4967cac973b0c7598e8b1d4605740f4964b0ab221f43fa882104320dc4c6492f92ad5592e211841d1d823af49f4c4c725694e9e36086af1b6e2a6c6e18be32ff6327c19c98bb074d4b8e0fb860d0e163bac9d283210d6a1afc32186c10c6617dc2fa86af27d24b8c9d38a9b05ba592c62653a7864207dc77593e925c607dc306870b1dd64e9419086b50d7e190c36086330bee17d435782dd274e29b461d964b8a1a14242188611048208ecb3e829706c6027c0888036a74f193c35f86af274d4fa6306870b0d7e1abc6d78dc30c9a4e9e367850907d617f444b88f728094b8e759860d0e163b0c0ae82690df61afc357866b25c636dc326868b1196142444b92d907d617f430086950da608c4303837133b653da971c66b1d6618343858ec30c9e1a2c46588c925b21e14d0c86950c0a10740ae860d0e161bec35f86af2ad6156443e882106e2089cb2552a18bea5ef2775c1f70c1a0c8435a863b0c821afc35782d5048a49fcb578089086a10ac218843705ea12c438b8e4d0a12353635f857b0b7615844118daf1b6e354c6a68d790c9e61da411c8231b86356c367999290471934335868b1196232496c878528fe359c4728d8c83ef3d5c7758ee503ee3b341e590f907863c5a0fbd2a10b160b541908eeb254268d497193a70d7e1abc0fb8bd7347a2f820fbda351dd60bb414f832127d24a8497193a71dca3d1c0ae8e9f046207f40fb99951b820dc433595dd103a208c46587ed10fe4b6410c8559083a1822ccac321346a3bac95092e3274e665416a93a50c76190435f86af347e29fc28483eb16926034b1c866f1d0a356c2ee85c9096568fed1a83211dd64a8435792e3274e1afcd1ec66b19ca60329d3c6b50d8218cc3578bd11b6a36bc3358ee526160dac46588c911a6162c64892d924aa1ff441e874b073a62045a08ce3042a4e9cbe752e3b46a3bac190863b0c82152c2ed85d70b824b8ccca84b33476354c79e8f53091e384ad1dc63b0c8212cc79e8f531c26123c6ad8bad1aca1b2c9fa5a358eee4a82ccad4bf05d95f4e94b94eea5434a847ab4eeb8d6a1abc77597d2b0a7050c09057d39c9a1de47ab52a1a5421de2b57c0f505e652fe35a86c105820af41af54b59d6e39daa00c5f7050608f410653e99eae1ad436085f725421de4726820d255208f41af836303664b8eb238e84a5431ad43578eea9daf0d5c167432195160c84c5d8cf08e2b4a5497196112e110c8635a93e906423d5ccd7860c864336cc19086d3062a4fa41be86b50d7e190c36086330bee1abc76b8dc90ef21c5432a87310e3223e4b2e93d3297e17f45ee83eb0e3a0e94b158295254254ca76bc31506fa36cc2fb8e4d17ba08440fe83a31d211c562b2877886434fa435a86af19360c8438a8f571dae3bae2b287189daf2a3454586bf0c661abc3bc873d169e58e47a78e850bb659fc28681311b4a4c0c0be857f1cd602ac6954715a7d21ad4360860d0e2a10dc3859659296a0d7c0d983628e2b4fa4357860d0d6a1c5c3bb86af1b661afc6e486550d9e1cc447c88f127a64d242fe8b4f07d614242c48da51a56651c26a99ad1b0d0c869f48db30d821abc19c81f534661c541908e4d1b92195436797d3112e665238ac6af27d21b0419c86b527d268cc35787190e2a3b5c36085f7169e5abca0085db1cee3bacb4b82bb34555abe2a994019d6e176c73b53e9b0a64fa4d1a8c9aa7d3614c9f482d506d236cca008bdd1c9a37245a796af1dfe16046d256af862a59c4321863334761624b575a3b969e39740be8da4b0a74fa416a836906fa36ccc298375193668eca00c2f90da609340fe942528020c72d1cc6bf0d5e68de217850cab0b003cac25853914a090c30695191c6a68dc6fa8e4d05ea03fc742819d169d4fa61be93e934721834c295a39a7d20df41ba83a306fa68e2c29cdb330a6) (q (ReplayFast.packedGroup 6 0x3a4a00ac2c11e3e207476c8155002a390c08487a11bce084409382eb01de182475d4211903a3b642fb831506323a4c777828d04211e8600a8e4302120b0478f881d1db2055407482eb024e0c5418c96651d250bae084804d1e3e207476c8155007a17d43d887b70f7a4d9c20b841b1e3a548c2084015903a3b640aa82eb103e0054749831934a107fe2fb85f50086684200ac2c11e3e430401e8339103a3b640aa80151c16012c3c693af05d61edc02a85f70bea011c3d08315024e041c007810b006e397c0508de7016a09a4d0a8f26802b0bac3db8055103a3b640aa80151d26011cb558e5f0216049c18a87a0802b0bac3db94011d760b0478f90c10672015440e8ed902aa00f418c96cf024e397c00580152d561e3402187e51bce09bc0ff5401903a3b64091833b1d265b3c0de8e5ea183038c0768e0b036239e2175c2c121820baa755ce0b1d56130e11b82bd264d0bae1608f1f0672207476c8155007a4d9c0288f1d05d610ac79342eb807a0b0478f8339103a3b640aa93670096382c0288f1d00121e7c42885f5081e121c26184c108a20bac05a8f0fae12379a175c04b1c16013c755826905c20bac75d4339882e108c20d9a531e410b0640e81230d821abc160833d06763aec76c83d134850b0640e8ed9349239e416083d11d750b06d248e790672397c085881d1db20554a0081270f6e1fa4091833b1d260b04b128e0a858317dc1e68f0f05760b041768eab04d253dab12da491cf20ce472f940101be5892a00c81d1db20c6474987a1acba3c9a19cda43103a3b640aa8123067203ac07280df1d76379c705833b0086669402981c52d565a3c7928e43288e54f219cc81d1db2055401e85f7079a0f447778f0f1d765004cd282bb1d26379c755831903d20ce414f82ed04d21e84d015a4b91c61bf2d21da491cf168f6cd28eeeb477048c35f86af0a225db62ea8f28a1833c7c07780e301d268f475d4711848e1c44860567981da078240ec81d1e4d511e28a85f50a3a148c7908ceb1e392076794870d0c190ce6794833902b2057473c85db1e410ce61b482152a666954116804f06725db4749967903d2511a19cc2150d821ad41b4835f103a057c06d9a431cf269342ee8f1f06d21b042fb86af349e0c54d2580e901c6379c70594f534760ce240ec36906762072d21c0df3485695620b927f1e4d694e4298f1c86771b043579401067654aa40ece2902aa08b474981e9063208643f6881d34a369341b85a4faa56693cd228e78b49f3c7c07681591d2607a4b3c822d009e08643f68783082e49fcb4d5a458d7e1abcd228f28b49b3c9c37d860cb4973c7c116804f06e2207440f87ed043200140f493671d265a6c20d8047047a4a4c78e5a498bba3ca2d23c3a5036e0e62d22c5d50bb61422d21c1c91c15690614696d6b47f3ca42ee8f1eb47b3bbc7058de73477027c05f576da8023bbab88c0950bea5b9cb888f1f090e124cbb68f1cb46b1b4c3688bcea4bf497c9964ed78c76190c76b8e8c9c7b037c0758e0497a719b43398bd29c4338f40888e20ad4b014c02b82d2a5f31a2c97c9a18a72f5a9402b863b0c860ef49cb96a58d825a92cedda0b1385665602285f70bea029c0898036b327193c32a8db2a2b3592c8ac5973ac6e01d4baa59678aca509ac3bc63325915fee24392b4aa1f543c7a357a5883a3d1a236c5f508d95d7632a86cf2eba51fab52d4d92cef062c0c69302accf510cb13c5892ccd56360e38396a9ab10d4a2653fdadee4a1a9fbc43724c13946728819d032638629d3cde708b63c7a283c2470a0d4deeb0883f4a5c7379477784591ded3bae6ec8e7104de39b2773ce571cb20f447294eb78dca5df2745c23b044939469fe8e1a9a9b057495b4ce5846208cc7454c3b909a100a537c47107e9244e35f86af0a21214e2fa85350821208e2c483f48e2b4fdca0246098d6a1b042fb8361057654ca2fec6ed0c0d035606a84b2864365cc2fe41f98cd619bc6ad41f783ee07e43069633289a1c44123870d06ea105c21584310d7e1abc287962b026a041c7a48f351ca2147ca6a41f983ee244c19086af0d6a29bc61d87130eee19341ba86bf03f232546e186d32ad61fdc78388f92e364f4c62085fd07d6143c94a94ef273507e6b528e9f007e29bc61d8f470d5e1ad438987770c9a0dd41b486430c6619ac0fc88232bba5dd4344868b08460b5417282e310a61b3c38a866b2ad623e447b88b5102e1814304804f1a99208e3bb86b50d7e1abc46587f7112e4b6464f86050da61bb42fe8d8d07d65afc28485bb2c56150a0fcc66b0d5e1ad45378c3b0e261ddc32683750c76190435f83f703f21a2c46588970fee327c36985fd07d614242bd85d10b7614fc25688228fef23243c288cb112e1afc35786cf28fe17f42bd8ce483f35a9474f86af0d6a29bc61d87130eee0dd41b486430c660b5416e82e110a607e438acb7d0e2a2fba0fcc03f03f21fda429d6a506ea190c3198be3189a1c5614a8715052d1fde36982e305ba0b947a3841d00a219ac32686bf0d5e55ac47c88f727a622d444f88170bfa1a246a683eb07ba181c28482190b761fdc7a988532f493a8e07880909a9b1a84376831f02ae4ada61dc70f1ead29be6d7866b06ea324431999691b6e193cab588f9113e29bc34585650c6665a4b5283750c860b5416e8295052e) (ReplayFast.packedGroup 6 0x5cea789c6b50d7e005407c857b09ea11dc29f80c71c9a175479a8f490a363c7a6f3ce691e6202e479d841b01c638a42fa8f030f5e21b426084511bcd3c0e07195169c5302e424392b51e5202e47148f029e2302e4781c5c91e8138a624392b5091a172479a4a6f8bea0fd42188f32817317d42168a6e8157032400a863b0c8202ac05c8e291e4a0284b9984b3256a3ca435a8f251dde1afc00a863b0c820324050973309664ad42a48f1d2eae39340248f1122b23c0c94f81f7035a1dba781c6b51dde1afc2a497571c9a3cc478199a5035a3b2c064863b0c863c4c16782a9223e1604609529f8dd6005495a8f210a961ad435f8549271a16546a085650d9e351caeb8d44a2b33d3479785231c953c4631d8641019212cc35a89f91a6634f42c08e311e9a3ce4725879b0f8606b4b3b87ab0ede3c4465980d1076607da792c0150c821afc31985f50d5e3c94d1c83f50a1a17642404f258192005431d864108da12cc95a8f251e530844793cf3b091a3cc2792c01509ea4ad435f86b50a7e06a47908f238af61754c3b8f1e9e4358f4790851b0a3a3912790cf2d0a46392278fcf1f1a6938a605c80ab0192005435a863b0c821afc7418e1b1cf212cc73e92b501c6123c73d8e290af613d473f853f0a3634d42f38e770e7a3c7e69e83218caa1b3c1904f1d8bea028423b948f2e4138a695a8e7b1c3639e47418e81034637647778e3b0a4660a495a929f1cf6386c35f86af0a1a15947144eef80aa04640ff4e798bea10b423683f51d0211c473c4ed98b7e143273cc1a31bb102e605580b91cbf1afc35785c30b7a143205cc0b91d0a3a1c721c70b0c1938a6084814b2d0a5ae41138e0b8c263a1205cc0ab002a02e440ece8505d71afc2fa86af08624dea05cc0ab1c3637640d18e810b763a1a055c015009218cc2fa84fd0226140c17580b9103a06bc705930301560fd42188e849c1739f473f80c90c76190402a8059218238ec25893c51cf5207605c85030bea3a0c40e8de787ea10c47a9481d82ce4a5c08986410c6612040559973031e06b4a3e40b989fa012c2fa842d07ea1144238881d256a379c7a28df31d063cc401d809501ba059c20e8f03252e5ba419a8ee31d3a057411887910f3a5b3405c8ecb04d217748ac922c9bcf171c2e28e86903b17d421684c707e90bae00a850305d63a043d087f78bba3d423d0c5910c82140c064863b09664ad410884fd0d7e164435a92b50a7e044c02486330bea3d0c797851b13f24c0c05583f508623d3a175c5910226005435a863b0c821afc175963701420164a1d9733031e12b4108933713f228042ca81f685d716442bd801509fa18cc2fa82eb097210b41fa9827256a5dbc3d08e7f1cf6124c28d8d331a6a34dc69c85810c9a19ac69e95ab2ee634ea3d0c5912ede12e435a863b0c661abc2ee967f0ece07dc9c685810f4235146a18d410c9a19ac3fb86888f43124c79a42eb8b2219042bd801509fa032431d86330966120495a821101ab1afc2c886b5002a4ad429f80d48423123c2498f2a81ab18cc06a8cf91a8635042c18d491c9a56d4cb48ba303ee351c6a282e10ce6603206ac6330afe160467b8d030b2a56d40fb40158d6a18ec3208633002a38a406a8f2304221e8470582eb1cbe044c6f38f25103a39e42ec85db0ab64b2478f847b09661d9c247963503ee4e9c9c68cf90b022bf26d8d53f0169207635a863b1bce08446d885d70ece07dc1758e5f01aa3c8c77786411e4a1e84705855b103a3c7425b8493162216545874db185d6397c06a8f231dde1e847058de71e4a005471481130c8218cc78f847b1b623b626f3c0151c520bac72f81130422035479186410c66170c2df8e7908f63bbcb1a8de685d70844721821105d603547919a451cf206543d08e0b1e4a15b4320863b1e3e12cc2478b109e1f1f3c0c14de79bce1e84705821101aa3c8c2df852f1e3e4e9c78e848d2a811e8610887a11e4a390e2e08f288f43390c06a86330c821e8423d8053002a38a4cca8e5f1e46066c7874e4381aa3c8c02980151c52665472f856d0c6619043d0847b2e124e9c58047a184220bae2eb8f28842359ac06ac211002a38a435a84f91e42035420b84231e3e3c9c2e8860d05835134cd740d581aa548c78f40d5802a38a41608e5f09f23c847498e0b02260bac25c8f290b763c9406a87a11c860154b1b8de70aa24ee4b8847a1802a38a425c8f210226035419cc55110ea1ef409e42c185820bac3d08f21288e162419c95238ba23ca219cc055002a38a402281112606024c7928f1f01aa0ce4076855110ea21e43d287dd2dce078470581931e1d511e79287a11e42390ca23810d1e52174478f940188464f22175c01505d638a2860c6b50d7e015402c85449ddf005471481a11dde379cb7493a52c6d3b66b1a8de69d7704449814eab834205340f04e9380a6665240ec5f5343d1e8600a84f91c510bae0ad84f91e41035679280151c52011431d86410bea1454a23851b1c863c7402a841501aa4c0a00ac81d1db2005475d9a3b07a239e2160c5bb1e510846bb68e78802b084400a82c11bce06740d18e792eda3c8a160c81d05d60b0430490c1347d0bae1088015347a5a0a160c2c1103a3b64091833b1d260c641088155007a69549b3881f34a10b06027804b1d55084640e8ed9024608cc1188ebb0676))))) (q (q (q (ReplayFast.packedGroup 6 0x1e74ba487a10efb17d421883f5019218ec320877c8fef17d421883f508a20fdc02580c90c761904aa087f70efb12c46f584771c5224b4252824504761df476082a71d5d1fde05c87b508621844a268227048237846ed803f2f120c846e984fd1bd91e8635a86af0bba1764306944d0e2d1df62fa843107ea18ec3208643096237ac23b892d1c522b043fb84a486431074bc940cf8bea39f421680b907ea3764228809501ba02dc3cc87a5019e0a7c7428e8d1cde0a9c93f8e7083ff0fdc05580c90c76190425c84b103fe1df400a8e810bea2c4c74284312d260c823bec1ff0c820fdc31d80c9097212c405580150efa1e846f383f7103a37542ad8b0e9bab2c447a686b50c7645642ca81f703661dba40ecf4d07ee1ad435f8f430a7e146c58747a181f21ad431d86bf09ea140c23b82eb018e393458d85bd0baa14fc3b3942716222c3c0fb948116311df600a80ab03fe19041fb863b019212e4258877d0f4213d42de86b50d7e14fc0d48f21161d1e863208633090224a43d081af1e991df632083f70c76032425c84b1002a24b40248633015a20743be848112511df600a83f70c8218ec06484b9096224b402480ad103a1ad435f877d020e038c02584f51baa16f429f8f4516222c3c2ca81f7285a1dba6eac01509ea16f45548b1307ee1ad435f85f70a7e2c3c28d8e332dbe089c0fd820d1d3920761fb86b50d7e13f40888545161e140c7a1851f1c951df6320863b09622c4c726832186422c6a0ffc3f7083602ac00a877d103a07fa494c6bf0bea1abcd1b83f4903b15ec32083f70c76032425c84b1002a18cc2fa881d09020fd457e843110d3116c6fa481d802a15ec32083f70c76032425c84b10836038c02580f9103a2c446f48e29125a0fcc252822708a224a435f86af098221a43c88dd51c3214340aa85651cb2141c7354dd589fa37547324de995fa031c2be8e4d1635375622883f30982129443482270f225e840ae8e391cb258ac1988e5c903b19041fb863b019212c4496857b0d7e1abcbab8eef2c6e393458d850d16261b3c58a86b50d7e152c72f8549161e1bb42b28b192bae2c5a0ffc6410c76032425c84b101c6012c729881d1dde38ec496963703fe386c083814b1baa10bcb4c82270c223a126eac57b2c7520760718dd9012a116c9d880b68fef08ec166477d8c820fdc31d80c9097212c42fa8f2508a2116c1fa808908622c442be8b1b1c9a031c6fa40d58afa2c42055c01501560354729877d017239f407187f71d02066470d84fd1cfe108c40e845114de39ec2468f1e94df038c95a84870fcd207605c8e7d019218ec32085f507ea022421280c7096239ec7268e568fef13d4281881c8efb394c6ec8e510336140c74040d58156005406a877d0a060054064877d1baa29bc730864108da18ec2588de90b7a005423684f51c5e065c6f68deb0fee37ca717c01508da13d47168e331c5e1fde24687f69cc3375427a86b50d7e16f429f4de99bd2065c7154dd588da012431d86410d7e1b0402c92b529fa02b425985030a760482537c0150efa11b473180c91cc212347308641002a11b431d84b109ea399435a86bf0b7a14fc73487f78a363c8a3bec0c9009229bc95a87f700f6105c216842f347202b408381111e0617247908dd51cc2398c734848d0ef937566ea819b1e864f247254dd59baa4f246f64f038c66190424086af0e863c0c7a8819b1baa37a46f6851f27913c0e7308e631cce395e24681248fef190431985f507ea12042ec8a6f256a1afc02580c900921abc28687f700f2089c05681070222395c7328dd71cc238e420e803b01ba054428f92b69caf395c0cd8dd51bd237b428f841d2791395e0258f2f1be23d0c725803b01ba10740a894392ab91fde35f86af0a1a18cc32085f507ea12040808e2914de4ad402493a11cae024478187f70336379419893a49e07012c7328dd71cc238e420e803b01ba054428f8e5d06620cd472c8e5504624ada714c0490d7e17d4046808b00ee02140b78f0307e929be320863b019229bc25885c7096d29be32086330bea10941fa84c70901035606480150c76190405c80d510cb4ad4a7e85a30965035600a80ab1c5202e406a8f2b1cc229bc071845108ee3cbc0cc8e2b09fa3cb421187e7898255b443240d58156035400a85bd0b86190405c863b019212c471487e708a23c44071841b036a130443488650f821e94b9d96e31cca38e4007955c9e07655c72bc6bf0d5e0fcc28681672df204d26f3c5c91ea11f9e07c85f507ea031c2188e4d1e9e04960928d030b0233e2092c57f0b06352206ac641002a02e431d80c9096238a435a86bf1bce049427e85030a7e1df472b84511e061f9c00a85f507ea10c4b9d87af10663c4c06a8f429e27146cba38f4e9e0703547974e578d7e1ad429f86410c7603242588e571e563cb478192472f09395e79a87e79e6e3ce428d856d1a651df635f86b50a7e190431d80c9096239947308e631cce146c0718d330afe51b4bc280130efa2192092c0151bce190405c863b019212c471480f9009617d4789963b085e0fd42288f291cc2398c70c80e30836130472e886910ca21b43f387a52dc600f40498011250e02fc134828d1cae39541178513024a01ca794cf291e5e3ce479ac0e32e761ebc43696f49e5306647168e2b1e4b038c20d8f1faf1a) (q (ReplayFast.packedGroup 6 0x17d4319864109020fd4218841700f60124b1c8f4f1bea21a45828b030176161cb5784c49c5302ac0ad8e15002a17d4319812f0c8212041fa84250862105c03d80492c723d3c7998869160a10043f04e15802a17d4319812f0c8212041fa84311e7904be0558015017204bc07680eb0f423b0429dc09f017e3bda097c6bf0d5e04bc28642eb85d6399c0c88e3085d706540cf8e18825f0bac00a80b90c7619040978e931dde58dc02c90c10962384c067853b13f104be00a80b905d6385471480ab066204bc72e81951dfd04be1758e6b1c525754175812e9bab015475d412f802a02e4a8780ab009217dc2fa8f47025e056c02a81111baa00dc04f8e129c53005405c82eb2a1e02ac02485f70bea379c7178e2900aa04447358037013e384c3dc8dd5053e53d476698ef288938be05582eb1c5e06547a74e2f85d639aa70ad62b1c2a38a6735812f81560054727812f2dfa1454a7e4e158156076c00a80492c990bae2fa801508620fd405581db1c520baa2acc42309824e642a842eb8156005421882eb0c22091c1228edb07a23af2175c01508620bac05585590c22076c03c8247048a58dc77345599c2a02ac00a843103b615640ca8611048e0914b2245598156005421880b90ab2184412382451dba0f447604559815610740ad860d0df6156443c958e9c2b005421880ab289a49fc70a4e29a56a65dca7e4e159c2a3b0a70dc431289937f66fe8e1587a23b7a6fed2891e9137660558015085a597ca7e8dff1bfa598c05c8df5002a02e46ec80ab01be17d421683f508a20254ba4879d0f321e443d28dd3053e032a705c015085a597ca7e8dff2cc61afc357850d017202acaea8dd91c26014c07b92ab044e090c7058e0f81d603946ef4e0b9bfa5a1a6ffd7a51e6537f60ad814d1c9137ae028804f1d5921a64348f3c9bd3116cba44de782b6376e0ac8ede9bb300fc01d8dda9bab012c05580150f72078414f87d90fbe1e94a8b8487256a374c9b3803f1d325cec74a4dd3844e4c9c9f347b9b0fa5ac23d0c0ed2d4d0c8624687e083ff00f401f8e1c825f39ac79e8e4f309a033e7a396ad1e6502ae00a80cf025e07fc05586b50d7e06c40d581b90bba176c2a194fd1e42543c7a38e6b0a0e393a055c0ab03fe384a166caff1a22160468341ff825e033c0558015059a176c1908e110bba17240d981ad1c1e07fc6fd8dfd08463c84283c10d27910c86218927f0a0e1ad431d86430d820b3c746835e859b033c09785db002a033c09782cd06421afc35785d50a190c860798053086249fc2fa83f50092190432186c10c6617dc0b38e930a064dac24096d70482027c7268295006e04c4d2342cd825e1774067412f819e02ac00a86bf0d5e37fc7428431025e49fc28382cd08da0c8428645078e1a141a166c015019e02ac6ff812f1d0a10c43088e731ce239f470d81550bea10c41fa80530092190431985f7047609047378e6d2c7e0b3473f84f50902027c01b810702565b243dc42cd809e39c40778e1b007a152c21182eb059a4e7a097c5f51d0a10c41fa80530092190431985f709fa140c73f87a11cfa120421180f1013e00dc0838111025e04c471d936b2cba0544113823b048a39b47378e71007e03bcac847a18bea3a142818e811d26394c27e8e7f08620fd422880b904224a2493f8dd90c2239ec7398e71059a066c1138051083a05743d04865875e151a19dc5030675208e02980490c8218cc2fa842f09ea05c41fa8ea309011e86073924a819f02ac0678e868efb091c9554555866a5972190c0b9085a49fc1668dd91ce2039c2fa83f508a213f43888e1b1ce639e40aa80bb0f3a1ed409683152cba58fa166c5f704d2685477542c18bea10c4411421189424ad2067c0151eae033c21687a0819f012432086bf0d8218cc2fb85f5019e13f427a892909023854029809f036206aca8040cf819e10c47ab40cf8bea0fd42c485df058218340dc8e128157005405580cf059a0054190877d090e4ad41088f270b921554160c6b50582659a3bec487256a10c429d45558c1a14ee79e848d1e650c8600a83210d7e11b43578dd28a5f052ca9e4321802a02e406480490642015408881a901590c8600a84fd090e4ad435f86b50a8a10b425c863b0c661abc2e38f210bba59fc3d099670ece07dc33c8b2116522c9459386552b550b3624392b50bea39ec24684931cfa3a0c216846d01720fd46ec845100760374ba4879d10f20b3427e8e7f083a0c8471d851f2f42054411385550df6382a190c7f11bb2037401d804b01923a1493f8ed71ce239bc153822b04320c840f48e732baa39b2166c6bf0d5e3b62067c0ab002a033c1668e7b0efa17d421283f508a253f495a8059019218ec32086bf0d5e39f4259852f0a7639fc71d842310ca5844b1b8a6f1ca5219622886410c66376424097490a061e74cb78e1a8efb17d43be8e7a859b0054166842d10ca1e8479948658bea1df621693e907e90b3606480150c76190443286410c76032425880150efa0b3400a84310c210b36064863b0c86091411d8ebd1d5a0b341538ac08efb032479981ff8c76190443240cf815600540ff80cf0efa3cf46ea85f5085a0fd422895409bab02e46fa4dd38bb2143240ec14b330d1fde3fa87ac8efb0fdc21887f701ba03843be80b924fe377a3fbc5f508620fd422883f70fee) (ReplayFast.packedGroup 6 0x19043198481025e07fc0c38f3d1d9a033c1198ee4830f18cc0ff812f002a02ec27a84fd1252190424083210676033e0678015017613d40558f4f030e067c028841b05750cee05c80bb002a18ec32185f7044e53ec411834704490aee05580cf02a60aec40e8e6b1dde393a0c3c0cf002a02ec27a842f01563d3c7998853030d0c8679e81ff802a02ec055842f03b618343859658825f02e405580ed01d63b02090c55b29f9033e00a80bb09fa38dc7218e348173005405d84fd085e49fc71a8015017610bc05c927f0156033c0728df4819f033c090879d0f6a02ac0a9812d062a54ac3198015017613d427e89290c8202e424085d70ace15949b88ea0824304bc00a80bb085e13d427e8929017249fc0678451015601246fa81212e9239ac70980532d56061eb7d8e4e825f005405d842f09ea49fc7a7412181ca12d4a6e833a817304bccd280fb002a02e405d84fd085e02ac02486bf0d82061c07687a100a6027c981812102ca02441228f3c830f04bccd280150172033c05d84f509fa24a422880ab030e38b470c81ff1bf20c843d787a510da1f640f0806f098229bc2468e2a8643005405d84fd2e76545cbfd8e2a83ff17dca7a8015017613f40c38e1d017238b409799a503fe033c21780ab00921afc3608053013e130ccd093031c3e388c090804f0452056442996891c55061e00a80cf015601240c38053013e5cc49814187825e669400a80b9019e02ac0c384cf05d638e400a80bb01f60124217812f334a059404882451cd50bae08596b4830f02ac0a9805500b20bac23b8015017613d427e892908a202ac7228dfb08360c82097c0fb002a02e406780bb085e02ac024812f030e66849c887a100aa3904267c0ab08ef0424b5a42eb81561e8400a80bb09ea3ce4b7d8e468583106c9b34187802a02ec09780cf0156054c2fb94f509fa5a3c09687b501723bdcac780aa825f005405d84fd1c4d033e00a80bb09ea13f40559649019e66947138015017613d4055819f1dfd033e00a80bb09ea13f417580aa8177005405d82c1025e033c0c380bb1c6a11dcb38832f1e0d11de03480ab002a4f9c6e98e9f053e08bc1a68ecd1c9e130cb508e130f86560c3d58e6b334e3c746fa40cf819e3d1a236d585016d0cee0c9970c8577064419d40cf8156056c00a80bb08da17d479e80ed019e4ad421294fd090e0fd428a84510ab1033e055815b002a02ec23680cf1bea133c79e80ed2a1e3ccc028803b2d0d033e79980510156005405d846d1e7a03b40ad950f0a0638d401e80ce830f005405d846d2a1e02ac2fa8de70576061c7a38f3d1bea03b428184771c6a0fd401e84251e660144067d2b70f1a033c3d98eef096a39aa19dc10b2d310aee772823304623b3419d8e9e830f02ac072803b0d6a1abc38c8de7002a02ec236950f0bee3d1c77284cf0a06061c71a83cd2c8e0dac78b812d05761edccd18eb0899f02ac00a819d0a0638d20c3c94f0f2504be00a85030177061c055812f03423d3c055818703421afc3578015017610b428681931cce3bfcb7481db24fe5912097c1870d7e1abc00a80bb085a143409780ab1be206546eb8de52dd237846fa927f07a2377a0c3c6bf0d5e005405d842d0a1a17d41fa812f0156012435a86c10bee061c4348dd9099e37d407286091d9a0aec11b92ab0122057c1b04609802a012405d842d0bea0fd40c3860901562c140ad812f1bea00ec6ee82111c0a38046e893be9bbb02ac09780bb0bea005421683f5160a061c0248df5007618240ad8dff1bd637743c8879d1c0137660c386bf0d5e02ec2868055274a382caea8dd89c03061c2fa8015017610b41fa8451025e38046fa46098d7e1abc28685f7044e4f9ca7d95d5041e182402a810332ad3806ba48e129bbb061c0558b0502b617d400a80bb085a0fd422886bf0d5e143409780490bee014c07b8df501ca381c11393e732ae083a434c18701562c140ad85f5002a02ec21683f508a21afc357850d025e01240758ddd10d208446ff8e011bd637d4703ce9300761e443c1879d016e024c00780971baa562471c4e01830e005405d8869042237fc35f86af085a14347498ddd015603ac582815b0bea0fd4228812f1bea38040288f329c0300ec925879104d209bc3ce92a92e1a3952434c6bf0d5e005405d842d0a1a061c6ee80ab01d62c140ad85f507ea114409788691c0a37d46e88e009c0b012c7094dd19ba2384a700c03b0f22492c3ce826904de5d249548e009bbb08bc1198e9f2baa3b926e8c5f5002a10b41fa84511bfe4ad4243954090d3061c75880ab025e02ec2fa8015085a0fd458281871bea380c16a94fb01d6056c2288e1300765d24153879d0f321e443d28dff2ff654e20c3c0ab160a056c00a80bb085a04bc35a86c124fe383c4348e29030e37746e88ddf054e1ee470d9a2b1bad061e00a842d24fe02ac0ad85f507ea11447038e05030e5d22714c8690d6a1b0470d8e1586c607241af4e07815600547038e1b07a23a92703c015085a17d41fa84511c0e5d2415387990f4a669a703c0150156386c1e88e06960b2c147a34dfd848e4daa582c0bb002a10b493f8ec31bfa02aa434c42d0476184205dc12f002a190431985f509020fd42188f470156385400a85f50c6604bc320848107ea105c0ad8e290aa221dc43d93af111e214405580ed002a))) (q (ReplayFast.packedGroup 6 0x114024858b0a16152c7cc860b0f42182421e8a0314c22874336894c94130114024858b0a16152c7cc86090c1628245018a6110d219b4c97960b120d280e30486e30d96280c512859514e6579c9bb4a038c1201fc03e80810106280a504c60900fe01f40408083147a291c501c4cf29f12536579893e8c171e843048721008a01244a6857b0b162934548843d2632196c5048a031452137c2ad85a30a1e29dc35586c70bde19cc397853f345e0eac1fb88f9116a229c30582493075280e37584d50b2a51bc3678a64929b17ec51487a10c120514526866d087a517c2bf894c93d310f42be945e8f43182402280430092020404187a1140627ba3d0c60913d21e844f24a35a46e42ea3d0c74d00fe01f402280430092020404185890a1611f42fd85d70b7e131c30b8a1d0f4248b24f4c609008a010c0248081010627a4501c5890a1611f42fd85d70b7e131c30b922d0ef71d343bd49e98c121b8c4ec854b0ab627a4470995a93d3182491b882326ee27a24ecc6cb008a0124285857b0b1627844f894810caa1cdc4ee931711f2137c4ec88b50a1e168c35589e933e614fa4fac04300923f6c90584592441275636f86db13811c46304807f00fa020404184cf2a4918265018a350c1227d404080830c2e011402180490b1217ec285847d0bae16fc2638a590e2248b2494c50b0bae11f2304ca03146a29b404080830c2e010c023892913aa262c0fe86091f3927565018a8b146a275454a892914fe19ac6eb8a6d0d961944021804704ae198c14b82d506d652aa494ca351bae280c54a8a6d0d96374c47193131406296421e89290afe25726ebca03146a2a543728a7e93ab280c52c89d5140628d454a8a9b0d9201fc03e8081010610f42be9a2f11ee23c444e93491ba61a7c26785709ba7270c36f804500921bf437f854b06d2143c36199da93ab280c51a8a9515361b2403f807d0102020c52c843d0afa68bc4789349099e29b42b8869f2ef924a6040807f00fa020c2678a030aea05cca77892913a928d65018a3514b1373e2f693ba946b280c02480452d7e28d426a88250e3a15ec2c4858b0d8625744fa8a9b1b9e37463c388fb299d373e5019947302266344ea4db18caa193c5304b058b6e17343b34a0394060f142dd88d49407280c1e24a6f808a012436f9a0b14271b0c2884a03808a012428585c111a927f635586b70a2127de8268f93217924a60be895c92273dc48248193207d1fa606b978b2f751a3604a80dd1b62669a267c4cf01221fa449499ad0b22008442982d5078a035c1e1980b13ea2a2c328841114fe1844257978b0cd612e448997bb0d1a2a5410a99b49253133c04887e9335a035c0228021009216442088cdd0c2212bc31b891312524b242c585d70a1524a64948595148e29344a7d89114a924a65128a29312228ba489c6f3104a159436b85d10e2521a650e85951479214e06b868307860b3c3238cdc904727742ca89e08fe717b499187fb28491fa62678091008a16443f4814732991fa63f484cf012216441e2877b8e221dea3f4c4cf012216441e299ad0e2229623d0d3950b32280a3bdca190b3227f2388c7110b2a164c5094711946a165c4fb4609816625722fdc0450092156c28545eb8dbe0c0cc8044cf8b220f140298059099e17ac50b9279078614822f5c0590b220f1426780570786203451c859314b514ee02b80550d861adc1b3452180ae014c323863d05a5133e26785210a7627e42ca8a008a7716642cb8a1a8a43016402b80550b221be42a486c307860d9a267c05900ae014c2c886832f160f0c16944c3847610ac30844a3884a65c223bc0d9005e00b4c47840e88db062c18994d886ff0af411b99e2868f00ec025967a8677021c0459661250d0c8627684ff0d890aeec3d854683ff07fc902848d240107fe249848f23fd061e0128134825f00541f58912817700541f5966a81571474283409dad46005202dc0e50156016cb39812f1be9016e05580ed00b614ec3d0405b8156037c097805b1c25026e0f480692d8d016e02d86af2f0e00541f580532c6e1afc288405b8156027c06d805b01b20a7c05d805300864c0c08384c3025e17dca7a806700d2393c7588e6b1d3e375471a8191030e049c3d887ed2e89016e05d80530086027c98181070156130c09785f729ea016c033806b00d2005402086b50c7617ac24384a309423d4c7998e4f1d6239ac74f8dcf07ba37540e481e91c6a1dbc78b819103ee1d443a98187024e1ec43db884d0f921dec3f48403013a026c94296c10a42165445385fb030a0dfc40741878bee53d4b2a88a51e0d04be21a927e817702ac04f805300864c0c05f80db0176036424384a30942041c0338139015601ac3e1884f1de604dc00a83dd0806148c7908f53086649fa05dc09f00a6010c98180bb020e019c09c40bb81560a7c04f80bf098617dca7a80690f8a1fd475497451d2102e63f98138815703ac0768e3d1c1e3b0404f80ab2d163b1a055c0eb1c1e38f4029857b01da3b0406d80ab026e027c0ed801507d61afc31986af0a221424b1b97090b7e4db40e983c301b102ae0298043013e4c0c00a83eb0d7e1abc71081232d1a144200ac0ab017602e40ed8015025e390c768412f802a02ac05c9646802b02ec00a87110bae3d5a067d3af0f6611b200ac0b9002a02ec27a84fd1252) (q (ReplayFast.packedGroup 6 0x18244c682dd00fa020417987f31382193c0218049010626c426884bb22f63ea422e8cc692eb0e94c16497189aa15da4aac6f707764f5a498c60933ce0b744b249118e86198c1d148698c9a680241dc6d3295d1fce4ba87f283ff07fc80f902109164072411c6df2b751fce3f9860900fe01f404080831046247430b883b2c42264241dc609133a010c2bf92c90b16198c7ea80b312c9208e304807d01020bcc41182dd05b220ea317c7230c5d20ee3f996751305208e3f980810106185c8d047f38072182403e8045008602040418773135e257454582f30c2e0b747d890650b16068c8cc45eb8cb21fca27bc3b3049e636a01cc4f712ea00e227bc039104620ec3718911120e240c485880124aa20f41d8893114c217ac27b89cf10d2093c4c188bf2fa2251a2f5c9311076182403e808105e600e44118047261e260cc8485eb137524c641d860900fa020417980391046011cbea8931139a4c3c4bc99090bd626da498c82310765f541d886e31222242c41e890324aa241c400803927ba26dc43489792f9e24fa488d8fb104520ee411814514ca209453b45eb873a17aa412c64d076219ecbba92f7265913de3718823139e24944dd40398072182403e8043008e020427b82f3226220947cd44f789ee2a1c16e8822807313dc543882305ba00e427b8a871046182403e80450102244417983b120ce4fac4e0831907a620ec534889f0c9a2532488c4f7152213dc54388232faa29a201cc039104b13dc54388230e9a182403e804500920204179877905ba2444b5f8825145e29542dd859520c5244627b8a8710460b741d8874d0ef201140248911033a0f5c41a923725da1bacb5f8a2e922313dc4aa45f988b645ea01cc4f712aa24c427b8a871222208c3a6860900fa010c01c804901020bcc3bc83b105ba1bec7d28a690bf263247d888c711a61c343859237107a3e7c7d592ed07ae08c40aa84210dd6077ca69493189ee2a1c411860900fa0114021808105e60b747b6492585f254b2487c36b2725208e411860909ee26ac4d089a710d22594487839d131e0ebccf395b127d626a2487c5eb104521a6304807d01020e84179982c904718244d38609131a13dc4d589a10e4201fc03e8043008e0204041866d0c9a28744ce882303fa2594331891d121e0e7c1798868921f182403e8083010201fc48e8663133a26842f695ed2d2a2644124825b0c5e263a411c60900fa0204179860909ee26ac4ce8a1d0cda01fc03e8043008e0204041882312ca198c987891d10d30a5c4c782492bc9208e30489a10da6011c17093f122621ddc4d4477b8c9a1a2a38ac6650c9e010c0238049052660c416a848308fe15ec25c977732651b1e304807d0086011c040866504b60bcc14b45fb876627d227bc045008601240408083121e13dc38885fb0a1620943bd86c708fa185c2eb85bf24591b1e02280490bf6142c2a5890f09ee1c443bd88250e2a27bca7c89e48bf713dc388890f0e2a19b42c4892513c2277441186eb26bd13de48786d70bf6162427b89ef13b227922fdc6d70d8e1c5402280490a1617ec2a5886934311dee02180491046490c3bd48698e2a23dc478889d246e24c4371995b10d264ba498c7150cda28a485d8a4c921f1c5448789310d8e64ccd1789969263243c38a864f0cda24c44f489713266265e2c1893692e31b245018a4c92631c4450c857d0e69243e49889710e2a19b44f489c50d621824504890f132d2826cdd8714938b24c447892370e2a19b4304871112e227a44cb9903145125c647892370c122674c818a4c926323c491b8609008a0124b5f871d104a134c2bd8931133a286437598fa926323c49a488f910021c543368609087a27a42bb8997126205cc0be9937138a25c412d93008e2b282430489a70cf61c5436f8711144a27a45234a1d8c12011402486e30dd626a4b5f89968e2b1c54504c045009226ec5308655143a282437186eb028a5afc5124a1d8c120ec44d34a098da218244d3867b28d127d61278bd88e2b1c54304807d010227b44c182f3008e29843678db10c12269c945940b139d1c5630489f5134e298436793ff139e0c14d0582d907621c524fac609134e26ec125925905b25efc53049bf8d921b444df49d58766233238ac3690e2927269c9875a929b19b4345460b8cda4c2a304c9c90c1618244818785129a182c5344609810201fc03e8083099e18249bb8a7a8c1727d4024860b008a5afc530864f13aa280ea04873493eb182c02480452d7e25344eac08100fe01f404184cf0c1223c491b93770c122884c8e8a729393182c4bac58b1049253e16a92e4903b013440e494d8c16182402280492d7e20942bd85890b1651fc52a8a2f13e210f4a2f867314f5243e2ad88da8f430ebcadc4711808a012426f855b0a1d182e4a687a10c121d340408083129e1de430b860b008a010c02489f524163f6c848845d245616e42e585d3245a143c894859509be0674498460b8102020c304860b129a1e844a786170e9a1de4363890f150e27541b58710921f1b1c30486e30afa68bca4088f7113a1b7c3638045008600e4023804913ea482c7ed913d212248ac37e86ff0ba61084118831902ae44a448780e5256d253e4a6860b0c12253c523494d94120114024858b0a16152c3058609129a28f45238975333e5f041d789c8929b) (ReplayFast.packedGroup 6 0x129a510c6c9338900360a5800c943b08a4ba247f38dde1fca50cc4db1b7128362c697f2941319b4cde4a0781ba669a501c6df29050cfe36f833e932f137c4cb49f582a65c2a4f8c6df28a927be392982493db194cbe149e9845e5b2a4f2c1e9306922b636588ac93c319acbba49dd8d96575a4ecc7233131274e36693f0939f194c55d49cda222619a4e2c6e32cdd270e02096ee9383015cb5449bf8d62572a4ddc65130e126de00d8437048a4eaa010d87d2dcd0036084812680131164006879d016e00240098020936750bc4d8c6df06810a161429790858303b416049af82960424291884f2d0926ae88583cd234d26a637597b6934f0e7492649a5a55a0c824d0d92f281a58624cec4df0aba245a2a2c6ab0d6215124cbc05900aa157437885449327056c0ac870093230e9c1d4838d067b1b7c19e498b82b606540f049878b4e20324bac30312e9260e00d8ca8930315b40cd845b160125d637c94c28f73037c3dc4965967e2d545a697d5159d00e601c8b511b4e15fc69640398072160c2be8b32909f1eac42780cd0026100a4aeca850cc626024a3c6f90d6e1aaca7e84130852142249fc4df0de24f5249bc0893305217e373866f0802181442f84949263006c35b87132ee2091ca3a492b803648bc93e492981ae1a0c9f1491d8dc61ba46cd49178dae14323bdc41f24051c5626a85930b02583a388c4d1085a142a304c0ef256d09ce37886d727b109b6329824b05b609ca0ffc02f0066063a041c083222e0f2c880408387a2666a040c0f72ab101fe332825d017a0a5a03ec151027501268cd98091fad011e41693810f0e23f42bb861f0e69011687b8feb091a43d2021c01b00aa4f2a01ccb090b02346a010c04108b2107ca2e401f8c6218fc14d401b8c12006c4d08711003618240ff93eb13520c0cd058369280a23dc44e944b1349006e38881ff1b624fac00d801f028a4df44a3817d148d007e00f801b83fe4fac3888db10036273c4e999bb2da1007e16e83ad0e22093c0ff8db1003e1cd4398857b0d3665d493b883507a60da4537401f83fe23c447e9277107a0e0c1e982f706d2682a00dc71103fe1b7c01c860900fe01f402280470102020c933839b003626bc4c5895d0cba0b6452c8581272a1b3c39b88f9113e2a2c338877a803707fc37b86df008a011c933839b0e221c7c304807f00fa020404196030036247448b8947125624dc1258671087e4c7c49f401b8b5a008402181ff060a1bdcb01826d0776182400f8081302a08941b381a90035010e0ff826d0dee182436f8045008e499c1cd93e1008601247c499bf0baa176c28540218106008437b9603335a10340ff826d0c121b7c022804724ce0e6c9f080430092077438a8fa51eda377c7d3819f29060f7420c8fad1f6613a42e88fab0b5a3ea4b148fae8e2b076c37b960304da0eec304801f0102089400d426d83fe1b7c022804724ce0e6c30499e71262260a00dc01b00fa182406c81ff0dbe0114023926707364f841368715033a43847f482af21b51fce3ba99be8e2b3f7482b82af20b909b60ff86090dbe0114023926707364f841829a0b06d21c4438f89a7132625944ce866f087e160445788f911fa268441e990f07b209b40ce90548e231fcc54387f30c1226ac16e87f314d2193430489ab0ce207fc36f871515221b2c1819a0b06d21c44a5586e7145d1c569f581fe8d8f0f042d6923083ff07fc494871512ea27b4363898327de29824bac71503fe24a43f9898f13e21b1c4c393ef14d11b1e304807d01020bcc3f986c712e91c5630481ff136224a43f989ab134e264c4c886d10cde57d44b286c7074a1c52156d00322ee0abc8a042a1a06e47f4157915083ff26c430481ff1326281c3f98a0d131e24a20ffc60903fe269c25d866f0fe626ac32d89292bee196cab441ff932e24a43f989b7150e1b4415082ad136607fc2d28a253312291a0ffc07d010626c422884d10036182406c80430042012420781ff08b23d8c2458f5c9367265c4d88609003e00840408083091e123415785ad044a103c8a642ad936e0a843f98a870cb6265c494804300925e544e782ad091e16b41e08fc908b2479a156c01b00fa18244d880d9055a0f044cb42ad8086012480984591eb50a863f989b7150e196c49486d10e3e19f403e80831362114426889970036182406c8081055a38344d993a911f223c4c4d993105e6273c7ff83bb05424052156c9b70fe62a1c32d89290da21c7c03e80831362114426889bb05520ab44df991911e268bc52349bf8c1201f404082f31d7d26ee3f98a870cb601f404189b108a213444cb8929008a010cbca89cf0782251c7e291f120f2160c0ce91ef0baa44324dbc07d010626c422884d1132e006c30480d9008e12ec4db8e971d363fcc4dd83c7226926ee32882a9055a4d64c8c88c6936f26dc304807d008a020417982dd20bd26de494860900fa020418c89b705e60b748ab49b78c1201fc03e808105e60dec16e91910e1a463a4d9c0430092407c22e8f5e936358c44cbc039151624a401c8609135e1fcc54d898fb37655aa4c6c6ef257525e637b9602925300e44e196311366006c03e860901b226ec4c682dd01020bcc01c89c30042020c2d68929200a467c249840f231124a63f989c10072270c022804300921dd44df89790b1224a24bcc9b31376)))) (q (q (ReplayFast.packedGroup 6 0x23e440586e10dc6278c4de83b90e5a24f434f81731ad62c8c1d489d10b2e23d4ab3874f1a6e342c10a980b27b630824ded9ad07720c2c49e93f307264b3c92697cb031630845d989bd164667e4ad48135033a41c24f3c6e30dd61ba449e86d513c61d1c1c591f693c71bac37499ad0762278ca778c2093c71ba437586e3127a278ccd68b230dc20c2c36a8dd92be635ac4f593430ea21a8434a869f0762308492689e7073a26224f5c57f2ee6342a4f3c17307564ef42b98885102e2a6c12f822303ea501cd1549e38ea21bac37499ad1afe0ec461094ef02e635ac59189d18d2a1a7c2c08a6e937b190c5018305277a36c24dcc7350e66186434a935e9347048c2864989b35a31e24c2c88711164e044f740b986065782008c22b2afe1ea4065800f002202e24bfc3c1292125ce06e987d140d25be1d994e492db10f42bf857092d305f445f49638d4e0e124a5c24d0cda0b84c8597e690b7164442d894b0b263164cd68d7e9297216c2c88c592c6235624a0c7732b6a18c43b3485b8b22250442d8593078a252c4a2895db35a35ea4a5d9ad18412516364894490b7250436485912c620f1c6aa885b128b66ecd0c49418b225604b1889410b261dd46ab49418eea24f6cd68d7c921b0eb4c5948f5887a68bc2be9604914305f42c088a0915708d4c4148a1b0ca4e0402388fd1bfd21ae54d86c490b75d9c9184019809e006450e48598c9e672c39a485581920f4c1588369042a3852417c2db300920663919984888f111c1f447d3806a118e54d83e8864710f4a2f40058646118c00287d288cf196c2334005800a297c4a288190b02663a40cc03f008219546f848058ce642ea201c59326bd00163278005114623c46fa893d034f160439a4005834e1b5c0208015007a001439487750dde22cc003944d0862421408b96ed239900160028dfb14d500163358004800f1b5c2b287750dde1c5a002c86b246e001c002806500c61ba4ce090bb31f6237446284032b1608623e9c7d30645200e2c186008fff10b426847d39bf628ea300c3af25d6240c92a87850e661a6c47a44638646292c4a5858114c619546fc947e8647069c300832314960514231898505c200ec01f82710ffe225c3e98a6288c7162c331999f095656d44a589d1137a2a4c1d7882f18850c8e19187772ee64b24331895d12ee25a4486866b0fa6228c455923710b2118c4b6898d131225cc41290bb12c602a44b743239032197cbb9880314be0c8c45588591009200e01d803f05c209c43ff8803112e21643e9865f0076010451d94d712792066bb9803b007e27ac17082710ffe278c44b87d2900b00ec02089eb128a291432f94d68c032a3c300898d1532069c5428805145a168c49f83f714ce1f4c45088c4900b18044c68a99034e2a1452986732176241c9e98a670fa7193419144638076010421d86510976118a300ca0b034e00fc0208a8514ce193430088a3246e1d7454c86e93382294a3e8c8e5260e4bfa3aec7752669119e01d8041087a15f42334323807e010430041a79482069c6f58a79064657b44f3857f12810c8e6f58a79034e15ec19189b9073a12ac2a3894112fe05f42bf89e72c421dcc53e8a71075e610a191c9a30645180e44f860a8647069c6f58a79007e00f43018323128215fc1b589e72ee629d2301c81927a62974301864d14e1069e0d389408c0700fc02086d30c0509de2c584aa834f00ec01e82770c42187c3ae854702fa069c3e8934924ee15dc35383888ebb09dc3ae897f0cb229723aec2770c3e18643ae8a7d28be287c6f58a7900820054af4475d9bd6634453c427784ee1a6401d80410eba279c21e846710aa216c9a488050aee651c0b985470fa626e44d1c6d314b91f4e6f58a79007e0e74c0d830512fe0e5c12492508ebb1a546f58a792bda163cb108a5d0da61b2c4dc8a75073a12ac3b8854712fe29c453e824d0cda579213bc03b007e010401e8277034e37543e942779c0a281413b963114f909de0b9817d0a8e37ac53c803b007e53bc99f9301335a268c1cf8249143e19ec1d8897f04ee1bac2ca99050eb938167029991335a287a702c03f0082221c6ead3d31ba938062c08735257a66426ffc6990e6537ee32a94051bf34f346fa4deb948237ac020803f2eba29726fac03f008237c636786029bd716044a04dd58c06297200dc01b1ba9379e00d93969abb006c6ae4de1803649926efc01b2a75377600d942a9bb3006cc5d44cd803613326ebc01b2741374e00d977a860f006c1834db9803649f26d8c01b28f5139600d84e4998f006ca0e40ad803602b2654c01b282915ae00d856a9187006c4614bd980364cc255dc01b26212a6e00d933c952b006c9814a9180364a62545c01b252500de00d80368123006c0484a298cf628a22fcca8b0bf2462c22c917c8bf311742fc4a8b9f5a3ea422b8fa4950f2a1c2c1857f05b230ca543c5830afe2f1253fd16722ca12347fe4a7b87160e9253bc729321929ce9699307327d02a600d80a894df4e242b94a6da5ba6862112c681044929a600d8433270504e60a7813894cb054428f848d0ab129862d58cdc93db19c44f642c180a20b02067c0e5019d29660728eaa94ab164c9924a4d8e3e6172523c71f263d28f63269856945f1b2cae84a298dd65ec24f2c04f13c9278632689e0944b1caca4444a78d06) (q (ReplayFast.packedGroup 6 0x3a9624991b49cbf03ac72f4ea38c9e393a721ce431cbd3a86ba681090f625ad43de80ed0f364604291918c9d3f0f441e7906a9d3741741e690589d330fac00a829105020f843244e299c52447274bc75f2ab5390e0778e429c5338a420d911a9d2b08c48974e8d84624362743c057046e024273ed0f10632435a73dc1c1219139e607480dd205539860768e6087d3104c1f4429d883e0a72738c41f07dd30560298c149cd7036c7358053012139be73780e501da3ea2737cf8901d24392736cbd924f139ae7358e6d01d2038c7ac4e6d9f2203747f64e6b81ca03b406f8f5e9cd3455c1e6916e8b0b15b42c247618ef21d8c3b081d29ccf457c1e691769cc705344b94e6181be40aa72fd51b2a2a3ffa72ec63f03e539662d68e57878e0752349c23d04860cf2061c42d01851a4634986190d2139567d1905d21c2426c8b780e92df5394e32786c925f1394617082dd16c1030e07e80c2820b029c0824e4fa80a1b3ca904e4b85ba2da2724c2e105ba2d72723c2dd16b5391636488f49c8703847f64e4180b210940484e3d837a04147174e3b86ea1de271cc04b1fc538de0a992b3025938d6a33840d1c670f9c2884e31b18603624b3c2e105ba259a061d6f7018538be1b980429c5b02640c14e2b8dee0c0c1af4e29a0a2207484c4e278f36388ea73974c9c430104a2e4e1f8f7a5a8270ec3dd0539386e36f832d0d89386670c8e1b0456451270dd15f1c3308b411991409c2b451c115916092273e044894011854e00424d7c41b091626ba3b4c1512a6d1d9e2c587710dde1b543a187470c62198c3b487670b861c5c1ba83bb0745384e802848d2311383e90b848f0916409a004c41f001138361f88036864f0c9c94a4e0b849a1974d0e8382944b379c5124e0795764bc2702c5e30bbe22360b6810113050ca636f832880271614448888d108a1f241f68013030537fe35986c30a1112c6320863b096137ee0aa83193025000602682d1019a00043c14df988e25ccc01796569beb056c9da4df181ee014c0b889829bd71c7ca4949a985f21b444d44ddd8dbe522a4dcd46b11e226e26eada1730b1149e9c583d5029a056c2934d4d89762e2266ec23b03e531e6319874298b31b542c585652b31305607a809097a368340c74bcf8cda650a5e6cbcd1fa63ddc0cc8f84979b2f3486881a320852f360cb819b21112f2e02a805706b91a1e443888b10ae20049c08465220a1a1c4f74bc980ae08ec0484bbd8ce219bc3358c149763132c2648090896f18dc318805300b212da5cbc5950b2e2c3a5c3c6f1271d2dde0c7961696c719b41914aaf8de263843894a8f8c7218c4b524a7d82fa5ed253cd6f72df2063a317c24d0cbe18ba4bbc6df060a0e7481d472f92ee2e1c1dc872e92fb1bcc1ba99ae8e5f1cbc5c3897792ee29f45e8472f8e5e29e45e686c90d9a2f3c5bb839d12f929e65de8a79155e25dc5e89773172e2f2c2bf843d0cda517c5474a798e5e1a545e79a3516ee2ef4ab38aaf12ee2f442b286d909862f2c336935f0b22165449f8bb08e5f29e45e68aaf12ee2f443978c590daa0ec45b18dd9179253bcaf9890302e62ef42699313302233725e4c97717a266b45d88bbd100a2f2262ccaaf18f22f3a397ca79179a2abc4bb8bd118b22f3c5de8581179252b43974c5998b21b545de8aaf12ee2f44af984d3335a2ec437585950eb2240c989896d19bb5dcc5cb4c598c6665a253ccaaf12ee2f4453c8c59179d31e64bb8bd118b366b45d88a75177929e64bb8bd10dc625f41ce8b7714f22d8ca778173335a2ec45de8c3db29e2e9647099b894f325f41ce8b7706d625dc5e886e3076263ec485883d07a60b745e5497d92ee2f44371830b12fa4934929839316c605cc33d83b131f6242c41e8a790dbe5d8c6ee8bb1177a15ecc964a798df62abc5bb836b23460f54b4092952eaa3ef48384a758b02684a4bdd643039d25de99a8775179a2f2c5e486e5078e1dcc5e7897712f629e447c88f7116a227c44e86f72daa2e94337988111ca29d43024a93849e0ecc1c34a7d951e2ef45e5866d14fa42ea547d9ad176129f6481931314f92a1617c838294fb61645574a79a95a5b4253ad4ad0d921a2c34486fd0dfe0b94115841b1a9929c616a89c894df1b1428483eb002929ae3b9962094cf48f4a43943e94c70c0c1ba833c94bf1b9c96c889d2972181428c86fc94bb1b2c44b889d0bfe1bfc0fa83692bc1294e1259850948b19b412682e1075e55844a59531118e60aa520c24d24dd28ee21083ee945b33741e1864714472f6411197ba943f51ac4784a1d85f2373a505c3af25d6495ca1f4a058ce619b461e49eb865e082a4f3c6f929f9278e198962a93a303a4b9249bda5ee28f24c4c10d030524f6126995f10560e1a42ac2e105b2302a3a7c6e30dd61ba449e99ad1bb2288c3a78d7f0daa57cc42a895d9b624c0242ac6e90dd61b8c49e99ad0e9e35fc5918d6b13d61ddc2c589e68e9f1bac37499ad07720c2c6ec89e30e561b8434a869f10aa096ca3e8b23073226246b581730b0227442cb88f50e661d3c69b8d0b11f223c4aca880b26922574610857705ba5ee431682b306d20854d1548558dd21baccd683b913c60c2c3708695176651c447c88f111fa202c91b883d137a53bc610867b33f20b643ad81db10aa64824dec695335a1ba43758bb328e2) (ReplayFast.packedGroup 6 0xe9c01f8305067a4aa44aa403f8aca007c394803f02d604d408a8773075268cc37b8320819f17342eb85c1050d00fe1e385cd0bb6007c3b983a90b8215942eb87290522033cb7f968125824dcc37b83c5044e08fc884803f16d20a8c09798e5068a556c8ea82c120e9033e00f85c11c1a176c2b285d716d2152c3b985cd003e0ea415185c12fda033c1f483c51cce323c71b96b51d7e042c53340cf96d2270c15191091bbe323c7da8e6f08b6033cb974e6b9f5a06748304e67866e39f45ab90de9c1b0f141764abb957638342314e5987160e9a72ac303254d01460268050889f41448908ed1089d1d9634087650cfe639271ccfa9033a417a718c3cf2359377e6ef91209b4307bc112427d851609f2690c8cf2082064c7ba401f8b9a007a103c3210656081a647d05b07a241a260ac2451829007e2e0801f0cfe635a53dd6971ced27d608d8bd8803f159400f49c39c72440a3efd0e91db241123eec335052d1d8694b98ad07490a6e3198643053500e67ca828f2412422c7ea89f52439007e2e085db0fbe00e400f84ff19da13b40b5846b0e521f744e18761052628bc37b8116945f18cc3218298822f05ac08b954d0641270e94b80a71d26260412d92b10ec6280a4c0c113031d1f7e2b185db003e13b40b5846b0fba305417383c7209d1f7600f84ed0fbe11aed04962a84f75d44060401f803e11ac13d85db130111ae09787292e121f74b21875f13fa11acaba4981b1ae1d940ea43f5a17e44947cb911d1302448200fc03907ea007cc6b48d788b65e3a2b3c9fd0edd007e2ed803904f6158c2b38765003e08f460a81d484f700e42ed827b0e0b1c14c6b47df8bb61f7a41fc8232d011c16050863f0ebe1d943ee81d702320c240c7427b807209ec1fac3f531ad113e8928f97223a448441f911a87eb18c4c8b43e18d9a235cd2542a3854641cc0cf81a11ee10a8e7c6981d209109ee2eb827b050f55dcc6b427b8bb6158c2b38705047a305413d828724c204bc01c872905460fd4c9d83e113fa1ca4227933732490fd62ed85630bae159c3b281d71cd60464184818f03fe00b41fa820f1b420c5471b908d1ef2421c84197151fbd0a8e2b1926105451c1601c801f31ad0c961e081d68547442414791de8073170401c42918852104a103c16b287900e63b98039040e13b4d0442078ace04d494b83a5022a0f04c564039825e00e414882070e0a0c941cd812f0ac61ca44e18e970545270e36f85db13fa14443ee8e5901425baa382c5d70e520e94b4086f726726054185863d2a8a1c0eaad847a840f183401c828d0412158c01c812f0e520e9410384eb09f60a8c3af925c85470a0423c8e98840f00e41d2828d05220a24c0a8563082627f4509812f0bb6175c15180a10ede18f423d80c101b6081c72a8e6684870f441e791a8840f38c482895fd21fe44840aa91192236041622b89c28073158c0829449020a159c01c8207065e090a194c6650901090ec6b863527bd081e1d2837b04b64ce411f8206807304141b4812f0bb6158c2eb85670e52152c16a937104860a2c1cd832510461bdc1e28c152ab611f472c84e3025e1ca4b759925005a08946908bbd0d16232c46488d3113a1e1441e83d3065200e438186950e090ca639a9031229e0abc517428f833e06847bc420986060cf2082c3c70209081e3188296820b081c275812f10460414c0a83a4840f041450989fd0ede18fc1cc83a5067a081c104822506bd04162b181050c620a3c332923114f60e2c19e81ff07ea284a082c12f0ac63b5c50989fd054604141f48eda85471ca453d876507160cf4194977f2dd5041676b89fd0bae284c2ed85630ace1ca43b7863f0cd21a040828283067a0e9416a854b031a413c0de82a3042a11f4690868b1196232496c889d0f0a323cab58e9f1dba12ecd038d629dbb3b746819031091e48a276ec2cd247e00e26d0d11922423e5c8928fef20a2447422b81a31b4104164fe8a13025e0a5c082839b06820d7a082c3a506520824bfc96eb020a024276dd2612fd60a5a76bc4eb025e1ca476b838d0dee556a76cc1a31f113b5e097882307493b460d18f969d9b387c3d84ec39d860f2c1e891129d8745d41e690ea9d83193436595df32b5392e1708e4a83f319b40fc4ebfa25a454c18c905a9d7b0eeca704b5785c20b745ab4ebb9b9e20a2231c463006d39be0a98e6e9c7338e48d24e6f82b241ba6efce5531450fa63858e6e8547015437b92312c620d7c6ef863d0d8650641f4426b84d60a8c3464eb1a36e4672647cc8f18e6324c4728c7e945f312460d8c39184e28bc61f4e7d9cfa412274fd1bd226e0c6484342c182a65ad400582c09d373a7c74d4c8fa80a5b446474ead8c9e57dcab54eab8da65d6a750c23d2fca0bb241fd09908b620fa737c43726c938a68328ea121392da67148b689c730f348e3405180a238e272ac3cf07a246c2333c3eb002a0f84333483f8a4620fa714c0eb1cdd2da673780ef01ce3e42533c3cf14cd00fe01e803f00763daa5b2c2e3079e38a25accb59222a03ac83f91f52df642ba5acce5522e5299e17082dd16ae2d945b48b590dca299a754d0512d3e4262509c6b314253a3631c99f49c63183474690fe8fbf0f1c0eb47dd81e2027c718476181e2027c06c876133fd1dee257844b08210b0607681e10fba1f7c3c882c10ef5))) (q (ReplayFast.packedGroup 6 0x37644ae501b86060d9a80ac6c909aa23d2809c3ad247525be9c098648ecb41dc3b2910a919b0ecc4b788cc92270cfc39e8912a00715fc19142e781ae0b9a7ffc39f19d93ff61d796530eb53fced07990531693fbe375935f329e186447881a69fdb2a0c4b442e78d060b9ca594feb8f0e23ecad64fe38f0a56b23c1cfc30f064782514c3b114513f7e0ea834903a13f76c79925715253f6e3b790ee9fb343348858765032a41dc27c91e0851f029c07a81bd051e03627ead27330b13f4e3bd934e9f9f1b14aad84e909050aa615482af227d3f360f78a9a9f8b0c2cb044fc18dae587c7deca9b2be53a562c0992c8fbb3a54899822f22bd1d863b087dd066d38ce67594fd1c653ed684a90930796425a7d8c22d0466450a3efc7df01ba3fc27d5c6d72be63ea61858a2e9b0705a49178d829c372a6c9a04a2f9b620e62149ca2f1c360a4a7d3c6af0d821afc5374719848a1c627d2c6af0d6a1c627cecfe907963faa7cdc4311791360e8d590e7221e0f448b84709883a446a383c7090e0e1b12093c157024d26266c1916c8f9f26243e79516840b08140f94f979536523401b4f93b29e23827c8d1dd220e06847e04f8d82124f227c3d3b72a2d1e0e0d0910a80030b4400087830f52000ca8943e387c6595a7c2c0fd2f5651e4aaf4f81a44642cc28f92129efb13547bcc43f2bf53b9e28f8ee69eef1adc2844f7581fa55127b8c6df2a9d3db616887d89ed74934a114e1f9c3e1f627b4c6e32b361bfa7b3c43d0afe66c27b1c66d325615e27afd8fb17ed3d766838a45175d28763928a1c9eb719b4c964f43887a3d0a520c64f0cda2902705d2550f0a382a7acc259006d3d4636b948c9e9b1b3caf84f49910665027a3d81b038e51f27a1c5ed0c9a452a7a0c6cd05f20ebc354407f80fe2aea052d6d7018a5eac05284b29e73423c7ec819d224d3cd605e8aba9c630ec49fc98fa939b273471890fa9e5f0f0c1ae4f2d8dc60ebc17c9959247905c60b893709c63273471898a29e571be49574f29a7025d7a793c05300b212ba792d6d71e47075c1c581d09e3f1c84374945726ed3c761d6997491bf4c5439988f1269248dc46f4f17875e0ec45fd496fa4ae25ba789c64d29553c4632792fb2b59152637c85490d8668ac0e84f07a45e52c4a6d4f038bb2075a77fc64f2eee56b2779c6c919110a9680d82a505523fe2777c09900411dbe3b790669dd75b5cbaa81d89dcf1e6c42787c29dcb1f643ed87bd275e5bcc09d4edf81be0782004c0e900110086076802094db19b45364edd846e4c32727c6551c9d20be329882e948b19445224edb8452543276cc3b12b4912160a584849daf16a4c194ebd8dee3af274ac2331d293686114979c93d708fc4f54235846a3682768c15133153b0e12b93ec9d7f19acb8b4ea99fb209bc89d42a1a06e3f6c150868c9d3f0e84b6b4c798d5e31e274cc6c93431103e0ff840e8e0b020c38291789d2f190431d84b2931302644c44e199c32588c74a4e7d81da5ad271ece3d24363f4c22c92069cdf0f0cb164e6b87620ebc5f84e699d8645748d783cf21f9399e7338b971622166458f4e6796562cdc2c98b1c9cbf5fd472f85970b2a34ea72fcd470b3235ba72cd2ed25ee253272bd62b03a5390eb848dc52dad38f671e8fcd08ae3f3a71ec45b08ba481271cc6310c720b2a71bc153025138be32796e08e070b741708b5e85cf0ba41738090867f0cfc3818e2f1efa068c81c4e2f833606647b4495d92ba4972714c64d0ca61cba707cf8722463f5c0c990d2930302844c048cf919e4832160c2c121dd3836707920f242d377e07180ef20093486aa281d0991f198cada4b658b12179201fc03f22423b448284b598ac6673a073c0e701d24642533c9110db60e92488c9110749284e3278651161527de6ac843f1b39270e32797773431233e2499028907f38e4872401f8b5a007cac047df81be03947b2476f833a3eca3b2c19121991d7e33282810c911c1687783cd22c11c0e467833f032a06847b346678c626592070ce5f1c85004607080108acf1b54a63446b8daa1d1a227cb0b09762c6a103c4ff040d0fd69b4818287d30b74bb4433f9a4227da19bc395074d0b06833819121910a8e0f98aba851f0af41ae401fac62007a121d16921be06847d04115888a19842404011829e004201cd5fd048639a200fc01f00725b5c08a84ed0b8211ac14797570142044c192818e822b17041478039022a176c382428f8bb6170400f80392dae395a106c305332d04562e6812f0ee6170401c85d7003e1ca41d383a9060a04541068e59071e0a3c23c8566851f1ca4318863d0ebe1c0a106c773003e0e9c2e09814822b1dcc00f83a70b8200e4bef9814819f19ac3378b148073033c01c403f851e422c0ce8fd4807300fc01c84ed0b82682201cc3c7007200fc08a956f07d20cda08ac6f7003e00fc2b285d70b9a176c01c82a30b82395409785630dbe0c54cff876f05da18fc5b492b1022a1444509833f047e083401696eb07ea38dc83a411589d620fc7178764807317343b985c10ac6007c39483a700721d7c4fe8667071e605201cc01f007e1b7c2e087730b9a04bc1d383050bb60f0408a956f0ac638d42eb872933fe4cdcaad82ed0c7e2da41ca8e3d16b200e47548b651c510a1e3ef8e6b0342067c7b640398072113a08ac01f0ee6) (q (ReplayFast.packedGroup 6 0x5d42d684bd14fa332466185810eba332c364993311f2227c7f783c517e93fbeb8d8cc894fb16b43ae8a7d1ada22841e28c2294fb16b41e28bbd0c5a29f47f78995133208646104fef8c9e5b4447c889f0d920eb416e98b3312635aa53ecc2520e235ba4d4cd6d1142308a316cbbd1a76410460844bd82ea12f43ae85ad0c5a33540a28fef197518b61e2864f31ae19a43168e0119ae41045fb462d997a32d45f986c90b02637a25ec1750b5a0f143ae89a9028a1b242d684bd0c5a366461785ef08020eb49488d19078e635c31a85890c7a28dc30691ea946f4a7420944bd9a8a12f460b49a98b5a26a41e28a7d146e635a53ec6c9343223f441e88f9116a193c70088e5185a0eb416e885926ae4df251bc6c9343223c493b934911ee227447c889f0c9e28dc2c0817d30da258cab89766946f63246094a19ac0e146c30249a98b5a0f1432789a91c0230c4ce68d929353351c60c84bd89aa16040be804730d9122647295f9343105d60ba89a91b0e36346678a33146e34fc6c081f90432362c6b9858102fa1b5c2b2864f087e56b447c88f127a6227c9a4857709a61a64c238d130b1214241f5975b1af108662f7871f0c9e1b243729a191ca623e447b88b5113e2274c4086050d1261ec37e822b07f612f4244815d0f1e229c3fa824f04a208624d4c175135234f46c28ccd1afe49a46b8938d02fa10fc8698d890816241c482890327a622749898a7d143215e42bf869930f61bf46bb815d0a7a5862869cccd26ee35c421f817d120e240c9e9931314fa15e42bd84d30d321b5c2b2850907d65d6c6bb49a982ea26a2868c6732182429e8538d6e8c1365b4304987aa14f193c3649a191ad323c491b937711f2227c45a86e90c0a122ccb649a9935233246598cc30c9e4c6a4d4c9a91ada34e46bd85810cf21ba430049a983f226a437490a721820ebc9fd8d68a14f34cc842c5810c0126a66b590c11a6d05d60ba89a91b86359c67a8dab142b41e484a49a982ea26a450a4fef8b02541c3c388fb29bd28566b08dbd142a36924d4c9a91982151c66d8a15a0f2541a4d4c9a9142a3fbc3278e01210a36a27f7c64f1c02367a50ac64f03f21c7c6ad8a151422359437686c91ca61cc447c88f7116a227c44e8a5f31021a24c3d86fd05fa08b42a697ad0fda0b7410c49a98c9e26a47008d9f0c9e380447288b10f0a29d6a028d96948723e445a88e49353193c6ad8d4b0bde1bb426a858102fa37acad6804718ea23e447888b52692258c1d59567042a50d2201d1d1239e1474853417582ea100c6af867919de368c40fd92b2129100e0ba840287c30be41f04403880632fc26ec7d10a8d100e0fc938d0dd61d544838903116a4c4cc2c8d9d11ca35220bac175080605143648a751a8a366433c903b1b21100e0fc84030c9e1bac74a83f90b325b84af886cf1b250fe63758d47207e350a0bac1750a8e19cc1fc8cd519761604c6a43f98ce6193c8578907120622d43c288e5034e32d20bac17507f2207c1e190c10b3219e46cc8401326a26a426e8c86903f3c5cc9f8907120622d4989950711ca36621fccfef1a8905d60fc864f1d2a1bec00286eb21a2166497f95f1120a240c48586990da221bc3c2883d2b5a0ebc413852702ea06541ea83d704660dc4b5d87d105ca207c2948a4307f24d9a868ce951a860ebc9fd8d40a183160446f50bf8c9e304498d8c1e8d4b49dc1d686a5326142f625d8651075a631c3529931118d18b62c986c90c5942ced0b90948807100c327866d215e240c3c281a72da2335a857d0bb25fe32d2201ccbb0806335284ed4052b5a1604668509b8d9229d284cc64f0cda4bb4a3489030d36594284bc6eb0b0205f42ca9280a12b164c828508f8ca263fa845c64f25da17ec48187852b5d42262cc88cc9b9f13540be85930c52414218bc89d0d9a193418b8dcea10f4e24a83497bac5625ea201c6eb0cf2100a842c8e52bf25b4226ec6ed2ace6764ace44dba37e624a18ed1972326146c8c1425387821bdc6ec830b268649749de8a9a80331b942f787250d9a0dac17c99b921065fa447184db09ba495440a8389063a094c1288018a0e722d44379072a1071b34a5b458f8b1e12aa83fc593305d41e69e388e4a0eb41541ec495d86164ef46ec895d0dbe62b2316c581271218b24b1c96330b518b60be85810c5a187c2ba506b89aa164c8359262a0e762a496949a389a60c7e4d1831e8c5b1cc4478934902fa16042ba85730c5a1a9c96d50718b022162837c3b31fb941ae3c39912a0d30bb476789ec91a366ac46892fca0cb10fc9689990a0c7240c98990618af2417e0b993008fcf038c3f3505db0020d9a82dc3b9061637647d586f327791a8e1d885950afe1a8a82bd1db215a14748f148d39192234c92a87fd107a5f3a82ac571032a15e27f6c17d1fd9310e2bf94a28c530be43668628950705f45418c428c531c94314505182fa6062827d3870819413626a9946a09324442354a238786095c51194b09f4f1ad47d3503b8dd6501432a903aa08b08549694fef82fa16547f750438f0a5014398865d0e5d410616e8e52a07f193c364866d343240eeaf888f911ee22d444e9030a07312e43484a938766648c549460982ba10743045031918a146c37e50298c9e37ae3688dea9d2b05f474a5021ac9618445458435095d407e1f58e4ea03b) (ReplayFast.packedGroup 6 0x13542ca896d0f0e2424c8d4ce1808e272c67a8bff0a8e33844128cee939705d4b1889ca94ab55dc23e94fd2851272e0ba80471395271e4e38c32946b06b40d49608939716ac4e580d730161a0c1e189d703ca078c51a84c90ba6176452a8647059e2d9674397ba94ab035c2d5997d14c227d4a7e81ff0dbe142cb1581d8946b0f0c34180d71e4e4d3c74b979b095e647c322844b0ef653f42538ceb301e28b4047801d05ea0d0476149f58b5665f49c38a6093af0f0c06b97f903aa37440eb49cb9396313461f8c2718663f5440249cb938e272c6e1986d1b6e3724415889f13c1272e12793d124d257924e3cdab1b2a368c4128d9c93530b743288e5893331b8caf2404782ea58c402343e9849e0eb41f4456b9a5e36a4625986d09aa15aa37ec6c90df915ae979994686f315ac38942e78dc61bac6654047808e05d4173837919e233cc66d864f0d92160439b88f9113e151c51098932e36085416a98f518010de64cc83793122332a1bcc3790a8d26660a28cc9213633521bcc6e90cda427481f88f1146a335a173c37919e2333c4eb8cdb0c9e427426a88f911e222d49a485470bde19ac37689991802035cc058683078626a4658830d103260449f9824902e60b9cbdd82cf13735f8c1108cd29333227c4f08ce286f30de46648cd510d71bac2c0859509aa26e21bcc6d70de616ac327866d0a8e17bc374909d11f223c445a9237265a4ddc1d5860901ae602c1bc89990b2a271c651830d10320924bdd99c304461914320844d10d5266633685470dd2427447892370c124cb41d588f9113e22d44e5830d27e60b9caee8b848c131824c7d8bf48c131bac85d8f5e8b071b944ca40478b0605d430480469007131c5b24047808e361c0a28da521ae1b240be84d5188e23d4c058d2a808f16ac32780471b1636044fa96d10dca0f0c47c88b51329011e2d580470d921b9cd0c88f911e222d49a4880330160f0c4ca8d9f1a4e16040be843d12e1265633598810c0a23fe10a83f70fd1200e3649a1911e249dc9a488f7113a23e444f864f21ae310461a989330f616040be83cb12c5011e32780471b52312c0d384d5301623c46979349328d18260ba85830c12051437188031f1e35b2401c99901ae602c34183c3100518260ba866d11fe182406b980b0d060f0c6c748ff8dd6265406b8683078623fa4cccf172089265632785fb2b5e23c491b866d0dd60ebc97540478ce2093c6d48dc10b0213540be8a550dda56b4023991111f21a6c45a99c68c13193c2fd8c25132a26646108c1f2b5e1b242c088f911ee394c5109607116a227c44e822b0c1223126e8c1ff023228b2450c6eb185a40fc618458382ea160c45089a981ae0de2450c8a1135227d66c38c29339a35e24d4c56521ae30d4a628c41188e13545f785ef0dda40a2450c6f3075e228406b868307863c6c8e58f19074e0e9412b94b32fb209f436f8375138227d2450ce95114237444d44e958dd63a521bcc6f30b561b5c2b299af0e260ddc1bc90208b0705d42c1908b01ae602c34183c31b1e361c51c8d731b02344c18685810bde19aca67862f27e623e44788bbb116a4d24173869f328d363ec9a90850d2a1ba46858d8f1ad5421647f8d7b1ada19cc84248ff875e42640be88fea11722844d48dd1185241c46b94dd1875e1ba4845458382ea436cc0585830d3e1a5437586ed1b3e349c6c7c17d11e9160e1e186833016035c40185831b4a374469545838b56193c2c1858102fa069c478934912e210e436b856532fa4d3c53085d1270d160e1e1980b1b3e296c68f866b061a160ca6793f311f2200445a82e734422f1a173c0d70b560b9c12b84c92f7612bc10a988690070ebc84b88ff1b323464339880291ff0ebc327866d31da426447f86010d9e06541248d8f33ca497a86dd0db0dd61bb486b8c40a1b73a5486b8c47186a3104327858109aa05f42f7866b034e37ac02388f911e22fbc45a934912c60eac2fe90d9842a559a86bc24f075a29546d290d3b39a365a74aca05075e3a548458d9903bf4fec6c841dd83be0774a085045a12e30bc2fd86551b2137462c084d51ba2651a186c3c30b560c3c1868a2d17b207fc9a785dd2fc529562c084d502fa011c1c348a19ad6228461042d3880217bc26a926314aa419444380c9049222d482282d2a09710fc7feda1733f63ff27c7c58102fa64d41d7804711da4af44b14f1d8de666ba4bdc43f09aa1bacc9f98e912064c4c2bc905502e606640cd904b12f63e3a65fd09511164e04c364c03a5a60abca5448b9b0da312a45bc8f9116a23946cf48738caa35023c4c6eb19f2544460144bd8bde658a1e4c82b1e3905d60ba85ad097a1e246668cbf19de336433784d50b2610fc45c8bff079267fc37085470a53100447288b1116e4c4c43188730af212642948173019204dc0ec48b999de151c47292d91196278467047898b5a1e246af8d851b464254445938130da0f1462247898b5a0f143ae87891a7a36246b88c270cde4f74c36824f05ba0eb463f8303078e1bdcc1c47898f1230cc60d8a15187d1e265de824f05ba0eb486b90d327ba0f1c37b90d911ca22c445c92550f1220f478e92bf07a60bdcc1b50d9875a093c6a48c7330da0c0cc1c50d79ac6369c83fc4d502fa41fa869cd5913ee367461f8fef89aa05f42c994c894fb1a944639358897b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c1738755120e241444f889d110a332ccdc860b18a60e845c1488582ea244241cc839110a41d24f2c65305b6092c13a49cf939e32c4667857f3322221c44f8a3d19c5273e337859705ce1d544838911113e328c51e8cc492230b9c2cb866f12221d524c2c1330cde336c66190af1223241c416c8b5103f23942a345fdafaa3342235c565298a07e2099c58b0db6330465986eb0bfa65a43bb977303f211ac31886390cc632d46508133170216547f98bf28bfb32cc375866d0e4232f465a90af0b2a1354483890512064f4c44f931312da3284af685fd18a20e845c0871b8ca60b84317d8930a8d17f618b8cb682eb011c0ba84838ee64cd2221d5d331691106126824f16cd0e261e1986e85ff1b548244175808e162c0ba82ff1ac2361c1c484ab17ba36f433a8da5087e42543c399271b650e2617f8d871ac2326c0fc81450dce373c6d242ff85fe162c25583890cf2207c6b692ff1b32241c20088b511890e266a28d39174e0ebc7f642ff83f2051437182ff0cf20ebc97589051206242c40b9313107a2224643909518f50bfe6a28d3918de0ebc54141f98b161b6c3bb904882eb011c38d8175105a0e242c582ff03f10e262c586db32d21ddcbb9846b0c6218e409942ff8cde12ac392838902fa10fc17f8985049a42546c085ef2fb90e266b98bc705c2194cc3a8d9f11964b6447242ff977628545eb41f989560c543928d3f1a9635945d6817d049a0b843298d5b03f217bcc49862f2fba232c4648d050872110c22092d924aa1ff42fe8389139e0bfc33089e50ca60b84c06930b07d6232424187fd314d20b62c586db122205d43bb882c981732044e98d78971332345e389d31b2d2d7663a8d65175a274c6a9482d853e20b45198d8b1ae632040be8a1180323602416c82d1422425444388b516ba1b9c4728dcf19292d7650a8dc0942336a464686cd06d6367c4eac8e513335164c3d482d853e352c5088c751aca05f400c8d5a8e37011c4cc882c82671594ae389bf0a1a04cc198871b2c961ffc7cd8b5d0bd126660ba89d52db64b2431c86310b165884255866d0db626642b295c7137e143409983310e365724b2581ff018e1ffc7cd8e0f16bb5a442ef49d58b1612ac3368777133327544cc881f14fb19b45d78f5d075e093417086531296198446989efab8a1a3c0578439286d26665d08d331a7609344cc49d593aa166497f89071206242c40088b52626495441e9051075e5f3c4728bbe93ab1bac3368a090cda2e8c1269561075e20dc3fd92eb24ae5f3a416c0470b161b6c416891192225b6a416c0470eee19b441689d513de207c53e4a93887e165c7fe4a7d99de31da4f7cd6f1cbe05f482549d59a6634ec635817d13a920b6336882d0b324bfc48389051206242c45a8817262620f482889ef11ca222464249ef8b324bfc481931320a2241c45a88e51b3520b6336882d13de28267ea90ba93df33bc636482d9cbe37546a346a599fe62d45d344f7975a62d468241758b1605d427b9773028a1a946b08c471b0e32fc6d246a59e2e1b8c3528c17185e20ae33c881f887e165c0be8ffc8d4b093c33d8fdd124a20dc3ab95e5190e1fec255994931d6364227bc58b02ea1e240a284f71ac2311c6c38da51a5610ec1d68fee89ef3c5c27b84ab0d4a308c6058c43185d1a963718725049e19ecaf298fb0c46351468c9821178105d62c58a0902ea5dcc352881f183a30a46258c35087e1b9c6e7909502fa2fbc443888b09564e044f78b6c903f5dcc2c58725049e207c9ee83ad14fa12ac549986d105620b43c38b5d087e4254c878d7896bb61b4415889f26162eb2549cbc711a64c2a53ec24f18ce323483f8c80903f093c72f8d651b1636a4c3983ad09aa60ba352ca090d4a336453e84ab075e58bc48389031216200492a883d2f9e2d845af881f16b929f61d7962f120a240c4858817262620f44448be730b22fa2444c3af0dc60be4366836b30d6282a352ca09049e0ecc41b87570ff61a943718a932c5e24940be890324aa222472895b12f9e1cba444c4ab2faa320a352c3b31cbe32bccea926d0956240c0be92552f9e2f0a0bac58b0f1205d444486a5183a30a46078c3509761b9c26a85931b9e2e245f784ab16d91a962c58ccd0ca2282435284ab05da43e453e8d4b175a15fc762862e999b093c6828d1f1a2605f426a843f0b26404a352cbeb18ce194425d86a4911315ac6c541759412162c6668cd90dc605d42558889075e29145b08c4316bd22265ad9a1b180d05d63718175111205f45f48cef875e1b341b589c491130ebc5058be917ce15fc444417582ea301266cce5f183230948598c30999b093c1d98ccd19b22a4cb17817d106e1d5c48187fb24aa338432898ff326e2e8a670d7cf1729336672f83b333aa49b4481817d24aa351c85e8d1a999b0ecc127858b095632bc3718a93124a05f4636908f18c932be1d98e5f33aa49b4481817d24aa5b4c6444a538976294a633d3dd18e92fae9ee8c688d4b1a9446398c693ab1b8c50549cb849e0ecca9847898b161b6c3bb8565298a412227bc6e309ee34e4611926b1ad913de3718789139605f426a8595087a413427b862917d5272e6a28c2f2112321a3c4ccff18ce373c68c41758f124bfc481931324aa425460389d518c9011e0ba9631008e272c0ba8cf519c2602c6578ccd19b2) (ReplayFast.packedGroup 6 0x19acab142bba96210e4c05858b09560aec6558af30ce6151a15dc66d21762bcc4828cad189e2274366836b0575136e2d584db19e633c460086e70ce20b742c584ab18be1b341b5851719621944a554517941a0facc068ce289b713542ca82e70b1612ac26d814517f6316cc7d836b120a240c718889d2626076c91e896d0a9662c465544db8b1612ac173866d0c12241c482890327a62274989896d070a28341f5854709b65864cdc8c5689b72ff44128cde870b19b46568c4f17e239ac1b582dd139105d612885ab02ea035cc0583c319b6335c66a8ca50a8e2474ca98651132a0b5426d417584a2162c66d8cd719aa2fdc25582e731f60ec416e890f18a900660999631070a011c09981750032361c28b967509ba2eec68982e10c51145e0be87771b16162c28b8c8109562eec17086291a26602c5068c2907d663f46bc4629849a44143fd934924ee23ba28bca3327ba284226cd34f0ef6647c235c08f19a511369a7830d8992132c2d589d7061a59fa00cc385008e04cc00c817502fa16acb3a84dd08d6136437385170c5241342bf8887111620043eb938130be11345ee46298c5234aa00cc385026616ac02380190a32011c0998175070a1ddc00c84d902fa16ac28b844d1a562f744eb83c30afe093432f80b303b61774c8f82d5308911363738629209a113444388b5078626545eb4629973e194c17083c31a4e624c8df89948a2f145c6958c4717ba41342b5d8cb3169145e0be8517209a1134445896f16d9145e5cf8c0f0ca60eb446998c889b32f840a2858b049a0b842268d2f30161984c1388b9015e1e2a226c653049a05f4826857f087a02cc343401982ea113413b86e709aa05f42d584d9301628341f5801919362fbc33882dd301a324200cc72505f2006462396d31d7636ca00cd3dd135a006462044d98dce136464d8c69209a221c44588b5270261b45f783c3132a325226cc6e709aa05f4314904d1a5627cc5f580191a4d11360ba877709aa1c942c584ab193a0be4226980b117236d441486d3307e3702226c58b09561ddc54b85ab0ad6035ca588a2313ae0f0c22680310286078c2ed8e1b252e07621c2c047026613641c244ddb2fe0e8c3a444d982ea16ac26c84dd0a2e1466330858d141a609cb6b94fd32a1145e371817d075e41bc28b8c231a1a2ed44eb857f03b6325a28bc3af0dc605f4336962f2bca240c126931324aa2e4c2bf896289bb135c0ba44d982ea135c26c858d0956198cc13844530163934371817502fa1c9ccc0875f20de19a45058be689b305d426b86e302ea05f42c584ab09b231ec50586731af513661d786e302fa19b4505962f18c6240c2bf931324aa258a26bc5951ba90e16023813302ea0e1426b84d9028a13745db9621148a343a26ec66d14111366023813302ea0e1423584d78eee05143368a09176e0ebc469860a870b05d433192c902fa1ddc0a2866d0b1612ac5048c7d14161ba46be417582ea36941c281750b561b6c2c583af0f12051426b84dd0cc257b4506982707e6136226ec3af178209342d58d190cbe02cc26e8c2f0d06275c1e180a51b3263e421c8fcb0bb627d226ec67b321662d226bcbc1190e2a846c8438584a216ac36d858b095635b40a28c870dd60be479686cd075e2494354854b185e0f0c26985190a2e1424a7e91e884a3198ccb4417582ea162c6b98a7d0cc612accb48c771ade0be4371825082eb16ac2c581752c424b243188663014a05e431b85ab32fa4d3c21384cb061b035c31c86371cde0f0c7838b6482f33944176919b233e3ecc0cd81a1219243bc0d681a90356427cbcd851d1e0646520bac58b0eee135c0ba84ab09b905d626b81790eee162c36d85ab0e4e05d4269838503ee296c6d48c8d27ba30d406b89d7061a176c2ee86c50a121fe64f384ae870b1a9c34f866d075e54b497595b712061fec41a92552f9e0e0c1c28249032a0f5c16a87f901ae1a0c1e182ce8ff31a9c34f8777186209445b044d78eee162c2d5872730161984af68a0d304e0fac1f983f109ae136674f924f32a1135e00a844507461d7c334841132a2032426b8da9191a4f7461a44d7923a0ebc975890727a6202c1f48c312c3230aa0bcc7770b1616ac26e84ab02ea1a6434f86a702f2094464693dd06d630d412b83c3307a367a128c58b095616ac336952d075e58bcadb8903102620d492a8889070a26d45f4817314460f0c06b814303b105e626c84d70d4e1a7c2438a4f1b52292c6448d9b075e19b4a96932d141630c4481817901ae495454282510efe1e9c80b44dd89ba1b9c3fc866b103e347c5e38651049a0b84059930b2b4609d240fc5ab0ff213741d7962f2a0a688c483890312160fdc10a8801113e495441e860b19c226a44168b608ff313746cf83af2c5e241c481890b1002495441e97cf177d137668d8da9148a2f0a0bac72509ba17bc376881f02ea420c64641758dda05d43fc83af13525414d118be907ee0854416c3c30fd11fe637685ef0e4a0be4366880f0ff23c7c45a88e12061207e6d48c89075e0be435486d31b2513766cd86e71b3e3d0464241759e823192099c047090605d40998cbb19e213746644133808e05d409989850f1219bc4e795ed110a33cc667882d07422e3c98588cb25b2207a416cccf0dce317c41688e9337120b64168cce910b011caf6866f02ea)) (q (ReplayFast.packedGroup 6 0x4bfc483889f1b4657746ce47898aca542228bc0470092145c3a4d9e1178e369453a88f905c2352c337865d2b41145e02380490a2e1d243c487ad0dd235aa3d6c517008e01243a487890ef22ebcb9e8c1f14361a8a3c4d2ff12061e14a0287890f171cbcd168d928f131bac97f89030f0a50143c48a3f0d451e26397973d2b5e30ba3bdc8af29be533c5cd47499a661bac3a4875f9a8e350c3648673207635023a4ca0117465cf460986a3860a53640c68de707120b9a28bc049061b678402342519a66304c6a0867b0caa1b3c1284049808e0c343918517075201243518d67087e2f8c64f92cf249a0924626867d05b217ac6db46a387524e343a48c7f0d4631ca3a4d38d07521d243518bb90772493461383b105b20bb48b1474987522eac50783b91bb24d0c926961f183664241738d628d47135497f843f12064c4c9aa85788093145c1d48047061a1a8c0248b7d18ea320432e8e0080931a8c2c0949511ee23c444e93490e9210fca83804903ee0ee49a1933f2c3e05cc17386871b151d265d68581292a23e4400924d183a5f346a946a38b0243043518b7118d622bc26a86eb0b2a287a351d0c10b021b44d098ba10b0243043689a13249a30443a7973c8a2f011c28b830d0d4636346b3843f0b26135412d93010e7f05cc2bc871b910e22d44728dc28d470c3412d938d0e3631fc3518c728e370c349c6871b0e7e01243bc874184b64c040b98dd9087e1b5c15d95f3184e134c1d8857924e64d1a39fc43f04b6135483192fe8e370c349c68d3d0e36358c375825b260205cc61e471b89aa357cc948903262625b4681868589aa283c12d8dd9260205cc2bc843905761a1497846a389aa18a697f843f20c5145e023830d0c52145c63a8c810c5f380432a8c908a2f160412d949511ee23c444e93490c5e10fca8380490a2e362c82f86878aee1a7ccdc45179b0e145c15d8c288caf0facbad45178c9e145a317c779142e358430482bb183918a6023830d218218a463586eb0b2a2f3c9af4629808e0c342c086d1342601243bc858121821b44d098d390c120aec85f46098c9e160428bd9cb29290c3618683a90a2e36ac5e28da305c20ee49268c3305da0ec48b145178a2e32345e3976124b223e440097cd1b2d145e26e86790a2e2dd463b865d0dd61664af885fd8d9e320a28bc5170bfa493423545fd8da2410c48145178a2e493415845178da251c4ab58bc089bb34cc5d186eb2e7a4934609430d861a13666d58d491ae24bfc48388b511ca367215dc3bd1bce096c15d444d8cf2100453982a709310c36186844d191a13646b944db9b5232346cb8eb71b3d13666d288b72ad511ae97f8d6f3206307a226c44d0cf223c491b92ff1ada193c6b48d6a889b50146c8956b19050ac647c88f11016227c91b92ff18ee35b460f86d10c9e0ec416e98c714da5ee424783b906160da415882152a4d0c366a58c6d1a660c343bc43858da219ec1d8887304a10c3637586d11402096c6a298ed07560ec46098de705770c2c9a186f3249a0aec9804301a8a666e215dc2bb05cf1b5c7de42bb84be088c141927505910946375946882f734e44608d6082f32424c9741758b26217a069d62b252e0214c72404993f228c48608a38808f04ccb188019803204cc02380d302f6011c099801902ea034c0bc8b8309ba328c05987210b561c9c66482e1198610f42bf80490576035c34180a51f6637dc7e1873f0e82094418682e713ad0aee6648b8305c241a45fa42518cbe1924259824909725f9c98e846482f7336c0ba8b8f0b56162cb1092c9196218c4059857f014a3f5a0bcc0d3008e04cc00c817509ba16ac36d858b259218c431b80a5089a1bac0bd817917f62e2c3518cd482f319b4801817882f70bb46528b7f10aa16548cf40d3808e04cc00c817501a6333c6648b8305c21c842d586db0b1614646618ca3087a15fc059817b01ae1a0c0528fad061a0e144eb417b99922e0c17082bb17e9034e0238777026600640ba85ab090e1c9c12881f719e62e3c67886e70ca60b8436d858b0a32336c658872309aa10f42bf80b330921cec1d1846b053e035c34180a51ec213647c1817b02ee034c3d683010cd6151a180cb8f0166336c2bf8def062a1c8c6788cf32c16338c17086cb115a203c0f5830089b315fc21e81732efe6494c0896eb0262221c2888857293d11ae6788b8f05c2300415dc2ed1d8a27b2128c047026600640ba82510dbe011c3bb8019026616ac2c5851905761a0c05284d90b2a11ac6558b8b0afe4d6a235c4d90b2a135423589071206227c989896d0e362dfa26cccd5170a194c170846b120e227c317446b8cda035c37585ab25d60eac18684d913ad0e169a782e788d61dea15dc6eb057613542ca82e717f632ac7f98b8a85cf19b430489071206227c989896d0c162dfa15dccd719aa17f45fb425182ea0e8c3bb85ab0db6162c91a95ed0c6e11343758251057613542ca82e717f6316cc848b8a85cf19b43048903262625b41c242bb98aa2e14c848bf684a31c846568b8d028a317466b8cdf17fa10f4336865682eb05d4667825105ce332c66485ab0b1612ac629836b0576602ca588ca30896194428b42bb8cda2fd430483b105ba4e4a0bac2510b5605d426d980b2962112c15d8cf319e232c4328858b0956317c1b5851793ae214c2a381db05aa) (q (ReplayFast.packedGroup 6 0x51475b8d9084a3239468b417b98da304c4c78d448093011c128817b04ea01246c68d670b2610fc26a873f29dd0126023827502f6094402483bd28fa0ac469e8d851772214c15dc603120d0ac618294d902e64e3426a8f79060a53640b983bd28fa357c5d5994f02f3231c305404982f609449c6804704ea098402482bb18fe28c469e8d850cf205e42bf8d110562362436682f186d63da20bcc43f1462011ca77924d02e60ea42ba87410f0e05e46c442bb82f60944023827505e267b426a938d057610fcb0094ee85771bac26a872318e604946af9929120e24149e984d90576358a26ccd5f3252240c989868485e309440bd804704ea66cc6af866d261264b213ac17b04a2012402382f104ea363462699e110262f8a1fcc88733a509d69c68275184e36141d882dd077211aa13ac4d50dd609d421f83f928620bb426c8c4516d6194c97f916d1d9e240c485914b262620f4124857920aa05cc1eb83ab066d136626a86eb04ea0fe4a18843f0762683c481890b262620f482a83d687f310fca3e981b075605cc7a4427584ea2eac7a3839b23c50bc60bd82510092011c1788d67189a19f46c68593087e13543918dc905ba0fe45f183a905da194c1258eb5114e136483243f9989a372416e8c9f1b1a164c21f84d50e460fe42bf8d310a2e372c373836b1072225c18b8db68a2f096c54f82b187720c2c15843f99b1a1c6ccc842f182f609443918049008e4e34c9c82f118fe34f4613843f0a2e17ac1d8825b07720fe228bc43f18fe1c8c28b85eb9772092c16c85eb1aed145e1d8825b0a2e1a7cca089032626417cbda4517a4d263a21fcd3432f960fe498042f184a205ec024804705e250c428b44d9910e27b40cd857885e313549c6825b0c520bc2158d3f305624c02178cd5f183635444128d5885770c5c6a8417b84a2012402382f1057605ec26c8581060a536469f83bd28fa2eec6c38173087e19bcad682e111e23bfc9a484b9097615d46898591091e162481981ab0bc9136618294d902e60ef4a3e84d92a0e1e1c47d8581077a51f427bd5ad115e2f7226ccbad1ac20c362c088af11f223c444f934912e21894985417b808e21ac860830529b205cc1de947d0b022e8445788f911e2227c9a4860b02f50aee02382f133da011c12882f1061a160426c8c811a7e10fc15d8d8b29be23dc478889d26924c2434342bb94720aea26cc4f709b118bea4a8c9b193a1b24c9944f7aa0e1e1c47d85810c5e664ca5044d98b0231d436884d91aca0daca6f88f7113a61ec6ad44d9942e0aea186c04705e20944cf690c1008e16044358c6b292a23dc478889d269253bc0b99305061a397c37199b8861b011c4fc82ba85e3094402384f705e21a6421f830d09b230a45dd867d0496291c6bc44d98d32541c3c388fb0b0213644578b6c89b31a64a83878711f6164c2c084d928fe1cba34cc58133c22eb44578c1d11f2227cb8d8d6085e321ac86082f089b310fc2c087230cba529426c8699110e498a178c581182267845d088af05e21eb227bc25109ee1a8c6408c290c12361a351c6a30c5e31d2351c58120d630744c78d608a2f0ea4c6e44f784a2160443590c118d6304436894ed0dd234da26ec40118051366a52869724b5094612884d888d751f4176917885631bcc2c48565335e503c1bb84cc84a3011c15882510e91113687c8c471a5662145ee43018802218445a849916964b4a128c04700920ac412899e10602240c3c2940512fa1e2a180d2ff060225f42354301943619e43518d6b214e35b2128cd330dd609445d1973d182634cc50086a30ebd0946a3e83ab077a0942158c2b1008e296c6b98c8d089a30d492683a9057636946d4956b0dce0c02226cc8d131e3692158c0490562011a1c2c40111f241cc47b42b187720e1422682b10752472c92683b1183d0ac663b82b12ad635b2158ca1b05620aec6b690d11ad50ac64789237056211aa226c38525fe240c3c2940519064bfc4818785280a55ac6c843f9a3f606bc88b81a1033e3f2c84080bf2dd21c121c2c385075213721c2cc6d1a660e146098d4514020aec1fc4049808e012428b84f7089a363454f99e117c6204c3eb8c4c85a7164c391867505a5204e6b3843f0b261354391856b1a621624409888733d636da409c4d51ace164c2b58d31087e2a7c2bc8173060a0ee49a1895d128e0c445178abb0262614a2b5c56b12d911369c699e1102611345188bb910521f5c6134853a4d26702414c679087e1c8c1d8875b120e67ac6bb444d887e0c1426a92ff120e240c48588b5262620f42bc905502e65364226881f060a53644728c3e903f0ec49b7444da5fe242c41e890710c22dac1d883d7089a2f52409d38d1a7a283c5d582750faf1a8c3bc427589aa64e460d90bb0762092c16c89071206242c4009313107a0f5c82a861f04ea06840c9992c89ef145c02380490b021f5ccf084f710262eec45788f9113e361caee8d809027380432e864f17b913de2c08305175a34fc45784d511f223c444f934909ee53640b985731ac25774bf844f78b022eb445788f91002307416c84f70b121de4407c3b9060a416c1ba82ed146a628a3ebc5170b02011c02490c133c221ac5d088af11f2202c3d68c110ef227e435147adae7a19ec1d886e31a764f6c1dc90d88a2f012402385171b5667846a48d71178a) (ReplayFast.packedGroup 6 0x35ec13081e68563160439988f9116a16acc4883b9145618246128261145a35f422599c285472ec4cef425587720c2cc5682a30dd609546448c87207e3212151cd6f312235b212ac18b0b561bac12a82a3280a3642151ca49077223e447888b5246e63ec6178a2d04c2112cce18d9884ab1bac0c583b91bb216ac395956b11f223dc45a889d0562095491e854b289e228413092e512521a0c92689c1046e0bd41118bd904f909561dc8a511862098449482231b362f64ce141f7808e01240d2800509b616042d5862f11ee22740fb8d871936051426a86d10dce48f42a583b9061662b40b988f528a234aa0fbc005008e012426d85810c5e23e444f864f07720c2cc56817303ee327464086c909aa23d4634980b17de0b74c498c9483ef011c002804909b6160431788f7113a1b440fb8d8b06d661ec6c041f787720c2cc5681730b0218bc478934903ee1cac26a89710872189412a92e50d06493413e83a884ab1b44151825506d6637c62542a38dda1b9c6e0425591ee227436888f927a61c7c12a831730f636ba12ac98f1895079e05899c283bf30bc4508c1e834b1de4002c0490b56011c39580051bce098423683bd25ca1a0c4e0830b28820ea413e80b1889628b2002c049008e001405881a50b0221ac6118c7b1af61b4437494ec834b30bc6cc83b103bd02c62d581f71936361c54686d11b4a160426a873311e223ec9a487d507724d0c37982e712ba587c0b983a911ea25c40d28d2a800b01242d580470c9e0ee46ec830b26861bcc9de98ad02e60a8c3a78005016216040d388f111f64d2491b87d531f60b9c36b961f24ba0ea426998110aee30140d2c439098e1e242c4832903b662e2058c2b1183d0016023874f0e561bcc6ec83b906164fccb7893430df60014024886b056256bc6168be911f21b449e980b10af615942858657185502c6ad788f927a621ac5f486d111ee0c2cc5681730de64ef438f837d05ce1b5cb0f925d0752134cc1f82fb0162301c2c48c2b0cae3712058c26903ce193c368932f2b5e23ec3ea88f911e2267c336825501620c040d242558c9e1b4499788b50cda09541ff88c484ab1b44327871f0f020954bb282cb06030f3ca9442cb913e0694229868885630ec4c7686d10bf90a8e18598ad02e60a8c2c095ad11f2227c1588c292f8e3602158c5812b5a23ec3ea88f126921354c089071181e131c3c4858903b606940578a54854730d44c78c8c82f71b243688c7c8093011c024817b05620f04a3e85ad054635c469e8d7f1b0a2ee4391843f0cde17bcbee824b078a309a151c5ad078251f436f84dd09aa0a8c6af8dbb087e164c200867505961a04130935106020fe2165cbdb05da50c462291850ad60a4424c85891a510a8e2d683c128fa1fcc26c84dd09aa1b9c18286df0a2e19ac294868104c211b49a88173031a0c743358a0f17564c2c46588c925b24c4cd038605302208541fb8d0305963a8415145298b5a137417694310a52164c200919d2af64612294c5ad18362eac41788cb11924b643fe9a0704da08540fa98d71cba094a28bc4dd0e4635644fb85930cde0f145ea82e105da30fc764824b2fb913766ce8d491b462f1433588e5237e4c2a26cc6df1b4e36240a28d631b7e2f7c26a801f0b2610046a68d2d0b121264306921489334e1c20a42b1809216b41e282b0863b10fc2c98301110e15e2158c17b0092011c3f982b1063a34f46138d891afe361463f866f05ba1b941b586cd295619346bb431d8b5a1fcc26a84d90a2e357c64c8c451b7610fc2c9831d080219f42c9843f110e222c43088b5107a126426e92d3054e32e228bc6e709aa16b41e08bbd0a2e10fc2c98529087e1c8c61f8c9305ba0dac41c8897062e36b22b9d69d12d9145e5de8c7318360dac36682dd295619346a844d989aa358c6df843f0b2641e418ed8790af10ac66d38d9d1a9235c464586e711ca5164cdc417b809216b41e2817a84eb19bcc4b417b8092011c1e0817b04ea1b7c182947d0b021c7c3f982b1063a308c69c81451af62ed421f94df0bde1974c8a431d8b022ef4316843f063a1c0c729431d8c9e1c7c6128d7d176e56b42f7991485630bb42c0871f0b5a1fcc39582b1028a1b24a6f88f911e220049a49507182e35545d386a50bde19dc32e824b05b256a42c488a7015e3b1c21c86f70c6a3f3c51b831c856316045de84d90d920ac4c9944d98c9e1604ad68e0111f2355c5d4889f2bb909d6023804902f616042d687f304ea136469c8c7b028a10fca4a88f711e222749a498790d0d13662c084d90d9264cc47c88f7113e227428b86e52e3666e45f34517ae36308226ccc25131e31f213ac5810fe609d40a286c9210e1fcc0a28d5518de3adc6a742758b0216b43278bbd04ea1b2439b82b191f223c445a93490dce1354c0a81730ae6286442d42758c9e38043f98c19131e31c20bdc3c10fe605ec60f8d6f1ad609d463b947d175e1b24b3e8d6c84eb263c6b6417b82f609d41e0947d0fe60ac46cc81451782290cd1642b1878251f413a87f30cde39441588e53078251f417685ad0fe6366c200858931ae18d431e860d146e461a158ce510cde394c6188d1b14a62f0a13ac3c128fa1fcc6098d471a862e8c33b86c92bea35120bdc17b0fe609d432782b111f21cc4ab58ef2856322d444f88e52e3630b213acc871b32)))) (q (q (ReplayFast.packedGroup 6 0x3e5a186c7dd139a2da401c85e108460714028830d07ce0f441fcc3cd03423e8a1f3cfb51da2147c88d430da1fe0c34180424587721cf47b983e703ce0f2c14387770e7a091449b803e848b1cf417a8245007d0f9e3bb83b5ab66512401f4389a6860ee439e94ef06220e240f285c90bb60364b0b81d92c56386a1c4d34d29de43e4176934307721ddc39e8fc72c560dde0e780d9010e0214b4081352e520d72194c19f1d350c361e781a11f3d0c067db81a121e5079e0f3906d21f606747dc41e79f16067c0d08f6e83bb67bc2ca8597182105de024804702ee0ee42c5976282ef011c024817703ba16ac1dc832903ce16ac18583b9061a0c04186817305da16ac28c9343018a0ee438292951fb63ce482992e707621d4c18e992d067d0ca61dc81770b56079c18583b90b5607741868329060307940f181ab03524a5c1bb83790b164b2418089fc86f30d9c1b095b315210dde0d581e303ca0c2c6ec83b90b561b5451a94730de60ddc29d902106f10ca60ee85ab061a0ca4b0d858b0bc50ca62d581dd02ee146417690f9268603147ed430da60218e49644301a9fa484217dc85517310b2e16c8bb482ef05dc0eec1dd04ab4b3c31c858b246907761dc934d0b561cec12a92e5144a14840ee42558e7a1ce42d5934d0a324d0c06283b9061a095431f8647071e585c19481d32c56244a12ac74f0e7a1cec2d58519268603146ec83b90eee4c041808a0505da16ac17d82cb063a0cfc8018254867f1c0c611431d9ca230ba165c3b104420b6416e8f7307a20b2c5e096e90b2a46ba186d34d05da1cf439c85ab0a324d0c06283b921f20c3431f8647071e585c18e83298bb6177425694fd1b62142218ece57050d0c3639e873b0b564d3428c9343018a376498082fb0603078c2ed85dd03564a5ccef94fd0a150bee2d5872b050e58acb0d8f2309361782165c3b1176a26a45c942b1836212ca151d0cf03363f2212ac85516b50886c7d890b107a0ec471883d7103e0b740a2836b16f5085e19f838b1ee507de2c5998082ef0e7cb6d411bac620012024c0052c620122002c049008e001408d8176834b197c2f7824b0cee110a0bbc3b928fa16ac0d281770ef2079ca3e943108d60bb41d8919f184e16546194177877251f46ec83050dbe16ac37995f32ace0dd4ace93bd09a6085409b81dd25ca28143a7943102ee07dc61f8c27186616544388e6907ee06c4ca841f78762077c8ba8bb90b2a2f120bbc17703be303461390031865077e1d898f325724f6a0d2c3b928fa16ac54f8dc917c60b840d2877903ba18348d041dd85da11b44948221044607720d2ca9f268637641dc83050dbe4fccaf9956706ea56742b28fab05ce138467481bd043e5c8c1514177978a2ee48018b9c82370014024804702ee046c1dc947d0b561de40f383b928fa0bb40d281eb03be21ac6129891184507ae1d88a80834b07ac2c0886b176e2d7c37181a483d72f0c5b08bc10d921b8c1d898ec82ef011c024800502360ee4a3e85ab0ef205dc0f3c26108da4b9449486830442088c4e081dda45e2ec45ec934e82ef0ee4a3e871f062a0df487c82ed08d63b3c0ee858109ee23e447b880103ce311c6148c4b16da0ed426a830d0d921b9c418817302ee23649808795049207aca4e41e785da43e40ee858109ee23e4400919b336e162422641dda1f230d46d28da90ce2394a08dc3b928fa376418286df0b561cac37995f32ace0dd49de811b03ba1d3c10b81e70b0221ac12a8b5f18460b840fb4255b1f65cf44818fe31769079e10a81e7185e30b4ad788f9116a50d20eec6df07721cac1ba8dd90de6046c18293bd2be616ac0ee821781ae28b41c483e71cd907761dc947d2ace43e40ee858103ef4aa436f8dd92be60ee4a3e8a6309e2203a0f3d8fb2e7a240cb09872e83bb36948698c34834b5cf4a7686c9176d05ee2c096050ef5001600280490b56011c0bd81a50772079c518821703ee361463f8d8906d60774613421782f61de20f3c5ab0ef20c2c1dc98ad02e6079c2ca994f23f623841d8821704c24b9434189c103ed085e6248bed06d61b34c3d8c3e83cf0ee452b81f71916369c1b58da3186607761d882dd23665ffc8bc41a5808e0124002817b1b1a2a7c6d584d506160ee4c568173193e372c36686e706d62a7454c85ab090e37246e181f70dfe5fa462688e911c623ac10b82dd116a227c989883d33ee1a44c0883d907fa07720bdc005009216ac023872b0772376418586f327e662b49de96f102e605ec93481f7034a31146c28da3076228a42ca857f20fa34a40cf84c70f1238c41b48a34834b16ac1dc830b0de64ef40fb81a51afe309c4128d76834b0ee418598ad02e61cac3798dd927e65bc42d581a519162fb42ca81e71eb507de1dc830b315a062c6ec92e50d06493451683a908960a2c94d41a587720c2cc5681730e561bcc6ec93f32de24ef49a185ab034a0ea47e041a5938e1654ca78f5b114615ec2bf81e7181a37140d28c3883cf0ec4be2819f20f906961f58eaa82f70ee418598ad03161bcc9de93431bb216ac6c68c9f1b92370c17386ed006a09945168c4d1b8636dc36989e10c9a232c44b92d90bfe4b34a1a4005800a06940fb804700920954435817b07720c2cc56818b03ce31ecc488c7c83cf160439988f9116a0ee42d582b1028a289c37194ed1846) (q (ReplayFast.packedGroup 6 0x3f3419e452b95361432294cfb11c290d8682e83608a33588428c420b805a082a28cc6db28c5085e37c8362832739fc73281931bd904be0978216813b00aca21809c8a2f157c0f281470de215041f3854300b22abc498450f970e09cc49f842b008513de37195cf0e011376b848d2089b75afc251893e89b308c489e4499a38a424418c913c88f356341c8446b835a0d72231c25b28f1114e866907703324782226d06721de067c8cd42a5854a45e48a182af200905c6387817083e307c4c5f444b89be142495a8540889358ac5c3426788b21562051c26708c5027604e850f0d5a028a221c72b31b10ffe725814487f311f4c038e43302d0f9e35586b10a850ed6247951687670134768438d8512229438c99988713198c33097de86ef14cc295433f919e122c2479024809721e43c88551009e012c7fb431d8df20c72000d9ad00010b4e21184c127320b4a194c5531dba07ca18ec1472a064b7a186c36b02890c0626f994b31890bc621192b685a7108c2ab42b1ac3e66a2147c6c306f109568ec851f21550916a6580468443059ca1e421788f2142a109c6e306d60be41d795b72ae507ae03c807706f62f2a0eec3b1103e48e4c79417785da07aa024ca672db100060008047009216b43b983c10eda18c4ada408d8d020b4a044c3b31e5265d2028c291093101162da804700920f043b99700807f146c29190a8807306d41584001808e01240008177269a00e4b1092c90c6218e4325803f008a02240468051028a525c0e781dd0816241448188172626084c6868c7b1aea25b41b586a71075084e26a906083bb33fc6a78c6f0afe07f41b591c3042644e2028c2e129d6014421f859703ba034c6878d0913a6318a0eec66d28be03640cc819b1ef611347d9405180a219b439086eb09aa64a48018907120a33ec6808c6127a60c5a046c72f011a10fc33c8597260205cc0ee8b9920062ed20eec0d9176e2dcc36982f081b313547b14089811203640a28d91190e0dacad38d9881b3036417094eb03ba02cc25d8fb31fa211340818b590e21077668d8c6513a6345206ccd411a8e31b44e98d4481132dd45e18ba3175e1cbc5e0836b0da61664a92404581b2077410b804509aa164c04482211a5615fc2b58c47077a0b4c6de42219a9a34bc4e98c68842f2d746b041dd975a2eec3978bdd173e13542c98573147903666d48b891b49034e2bf88d0811b2e9c5d08f67172102266918d4d1b65014669d8c6b13a634d2022cd871816362a01fd62118f231644df94728073162c02440018092011c12a80490eee011c0bb8245000207940f185db00720e2c1c681a9252e1cf422140398b92076c39e8777269a00e401f80451cbe1b8c11094ef03b901165e6844d218e3ebc0cd919680734d3401c803fa686551a01cc5c903c607943bb934d00722f340e794ef08a500e6b158135005611b406c83b903b100061228047009205dc39e8777269a034c1de800129de00e4bc89755010a5a0449b9297139a0ca48764039808e01240bb934d0e7a0914069800129de06341de846d0e721ddc01c962b2dd24a5cb0d844d089202340458077010a360c4e683f9212601341ae84990c2a088c70c870907ce3e5c2688b6880731cf414383bd0eee4dcc5e5873d007224ac01f40398eee4dcc1de828f0e7a0e3401c81c10bc24fdc01f4039877a1ddc9b9873d06c23c8c35b85c126810006023817700924d3412280d3077a11b439e873b05aa53bc0c680012dae5f7cbfe97550592022403a83fe8003011c0248177269a1ddc39e824501a653bc0c682d5077a11b439c82172c565ba494b961b011a022c03b80850292360c1ae84990c2a588c1118abb09a21f745b480390bc2108c0e2805100020f441f3400180a20b545b489cd06020f3c7ce8fb5008a000210bc73d0eee085c1e583b503cd073e0e785970b2a34e20e7cd450b3235b2069c0490e7a1cec3bb804705da0c740e7838b01a65b5cbef97fd2eaa02240429681252e2734186803906523fa487090e30762123460c836b17c9034e023838b00920bb439e8739050e58acb7492972c36034c22489cd011a360c2e281c516d200e41fc8f8921263fa422d8a65209e438a0e7c31d00920bb439e804708963f1cb6b962b0772073a18ec0490eee011c1bb817307160e2418e83b105b22f045d38bb50b2e25ea180cf732dd20c0218ec1dd063a0cfc7be8c1687130b7472487031ca2392c0ee843f08161354441437780921cf43bb804706ee5b5c1dc9343039e4a1cb159681126e0e241e883cb22290dde489962b07724d0c1bb445396ae0b7472586cd03ba0daca92430d861a456a224cf9f21ba06848ad4089a8ce11ec22492a501124a1a226c2ed245e5f4a225c44b089a06840ca8f7e889b43140c98fac889742dc874819b1f110e261c4844b033e065481e444ba19641b21c4d0b921f606648234245808e01240bb873d0eee0ee41858389048a07940f185db03524a5c221d57906f10916023804902ee0e240c5934307724d343bb87390e7a0914b6b97912fbe5d540448075010a5a0494b89cd065224dc87690f9059238d41ffc22315750c3686e819f20b10916023804902ee0e240c5934306160ee49a687770e721cf4122962b2dd24a5cb0d835d06c22f2c046808b010a48bc6c196230826185435b8509061a17143ff80d30446) (ReplayFast.packedGroup 6 0x138c270905b0aa62d5442c8a2d15a1154e509866d095a0c8c30085fb0dd628b4561450f942611fc33684ad09620c8c287817311022c7cc8e854f9fc6240a258c47f075e12c2191caef15d20c8c57641fb8dae41ec261871d0af6179c2c885ab03f605cc509847f0cda12b44408b1f16022c44c8e92f730ad07ee36b859120f6143c37d94c5074a07ea287cfa9075612c2261c0050fe6011a258c47f0cda1d6c48187852b5a12b659a8b0b06462ca223fcb5508932c345958b3726ea0fe63678b4087c3221c44f9856871b19ac30243718bde0f82169c21531550a6e37199e8841b606c106429980120d4a14ac0092be507ee83b91db221643349e091cc83bf19b433c8b168327143ca0d4187898e0fe206cc59501b103c633d89ca811319ec04440e18cf6077a063d233146d00a60178028818b02bc3ef40bb89c23d4202dc1471e55012e2be92ef26ba1a5421e869f265215c2014c0290fa5006e21589b2802b08c46fd4009801202ec2ed801a801302ec00485d70035002605d85f501c2012c742804b0012031402d8015018e115c79e40c7802a0facb4d8f3d002a3ccc7a983dd2dea62941f640c5809602ec2e08f568013031405d8e810012031a070c55b19d5031e0628f4e8013031400493f7086e3b1ca2483d11dc102ee05d80c58b16006c2dd80090c76635c3bc404b8012183200dd71f0013002400d86bb00963e9a00dc5d90035012e00485d30037159405d80090d5e1ad406286bb1f4e006c2ea8008803700242de86b50d5e1c4c0c9863b282e1904a26945b095a012c00d40c58baa1c5a056c077030d00262b28008813b166458b401b9cce3d52004c0090d6a1abc00d87170ba202ea00dc0090d76006c35a86af018e1c4a00dc5d11f4d002635a86c10d5e006c00487171f4a58ccb25964f013a17f40899637152a024c94b95e104825c1c3088e9309621dd42a7804b002a1afc35d8fa70b7615841b8409d80123e94360801b013a578412085f7342a190c319964f0bfa031414c8573026252fc05640c58d8257842fb94f5296902760048fa50036012cb2e80e100123e942fe964b2c6602ecb138134801318cc00d85fd2baa027414d801507d6190423f804b25c63bdc6f28e91018a2c0c55381fb0011038614d801507d61904319847f25c63a445818ad503fa2a9a04ec0bb01c21c3400d85fd0db20272062c56b1ced0276aea801507d618ec35f86430c66599c07d809d0b120a5406240e18bfa17a435a86af0e26592c2f5401b8a9e012c00a86bb05a61dd42fe801b01c23e94b2780f102263a4c54a8fa7012616ec74b92a1127e0dc67338f3b1e6238746f940f18bfa03847d2855506e2006c16980f124fe10ac05d80150c821dd4025863b0d7e16ec2b084ad1cce3cec6f98ee31d3a08c400440f18bfa03847d282d3003602ec32186330aaa0a5cb279633002a0fac320847f0eea1ddc02586b50c761afc36085f50b760ea43b08131015a07242a19723095a3c847338b0f15fe2c9425d8f3a81c317f41698777066237641d2401b8bfa0b4c3ba80f1017616ec1b88fa50aaa1ad4357838d0096038400d437186e2376c73f40e18d7e190435a863b098614fc2568e671d063b8c1e88eca80373e942a7804b0df6005402095330892006c04f8e9701c2380c9508793127e399c7a240f18d760cc4b748fa70b76599c0788fde8a9f005420f84211e6d0b4ea6286b50d5e1c4cb2596330e2e17a42fe92972cce162c16944498b6a18a2169c6b50d5e1c4c12383310aae180c9cd404b8aca1aec7d3804b0d6a1abc2e887130e2e031e9d1944c80971aec7d38553009617540c9858b018d064e35786b50e2e1c4c35f86090a7d031e02585d50aa618eca0b8004809717f42a986b50d7e18b429f844900963a4c063404b8bfa154c35f86b50c5a150c224831502be14fc28a804b0df629ec0c989e30a9e3e9443e964b2542130c21588211516121c93f822716d20b4c1b8c15d02b639ca169c01507d60b4c1b8966c8c5b154c2f387750eee0012314cce51d651826a2d944c8aaf331c1d440c79d2e4a8436c404b8aca1aec063804b0baa3e9a025c6bb1f4e031c3ba87770aa617440258fa50b125c2474b92a10aad012e06385d10bfa1dd43bb85530bea1c34aea85892e123a5c2ab84150a2a2e1c1a6801b13c64f9c049804b1d0a15ae0ad8efa809700541f5969b1d0a380c00a804100b6012c95b87a91e8a3cdcb738e108aaf1afc35a855688e70a344f542d3802a0104c5082d3009e3aba063c5530d6a18ec35f86af282e1c4c38b824708e603e40b680c71516155e29f800488e71abc35a87170e261afc2a9801507d6179c05d80fd08e64e8cb34877d0e39154e2a985b70aad154e2b586b50d5e1c5c2fe81690aa6531494b45538d5e15ac35a87170bfa1c4c12385530ab2190c3608633072e0cc496483a9198e180ea778573ac960bca2a9c5650bfa15ac2a986032c6e15cc2c496688c071abc2b586b50e2e1c4c2fe85590c861b041cb80bb0662592cb3345fd802a0fac35f871c8ad71aec2dd856a8bd75314b3340c7aee6393406345b5845e08ac74445738d6a1abc38985e929aa1c5a2b5c5c11f4d15662d380468aaf1aec2b28fa68aa71ad435f86c10d761abc2de85c314dd0cde1c4874a81470e9c19b8311014514cea738484867b0c0c4118e2b1796))) (q (ReplayFast.packedGroup 6 0x2cc442c83c515890c8e58383c507f10a4e2a980ae834f0024aff41a58eaa4ddc0bdc6eb164502becd6817b003a15842bd81a5052600742b0817b034a15ec05781a71cce0c8c4eb833d0cb617ecaf1432395ea19b419141a787d6113c4eb833d034e17d4598433d87f22c1a0d3c04b034d02be2b0817b0af602ba0d2c3eb0af62d5458681a5169e56b442c88f915a2215c4dd89d7163906965aa8b0d0cb62cdc595857b0b2256f496a417b803a15840d2833d3452002428084ef0af61644a798575053605ec5858b35165213549638787121263eca77942282f715d414d81fb02f6240c9ae444f8aee2c045988b1f1622113cc8e457783be15cc30f864f28be2c922b9d3170b6a2c5a0d3c5731649069600e850109de15842bd8173034e0a54cd68577034a0a4a2bbcb2b16aa2c3459b901516a507ee5988145169a5204592417b8f0a4c4c0bd81fb0d924ea20d3c5610af616442d585a7067a11fc0d38b35165266cc58d457596562d545868b37270a2d4a2b0c571003a13bc00085578b5a682225fc5af0601113e96289ba88931b2481d440b8b4e001219ec009003a140427795f2852712b43398b4683db0ebc57741a58526399c0d281ec85270a6c14981d50d9207ec9d488f1246e63eca11934f08da02c20eac1d516650a4e14d82930d9207ec92493a911e248dc9bb87550c4a19eca11989f02e615d4597429396122ccc59392ef100a2d120d2c6c9034a102c4818785275207ee1498b0083db2c2459993191631069ecb5873511e24d2491b817b081606965888b0f270a2bf20bdcb0916664b5459340af8b2265ac224873511e248dc93b93772a3e151a051c30306c502362ab96be803b07ec0578145034e00745988b07169a66b43648b253312633200ec57b003a368c69499ad087a1c8c00080471b0a01141e0947d1abe2f6c6dd865f034a0234622401db35a00240a286c90002007436f85ad0af6011c02283c1060a51f4a4d80a30e6e05cc0c688f9116a6824bf6825309a613c46d8833d065e07cc10a817b1ada35149698d9882f7525c0bd41a783f602bc0a2857b0ae22cc45a68b4f290217aa057c1fb015e069c0f68b35089e119ecd68b28889f2d440bacb0b087a58c458d844f02ea2d1a0f6c1a7015e000400e99ad000216b42bd8047008a0f04182947d31ee028c0b981ed1a3a35244688bc483db01140008047078251f42d6857b03da68241e284d309e250c41769811107e221c25d8801183664dc5d541ed9a22340c69290793321069e057857b0ae22d5433699ad095902be0fd857b015e069ccd681ec87f3216455f41ed87f224e45998b01126a2c7c364993311f2227c0f68b2e87f30bc4364993311e24d241fc8aff332258c457e43f98d9264cc47c885708ce09d4364993311f222d49c2832b90b6581c28d84b085e316b442c8acc834f02bc0fd857b034e2ccc59b86c9326623c491b992f0b2268a20d3d9ad03f602bc2bd81a734510a4e586948115fd09d61788b2284a32d4c2b081d58b2a2c9a0d3c64f0b2216ac2b085b50d922c349ba8b2a815f002432781fb0af6000436f81a70ae21ca42d681d509be1bd4c60907b14ee4d2c19583f904a21b24c9988f910ae227c13a80af10b2301a057c4bb08764d6423282d5015e394213ac8591825094642c8c3083ab00040238045078251f40ea86c9326623e442b88b5113e09d467c82511a0d09d613a84bb25fa3afc5df42759a6627fc4fd81ed1a85075668d8d4711a22f0a0d3c001003a15ec2b885ad034e66b4364993311e24d2447c889f116a00043278047008a0f04182947d014605cc0ea8293087e1c542ba85771a161a7c13a429399fa62545c841d58d9264cc478934911f2215c21e846712e20752051c3c101450756364993311f2215c1788d3725fa2eca0d3c5710c9e07ec2bd81d5034e23c49a499ad008a343ccc88d0083ab15c42d68001003a07ec2bd99ad03a902be057829287f319fcb6a8dd3039212ca0eac001008e01141e0830528fa0fe40b980a3a6a20e4c0ea83952d86191c05143f9887a0fe425f859301a62eda25fcd3b09aa05ea178c6c9326623dc44e88f9113e193cb038a211d7e624cc3d804f045612fc17845f590b22b120f6d71b03d91586584804b16a515364cc84b083db1b24c9988f7113a23e444f864f0e3e19acb038a211d7e624cc3d8a5f0a9a08b40f644b18dca0e321fcc64f087a0fe42ba42f182ba0bc20fdc1fb09622cc45838b4d0ac2179c3ba8b4f0ae617aecd68b248ae716549ba86cf167515865a685ab0b5a2c5c98c8b4e896366b426143f9a57a069a0fdc1fb0ae666b400484f10ad61b5c2bd85eb0b760fe433684ad09622c7c37586010ac112c6004866d095a284caf983230962399c2ca85fb13ae2b0a1fcc56b16562d5459b847f09aa399c1fc817320b621644eb8ad08bd7284ca1085e70b2216ac23f866d095a16d458f8b011622647421d84bb120e240c79f885710c2227c45e8465092e09ac9ac45b5a62e012c57e457383f613c42b58571b35a00122b5c6d70e521bbc4598557000d1586af983228aaf00240b494610e0d1556004872b140650f20fdc1fb0aa71dd4287c5ad0bcd07ee36b907b09861c7427184e109a615ec0fd85bb0a1e399c2aa817307f2155c2a943f996aa2c3459b83f911e9155e33684ad145a2164a1145558986) (q (ReplayFast.packedGroup 6 0x158c23f82bb325e63ec1f88abc88ff0b8432983af1cb10fe62b2855b066e0dc414d81150bb617042c5872d0a960fe45598ab515561654c948907120a202c437889d26c648f409b8aa303a607444bb80c9154a0fa423dc3c32bb50fe61b883370b1615942a584ab333e0fe457081451e5a2bd21fcc58b0a96156c2b285c10bb60cdc1b884ab333e0a6c08a872d0cda0fe457181d5164e2bdc46687552bb624144379363026e61521fcc58b333e12ac2b2855b066e0a6c2a583f90b2a64a4208d4f908fd0fe656c8f2d15d90dc63918115066e1dcc2c585650ab6152c5958b53169e135437383f915ce104455c999f06e22bea208c41115cd0fe62b283370ee62d4c2ad8b2b0dce2d3c2eb858b0a9612ac4bb8ab915f60b841268b410d96656c1c488e930c22c321c4d95b2fb623a208ac3370ee617042eb858b0ac615942ad854b02e60e2408a84ab07f22d4c5a78ab916821b2c9fa8b4887f305cc393854b09ee2c9418184d50b2a14942bc8439087a10fc5838b170cc257b4240847b1d3e1fe41fc45258f0e24244028b4289ef0a6c255817309ee2c9c55585250c522bfc5228aed0c5b0ee4bb1462989562aac33686611bba2bb41d786231279149621c843d15fe198423d8b2107d6277227bc4ab02e613542ca994f01b264a44638439087a10fc482886f0a4a0fdc27b94f90c162ad227bcb030cc257b42408b131d3e12ba08ac54b0ab615942b1858b0bae17043b9833702e60e2439185db022a2cac5a98ae709aa1b9c27b837186e22d2227bc565066e1dcc5a9858b169e2becccf8ab90823274c5a0411585361044571814503aa2c9c336875501b2282c482843d087e2bdc4378b091632667c9b195ed022a04dc792441188222b845928f932479104627b83af082113debe0962f08ff241444e923d15b910461d88abd07e264bc482889d247a2b6406c847f087e2b5a1f8c47f172d0e265988b37166619b414d838915b63cb4366836b247a13dc47083b1246e2af4c97847f1ccd0e262558aad07120e7457783af324622fa1c4c4ab155a57b45808b2d148a5f0457783ab2ec50cde3b985db0db6162c2ad8389000200642b884ab073a0cdcc0182ed05e2090a1c4c7730b16156c2b883f10ee6176c2e0858b0ab6000400c84ab1bba0e741c4980305da090c87c85951f210fc63b986db0b16156c1f88411066e00041ce801888231dcc2c5855b0ae10fc63b985db0b82175c2c585650ab610441f88571800225dc00c44118a963e5427e847d1c7a343c6868d1329f234221f8c7730bb617042eb858b0ab6000400c84ab1bba0e74bb183bd0c6218dc0e182ed0966090c38181cf21f1046e211841b083e46548c4917f13ce0fe2022c4c70b120114caa962107e2046c55e4045b35a01142b8841107e22ffc4bc87788ae30fc4bb98a0d0ee60fac3148bfb0ae23002314c6610b123774000881a8ae32fdc5fa859517f226845fe40458e5a0114208c98d07e2001455e40458e5a0fc43bc804515790fc61be83f10ae6206a1f8c5710b56131c22297191dae16240c383f307e210422b8c57106fa66b40238acf158e2b2c5688ac32b9a195433685af8dd61654af8457186fa15c22b9d9ad008d15c6cd68047158910462d58411036e17842ad8045003e2b2a208c5af0821097612e8f588a7f137c2d3855b2af214fa272c0e3091a213a26dc15102125542264c51f0a3a46e2256c5b7003911fe06b8fd288cb159400e44038dc626a217dc6f109ca1402178ce51311102c62d580b084eb215472382fa84e75314000401d8b16007212ac36b04a34e4cb17401d803a174499a8250814f029cbc0403f880600fc12a425184a209cc2b88b3484e766b42c48251003a174425c800504e615ec5988b010cda09d45998ebf165d09d6a628ead15b509ce0028b3704a315c41288b550b1215ec00e8b4d0cda0bc428a85b90ba212e45858a13087a11fc58d82750b2e2d44c97890710ae5de4139846488ff2d3433684b90996064c5a38b510dd21a2446588c725b248dc462988125da63ec1fb821507561fa456742f1965212b4cd984c7163509ce893922701ca10846fa4251b35a09420c9c2732836091c0c94275970e136ca62962a84a315c400e85d10af6162413a847f05e207ecc48825088ff65ac2b94275897211fc73384c9099609d431445739cce15ca314cb0d169e2d4c221cebf16910026004844286ef00241bb422180120882312c00928790b9e00482e68c1300244d2460580123e12301c0091ee1081e00482068bfb0024c07427d801209f22fbc0093095045e00481168beb002470345eb801225d22dac0092a950c8600483208aef0024b814575801237822b0c0092bd1154e004977e8a7300249a9450f80125652279c00909e514060048a028937002424d42b980120ae2277c0092aad0b0e00482c2868700241a144bf801214e2227c00929850fe6004955a86a70024aaf433d80121922191c0090d890bc626484cb04e90a4e327996c84eb32a478e4175801257aa00ec589003902be478923711f222d499688dd0756436200ec009015e1ca400e850309de14040ba85a50dea12fc1a9934a82eb02bc2b0857b0526143c2dd8275166a2ca45a88175169909d6178892f15fe2c9c13a8b2485e30cf417883230d924e14d17998911f222d4b18832b162d0bc61788144867b) (ReplayFast.packedGroup 6 0xd0e2e3919f0bb2465428e8151231210741a181ab200a4f242a88493002e30ec43a43438b8e467c2ec91952312107428e82c78a0e4322162d0ef058a0b1c2df8353232a45fc2d3834286a70b1487786570b7e46542108353200a037c0e196c521910d4e16285bf232a071486485070a2a147cbd39188858b43bc2f185e503860b12163d0ef064e43bc32b919101da5b12162d0c9021a43bc32b919b0b7e467c2b682c51f66296404b83f4858b16fc09b8ed30a5e131c0e981d12c860b1416383528a5f43bc32b90c92d8a43bc06f970920090e46073819b012e116ca9a80b68687070c86482d12312107428f8506864f070c86442d1893a519a0e1c65f05a2070c32b919b068607040e385bf038a427c8c89005029a59e43ed93af0f6637a40068fb320ce13f44c096e9064e52141c88e8d332d0d0e0e1865f1da614bc83384ff2dd213b41a189888a5f076c32b81c30bca467c29786490cee427a297c1530246197c21981c305a2195c36f85370cee427c297800d0a461ecc8c487db1dbe40142508e348a6f1b7c76985150a5e427c296853706060c8a32fc1db0bc6197c84f919502b60b440e18657038e071480280df03c21f6c3d9800d20ce5ba44c4467786920d340de867722f10b4618a81c30cae0b448bc8649213e0d340de8677a28640141648675855e0e1232fc1db0382178a324c1c3252a1922168c1c3062a4a5483386570692427c711831503860d2484f929505a1192683386572d3d0b46b509066838719248b081590cae070c0df81c7200a427c06f8edf0fb256043de919f05a204f424385151ccd195e0ed844d23360654864916d2dd206847d9864907162602324c1db0e0914ce06f836583964012105c16d22c2058484f816f232a059c833808b01f20d948c885c7233e1474299879b06321efc89887b304150d96045816102de059c0b6814901f20d92242d1891c263b9a1b2d19520ce108c6ef9161213e0d948988ecd0417121418a916d251e0a34105436582120d9418c97828c8720741138575951646821dac11303ff0284bab947d031d047e833811f2192042c0cc86432336467c2e985cf23224654000815708460c5409580ab0f62427c3d281b1200a377c1da411f81f222a4bab80a11da645b4a1980010dbe4a2c023818f03fe009408f85748c8706642de919a8c83190480591bb091a46e2320c641200e122c8044641891e3a92264c4c92145118623092c325a905de3a6829f0ef205da31dc3450a85023626f86d70de20232319c3b1075a2bea122c24508fd18be2af801e8c5300742f1436f93260dbc1ea45338a661e6a2e0c055283d15c693b92370b2e547a1e4c24f121a1a5c34d89d9079113de3679a1887f30b741708b5b07f262745cf43f985c22a9c17084f716fe0fe416682dd16b625ac5ca882b01522e4227bc3f9059a0b8416e8b5b09ee67b439585ea89ef0fe42b082cc87f30b8455382e1172a13541fc8b910b324bfc4819313087e15e40b999b30af6145426bc74d08ff15c400243f985c22e541708aa705ba2d6c16a84d725ca2dfa16dcf2d0a960be4c7388170d9a0dac4d186a8859b2bfc23f8d1105b634343bb8d0f059a344c0008047073a600c60297d51a110b6e1fc82db08fe344427b89a718c5149618a800089ef0c540008afe85b72bfc0008d0d180a11fc68894bb17260b6c57f82ed22da0e7402344818d921b8cc76447f8e5a0b340028afe88f700742f04411960a0072166c3f90fe6343c99a87731a22104465183c115fe0b3400094df28fa23e45c9889f0cba343417098931a151046208989d1809104668889df13b658c467b867d1a16086468643f9808e2bfa1f8c6f10dae137c19143898bda22ea1c2c3892bb62af4ae683f115a21bacc9a83af0d520e1456243f1abb65734b188ac115921224565438587122af435095db070a2b442ca83af2bde1d621c2c6a105ee1a9caed95cd078e1bdcb188ac115922b2c2c9838534310e26cd68ac286e3000400c8303275907f65748b0915aa3cb458640c980921b6c2c580c90e8e07f415dc39d000107f6024855b008d01262c586db01921d0c31897b30b161b6c06487430cc6192c3a396210aca156c2a58115057601241ce81fd16622c1c5598af5087a09341d798f9168507f60fe811506e20e242ca8aed08fe2aaa1c4caad15de29145804371a9f21cbc5818a4515e107f60a28b27156a2c2459e8b3315ee09347a140498aca152c06496210db6162c3a186630ab6045415d8639009207f40a28b2716122ccc21e8337a0be03620fec1fd15662b8459d836b2b4e2d0a0fec66d066e07f485d8595082107f65558ad903fa2c8219bcaad15b62cb40fec1fd1d810aee5a98b4f15722c345a082e132b60e2447486272c15075621f80d8822b0a6c59586e716a5032619b87730b161cb42b2854b022a03245988b3716660754577999f12ee2ab456d9909057507561d797c11659032608a83370bb617042c5872d0aca156c2a5837105360fe40ea8b25028a032457a897715c20dac47382bba9de576a064c595075e1d644838905101621bc9b1813703a607441e180c910360b64c7841d587f215942ad833706e20a6c08a85db0b821cb42a5866d057607545938755120e2414405886f26c604dc0e981d1075603249bf847a85770fe42b2855b066e0dc414d85c10bae))))) (q (q (q (ReplayFast.packedGroup 6 0x46c8778327023643bc04f8657023a047c05b9004823f037c7c38ede823b047c05bc06f213e02dc8ca811d02ca03dc0e480550276260c8d0413b82361c1208fc487016e465408e85bf233e01bc84f90050926462429a8290823b027c08d90ef0cae02dc8ca806f213e46442f280ed2cf214c43ec87a5023a121c0e681cb22f2401470996b12e1e0a7c157803522863a2c8d0411d813e046c8778657232259e43ec87a501da1794037909f2a2e0d9208dc0b7232a156c05b91950b86467c2ec919100de427c04f919b035243242b6811b20ce066408581b1200a377c04c848f1e1e033208dc09f233602dc8ca85c3233e01bc84f81a9219215b42ec919102ca3b4cac081b11c2e40146ef847f0132123c0668609255a1ea41a8835b023614a449a8790816f027c8cd806f213e02dc833815f023a06a4864811f233e15b40909581036611fc8bc92ad166e0ebc1d88aef29b20e12090c06f028e427a08fc06f213e06d408ed0ef013e195c037909f0a96178c0e081cd039643248bc90050f720abc8a1834d0e09034621a8bc8816f152c04f806f213e048c05b90ef0bc6113429996b5021639ea05bc0d1233e027c8cd806f213e06a486481992f2e042c2b687b10f9206c405b40d180de06d484f40b79c5a401204fc09f232a156c04f91950b9e16dc2e5919100de427c27c9067016e40140de82c121de03b417590c8816f43bc8cf806f213e02dc86481bf2b020344073c047000a583400040d180de427c0df86770e0902de0a981911ddd027e037909f00aa3b4c2a5801d0ba616f48c8919f0846027c28d81a92312432405b85052c5606c4181850309e2385c8028ddf22fe0c8c2da848f2a2e01041ad91610f5214a4bc940b780de427c0d490c92322108c8cf906702ae042c05b8fb3036240146ef848f2a2e1ea43da811f025102de01e806f213e06a4864919f23220584073819703ca06c470b9005091e545cb8a87a922fe1e441138e40813f01bc84f80550a9600740d490c900de427c02a854b003a174c8c884230b7a467c0d890051bbe123c04c80cd0f5221e404f906702ae154204fc06f213e01542a5801d0ba646442118ed30362401486485bd233e123c04c8ddf019a1ea443c85052c5613c42a8830302ba0c8c1a8916080df04dc03782c5013e46442dc85cb016e007402985c101a102de03782c5013e46442e591950b72467c28e801d0b8224ca04fc09f232a108c05b900500de0b1400e80592312147caaa93c8813f027c03784f9058902de029809f00de0b1427c801c813f01bc87780ed029a419c04f876f1c3e078204fd06700de43bc076809f232a5cb403782c5016e1624b8440b780de0b142db919f219243bc076814d200a123c05b8f6d03c102de03782c50b6e02dc28a813701a345b47918046816f01bc16285b7233e43bc076814d1da61e6c3e187c70f7a21443d588330fb207848b680b7231210a40909005091e03442d083b122f204741c58001008e1b7c1bb4121adae5c24d2086650502000494582c3081d02de4d783f52de9027e833806f21de03b425c82c50a96108c2f3809f2192071400e900500b2121204fd067021203b40c896b480df06248c881212192043403785bd0b9e467c8ca851d280101be0c48121233601bc8ca85df0416419c04f919108460b1a04fd1910846432428a851f2312027c7d980e70336025c22d80b70f321e8c3d2886d07be13048bf8487053a0f6cbe491a0813f147c8c490c901f206e48028ddf013e114422b8210813f147c8c48515084605440b3804d0fce121ca33917f0aea023c113840d07b63882037c20b20ce466c09090c9021a06248c885c3233e15b41c88fb301f20e3c8c48429027601bc28a827b013e5c2213dd19b219215b48028ddf0b3e135c3e7409f88524a9404f84fd04f504ee07c9191090e123c802809f2e124ad41f2975080df0434ba3889911361f0442887ab027601bc033951709820fd680284512e110e3e086841b0916148cba3889911361f0442884e50276401403397372e11082e09090c9233606640a5810d0312464409487b10f6e1e943cf838f232a177c21193c30a2a147c8c483df22fe115c4e88fb301f206e46ef820b0c850f7e2549467200a377cba1438f82960484864810d033204a43dd8895031246442e1919f2d7a1614291845108ae4624108c4a322fd04860c49191042245fc0d590051bbe0e3c09083df20ce06bc8cf85df135e46242ad946687bf0e3c108917f03120f7a090c38f031208448bf812120ce0f7e27e940e82430e3c8cd8189232206ac802821122fe052c08483431f6622a40d799510242177a1c7c21122fe06248c885bd0b9e140c8cf919520ce0d4e28e84231f190d0e0d195492e95084610881af233d08460c491910422107c0d590051bbe123cb82421188a2116410841898b8e17642e9919f232a466c0a8851d031245fc21080ab21924f2400b853d08a21174108c8a91f6506262e3919f0bb2465428e85d32336062483396bd21920d4c7d981a309b506261a182110b8e467c2ec91950a3a05442e9919b026e40141c790c9021a15b404c807d0f9a1efc3e380010f9620cc36f81890b360df4243844b008d0e3e1a1810102ce0f7c02c85d30bb2171c7698113333a4684702846f2e0e3e6c24f8553006e0c1c0f995e1071e063a1a9c4711151) (q (ReplayFast.packedGroup 6 0x17642ee854114f20014a3e804905de259c0374089801a02240f5c5ad081502260068a8903a2016402a97f90bb2174c2ee85411492289c2c0808883a30b6c0e8800d00ee01d403c807b0002071c36f8a7903d60e2c15684d12f52093a156c00d00021b7c02c8055096e0bac2e885cb0e8a0ab2175c00d096e000436f874b049d0b6e0d681d1801a016402a81d10b8e17642e985dd0a82091210cc66f043107461dc800d00a601542ac81d0855b1504002424f855a00120f5c07700ea014c02a807900f60c9453c41798bae17142e041218192178a051c6c905ba270a02bc05700aa1bdc1e3901a80930efc024408980b201547c040498a422a3c29c402585ba266a011d56102f1003602c805300aa028c4ac800d0046076c0dd80250bba176c3b999df0a8225244b0892d126616641e197c507090096006802300ea06ec051895900f60094b1092c9009212dc26885de804b028c2c589588047008c01280a312b202243bb85668113028c4ac894900ea01e448d82f505c21ddc0374025801a00941e38960804b254400680250786247a012c6e3004600341d580a312b257b449389a91291008e00683ab014625640118923078e0f0c4b083850cf6093c01289510dc61d5c49288c712420e8448d860b1291009637989490046248c00683c3070a093c1e389610cf60eac02c805700a6015416e883707a60da41b182f72a5a022437585910a9224ca011c3b9001b04840128023001a063cbf0400d83d60484491805900a60b6c2e385c90b56258449683af23da47c4246800c83d70484012802316ed04860f582eb0b7a0482175c1eb00ea028c4ac805700a601e417582c905ea04842ea937885d724ec0f5807505b625841c283b100b2014c03c894905e60b748bc91750bba165c19342db814625642d6956483d75fe4bf08173127604842bd81eb0b5a25820f5c59103d624b433c97b50f0e24243aa86eb335a24ca0f5c057125216c41c28a291265048605189590242254436a853b0529048605189592ec61bec0f540a3814625844a4872d00b2015449d82eb070a04843bc82db0b221654bcc893285b7028c396894912c20bac1c281210ef20ec416e82db02e624ec336864f00b2014ccea89071206265c44f931312661a3cb0a84b9087e0c9ecef892c85d70b6c0b982eb124624ec4a4864f0146258403b807500b2015c012805300f224a41de892d059210fc98b82f501b215eca3e8933026a14fa175c9490c9e028c4b0807700ea01e403d85fb104e133c48f42db814625844a4866d0c9e01dc03a805700a6015403c807b05b6248c1d785fb123e0f0c79784cf05920da453842db8146258439683b929de62bcbf0947d070a076c76c891a855b156c2e040a392920b6c4a886c912861b9403c807b0c2a19ac327807500ae014c02a82eb070a0bcc16e8121131e52ac156876312420da405142eb85b6254436489432cfa246c335805700a61a04c9e82d51ca50b6e3778775024267fc48f412180ea01e414f82dd02410b2e19f902e858f0b6455942c58596308a0e9cbd103a50b0e16e83848583265496c88cb01ae0b04c49824933c90b062f7866b132a22c496c88bd119610e4965429d93620c8a148c2912af61c4a144c64f07910a062de84ac84f7000457142118cda194c170824d2ac2252c46389ee841715041f392b528c9072646a8384838708cc345419785b201ba0c4c2ed00dd061637182da8277123c808412b887a0362082c4bf2665031619684f2815b0654b7e40278d563dda006d011001a403c02a8fe5004a5bb47f0969f00ae3fe401380ad001a403c2398ff503d201547f280252dda3f840a5810900ee01ec03c807527fa0a2403782690046030400083152516144c02387e30a2a550a056cf6500ee00940628315026a3f8405680552d3e3f92062c00d201e00940628fe128860cc480840c5815a0154a748fe4815b016481380551fca068c0ce90331fe216f481a85d333be173c2918e0d0a8227e2006c05700aa3f941b48105025602b47f0879b0f7e1ecc00680c51eca06740cb8ff108d63f9a062c12b015a3f8402a8fe5020a015c3cd8ff90f8a1fac03b8075004601e403d93fd04d253dc7fa928f202102b608280551fca053c05687c5027902b60568075018a01dc03d807927fa09a409580571ff21faca7b8ff5066a4042062c10500ae01547fc822d1fca01648138e171eca00ec09d80c5030a39e408280551fca053c2ec8339205906160a78184818b00ec082805700aa3fe41168fe5029e385c0628185a6ce1f0c09e413b8832107481184fd205904ae18a802702563fd4b2d903682570c54095410580aa3f9402c90270a4640d428f902d00ae3fe4116814f1c2e04ec815841b0b6e170c8198ff11cc206147f084fd020a408a0c2c109033e504a09dc0551fca01648138523206a147c2df902c825701dc012950a82430bcc037411b829a547205bc0010709027e0948525025501be037909f013e02dc08d813b232a056c0ae90ef22c20d248bc8121069a06c499a9143200a0b2423f8674827702dc09d90ef02b24584037909f02a6419c76985768277046c86480b700ce027c8cd806f213e17642e19191233e15b40d881b3200a45e42cf848f2a2e1d343d387af0f9620ccba3851508fe04761d78184823701bc84f809f0352070c87740b7813e) (ReplayFast.packedGroup 6 0x2cac14d817731f60e12184c2e10ca61b1c31f866906122c8cc498e5311962ca444e839d08b10a6e593866d05360efc594802326162bb446589a7113a1166cdc8ad8877f0b843299a2d11f2227cc498b2287172c9c1c58b29077e624459543bf8d920efca3e8ad92ad60dac47b889d30f62c8a0bbc9030f0a0e1416e83b102ee2b64ab58b2907c22c9cad88b2087c3102c3bb808d155505de1c28311155602340708365042a0ee4bb1956702ed0ede3a6875531f616441c294ef03160e86733868301ae02c4259431386222aac47c83a10de62c9c1899a2d134e2ca21d0c50111f21cac1888aab0ca61b7c18983b7134e53bc59484ef2da22c9cab384e10446063401b4313920e23e45558385011a63ec34a829b28e21ddc5944311b3c208461088b290c9e2bb452085fb15560e1418882cd04ae19b458f804b0afa2e5c34180d71e220f0ccf2431184222ca43278aed0bf60e141d78b1f16421b3c536980b172d084657682771556291416686610b1a0842091c6c906d6501472788f707d6205c44e850b3372048cc2742ef8ba6007212ac8cb105d088627183130645069e110933f0db60e740008255169e0f0417781a684ab0ee4a7782550ca60c441ce80010db6508c16186710ac2094c82d811515ce2d4c1b586cd29550956177839d00020e7c36d81a71571088699f94ef07c20e84000839f05860bb4a11856120b60ee4037873d04422a8c55a83b104a908863a681150ca60ec447390c31d7245cc110856f24890f861cf83a100022b84559905b29de0514c8494228743538c1b2897684e70e741828a5c842f150c3618216842714344df850a831366b40238384811b0b840c4401997fa023400c8bfd04262ffc3bb855f04e60e12109cbfd011a30045fd83850a8e56bc0578000803300641c2408d811a26345f9408d890e1ca45fd862f1166001c10984df0b4a023495a98c4842722cc0038bfb0c5e1dd41098bf10b1216b4127421397ee2fd42c98bfb04262ffc327838187c24b52109c6ef0b5a2502083c2130b4e041a109c1070b22163413b977308a2084c0fe8001022a19b43aa8905113a667c1d0838133722b4a1c0c66d0eaa240c98989070e42113456d8ad715ba2b6421f86cb321e13541c08578889b241444e99b887432b8c5998b3d164e2bdc26a8a1c820f041caf64205843e0812083c277020e1be47cc828fac564d2a083c107051e032419a428f89720e7c08382772ee61144109866d03fa000473381150eaa241c481889f24aa0a3c1c283b1089a4a8c56e93dd15e10a3e25c83c30c1a449434883cf23f1098e16e8250820f57b413b800103b65dcc228821303fa041c1d5826333aa58bc59985971631098e1d5826307860e12110cadb06d62cca083d62104ee5dcc22881fd0bb6041c73386f911b6051c0f181e5051d041e2ed87390b1a09dcbb9845103fa078c3069229020e4894228872d211a5a7c2c390b5112206a43da979721a9041e228872d0e4e58ac1108135128e041c2c3860d11221f0490a92252aba42d2109c1fd04265dcc58e8b532bda0e8457386cd06d666b459589d51691084e2c7800083fb07f4393850f2ee609dc2c684c7042600042d583850762112c13181db01921782226c27b2da62bda225d62f265a2d12131c90b107a098a109c7272bda0e7c13b97730a1e00045688afb16a64f7457341fd83fa09dc0008ad483fb4d34225866303fa1494cb48b0883fb1bec18a852515d207f410983af0a96076c00e86db0309112e5868277000109ae328890126b209ac40c44118d561acc1bc440f8df2180a205c77729a10fd62af8334804719b401143e58dc60ebc17c95b717490f7e3648488877b1e14d0c43918d361a54ae1438f81520e1209ec14d276604f21c5c39f24990dde1d598ce86cb16ec2e885d50b9a0cd2140c2dd00dd0036006828086c70034256433f801a18a219ac00d08f50976006825c8163003405842fb801a0bea196c00d08210076006801c864f00342324325801a2232183c00d0a550b9e00682e685df00347d442eb801a3cd203fc00d00fd0b6e006901c855b00342fa424f801a38120f5c00d176107460068dfc838f00345344179801a5caa099c00d136d0486006877c815300340544091801a1332044c00d060d01ee00684a480f300346dc4077801a36c203ac00d26d501660068ca880af00344614055801a2f62029c00d153500de006803680930034048403f88c6561a012c3c50ee658c4000855731ae134c31f8775004a355c6ac86c9335a68640238d4311e260542c0885b2692622a012c001060658c436f80251836358ccd6804730fe094c5d5882f1196232496c87fd31024b341364025800258c45de99ad008e61fc7248e531a8e1604788400d807e0034cd6800100a601640248077095e27e4513805700ea01e4099839d30060bcc0128a7e807f0034000805700a601640248077095e66b402a813300f60e7401f407b8192015e0068001335a015c0024077801a01dc00081eb0ab2071cbb185bb2c1901decd6800d000207ac2ac85ad08fe16eca71404980ee01240bc808900f604842e585c080f701dc0bc804900ea016402a807b0b7e168c2a2932109a1022603b85c70bb2170203bc04903a2003400080472c1a1744bb1404981120744006807700ea016402a807900f600040f597f92c2e))) (q (ReplayFast.packedGroup 6 0x35418482550e86198c1888afb056a2a92188c2550e86198c318843b073a0c44cd5808d11924c4c1898b41279e4cac9b08b2d164205cc2c896148627274ca668ae686231d0c3318631299a2ae2184c66f0ca20bfeacb817a85d32bc47ff872e859f519495a92f48427162c17486d50eee11442b282130bd2059c16742e988a265ec36a85650eee114410982cf8daa1d1c16794c505fd0b3e1ce9297034d0a4e2e582ee84532ab40bbc1e9166d012e0258b1b02ee2c6436a8229163a1dc414987430c6216b4a0b429380962c6c0bb8b1904522c743b8845105260a7c16e806f33a20ba2149c1771632012c58d8229163a1d9c37783850d020cb2114cb1501aa19440bd8907113e65e20bbc229163a05dc114804b16362c7413b82cf15ad08a602584831635012e1148b190096624458e82930ce20c061e28384852703541148b190ca21a244648785248108a61148b1d01aa05ec483889f052508a6114804b0c5e1b5c26f856b060108a602580d508a22c3c00f8775294e08a42ef85e30202134421a88b284530c9c2e9921f243214740d990b080971644588804b163a08a42d28b0e84534dd43678b1281ab12ec06a8b1d0b5a0c2418884bb045212e432887350af65b442ef856516310c2618884bb01aa2c74114877506110c4625d8b11097623e445a8313161e035458e88f1269208a496a857d06562354188432b963a1dd41958b18862712ec06a8b1d04522c442be98c1062321641c2430996321b24d178b10856f07f4ab540d5897608a4328817b12061e1406a8734845312ec25c8b1b04522c6417482b716390ba63bb87670c5e00742f442b789762c6c1148b190eee07a4b3a8aa8845312ec58d822915ae0adc167c6e3089a05ea15bc4bb04aa2c7464782b6845312ec58d822904aa2c74a5d82b795520ad646a808c845312ec58d827702ef05dc55441fd91e21e1491b81fc842f2c6c9698b4683f30f0c14f817b120e227c33686830152035c10b825732a65eec16a82e9042a088c0fc94b13016284c34784b930c507e60fc86eb02f6241c45a866d0c6e191422280550bfa050c11486070a8d08a6375817b12061e1492a81e90cda0ebc2d581d9045205cc2ca88ed14162cd413b8ada845340643468fc8842f02a40fc80d70d060f0c0f48aad154a165410b84390c8e0364bdd82cf02e626e210bc3af03d20f0c2d580d70d060a7c78a9019269e1a343028fc882f766b41848217070a66b40bd866d056a06943a886830e564934236822925c90ad610b8385335a07f4989817b056e0ebc3a68aeb067a0c4a0bdc66d265a05ec9754217b35a63ec37583b12c5e07f43c281e904222c9c555831108162b64ab58b2883fb07f4395838b335a085c341924d08da4b943a78229816209f415a421783fa1d34cd6821711920e14c7d98c70dd604543278228871707f4189874d067b66b473343138cda1d3c3aa41fd87160c2419e932d042e23240f4874d156202a41c298c70ca2193c0fe8b46861319b41894217901219b41848217062708443758312842f0e2c10b833d87620e3a10bc33d0b220e2c25c866d265a4bac22585470dc202a40a3838505ba4b5c2af83f52f3208540f2840900b2085a1c5c33d07164cb458a99dd165d0e2e1d7875115d66704577433db3aa4ddc4324309897219b4cd68308863f1a0c19e4313b25207b497543098e9e0eda114c3e1165107a632982e1129a232498988c7246e07a411499ad056f4bfc243866d0e9a07e4a7781731cce2c7c3aa843f056d08a60f4865305c22534463923711964b640118269045266b41848b0f32522c42184c3ab0cda06942c88751056a151c46288ff0c0d0ad6336892925ca08dcbfb83b68453194c170894d118e48dc72c932d0dd666b459141e98ca60b844a688c7246e201c46487fd0cda1c841c283b131f6092ca5e861d056a4cb434e97dd092209b44f281e904525c4c3fb821a82ef194c17086e3004639641d883850dc6194c170894d3122232c463889f113a48dccdc992f02ee2be457299ad166a165418941778ca60b844a688c7246e64bc2c886e31196396496c83ab02ee151c462899531020fdc57582150b32203410841778ca60b843718e59075668c432982e10dc625344639237325e232c44e99b915b666b42ca817684e718e49674255863e1ddc3b9836508ca2d3c1848ab90ca62d4c1b58ae707162bec4d38b41070a09cc12a438b8ee61ddc1b2830915722d4c5a78b410e4e0dac57385eb1656194c170838b161a2d243359893301a232c1f592d9141a239458e438b8bda0934392865305c22d243359893301a5f74464845534090c7e3b98777169e0d941848ab905c2194c232838b063d119606495bf02290e2e3bb877316a61b2c5a043098db62d4c0fb8277073e0c2218fcb53169e2d2433594aa86132b9c1b586cd01922bec39282f9169217bcc3d86e52106238c2698815063d068e0d1974c84232c941c5821108ca0c24593446584221d74595438b8422120c595429b8cf60e12108cb2503f3084456c8aed03f20e1449286e9164507e61088ad915da0a6c593838b03f22ca2231c58b05fd0e2e1d7864f0da24cbc591429b85362bb41c58cef15b10e2e108829b8df60e2c14d8aaa88b3602c73343bf875e0934c83430996520c24c4e8b2a86133a643c288c92e360e120bbc6fb0612) (q (ReplayFast.packedGroup 6 0xabc4b9400b80da389401e801b1dda019c00a8ea7009e002c77c805d0be617bc10d87f5018608fc0628eb5025a3bd4211878f01da038c73a81b11c1104b621681030085031603380c3047e17cc2f780151d4e086c3f6806d1c4a00f400d8eed06923ba4027800b1df20174bd68ef5085a375c1e78e74818717cc2f780151d4e086c3f787e500363bb4033816300163be42f68e8f1b4209a406284231dea3c1403c82471d6a030c1378de2818b17cc2f780151d4e086c033806d0fea389401e801b1dda058c027805d0f1e036c0e88f0480db006c776806706a20d146e684f28037019c1a48ee902c60054753800b1df217cc2f885ef0bda108400d822b1e0a3ad41f7884910821fd4426821d055e382460a842b1de2101c28d81cb1e01019e2f780671caa17b40008b3880d717cc2f683190405019e76a80151d4e08b47828dcd0222057c00d8eed026a10c405c80c504821bcc309401b8be617bc00a8ea704361fbc421800b1df217c42f68a3a802b002c77c8dcd0be217bc2f6835506b600542798eed08420fbc4208843109a1f6c782806713620c8c26f84f100363bf477884070a363c040da81c1039639d472d8e0901be262a033c34d002a057c08880b9026900561ab8ee9069a3b5400a8eed1e0a08ec21883cb079a3ad473a816101fe012200ac00b069a39547128ed51df217c42f6842107de212442587eb0f7600541a08e8e80c3176c784400b9b9a019c73a800b09f613ac2da829902663b52005ceed00d63bb400580671cea018471285f30bde3b54096806d0d561acc09f8ea706be086c3f787b3096a06fc72d413f86ae04ce1e68ee880db3bb4005812d00c237342f985ef0a2201b42f885ed0fde210c73885cb1de904b66e6822d04623a9c747835506b60a72005c12d00ce39d40b2805d0be217b4000806b1daa002c113807104660fbc75a8843038e1f6cb3c8ef4801714b4096800109d21ac40338e7500c2389401e805d0be217b409983ef1086212c3dd84b51c6e396c00581bd0f1a037c7044133883238cc778406b825a00040338e7500c238942f985f10bde17b41a4834d1dd23a9c099821b0fde1fc43d988430f5212d471b83ef1cb6003c03581bd2dca3822099c22b1d6a05c4784412d80ce39d40308e2500ba37342f985f10bde17b418a86df1caa0d342da8ea709d23bf40cf812d0f621edc3f68847043601c41f740679b9a3c140998eb5027e212c0338eed09f613ac2da82991daa0f2c774413f80c238943dd813f0352396a09fc05d021604a40cc85cf1df901b610d8ea706aa0d6c19140678be217b473885d91de9018603080671cea17cc2f885ef0bda01b4753821b0fde210c27e85d91dda39c477a406d9b9a04fa030c0611daa05946e6822d00d9019e033962a827f0d541ad832080db3a9c1ad860880cf018436f8ed51b9a0f3477484ed053101866e6857680bb373402e8e7502a6056c0ac814d1c4a3be476a85771c7d017603685f30bde17b402e8ef902ae05440ae8e251c7e3b541a68ea704361fbc3f2962b062a0ccc110405d82aa38fc0a78ed5029638940a48dcd00ba3a9c1a7860880bb053c76a806100ba01b40a485f30be217bc2f6821b0fde1fc43fa87e50f521f140338e0901e606e40d58f011cb604343bf813f0126025c2918de31de2551c6ae8269047e368474740678fca053c76a814b1c4a01b42f985ed00ce026404a8e5b1bc6667494683150443080c747406780ce018402e85f30be25b943bf8ee9021a06b472d415580ce01b42f985ef035206cc0d88e5b1dd2382404c81551d4e086c3fb96e482ab05246e6834d06b63b540aa86091c49084e10d8ea683ef1a4c17a41b78de2137c4ce85012c55064e36b872b0de2137c1f8855d133a519411085010aaa510c1f9808b0c221ae206ac89d112e1b7ccae86c314b9012e06a804b03ee06dc0c98213049e2d4c59b857d0885093e98c98911665084e337865116aa2d4459a86e32b2e67020c9c1b701aa084c2b2801d06ca00340f281931cce0aaa109c1f7036e084c5aa85650dae012c21d866f01aa09ac14894650a122cac59b8e6709a615f496a8f4b049d0a465aa83eb335a2cac59b8e6708c109ae0fb81b70426012c2c88b550ca2169c59b83811655093e4438861113e09ac24b421381aa084c14882ab0b4e093a155c293001a0d9490f4291842615942c8824f06ca145c00e424f842624fc22885650dae128ca32421383ee012c06a8213165218ac5a342138096035498c8b1f263218ac59741b7814618bc02585ad000f1b5c377800711661dd4127801d294e06dc2e983491c1a2e1c14840a38b5a035402581f701460f141c28ce711964b6410988e508cd084e32885ef19ce231cc98885d11921e14465889d25b20b743a6843b0cde1c7c526956b117a084c75f86e50d920e3447298810afa52ac37e83fb0556057424b85510b3a204443a421395ee2ad4c3f827a81470c043378b4501462d1a0fbc1f703921dccb6d41f78392084c15a8b5303ee0ba60f48ab4856b072402580d50b160ad417f86db03d205ec4de82e885ff1b6c67681e9075e4a8c39742b584aa5b6a0e4c6db0b160236109804b01aa02341848b5304aa4cd2046c04b0cde035432882b505fe10ec337865104aa1d0c331808d15721cbc43481c8811b1c94046824d071223545a042b58096) (ReplayFast.packedGroup 6 0x4cfc8e590cd0ada011c0f68b368083006c8f185d90b9e475c8f0855b035243342b681b10366091480891cb0132038c247859f019a1e9c3e5811c803b171c8eb401b836a01040e090cd009e41dc085910b003a006cb5a404f82ca3c340e691cb13560d443044041a216006c8ed815b039a07040e591cb219a40443dc82af22920d344d5403d9356472a00ec0df0396404200dc01b2c5607040e694990ab1006e0e08764802b3c3407680eb01be475c8b690112e125b5c332846904fe126c15c964280231bd49a5400b88e25c22001c0151df2006c0058e3f007a3894084801d00060044776804d0be617c403e87bf0efe010404997331bc5010600a800b1c7e00f471280030f66068c1778efc802b00540088eed09ea3bf4001803d1c4a002c71f85d90b7e39d478085232df63bc406f952f0942382200ac03d1c4a000c0058e3f0bb239d400a8e26807b004477684fd1df2006c0088eed001638fc2818efd007a378c0208e7501ca068409e404180223bb401e8de30082396c001842d0be617bc2f6810102ce66740248315044e013c74782030fc61fb47828f9b1db63a9a027c2411e09010600d801d001638fc02685f30be2043404b877f0f7e01f201ec0111dda37e4001401b8a2a000c0088eed0016006c71f401d80060044776800b1c7e00f4031806500be389427e8ef90766145400dc51d0a3e3c041688ef080070074712800300363bf2001c0031df2004427a8eec8037002c71f8109003639d477a80ed2d6d00760018ef9002213f4776401b80063be40088eed003613f4712401b80223bb40018ef90b9e3bf40058e3f0036396c086805d033204a43dd8895003a170c78085230b0a3bc422884a2803b002cb5e8e3e8037000c77c801d1bc6156c00d401d80063be40088eed09ea3bf40058e3f09fa38940848ef500ba0d0c0d58e088037000c77c80111dda13f4712803d085e3bd40058e3f009a01740bc81ab044e382407194fd1de2106cb9a806c8007007473a8ef500223bb40208e250a06007473a8ef5008238940b38423001638fc02e8efd00c2000c0868e5b333a0c5400d804f0aa1006e21180111dda002c71f804d00ba21d443b887b109a4ebc428801b1de21094033807b1c82378c06d80ff01e6116c9b38eb51c12131416f98e280cf21f43f5887f001638fc026805d0be617b41138073040603bc747823d1d69018677a8423001638fc9e4801d1cea002c71f804f8a3a013a020c0111dda002c71f804d007a04240338f0100c2145428f80411de23824a3380e3090e01a404c81af1cb501a62f985f11b8d01860058e3f08460182033c00b06a638fa030c79b0f8e0174b93404180223bb40058e3f0a2a147c2548ef0803b3bd40ed854b066a108c0088eed001638fc00e85150a3e3bc42d59466803b002c71f805d0671006e2f885ef0a3e101a008c5f10bda006c0088a3b1df1004600d85f10bda0fbc00e8ef50866010473a816f0202012411380111c4a10640308f051de21fbc19297070fca3b540358e8e80830044712801d1dea0054005969f1c7d007600d85f10bda39c2008cf05003617c42f683ef086e05ac2f985ed00e2107c20c8ef51de201e475a80111cea018408087ef00925c1c3f28e8f0406080418a826904de0cec6f1401182d601e475a80111c1237c41e88ed4802305ac03c8eb5086e002c71f801d02422f2476a80111d4d007649b870b1e11006e42488410fea1e9400e841700e2108420f84191df23bd47828ef100363ad403a8e25008203dc07e8e091bc6281cb89829f054e121c75397bd006a3a2a020c5f30bde05ac5e4821280370074782841f1dea108477c801b1cea212c3dd800b1c7e017403c816b1c4a0054aa9401d803639d442087bd10921fac0058e3f003a036c034809a803b021471280411096007477c800b1c7e013402e8dcd00e6019c75a8233045608bc76a8ea71d1e26c41a7811680cf002c71f804d00ba212c0208073044e007477c80851c4a05ac00d8e7510821ef442681c71dea019c70480f51aba3bc41a58f01038a026e08d8e5a80cf007477c80851c4a05ac00d8e75108a1e74420884d008201b4778806701f6378c04a971d09f2068477e406d8be217bc0364085908201d63de800b2d4238fa036c48d0809007600d8e7510961eec0058e3f0a96007471281091c6e067c04d401d801638fc42080411096006c73a806d1cb61ef43d288490fd6013402e801d010a05a476a8f0500d201cc118822d04663a3c7538eb503de3a2c14f82bd1c1204e400780ca80d317cc2f6806901d6039475a8de32eaa0a1413482011d1d0076420801b00da396c421887707d601d46f1801d0142152c0058e3f00ba37fcbb580532dd61544132851d08f23c0200ec54b003901d600d8e750a96210c3ed805d00ea026e00e8efc80eb03940d081e080db1ef40058e3f00ba547200dc8490fea018400d4067909621240058e3f009a01742f784291aba089c03980ef1d6a3a1c11e8ea701363a3a030c5ef0842107c20c8ef91dea3c14778816f02020344b838ea71db63a3a00dc01b00c23be200dc01b009f3c042e48f088037210c43b800b1c7e017428e8550802b06740c8819f1bc6396cbc38efc8017017400a8ea700ce058c1a48ee900363bb40368e250016089c1158f051d6a01d407f80f501f639d47048de3033a)))) (q (q (ReplayFast.packedGroup 6 0x1749e783852c622b6c2d98ad70c9e0f241e08ad280bb1bd43b985a5051e0d94572855b0a16407c56e40339616012c5a640278db601043938625006610b40134033808204d401984e30a3101060209961073a013e393804d8bd6011a020c6dd095600fc020804d154e07a446a8b0c809b658436e86df0e8618dc255803f0082023406486df0b5665f4251938728ca2982020c4ab007e65841ce86dd160e2acc46a8b31087a2bd45a783af0ed62d0a01fc2ed00de00f61c282c3058d00ee38182c4806304dc264402f815202c2015c3b1080500760b58608803709641024017861e00c408c8360802b225c18b4013a73a04ba008c5a500210036044844e8017003400d90ad00163b3483b400d803642b400590770212052c04f400b802a00348eb800b219a171ccce80170036176482b81ad2396004c023897f01cd004e108897f30060e141d88b2a8017006c856810d002a00348eb800b0bb2005400691d7003642b48ed807d0b8e415a005c00b23b6005400685d923ad002e3df87cb0026404400591cd084200348eb8015003642b42e3802e8017006c856810d001a475c00a800b1f86025c00e91e10336060c2b685c723c5007600691d70ba60052009c7c3002a00348eb8167002645b403c91e480271eac00a800d23ae04040b39593229203448f2400d802e005400d90ad003a433400680db01fe03cc07c806f20223f0c00991db02a2108c0158487091a474ca3391cd00761efc3e193af0f560d1cb6e82d72d6100ee00e90cd0026476c00d90ad02a25472015c01b0ed242b2006c00d002700542e785c323c2478c00e90cd0ada006c856810d002e13f48e6841f08ae0914009400d8056476c211801b215a0074866800d005d00ae8ed8423003642b40a8801d219a00540b3804d23c200ac7e1803b0336116c074970d0f3a21e43c882270092154428f91d308564792015c4b9002a177c0b3801b00561b7c36b81bb082100ae25c8017002a177c8ed8423003a43340b38f0d007a04d431280330056009c06083f3003642b42d58507081a5d6201ec4b9002e177c00d90ad23b6007401e80470b56084428f91d3270e5f248f2403d841a0c1401f8396803b00540d7801d23c2478c0898015333a12e40d681ab281e404427e91cd083e235c0ff8fc2803b006c856801509f2476c0a88503239a16f40d5858923c6415c80888a900823f0a00bc015003642b428a8017239a156c8ed8151003a667436f9465007a3f0c2e991d701d216f40d582670276478a020c0dd091e099a01ed99d035a0ed200ec017239a156c8ed8421003642b4866801d005f02ac8f1401d802e47342ad91db0842007200bc4fd0036005c2a0802f0a06082c26384a2805f140c2ef4017a3b6005c00ec515002a006c8568507035e433200bc0150846007200ac02f003642b4885814d002a0d8c8f080171f861e0c01e84fd0b7e47348eb841f2b825cba01ed1e1221600542c8801b215a05348ed85e9097200f40e290cd015a5d0428a851f08ba474c16891cc807b006c856910b029a3c2c00190111cc602540f087d90fb61e949d780cd2e9202d421d867d08be092c3cb8863092a107428f8df4802f005c8eb91e10bd213f48e684570ab6158c0b5910b002a00bc00d90ad029a013401e83db07ba5cfc8e9403d883e0fb47108843044e219c02484c501f60b8c0374017a3c2442c00a802f003642b40a685bf23b600f405690cd01423dd4b998451239a14f42108017279100f601785bf23b647848858015003642b40a6804d0a2a147c8e982d1093a109c8e6840d084200d41ed93870dbe1b5c01e90cd1eea4a5494b8451234e022c7108617041e136201ed10b002a006c85681952d8900be19f855b22160cfc00d90ad029a13e42f2803d005e00cc08997392e1e43347ec9011090e047a017c33f007a13e42f284fd239a13fc0b5801b026a00bcb9c970f2022121c40184cb09ba47847e187832ea500be2f291e1003642b4885814d005e01047e1878314b211743ed9741275e4334ba4818f2022600c0404041805e179407e80c11006014201ec33f09f217948f084fd239a13b4885801523c6006c85691d30a4602b486681132c3601047ba84470142022401e4041a3c2006c856910b029a3f0c3c18a5908ba3b9201ec5e5014203f4bfe8f75006e199412e82b1065251da00dc05d0082006c1ac83510079006e020910b002a059400d8f0d00c2078402f87db0f661f643d2801b009e010488596b5096a003c86680cd037a4042030c1650082442c786815300bf182483b401b80be010400d8fd9037e5604073401581ca00547e1405f8082006c2ad833e809f051c243801b23c6013c0de9011091e124c8eb91d3084e104a027c0412216017c83b8487219a1d940858061009e5ad2030c05f20ee433408580410eca442c73e91d680bf017427f84ed00823c342da829900790176020801b067d013e78680eb01ca037c8b68fc320225c24b21846908ea0ae2020c1470352010400d91e3036206cc02791db219a404404c805f0ba6017202fd0cd20ee042c8f084532f2e15b4ba7405da19a41dc08591db02ae40448eb80e3091e545c3d487b500ba0004094405d862a52640238126809f06cc8e581b1202206a400d91e31e1a0444ac0933f009e4784b0e84f10c060d6c8a482af0ba6011c1d08384809f) (q (ReplayFast.packedGroup 6 0x16b418286df0e52635c37b97ed003a18fc0558991069a07cc12940ab8dee0cbc11a9a2a814f1dcc1dd8775014658c42d68365014e1784a3e96d705da05cc39486f731ae155ccd6801d2aee134c275801f028a02ac143943105e2391413a40ab85da00f42fc8b0681470c141dd83990c7e1b1a02cc12500b22c6c2be8afc813f00f45438274813705ec4838b0b0096284c0548385097a2d1a034d9ad0136027c5aa8b3504222d34c94890715f22c2c21e80d9030205fc01984871426254c4ab8063113e202c1f498c732c6038c034409f813658c4019409b8136027ccb5857d15d258c42d68afd07920c0204fc09b0afa2c34583817b12061e14a028b0281372c0404d87752c62028c598409b95de2c0432d8b370bf60e1459881f900b1025e064858b0bbe178c0b38026812b5d8c0d6897680e7005c0e9401984921c9c00c8b9b171a2ea433080730c1d00661248727049a092c6568019197a198403940599602012c59840038e9a000c0ed836907aa20d491b962f00af4cb45a140038006016402b8375012a09dc1d78af715f2624457a409580b2015c04a83af03d22bd204ac3af1549015e02c8003075651f402b83b1070a0dd44d399ad156a2adc5558ab10ce61124397405780060eaca3e805700060eac04a80972fae0e74198832f00de298c3bc4097812e016204ac059012a025e1d88384812b000c1d5947d060609841cc97572fae0cbc1ce82d500b24b940d781e916622c5c2cb8e3b1d5101660018303075605b40ed836906ea0dcc02c8095070a0eb457d947d303e2ae416c80972c3e4b3c32383930c7e60041c281ab035e12cc19e82a92001025e5a9839d16aa1b24a38934507b102560b6800306e601641ba83ab012a026c04f8097169102861d3800a813f16ac06b934f095e07641a684a6813702540b6800306e601641ba86df075606ac0d78b49012e1a0c9a784af2f361914253834f0bed025e5a98b4f163a012c586809704aa65fa04bcafb12b6257c10c8b54812b000c1ba8b5303b60da44d3982316aa2ae4364947111fa20f41ec82e1169d01660f58091169e012c5864003800601641d594ef061605b49a181ab03520254379836704460b9a04ac37b26e2610202cc38507620e1400183ab012a01649bc981f032e2ae202cc09503ca0e14185816d315a06ac02c837b26e208e41524059870a01642b4957d05022d3a04ad9ad16562cdc26a81e5061601740b683650bb609545aa98ad0da205cc94a81a911ea142cabc8b0d06f20fcc02c4003800618cc1c2400380ba0eac1b4809515f60be404b83650bb60954cd683a516aa1de45a48b4f0422000c368864f2ad61bb46f588f709a6205cc5e8916812f05b4042846306f64dc411c8e392591025602e83af15ea0adc0fc804b03d22be457481071549024e16482a50709022e99c822512a90226361863a810b0e940054081964a35b42c08d8480fb2c045868afd03aa2c1a03dc3e30a1501c6000805c80af5e7c02b4065828e57640004007956601c455c858914d62adc0038aa90b52061c1f58ea30e5d001e03d8aab00e22ae400f8065090e16b40038ab533ae1dcc55b83df156101ee24380711572162426f86f50b4a156c4a0872f000e2adc55a81230aae0172032c06500fa2aa42c9807a80fb01c4b188ab880e30194038859500f766b4555407180e22adc03cc72f0d9e2acc03ac07502f501c639780710d965dcc55a4073888a0c7a038c58900ca2acc0648e290e5e1b6c396866d122a24642289773156a64bc4d094f92a4a241c1f5815d0842227ca3286890d16070c55580ef2d66504444985873365019e32c8f4c80cb019459b806714d62cd2033cb3100ce2ccc556807105c2394a038cb3100ca2cdc338866f070a67f4588406796622ab40bb80672c42002c01f9403074d01b636b86f1036e0b3a033cb310eea08a2032cb3103d22ab202fc6eb09aa51ac47887350c32187ca2f405d80ca0174570804b00be2b5202ec06715a6019456b8adb00ba2b9c572857111e201b202fc05d00be2b9a033c07300ce09ec038977315c901c61858adb15c20174573806704f61cac1f88ad93252240c3c2807080cf2b840328ad700ba2b9c3718adb00ce2b9436499c100eb0ef4481406780ce158456c406795b6017457386e300ca2b5cce089032626019c1c28597087e4c24b0a407380ca2b540258ae080e313dc56e406780ca2b5c56d805d15ce0ec40338ae533ba240c3c2806da80a2b72033c05d15ce2b6c0328ad7087e1c841d899dd00ce241c2bd999f154667ac56e406780ba2b9c1d8806515ae2b6ccee890326265ed40b981a680cb2b84032857b0b162b942a7805d02f62b9a032c05d15ce2b840328ad300ce2b940f48aa30cc6096c205839f1ffe2b7413d86b306ee5302033cae100ba2b9c3368adb0c9e01b403385af15b1019e56d806d00ce15f456a84c70e5a0194569805d03261de4caa406d8d9e2b72035c1b7170d019e570805d15ce07f4c99406580ca2b54570805d15ce07a45518dc507d6019c13d977315ca193c2fd980b0709019e02e8ae702f6241c9e9961915b901961be8ae115b60174573843d0ca203c4031c1f907090186a78817a80bf07a40838aa280bb4cd402e877504f5017657093350ee62b9402e8ad92c622b5c1ef8ade80bb0174479863100be4b24572405f95c2) (ReplayFast.packedGroup 6 0xac553401b802a0d9439d8ddd04ee1ce4010801b000e2a9c0fc808c80370d9439d80151bba013a00ac73906ca00541d78033030a006a019d945002b000439c802106ca005457a8fff15650056000873906ca003c00a8031020e006c574836b011a07e41c283b104c500c601086e316de0dac36699b9138a549447488e107560ec42c888b5246e06242a3854d2fd2160c1fb82151702261c97f8b82802b000439c80210dc61c841b28fff335a2a8c0bd8aad1556241426a80150e5d008613486e3001e008401880330076110401e8a052bca00e4617403d80660a6c018802100663c5c01d826908820e1437192eb120649541c182fd117e043c3d08907101620dcab088e107220dbc3fd862305b253fc47381dd01320db406f81e10fb21f6c3d287c90fca545c0c183bf13b25d0432c820304e100ee018802100661b8c007818915ea00e6070821511ce0da41b84033806600c401080390e4e17ac0238af4807300c401086e3075e00e401d8d550cf24bac4819255168625a46cc403b8152011c5a14039849a0ebc01983030062008413483650ce64cb441b8907120622d492a88bf02e600f401d80470422239458b85ab007100f61e18591007200f499d81ce807b076c1ea836900b6011c04e821080730f0c34180d72fc607642ee8143005e00e201dc3c30b4e4b7c99d91f324e2000cb6b82a2806700c4010800100e20f9457a403180420d940188033134e00045a140338c5a02dc316990900e100c6185802104d21b8c1b287770ce600c417680331bba0e74bb1864b07564bac306916b13e20b6461b403380022b84c848384806300844d394ef02e61b8c0008071335a66e45988f93164900a61ce802880430b8433686e3001e00c401086cb1e26182c011836911964b642a381e911ba08541b84021806200a432982e10dc600cc72c826906ca1c9c1d583af194e07a40238559081e139c0104033948a00cc1d583b10312151c30588cb118e4b6491b84b1310264bc1fb82150b221fa44c38cb725fe3312019c65305c21b8c72c403180520b841b2976307560944336836500525d8c1d5962f120e227c974880105c256c413489a705da1b7c1ce97a906d202e40fa916904da09c422d8c08805300040f44025b0160112010c14703a601942ed85dd03c607941b985411dd6390423e401f801e1de200ec58b0081006e13b8070802f19e454940118d921c9430d927b2da1003e37b800f06ca1dcc3ba85ad2c620f1cc6b863533fe19a400b8047070a084400d801115ee2bd42a383df15d500463b98365001e16b4b188775008e0e1400d8011168a41045a140118ee60d9400785ad2c621dd402383850036084400e8011003e251458b401f8802007a008c1450512004200fc3ad0b260f248f480c732d5007659889451665006e1088b4700662c6c57c8401018e0eb459a859323d1005e37b99ff0b5a0f1cb18800f0e52051c00b85db03ca150418e83e7011204141b084773352076200bc14700e64cea007c5ad06ca003c1b499ad12aa3af41e298152fda06a400b82ed046e0e6c17980710206007400f85e0802f003c1b48ebd0dee25543b98365335a0f14c0a81410eea06f40d493390c6222acbf689790e52005c1128035082a006c1cd81f100e2007400f833501223dd200ec7750619006e0b983691322081c19a80910c1a006c010401787761bdc007836912aa1dcccd683c5302a4d0c99c863d1156005cbf6897906161ca4047821f082600dc00e899109e600a200ec3bb001e0da4cd68979011e104c4aa821f010e1bdc1e29815267218fc31888ab002e0a5c03f9544803700c41ff4011828a009458c400f8776003c3ba81e303ca006c0d480110dee0c2c1bc4011801e006c0d581a902e600440f287732c620eec2e485dd06ca1dd4a3e830503ee3bac01d86f726720d84cd69577006a1054306801d007a008200ec60d2c6200740a28031004100ee34092e08037003c2e498148023003c2e49815001e58c42e485db0bba0d940d481ab333a1b7c008805100365ba4bf64031a86200ec178901504e900868cc8eb100b1007601282cb013e3ac200dc0310c8234e40128b0e801f0eec00e80a30b5a003cb1581d6801f689c1dd85ad0146006c00e83650ee61dd4007829f04c21a049709283008666941d481e704d23eec346900c801f0eec2d680a3003600741b287730eea0004b188071004225541c288ab001e5e8ca6d9261046e0124045933902066894abb91c10c820162010c01d0776006c05185ad344e06343b983650eea01c4b18800100420bb405f97ca80430e14bf683a9051a003e4e68e69014e033c16e804b21ba3fec82c912b01be054cb5b831b03c2003c3ed8021111e270c2c340a7828a2d345a18eb71675028e2d69815003606f475e40318062428c852851b2141010e021926127ca1852021c437086a0cd200dc5ad0eea00744bc830b0dee5a04ad983bb302a0f1491880170c6218fc051818d335a639420998b7008608fc00d829705d60302051c01d2fda1dcc1d4401d8b5a0f14cd685ad01460c1400e98d701565fb200ec0a3077651f42d680a703ae007419a97fd05da06343b99631060a1b7c1b287290dee635cbf6863f015a082427980510cce273404f80591ff645742499154815b1b7c1b28775069a0dcca8c81f3060d00761dd947d0ee6))) (q (ReplayFast.packedGroup 6 0x2d3a014c6f7337d0086134802a803b00542cb8679335a004432e90c1262e004403d86eb00ce2cea00ac08100fe2cc2009c00100150046cd68011010200ca008c74d000a00e2006c0210de20032005c0810086000c00599ad042200d41d7804f00825414d1187d107ee085401e85ab105a0162005c0290006010c00780350072002c01d80110422013421e80148023000c0078035007601a45b1804c8017000c0188003001e00d401c8043075e002c01e801105ba0092008c64d003a0102005c0030072003c01a817b120e22d4cd6821111ca0102001c0130006003c046400380264cd45a79335001600b40098011090e000c0258b0d0aca16245a0901f2b8d00b601680030026002c011c6fb001e022a009c0110086004c59d940511e215c4598401382f6240c3c28011280a66b40428210802300440098b1702f6240c3c294051625004e0218011075e004c02e82b705f21b44bd786e91685004e00183750de6004401180430aca66bc1b280570bf601841c2806904ae1a0cbec8665304e02ec05e8013026200da030c00300221cd403080af1685004600186fb002226345a78075005325f40144011962e2c74317800f0145000e021808701121b8c1d7993500220bdc03286c900f20f0c04b8679012a4baca349869120618840019255311a0e1a04bcb1527f62c4a04ac21100f20f0c021808701121b8c1d7848100ca19e42cc96e10c02192c2bd996b018e007cc6991ec811301940438043003e022458e99ad0422025447c88b5169e239404e408991aa01e2032c08700f2019400f88d50d922d3cd0c88f9116a0f0c2d585831691019603c8043010e0ebc240980b01520264032408781022d4c0a2817b12061e14a028b3c80f302041c280791682501447c889f2e362d3a03cc079070902163e88b3880f3010c2fd80578caa193c59d40238046003c0154023808600ac00f86fb00ae008c1d78075810a021c0448b4080af010c03a8e0b1206015c04b8b4e80af07a402b407580f22ae2021c075001e2bec57a817b12061e1404f804280eb01d405080a3a98a00a2050c56500eb2bd403a808115f501d60218af70d9201d204fd40515e102765a486e30cda193c36499f081372c9c040800481332cc401c857d160d006600c800a812f025447c889f2bba2d2204ac035280a2d02047c43d0afa3fac4b8400d8e560032046cb41003e2d3c37d80890117021c0424089803e1bec04284df165600d4a0288f9116a227cb8d838507862d241699566810f138c2b28b4f06ca0174043959f2886142c1f58b41006a55ac47c93d30da25d6a043c0350d6e1af436b8b411c9e0fac28596330c4902165a983650aca1b5c28483eb006a393c5a04081801e4cd203fd9ad0009005600a809a80d30054034407b802a0202039c015042d019600a81fa80c70054261405b802a284a002c0150009016600a896480a300541ca401f802a007a027c01516a1013600a8b348093005455b4045802a2ca2021c01515f1010600a8b46807b005458d403b802a2c2a01cc015169900d600a8b54806700546e44031802a2cfa016c015074900ae00a80a0805300540424027913e40e4c304023969e0ebc57a4007800e2a9a010d81b031a0bea006c035005a003200dc01b165500763748e5880330ea400ac0152592198cb6d80190746007400a858b0192503c0d3401d8db6005499082930192007403d850c803b032400a82932642025c01385ab32f5006e0f48aaa8033005400e4017961a07a45534015802a09542b9801504aa0aec1b2801704e6377200bc0150002095200ac017002a013c00040158eee00540a2801b05d1005e3bb8015028a005c0148020802f005c010801b0eee00545c6839d00022ad200bc777002a0514011801b002a1ddc5e18019002a006c3bb83ff028a0b84015801700622ea4c0583f8805700543bb8145003600aa00cc0150eee051400d8e29075e19b40118019087a54c4307802b006304ac00b8bb701522ea2015c17d05d10066714837d0056006441582e880570ebc3368757118e1a2a010c777002a051400d82e90042006c3bb8015028a0d9471480010b561b7cbd4874b0c620294018802b00662e6c0118cac806710f42bf8fbf01662e341d795c523920f0c307402b80560002018c001028a2f0c68d82e1148a02cc66b8fa130060bb2010d5ed004100aec01809505da0ffc12140218e4e00841be804d0001008600d8777002a05141b2852504f61b7c3a58639259e2e3465e8cad01a6335a00dc3650956000400d839f001e1ddc00a8145020e05ec5998b0915ee241c32881c9087a0ebc311996300c5006e1b29980802b0d9400a99810042006c1b2801500562e2c13992348057008400d8365002a1cbc37183af07ca2dec18186df0e96192c4f88bd325d5006e1b2801500421b8c00d83af2c5e241c482890b27a622d444e883d00561cbc71486cb2b624a8cbe085ff19de0dbc172842313d262041d7962f0e5e33bc71489050dc603545bc402b86ca0054cc0401b86ca0054cc08365002a008437187210e5e38a4bea801b0dbe5ea43a58631060618b44f88a5d03122dfcc9788cb0786164451e854705822e0200dc001002a008439797d51ed600c200ac01506ca1cec6ee827700421c9c00d804d1565006e00a83650e76377413b80210e4e006c0268007070a) (q (ReplayFast.packedGroup 5 0x96c01e843f066d0016cd6800b0102000401a800f08a20114026859509aa05ec485883d120a21bc483889f116a1bac39584870a1e01041c299f705ba0ec41fe86910a4e1f841eb4001b35a002c040800104c2001c00d805102e608a40478017000a2ae42c4800d1681001e005947d00ba55ac4789349056e0004130905f335a002c0408b3716561cac0034001801600041c2803f131e51f402e4007811e2c3422c850f2c2a10fc58e400583d2001a000c08106ca007c000800500160c1436f83750de64d0c1dc82951f8a4fcc2b2805305b601dc36c800902e607040088a350bc1001600f817500150006009801500320e140028001008a01040268081006a64a448388b5003a239401e401d810200d4395850f00764c2409540018026005400083650abe01b400085a300d500663388013002a0004011817b05ba0ec4483890b101620f41e9830b06d2006431082b3042a0ee4a93401980260054000802302f667244834015802a001602e82b70046001200ac081001e00d2008c09103d60082004c24119b900160098001003e0062000c08133c200041dc825b259e0014141930100120e14972833d003e01bc00899d7035e59040414011afde0714ceb4009803e01bc16e8002800b678400099ad022a0ee40388011003a002400280030ce200543aa89030f0a55ac02c804e802b263c01a40098022007410a825b2602062c0b992cf33c200041dc99ad00e2097c0048025002a19a40018027005206945a98035163a0f7c5a44029920e240c45a87852ad601ca013c09b008a38bc59540218096008200ad4b3038a0052012c003057e012c156802180fa0b32004c18b25ca1a0c02a828b0011007612d9301031666b496799e100021cac733801d070a00bc972868304f90076cf08001335a399c2c8801f335a000c14f82dd00de536cbd1823706fe3a1c0f584af289e09e4675401184b64c04cf08001077266b403880111cce24a40018005003e0b7403794db2f464a5c9b89261093100460088015803e675a008c25b33c200041dc9301259e09a40e081c506ba56cc00f944901266694150400f83d20122006c2e1280a23e436780270c4e57d2002d47d016d000e00880050102000c00a99ad00fe2c5c59285950dd6017c04c80251676015c33d8f4c800b0204015400380064cd42438015002266b40028b4f03be2c9485d89030f0a501459d40038006003c00e801f00422f745a78063001a0002010c011002a165c33c90c111be015c59d86cf2be21baccd6807a8007005400880212182000a010d9ad001e011c5a7401d803a0084007801f335a018c5a74021803a0084014802b80fe) (ReplayFast.packedGroup 1 0x808100fd0006001800b0772002c0408001006a19b40bd8907113e001c002805b31921a2c4a78384800f66b40008045009a002c0408035001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40837 : (runProg 6 (evenMask 217) (s40837,get4 s40837 0) p40837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h52 h64 h78 h79 h91 h96 h106 h109 h112 h114 h115 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,Z6979,(R u1 Z4 1)⟩,⟨Z887,(R Z4524 u109 109),Z7800,Z887⟩,⟨Z1782,Z5234,Z1782,Z1782⟩,⟨(R Z2583 u52 52),Z6046,(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨(R u68 Z166 68),Z3733,(R Z7144 u64 64),(R u68 Z166 68)⟩,⟨Z1110,(R Z4710 u120 120),Z1110,Z1110⟩,⟨Z1974,Z5389,Z1974,Z1974⟩,⟨(R u117 Z2847 117),Z6334,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3881,(R Z7443 u64 64),(R u68 Z378 68)⟩,⟨(R Z1256 u27 27),(R (R Z4841 u78 78) u109 109),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u106 Z2179 106),Z5660,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3075 u64 64),(R Z6557 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z619,(R Z4173 u120 120),Z7667,Z619⟩,⟨Z1464,Z5104,Z1464,Z1464⟩,⟨Z2358,(R Z5810 u115 115),Z2358,Z2358⟩,⟨Z3321,(R Z6769 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3586,Z7013,(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R Z4602 u115 115),(R (R Z7842 u52 52) u64 64),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),(R Z5280 u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6122,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7241,(R u65 Z206 65)⟩,⟨Z1131,(R Z4751 u78 78),Z1131,Z1131⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z6398 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z3988 u78 78),(R Z7484 u52 52),Z436⟩,⟨(R Z1313 u30 30),(R (R Z4870 u78 78) u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2200,(R Z5696 u114 114),Z2200,Z2200⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6610,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z667,(R Z4230 u114 114),(R (R Z7687 u52 52) u64 64),Z667⟩,⟨Z1544,Z5139,Z1544,Z1544⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5832 u109 109) u120 120),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3378,(R Z6819 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,Z7064,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4629 u109 109) u115 115),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R Z5306 u115 115),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),(R Z6194 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3808,(R Z7306 u64 64),(R Z276 u78 78)⟩,⟨Z1163,(R Z4773 u78 78),Z1163,Z1163⟩,⟨(R Z2052 u48 48),Z5541,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2943 121),Z6470,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4029 u78 78) u115 115),(R Z7576 u52 52),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1340,(R (R Z4893 u78 78) u114 114),Z1340,Z1340⟩,⟨Z2237,(R (R Z5726 u109 109) u114 114),Z2237,Z2237⟩,⟨Z3204,(R Z6670 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z744 79),Z4306,(R Z7728 u52 52),(R u79 Z744 79)⟩,⟨(R u79 Z1595 79),(R (R Z5168 u109 109) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u112 Z2486 112),(R Z5867 u115 115),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3425,(R Z6845 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3684,Z7114,(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R (R Z4678 u114 114) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z5352,Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z6266,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3858,Z7425,(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),(R (R Z4795 u78 78) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5575 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z577 68),(R Z4048 u78 78),(R Z7642 u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1390 91),(R Z5065 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R Z5749 u120 120),Z2276,Z2276⟩,⟨Z3243,Z6727,Z3243,Z3243⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4482 u109 109),(R (R Z7765 u30 30) u64 64),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1692 65),Z5191,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2502 112),Z5986,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3475,(R Z6900 u64 64),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3538,Z6986,(R u1 Z8 1)⟩,⟨Z901,Z4542,(R Z7813 u52 52),Z901⟩,⟨Z1796,(R Z5252 u114 114),Z1796,Z1796⟩,⟨(R Z2636 u52 52),(R Z6061 u30 30),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u68 Z170 68),Z3739,Z7167,(R u68 Z170 68)⟩,⟨Z1116,(R Z4716 u120 120),Z1116,Z1116⟩,⟨Z1978,(R Z5394 u109 109),Z1978,Z1978⟩,⟨(R (R Z2880 u52 52) u64 64),Z6350,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R (R Z7451 u30 30) u52 52),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z4846 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),(R Z5674 u114 114),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3093,(R (R Z6565 u30 30) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z625 u15 15),Z4185,(R Z7672 u64 64),(R Z625 u15 15)⟩,⟨(R Z1472 u30 30),(R Z5110 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5814,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3339,Z6781,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z7023,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4610,(R Z7849 u52 52),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6138,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3780,(R Z7252 u30 30),(R u65 Z218 65)⟩,⟨Z1137,(R Z4757 u78 78),Z1137,Z1137⟩,⟨Z2021,(R Z5527 u115 115),Z2021,Z2021⟩,⟨(R u57 Z2929 57),(R Z6410 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4005 u78 78),(R (R Z7488 u52 52) u64 64),(R Z462 u42 42)⟩,⟨Z1319,(R Z4874 u78 78),Z1319,Z1319⟩,⟨Z2215,(R Z5703 u120 120),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4242,Z7699,(R u79 Z732 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5145,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2435 112),(R Z5836 u109 109),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3639,(R Z7072 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z4636 u109 109) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z5310,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6214,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3827,(R Z7342 u64 64),Z281⟩,⟨Z1176,(R (R Z4779 u78 78) u115 115),Z1176,Z1176⟩,⟨(R u112 Z2061 112),(R Z5555 u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2947 57),Z6481,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R (R Z4036 u78 78) u120 120),(R (R Z7596 u30 30) u64 64),Z546⟩,⟨(R u91 Z1373 91),(R (R Z4897 u78 78) u115 115),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2241,(R Z5730 u109 109),Z2241,Z2241⟩,⟨Z3208,(R Z6686 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z748 79),(R Z4390 u109 109),(R Z7737 u30 30),(R u79 Z748 79)⟩,⟨(R u79 Z1599 79),(R (R Z5178 u114 114) u115 115),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u112 Z2490 112),(R Z5871 u120 120),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3441,Z6853,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,(R Z7118 u30 30),(R u4 Z153 4)⟩,⟨Z1076,(R Z4686 u114 114),Z1076,Z1076⟩,⟨Z1954,Z5362,Z1954,Z1954⟩,⟨Z2806,Z6282,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z3862,Z7430,(R u4 Z347 4)⟩,⟨Z1211,(R Z4814 u78 78),Z1211,Z1211⟩,⟨(R u106 Z2163 106),(R Z5579 u115 115),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3010 57),(R Z6533 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4141,(R Z7648 u30 30),(R u68 Z586 68)⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨(R u112 Z2285 112),(R (R Z5790 u109 109) u114 114),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3259,Z6733,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z814 1),(R Z4494 u115 115),Z7779,(R u1 Z814 1)⟩,⟨Z1706,(R Z5200 u109 109),Z1706,Z1706⟩,⟨(R u112 Z2506 112),Z6002,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3560,(R (R Z7000 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z4549,Z7827,(R Z915 u114 114)⟩,⟨(R Z1815 u115 115),Z5259,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R (R (R Z2715 u114 114) u115 115) u120 120),Z6082,(R (R (R Z2715 u114 114) u115 115) u120 120),(R (R (R Z2715 u114 114) u115 115) u120 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3745,(R (R Z7172 u52 52) u64 64),(R u68 Z174 68)⟩,⟨Z1122,Z4722,Z1122,Z1122⟩,⟨Z1992,(R Z5407 u114 114),Z1992,Z1992⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6362 u30 30),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3967,Z7457,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z4851 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2187 106),Z5678,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3098,Z6586,Z3098,Z3098⟩⟩,⟨⟨Z653,Z4206,(R Z7677 u64 64),Z653⟩,⟨Z1495,Z5127,Z1495,Z1495⟩,⟨Z2401,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2401,Z2401⟩,⟨Z3353,Z6787,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7032 u52 52),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4616,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z5289 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6154,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z237,Z3786,(R Z7282 u64 64),Z237⟩,⟨Z1150,(R (R Z4763 u78 78) u115 115),Z1150,Z1150⟩,⟨Z2026,Z5531,Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z6442 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4014 u78 78),(R Z7511 u64 64),(R u106 Z476 106)⟩,⟨Z1326,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1326,Z1326⟩,⟨Z2222,Z5707,Z2222,Z2222⟩,⟨(R (R Z3180 u30 30) u64 64),Z6642,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4266,(R Z7703 u52 52),(R u79 Z736 79)⟩,⟨(R u32 Z1562 32),(R Z5159 u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u79 Z2445 79),(R (R Z5857 u114 114) u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3412,(R Z6827 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R Z7080 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4640 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z5329,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z6230 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3831,Z7392,(R Z306 u15 15)⟩,⟨Z1180,(R Z4783 u78 78),Z1180,Z1180⟩,⟨(R Z2079 u120 120),(R (R Z5560 u109 109) u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2953 57),(R Z6490 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4040 u78 78),(R (R Z7632 u52 52) u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),(R Z4901 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5741 u114 114),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3230,(R Z6698 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z753 79),Z4409,(R Z7751 u30 30),(R u79 Z753 79)⟩,⟨(R u32 Z1623 32),(R Z5182 u114 114),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2494 112),Z5954,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3451,(R Z6873 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R Z7128 u30 30),(R u4 Z157 4)⟩,⟨(R Z1097 u30 30),(R (R Z4693 u115 115) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z5370,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6302,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3873,(R Z7434 u30 30),(R u68 Z361 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4820 u78 78) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2169 106),(R Z5583 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3028 121),(R Z6541 u30 30),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4154,Z7655,(R u68 Z592 68)⟩,⟨(R Z1418 u27 27),Z5077,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2316,(R Z5794 u109 109),Z2316,Z2316⟩,⟨Z3291,(R Z6738 u30 30),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R Z7786 u64 64),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),Z5223,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6014,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3501,(R Z6945 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z7006,(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R Z4590 u109 109),(R Z7836 u64 64),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5265,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6106,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3753,(R Z7200 u52 52),(R u1 Z186 1)⟩,⟨Z1126,Z4729,Z1126,Z1126⟩,⟨Z2003,(R Z5413 u120 120),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6378,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3979 u78 78),(R Z7466 u52 52),(R u65 Z424 65)⟩,⟨Z1302,(R Z4856 u78 78),Z1302,Z1302⟩,⟨Z2191,(R (R Z5683 u109 109) u120 120),Z2191,Z2191⟩,⟨Z3102,(R Z6598 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z659,Z4219,(R Z7683 u52 52),Z659⟩,⟨Z1499,(R Z5134 u120 120),Z1499,Z1499⟩,⟨Z2418,(R (R (R Z5828 u109 109) u115 115) u120 120),Z2418,Z2418⟩,⟨Z3372,(R Z6792 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7053,Z35⟩,⟨(R u68 Z1004 68),Z4620,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z5301 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6170,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z3792,Z7296,Z251⟩,⟨Z1158,(R Z4767 u78 78),Z1158,Z1158⟩,⟨Z2030,(R Z5537 u115 115),Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z6457,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4019 u78 78) u109 109),(R Z7563 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨Z1336,(R (R (R Z4889 u78 78) u114 114) u115 115),Z1336,Z1336⟩,⟨Z2230,(R Z5721 u120 120),Z2230,Z2230⟩,⟨Z3197,Z6658,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z740 79),(R Z4293 u115 115),Z7715,(R u79 Z740 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5163,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u112 Z2482 112),(R (R Z5863 u115 115) u120 120),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3418,Z6835,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3677,Z7107,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4646 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z5335 u115 115),Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z6250,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,Z3837,(R Z7409 u52 52),Z330⟩,⟨(R u32 Z1184 32),(R Z4790 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2099 57),(R Z5564 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2976 121),Z6502,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4044 u78 78),Z7638,(R u4 Z563 4)⟩,⟨(R u91 Z1386 91),Z5059,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5745 u115 115),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z6716,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4470,(R Z7760 u30 30),(R u79 Z757 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5187 u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u112 Z2498 112),Z5970,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3469,(R Z6882 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,Z7139,(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),(R Z4701 u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,(R Z5385 u115 115),Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z6318,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3877,Z7439,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z4824 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2175 106),(R Z5655 u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6549 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z607,(R Z4166 u114 114),(R Z7659 u64 64),Z607⟩,⟨(R u91 Z1430 91),(R Z5083 u115 115),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2321,(R Z5806 u114 114),Z2321,Z2321⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6746 u52 52),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z873,Z4520,(R Z7794 u52 52),Z873⟩,⟨Z1770,(R Z5229 u114 114),Z1770,Z1770⟩,⟨Z2579,Z6030,Z2579,Z2579⟩,⟨Z3521,(R Z6970 u64 64),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R Z6980 u52 52),(R u1 Z5 1)⟩,⟨Z888,(R Z4530 u114 114),(R Z7801 u52 52),Z888⟩,⟨Z1787,Z5247,Z1787,Z1787⟩,⟨Z2585,Z6050,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z167 68),Z3735,(R Z7150 u52 52),(R u68 Z167 68)⟩,⟨Z1113,(R Z4712 u120 120),Z1113,Z1113⟩,⟨Z1975,(R (R Z5391 u109 109) u114 114),Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z6338,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,(R Z7447 u30 30),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4843 u78 78) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2180 106),Z5661,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z6558 u30 30),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4174 u120 120),Z7669,(R Z621 u15 15)⟩,⟨(R Z1469 u30 30),Z5106,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2368,(R Z5811 u120 120),Z2368,Z2368⟩,⟨Z3325,Z6775,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3587,(R Z7015 u64 64),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z4604 u115 115),(R Z7845 u64 64),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),(R Z5281 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6126,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3775,Z7243,(R u65 Z207 65)⟩,⟨Z1132,(R Z4752 u78 78),Z1132,Z1132⟩,⟨Z2012,Z5523,Z2012,Z2012⟩,⟨(R u57 Z2926 57),Z6402,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,(R Z3996 u78 78),(R Z7485 u64 64),Z440⟩,⟨(R Z1314 u30 30),(R (R Z4871 u78 78) u115 115),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2207,(R Z5697 u114 114),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6614,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z670,(R Z4233 u115 115),(R Z7688 u30 30),Z670⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5140 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2432 112),(R (R Z5833 u109 109) u120 120),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,Z6820,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7065,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4631 u109 109) u115 115),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5307 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z6202,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,Z3809,Z7334,Z277⟩,⟨Z1165,(R Z4775 u78 78),Z1165,Z1165⟩,⟨(R Z2055 u48 48),(R Z5551 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2944 121),Z6474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4032 u78 78) u115 115),(R Z7577 u64 64),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1368 91),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2238,(R (R Z5727 u109 109) u115 115),Z2238,Z2238⟩,⟨Z3205,Z6674,Z3205,Z3205⟩⟩,⟨⟨(R u79 Z745 79),Z4310,(R Z7729 u64 64),(R u79 Z745 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5169 u109 109),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u112 Z2487 112),(R Z5868 u115 115),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3427,(R (R Z6847 u30 30) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3686,Z7115,(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R Z4681 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1947,Z5354,Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z6270,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3859,Z7427,(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),(R Z4796 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5576 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),Z6522,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4121,(R Z7643 u30 30),(R u68 Z580 68)⟩,⟨(R u91 Z1391 91),(R Z5067 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5750,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3244,Z6728,Z3244,Z3244⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4489 u114 114),(R (R Z7767 u30 30) u64 64),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u65 Z1694 65),Z5192,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2503 112),(R Z5989 u30 30),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3488,Z6910,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z6989,(R u1 Z9 1)⟩,⟨Z911,Z4545,(R (R Z7817 u52 52) u64 64),Z911⟩,⟨Z1802,(R Z5254 u120 120),Z1802,Z1802⟩,⟨Z2639,Z6070,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z171 68),Z3741,(R Z7168 u52 52),(R u68 Z171 68)⟩,⟨Z1117,(R Z4718 u120 120),Z1117,Z1117⟩,⟨Z1982,(R Z5395 u109 109),Z1982,Z1982⟩,⟨(R (R Z2881 u52 52) u64 64),Z6354,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R (R Z7452 u30 30) u64 64),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4847 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2184 106),(R Z5675 u115 115),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3095,(R (R Z6567 u30 30) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z637 79),Z4186,Z7674,(R u79 Z637 79)⟩,⟨Z1476,(R Z5111 u120 120),Z1476,Z1476⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5815,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3341,Z6782,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R Z7026 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4612,(R (R Z7851 u52 52) u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5286 u109 109) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2734 53),Z6142,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3782,(R Z7254 u30 30),(R u65 Z219 65)⟩,⟨Z1141,(R Z4759 u78 78),Z1141,Z1141⟩,⟨Z2022,(R Z5528 u120 120),Z2022,Z2022⟩,⟨(R u121 Z2930 121),Z6418,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4006 u78 78),Z7501,(R Z464 u42 42)⟩,⟨Z1320,(R Z4875 u78 78),Z1320,Z1320⟩,⟨Z2217,(R Z5704 u120 120),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6630,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4246,Z7700,(R u79 Z733 79)⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z5837 u109 109),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,Z7073,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4637 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),Z5311,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z6218,Z2753,Z2753⟩⟩,⟨⟨(R Z302 u15 15),Z3828,Z7349,(R Z302 u15 15)⟩,⟨Z1177,(R (R Z4780 u78 78) u120 120),Z1177,Z1177⟩,⟨(R u112 Z2065 112),Z5556,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2948 57),Z6482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4037 u78 78),(R Z7604 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1374 91),(R (R Z4898 u78 78) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,(R Z5731 u109 109),Z2242,Z2242⟩,⟨Z3209,Z6689,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z749 79),(R Z4392 u109 109),(R (R Z7740 u30 30) u64 64),(R u79 Z749 79)⟩,⟨(R u32 Z1611 32),(R (R Z5179 u114 114) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2491 112),Z5872,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3443,(R Z6855 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,Z7119,(R u4 Z154 4)⟩,⟨Z1079,(R Z4689 u114 114),Z1079,Z1079⟩,⟨Z1957,Z5364,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R Z6286 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3864,Z7431,(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),(R Z4815 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2164 106),(R Z5580 u115 115),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z6534 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4144,(R (R Z7650 u30 30) u52 52),(R u68 Z587 68)⟩,⟨(R u32 Z1407 32),Z5071,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2287 112),(R (R Z5791 u109 109) u115 115),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,Z6734,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z819 1),(R Z4497 u120 120),(R Z7780 u52 52),(R u1 Z819 1)⟩,⟨Z1712,(R Z5204 u120 120),Z1712,Z1712⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3495,Z6935,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z7001,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z4550,(R Z7829 u64 64),(R Z916 u114 114)⟩,⟨(R Z1816 u115 115),(R Z5260 u109 109),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R (R Z2716 u114 114) u115 115),(R Z6094 u52 52),(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩⟩,⟨⟨Z175,Z3746,Z7190,Z175⟩,⟨Z1123,Z4725,Z1123,Z1123⟩,⟨Z1995,(R Z5410 u115 115),Z1995,Z1995⟩,⟨(R (R Z2885 u52 52) u64 64),Z6370,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3971,Z7458,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z4853 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2188 106),Z5679,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3099,Z6590,Z3099,Z3099⟩⟩,⟨⟨Z654,Z4210,Z7678,Z654⟩,⟨Z1496,Z5129,Z1496,Z1496⟩,⟨Z2412,(R (R Z5825 u109 109) u114 114),Z2412,Z2412⟩,⟨Z3355,Z6789,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7033 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4617,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z5290 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6158,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z248,Z3787,(R Z7289 u64 64),Z248⟩,⟨Z1151,(R (R Z4764 u78 78) u120 120),Z1151,Z1151⟩,⟨Z2027,Z5533,Z2027,Z2027⟩,⟨(R u121 Z2934 121),Z6450,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4016 u78 78),(R Z7520 u52 52),(R u106 Z482 106)⟩,⟨Z1328,(R (R Z4880 u78 78) u109 109),Z1328,Z1328⟩,⟨Z2223,(R Z5717 u109 109),Z2223,Z2223⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6646 u52 52),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4270,(R Z7704 u64 64),(R u79 Z737 79)⟩,⟨Z1568,(R Z5160 u115 115),Z1568,Z1568⟩,⟨(R u79 Z2446 79),(R (R Z5859 u114 114) u120 120),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3413,(R Z6828 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R Z7081 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4641 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z5331,Z1928,Z1928⟩,⟨(R u53 Z2757 53),Z6234,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3832,(R Z7394 u64 64),(R Z307 u15 15)⟩,⟨Z1181,(R Z4785 u78 78),Z1181,Z1181⟩,⟨Z2083,(R (R Z5561 u109 109) u115 115),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z6492 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4041 u78 78),(R Z7633 u30 30),(R u4 Z557 4)⟩,⟨(R u91 Z1379 91),(R Z4902 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z5742 u114 114),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3231,(R Z6702 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u79 Z754 79),Z4410,(R (R Z7753 u30 30) u64 64),(R u79 Z754 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5183 u115 115) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u112 Z2495 112),Z5958,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3455,Z6878,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3722,(R Z7133 u30 30),(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),(R (R Z4694 u115 115) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,Z5371,Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z6306,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3874,Z7435,(R u68 Z365 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4821 u78 78) u115 115),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2171 106),Z5585,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6542 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z599,(R Z4157 u109 109),Z7656,Z599⟩,⟨(R u91 Z1422 91),Z5079,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2318,(R Z5795 u109 109),Z2318,Z2318⟩,⟨(R u112 Z3293 112),Z6739,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z859,Z4509,Z7791,Z859⟩,⟨(R u106 Z1749 106),Z5224,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6018,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3503,Z6953,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7008 u64 64),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4592 u109 109),Z7837,(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5266,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z6110,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3754,Z7229,(R u1 Z192 1)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨Z2007,(R Z5414 u120 120),Z2007,Z2007⟩,⟨(R u57 Z2918 57),Z6379,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3980 u78 78),(R Z7472 u52 52),(R u65 Z428 65)⟩,⟨Z1308,(R Z4857 u78 78),Z1308,Z1308⟩,⟨Z2194,(R Z5684 u109 109),Z2194,Z2194⟩,⟨Z3103,(R Z6600 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z661,Z4220,(R Z7684 u64 64),Z661⟩,⟨Z1531,Z5135,Z1531,Z1531⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5829 u109 109) u115 115),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3373,Z6794,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,Z7056,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4625 u109 109) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5302 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6174,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z254,Z3801,(R Z7297 u30 30),Z254⟩,⟨Z1160,(R Z4768 u78 78),Z1160,Z1160⟩,⟨Z2033,(R Z5538 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2939 121),Z6462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4020 u78 78) u109 109),(R Z7565 u64 64),(R Z515 u15 15)⟩,⟨Z1337,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1337,Z1337⟩,⟨Z2233,Z5722,Z2233,Z2233⟩,⟨Z3199,Z6662,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z741 79),(R Z4298 u120 120),Z7720,(R u79 Z741 79)⟩,⟨(R u91 Z1592 91),Z5164,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2483 112),(R (R Z5864 u115 115) u120 120),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3420,(R Z6837 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3679,(R Z7108 u30 30),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z4648 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,(R Z5336 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2761 53),(R Z6253 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3839,Z7411,Z334⟩,⟨Z1186,(R (R Z4791 u78 78) u109 109),Z1186,Z1186⟩,⟨(R u57 Z2100 57),(R Z5565 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6506,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4045 u78 78),Z7639,(R u4 Z564 4)⟩,⟨(R u91 Z1387 91),Z5061,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5746 u115 115),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3235 u64 64),Z6722,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,Z4477,(R (R Z7762 u30 30) u64 64),Z758⟩,⟨Z1659,(R Z5188 u120 120),Z1659,Z1659⟩,⟨(R u112 Z2499 112),Z5974,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3470,(R (R Z6883 u52 52) u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,Z7141,(R u68 Z163 68)⟩,⟨Z1103,(R Z4702 u115 115),Z1103,Z1103⟩,⟨Z1971,(R Z5386 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6322,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3878,Z7440,(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R Z4825 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2176 106),(R Z5657 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,(R Z6550 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z608,(R Z4167 u114 114),Z7661,Z608⟩,⟨(R Z1446 u96 96),(R Z5084 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2348,(R (R Z5807 u115 115) u120 120),Z2348,Z2348⟩,⟨Z3317,(R Z6747 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z877,(R Z4521 u109 109),(R Z7795 u64 64),Z877⟩,⟨Z1771,(R Z5231 u120 120),Z1771,Z1771⟩,⟨Z2580,Z6034,Z2580,Z2580⟩,⟨Z3527,Z6971,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R Z6981 u64 64),(R u1 Z6 1)⟩,⟨Z891,(R Z4533 u115 115),Z7805,Z891⟩,⟨Z1788,Z5249,Z1788,Z1788⟩,⟨(R Z2634 u52 52),Z6054,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u68 Z168 68),Z3737,(R Z7151 u64 64),(R u68 Z168 68)⟩,⟨Z1114,(R Z4713 u120 120),Z1114,Z1114⟩,⟨Z1976,(R (R Z5392 u109 109) u115 115),Z1976,Z1976⟩,⟨(R (R Z2857 u115 115) u120 120),(R Z6342 u52 52),(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨Z384,Z3883,(R Z7449 u30 30),Z384⟩,⟨(R u121 Z1268 121),(R (R Z4844 u78 78) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2181 106),Z5662,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R Z6561 u30 30) u52 52),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R Z622 u15 15),Z4177,Z7670,(R Z622 u15 15)⟩,⟨(R Z1470 u30 30),(R Z5107 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5812 u120 120),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3331,Z6776,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,Z7018,(R u65 Z25 65)⟩,⟨(R Z966 u115 115),(R Z4606 u120 120),(R Z7846 u52 52),(R Z966 u115 115)⟩,⟨(R u68 Z1848 68),Z5282,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R Z6129 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3776,Z7245,(R u65 Z208 65)⟩,⟨Z1134,(R Z4754 u78 78),Z1134,Z1134⟩,⟨Z2013,(R Z5524 u109 109),Z2013,Z2013⟩,⟨(R u57 Z2927 57),Z6406,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z452,(R Z4002 u78 78),(R Z7486 u52 52),Z452⟩,⟨Z1315,(R (R Z4872 u78 78) u120 120),Z1315,Z1315⟩,⟨Z2210,(R Z5700 u115 115),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6618,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4234 u115 115),(R Z7691 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5142 u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2433 112),(R (R Z5834 u109 109) u120 120),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,Z6821,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,Z7070,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4633 u109 109) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5308 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z6206,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3823,Z7339,(R Z279 u78 78)⟩,⟨Z1169,(R (R Z4776 u78 78) u109 109),Z1169,Z1169⟩,⟨(R Z2056 u48 48),(R Z5553 u114 114),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2945 121),Z6477,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4033 u78 78) u120 120),(R Z7586 u52 52),(R u79 Z532 79)⟩,⟨(R u91 Z1370 91),(R (R Z4895 u78 78) u115 115),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,(R (R Z5728 u109 109) u120 120),Z2239,Z2239⟩,⟨Z3206,Z6678,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z746 79),Z4386,(R (R Z7732 u52 52) u64 64),(R u79 Z746 79)⟩,⟨(R u91 Z1597 91),(R Z5170 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2488 112),(R Z5869 u120 120),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3428,Z6850,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3689,(R Z7116 u52 52),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R Z4682 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z5355 u109 109),Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z6274,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3860,Z7428,(R u4 Z345 4)⟩,⟨(R u32 Z1202 32),(R Z4797 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),(R (R Z5577 u115 115) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z6526 u52 52),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R Z7645 u30 30),(R u68 Z581 68)⟩,⟨(R u91 Z1392 91),(R Z5068 u115 115),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5751,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3246,(R Z6730 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4490 u114 114),(R (R (R Z7768 u30 30) u52 52) u64 64),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u65 Z1698 65),Z5197,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2504 112),(R Z5990 u30 30),(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3489,(R Z6916 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,(R Z6990 u52 52),(R u1 Z11 1)⟩,⟨(R Z913 u114 114),Z4546,Z7819,(R Z913 u114 114)⟩,⟨Z1813,Z5256,Z1813,Z1813⟩,⟨(R (R (R Z2713 u114 114) u115 115) u120 120),Z6077,(R (R (R Z2713 u114 114) u115 115) u120 120),(R (R (R Z2713 u114 114) u115 115) u120 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3742,(R Z7170 u52 52),(R u68 Z172 68)⟩,⟨Z1119,(R Z4720 u120 120),Z1119,Z1119⟩,⟨Z1984,(R Z5396 u109 109),Z1984,Z1984⟩,⟨(R Z2882 u52 52),Z6358,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3902,Z7455,(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4848 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2185 106),(R Z5676 u120 120),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3096,(R (R Z6568 u30 30) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z639 79),Z4190,Z7675,(R u79 Z639 79)⟩,⟨Z1479,Z5112,Z1479,Z1479⟩,⟨(R u112 Z2388 112),Z5816,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R Z6783 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7030 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4613,(R (R Z7852 u52 52) u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5287 u109 109) u115 115),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z6146,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z3783,(R (R Z7256 u30 30) u64 64),Z225⟩,⟨Z1143,(R (R Z4760 u78 78) u109 109),Z1143,Z1143⟩,⟨Z2024,Z5529,Z2024,Z2024⟩,⟨(R u121 Z2931 121),Z6422,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4008 u78 78),(R Z7502 u30 30),(R Z466 u42 42)⟩,⟨Z1322,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1322,Z1322⟩,⟨Z2219,Z5705,Z2219,Z2219⟩,⟨Z3158,Z6634,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z734 79),Z4249,Z7701,(R u79 Z734 79)⟩,⟨(R u32 Z1555 32),Z5147,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R (R Z5855 u114 114) u115 115),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,Z7078,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4638 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5312,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z6222,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3829,(R (R Z7361 u30 30) u64 64),(R Z303 u15 15)⟩,⟨Z1178,(R Z4781 u78 78),Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z5557,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2950 57),(R Z6486 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4038 u78 78),Z7615,(R u4 Z551 4)⟩,⟨(R u91 Z1375 91),(R (R Z4899 u78 78) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2252,(R (R Z5738 u114 114) u115 115),Z2252,Z2252⟩,⟨Z3211,Z6690,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),(R Z4398 u114 114),(R (R Z7747 u30 30) u64 64),(R u79 Z750 79)⟩,⟨(R u32 Z1612 32),(R Z5180 u114 114),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2492 112),(R Z5914 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3445,Z6860,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3696,Z7124,(R u4 Z155 4)⟩,⟨Z1082,(R Z4690 u114 114),Z1082,Z1082⟩,⟨Z1961,(R Z5365 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2808 53),Z6294,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3866,(R Z7432 u52 52),(R u4 Z352 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4817 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2166 106),(R Z5581 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3013 57),(R Z6537 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4145,(R (R Z7651 u30 30) u64 64),(R u68 Z589 68)⟩,⟨(R u32 Z1412 32),Z5072,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2299,(R (R Z5792 u109 109) u120 120),Z2299,Z2299⟩,⟨Z3261,Z6736,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z825 1),(R Z4498 u120 120),(R Z7781 u64 64),(R u1 Z825 1)⟩,⟨(R Z1734 u42 42),Z5206,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6010,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z7003,(R u1 Z15 1)⟩,⟨Z917,Z4551,(R Z7830 u52 52),Z917⟩,⟨(R Z1817 u115 115),(R Z5263 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2717 u115 115) u120 120),(R Z6098 u64 64),(R (R Z2717 u115 115) u120 120),(R (R Z2717 u115 115) u120 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3749,Z7191,(R u1 Z176 1)⟩,⟨Z1124,Z4726,Z1124,Z1124⟩,⟨Z1998,(R Z5411 u115 115),Z1998,Z1998⟩,⟨(R u57 Z2914 57),Z6374,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3977 u78 78),(R Z7459 u52 52),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z4854 u78 78) u115 115),Z1288,Z1288⟩,⟨Z2189,(R (R Z5681 u109 109) u114 114),Z2189,Z2189⟩,⟨Z3100,Z6592,Z3100,Z3100⟩⟩,⟨⟨Z656,Z4217,(R Z7681 u64 64),Z656⟩,⟨Z1497,(R Z5130 u109 109),Z1497,Z1497⟩,⟨Z2413,(R (R Z5826 u109 109) u114 114),Z2413,Z2413⟩,⟨Z3357,Z6790,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7035 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4618,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5291 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),(R Z6162 u52 52),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z249,Z3789,(R Z7290 u52 52),Z249⟩,⟨Z1153,(R Z4765 u78 78),Z1153,Z1153⟩,⟨Z2028,(R Z5534 u109 109),Z2028,Z2028⟩,⟨(R u121 Z2936 121),(R Z6453 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4017 u78 78) u109 109),Z7533,(R Z487 u78 78)⟩,⟨Z1331,(R (R Z4881 u78 78) u109 109),Z1331,Z1331⟩,⟨Z2224,(R Z5719 u114 114),Z2224,Z2224⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6650 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4284 u109 109),Z7712,(R u79 Z738 79)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5161 u120 120),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u79 Z2447 79),(R Z5861 u114 114),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3415,(R Z6829 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,Z7083,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R Z4642 u109 109),Z1044,Z1044⟩,⟨Z1931,(R Z5332 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6238,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3833,(R Z7395 u52 52),(R u79 Z322 79)⟩,⟨Z1182,(R Z4787 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R Z5562 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2973 121),(R Z6493 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4042 u78 78),Z7636,(R u4 Z560 4)⟩,⟨(R u91 Z1381 91),(R Z4903 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),(R (R Z5743 u115 115) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3232 u64 64),(R Z6706 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),Z4418,(R (R Z7757 u30 30) u52 52),(R u79 Z755 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5185 u115 115),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2496 112),Z5962,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3456,(R Z6879 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R (R Z7135 u30 30) u52 52),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R Z4697 u115 115),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1966,Z5372,Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R Z6309 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,Z7437,(R u68 Z366 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4822 u78 78) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2173 106),Z5586,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3037 121),(R Z6545 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z605,(R Z4158 u109 109),Z7657,Z605⟩,⟨(R u91 Z1424 91),(R Z5080 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2319,(R (R Z5803 u114 114) u120 120),Z2319,Z2319⟩,⟨(R u112 Z3296 112),Z6744,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z864,Z4510,(R Z7792 u52 52),Z864⟩,⟨(R Z1761 u114 114),Z5226,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6022 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z6958 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7009,(R u65 Z21 65)⟩,⟨(R Z943 u27 27),(R Z4598 u114 114),(R Z7838 u52 52),(R Z943 u27 27)⟩,⟨(R u4 Z1827 4),Z5267,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z6114,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3756,(R Z7236 u52 52),(R u1 Z193 1)⟩,⟨Z1128,Z4731,Z1128,Z1128⟩,⟨Z2008,Z5416,Z2008,Z2008⟩,⟨(R u57 Z2920 57),Z6390,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3982 u78 78),(R Z7477 u52 52),(R u65 Z430 65)⟩,⟨(R Z1310 u30 30),(R Z4858 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2196,(R Z5685 u109 109),Z2196,Z2196⟩,⟨Z3104,Z6602,Z3104,Z3104⟩⟩,⟨⟨Z663,(R Z4222 u109 109),(R Z7685 u52 52),Z663⟩,⟨Z1533,Z5136,Z1533,Z1533⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R Z5830 u109 109) u115 115),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3375,(R Z6804 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,Z7057,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4626 u109 109) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R (R Z5303 u115 115) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6186,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z264,Z3803,Z7303,Z264⟩,⟨Z1161,(R Z4770 u78 78),Z1161,Z1161⟩,⟨Z2040,Z5539,Z2040,Z2040⟩,⟨(R u121 Z2940 121),Z6466,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4025 u78 78) u114 114),(R (R Z7566 u52 52) u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1338,(R (R Z4891 u78 78) u114 114),Z1338,Z1338⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3200,(R Z6666 u52 52),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),Z4301,(R Z7721 u52 52),(R u79 Z742 79)⟩,⟨(R u79 Z1593 79),(R (R Z5166 u109 109) u114 114),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 Z2484 112),(R (R Z5865 u115 115) u120 120),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3422,(R Z6839 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3680,Z7109,(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R Z4673 u114 114) u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z5337,Z1942,Z1942⟩,⟨(R u53 Z2762 53),(R Z6254 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3841,Z7423,(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R (R Z4793 u78 78) u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2102 57),(R (R Z5572 u114 114) u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2979 121),Z6510,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4046 u78 78),Z7640,(R u4 Z566 4)⟩,⟨(R u91 Z1388 91),Z5062,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2271 106),(R Z5747 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3237,Z6724,Z3237,Z3237⟩⟩,⟨⟨(R u32 Z770 32),Z4478,(R Z7763 u30 30),(R u32 Z770 32)⟩,⟨(R u1 Z1663 1),(R Z5189 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2500 112),Z5978,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3471,Z6889,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,Z7142,(R u68 Z164 68)⟩,⟨Z1104,(R Z4705 u115 115),Z1104,Z1104⟩,⟨Z1972,Z5387,Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6326,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3879,Z7441,(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R Z4838 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2177 106),(R Z5658 u115 115),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6553 u30 30),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z609,(R Z4168 u114 114),Z7663,Z609⟩,⟨Z1447,Z5087,Z1447,Z1447⟩,⟨Z2356,(R Z5808 u115 115),Z2356,Z2356⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z882,(R Z4522 u109 109),(R (R Z7796 u52 52) u64 64),Z882⟩,⟨Z1773,Z5232,Z1773,Z1773⟩,⟨(R Z2581 u52 52),Z6038,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3528,(R Z6972 u30 30),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z6985,(R u1 Z7 1)⟩,⟨Z895,(R Z4538 u120 120),Z7812,Z895⟩,⟨Z1789,(R Z5250 u109 109),Z1789,Z1789⟩,⟨(R Z2635 u52 52),Z6058,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u68 Z169 68),Z3738,(R Z7161 u52 52),(R u68 Z169 68)⟩,⟨Z1115,(R Z4714 u120 120),Z1115,Z1115⟩,⟨Z1977,(R (R Z5393 u109 109) u120 120),Z1977,Z1977⟩,⟨Z2869,(R Z6346 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z387,Z3884,(R Z7450 u30 30),Z387⟩,⟨(R u121 Z1270 121),(R (R Z4845 u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),(R Z5672 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3087,(R (R Z6562 u30 30) u52 52),Z3087,Z3087⟩⟩,⟨⟨(R Z623 u15 15),Z4182,(R Z7671 u52 52),(R Z623 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5109 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5813 u120 120),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3337,(R Z6778 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7021 u64 64),(R u65 Z26 65)⟩,⟨Z970,(R Z4608 u120 120),(R Z7847 u64 64),Z970⟩,⟨(R u68 Z1851 68),Z5283,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z6130 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R Z7250 u30 30),(R u65 Z212 65)⟩,⟨Z1135,(R Z4756 u78 78),Z1135,Z1135⟩,⟨Z2016,(R Z5526 u114 114),Z2016,Z2016⟩,⟨(R u57 Z2928 57),(R Z6409 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z461,(R Z4004 u78 78),(R Z7487 u64 64),Z461⟩,⟨Z1317,(R Z4873 u78 78),Z1317,Z1317⟩,⟨Z2212,(R Z5701 u115 115),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6622 u52 52),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4238 u120 120),(R (R Z7696 u30 30) u64 64),(R Z677 u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5144 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R Z5835 u109 109),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3384,Z6822,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,Z7071,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4634 u109 109) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5309 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z6210,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3826,Z7340,(R Z280 u78 78)⟩,⟨Z1175,(R (R Z4778 u78 78) u114 114),Z1175,Z1175⟩,⟨(R u112 Z2058 112),(R Z5554 u115 115),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z6478,Z2946,Z2946⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4034 u78 78) u120 120),(R Z7587 u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1372 91),(R (R Z4896 u78 78) u115 115),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2240,(R Z5729 u109 109),Z2240,Z2240⟩,⟨Z3207,(R Z6682 u52 52),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z747 79),Z4388,(R Z7735 u30 30),(R u79 Z747 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5171 u109 109),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u112 Z2489 112),(R Z5870 u120 120),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3430,Z6852,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3690,(R Z7117 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4685 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z5359 u120 120),Z1949,Z1949⟩,⟨(R (R Z2805 u114 114) u120 120),Z6278,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,Z7429,(R u4 Z346 4)⟩,⟨Z1209,(R Z4798 u78 78),Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z5578 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z6530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4124,(R Z7646 u30 30),(R u68 Z583 68)⟩,⟨(R u91 Z1393 91),(R Z5069 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5752,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3258,Z6732,Z3258,Z3258⟩⟩,⟨⟨Z811,(R Z4493 u115 115),Z7773,Z811⟩,⟨(R u65 Z1700 65),Z5199,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2505 112),Z5998,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3491,(R Z6931 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R Z6991 u64 64),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),Z4548,(R Z7822 u64 64),(R Z914 u114 114)⟩,⟨(R Z1814 u115 115),Z5257,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R Z2714 u114 114) u115 115) u120 120),Z6078,(R (R (R Z2714 u114 114) u115 115) u120 120),(R (R (R Z2714 u114 114) u115 115) u120 120)⟩⟩,⟨⟨(R u68 Z173 68),Z3743,(R Z7171 u64 64),(R u68 Z173 68)⟩,⟨Z1120,Z4721,Z1120,Z1120⟩,⟨Z1986,(R Z5405 u114 114),Z1986,Z1986⟩,⟨(R Z2883 u64 64),(R Z6361 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z3911,Z7456,(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4850 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2186 106),Z5677,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3097,Z6570,Z3097,Z3097⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4198,(R Z7676 u52 52),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,Z5114,Z1481,Z1481⟩,⟨(R u106 Z2391 106),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3352,Z6784,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7031,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4614,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R (R Z5288 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6150,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z3784,(R Z7263 u52 52),Z228⟩,⟨Z1146,(R (R Z4762 u78 78) u114 114),Z1146,Z1146⟩,⟨Z2025,Z5530,Z2025,Z2025⟩,⟨(R u121 Z2932 121),Z6426,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4013 u78 78),(R Z7510 u52 52),(R u106 Z470 106)⟩,⟨Z1325,(R (R (R Z4878 u78 78) u109 109) u115 115),Z1325,Z1325⟩,⟨Z2220,Z5706,Z2220,Z2220⟩,⟨(R Z3179 u64 64),Z6638,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4250,Z7702,(R u79 Z735 79)⟩,⟨(R u32 Z1557 32),(R Z5157 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2444,(R (R Z5856 u114 114) u115 115),Z2444,Z2444⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,Z7079,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4639 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),Z5328,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2755 53),(R Z6226 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,Z3830,Z7367,Z304⟩,⟨Z1179,(R Z4782 u78 78),Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z5558,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2951 57),(R Z6489 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4039 u78 78),(R Z7628 u52 52),(R u4 Z554 4)⟩,⟨(R u91 Z1376 91),(R (R Z4900 u78 78) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z5739 u114 114) u120 120),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3228,(R Z6694 u52 52),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),(R Z4406 u120 120),(R Z7749 u30 30),(R u79 Z752 79)⟩,⟨(R u32 Z1614 32),(R Z5181 u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2493 112),(R Z5947 u52 52),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R Z7126 u52 52),(R u4 Z156 4)⟩,⟨Z1088,(R Z4692 u114 114),Z1088,Z1088⟩,⟨Z1962,(R Z5369 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2809 53),Z6298,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3868,(R Z7433 u64 64),(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),(R (R Z4818 u78 78) u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2167 106),(R Z5582 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3026 121),(R Z6538 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4153,Z7654,(R u68 Z590 68)⟩,⟨(R u32 Z1413 32),Z5074,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2304,(R Z5793 u109 109),Z2304,Z2304⟩,⟨Z3263,Z6737,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),Z4502,Z7783,(R u65 Z840 65)⟩,⟨(R Z1736 u42 42),Z5207,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6013,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,(R Z6944 u52 52),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7005,(R u1 Z16 1)⟩,⟨Z924,Z4552,(R Z7831 u64 64),Z924⟩,⟨Z1818,(R Z5264 u120 120),Z1818,Z1818⟩,⟨(R (R Z2718 u114 114) u120 120),(R Z6100 u64 64),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3750,Z7193,(R u1 Z180 1)⟩,⟨Z1125,Z4728,Z1125,Z1125⟩,⟨Z2001,(R Z5412 u120 120),Z2001,Z2001⟩,⟨(R u57 Z2916 57),Z6377,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3978 u78 78),(R Z7460 u64 64),(R u65 Z422 65)⟩,⟨Z1290,(R (R Z4855 u78 78) u120 120),Z1290,Z1290⟩,⟨Z2190,(R (R Z5682 u109 109) u115 115),Z2190,Z2190⟩,⟨Z3101,(R Z6594 u52 52),Z3101,Z3101⟩⟩,⟨⟨Z657,Z4218,Z7682,Z657⟩,⟨Z1498,(R Z5132 u114 114),Z1498,Z1498⟩,⟨Z2415,(R (R Z5827 u109 109) u114 114),Z2415,Z2415⟩,⟨Z3359,(R Z6791 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z7036 u52 52) u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4619,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R (R Z5299 u114 114) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6166 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,Z3791,Z7295,Z250⟩,⟨Z1154,(R Z4766 u78 78),Z1154,Z1154⟩,⟨Z2029,(R Z5536 u114 114),Z2029,Z2029⟩,⟨(R u121 Z2937 121),(R Z6454 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R Z4018 u78 78) u109 109),(R Z7555 u52 52),Z493⟩,⟨Z1335,(R (R Z4882 u78 78) u109 109),Z1335,Z1335⟩,⟨Z2225,(R Z5720 u115 115),Z2225,Z2225⟩,⟨(R Z3183 u30 30),Z6654,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4290 u114 114),Z7713,(R u79 Z739 79)⟩,⟨(R u91 Z1590 91),Z5162,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2481 112),(R Z5862 u114 114),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,Z6830,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,Z7095,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4644 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,(R Z5334 u114 114),Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z6246,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3835,(R Z7401 u30 30),(R u79 Z327 79)⟩,⟨Z1183,(R Z4788 u78 78),Z1183,Z1183⟩,⟨(R u57 Z2097 57),(R Z5563 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6494 u30 30),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4043 u78 78),Z7637,(R u4 Z561 4)⟩,⟨(R u91 Z1384 91),Z5057,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2267 u48 48),(R Z5744 u115 115),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3233 u64 64),(R (R Z6710 u52 52) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),Z4420,(R (R Z7758 u30 30) u64 64),(R u79 Z756 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5186 u115 115),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u112 Z2497 112),Z5966,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3458,(R Z6880 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,(R (R Z7136 u30 30) u64 64),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z4698 u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1968,(R Z5382 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z6310 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3876,Z7438,(R u68 Z367 68)⟩,⟨Z1235,(R Z4823 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2174 106),Z5654,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6546 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z606,(R Z4165 u114 114),(R Z7658 u52 52),Z606⟩,⟨(R u91 Z1429 91),(R Z5082 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2320,(R Z5805 u114 114),Z2320,Z2320⟩,⟨(R u112 Z3302 112),Z6745,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z871,Z4518,(R Z7793 u64 64),Z871⟩,⟨Z1765,(R Z5227 u109 109),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6026 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3506,Z6966,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7010,(R u65 Z22 65)⟩,⟨(R u91 Z945 91),(R Z4601 u115 115),(R Z7841 u64 64),(R u91 Z945 91)⟩,⟨(R u4 Z1831 4),(R Z5277 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6118,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3757,(R Z7237 u64 64),(R u65 Z202 65)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨Z2009,Z5417,Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z6394 u52 52),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3984 u78 78),Z7483,(R u65 Z431 65)⟩,⟨(R Z1311 u30 30),(R (R Z4868 u78 78) u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2198,(R Z5686 u109 109),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6606,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z665,(R Z4223 u109 109),(R Z7686 u64 64),Z665⟩,⟨Z1535,Z5137,Z1535,Z1535⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5831 u109 109) u115 115),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R Z7058 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4628 u109 109) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z5305 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z6193 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3806,(R Z7305 u52 52),(R Z275 u78 78)⟩,⟨Z1162,(R Z4772 u78 78),Z1162,Z1162⟩,⟨Z2046,Z5540,Z2046,Z2046⟩,⟨(R u121 Z2942 121),Z6469,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4026 u78 78) u114 114),Z7575,(R (R Z519 u15 15) u27 27)⟩,⟨Z1339,(R (R Z4892 u78 78) u114 114),Z1339,Z1339⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨Z3203,(R Z6669 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4302,Z7724,(R u79 Z743 79)⟩,⟨Z1594,(R (R Z5167 u109 109) u115 115),Z1594,Z1594⟩,⟨(R u112 Z2485 112),(R Z5866 u115 115),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3424,(R Z6844 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3683,Z7112,(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),(R (R Z4677 u114 114) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1944,Z5339,Z1944,Z1944⟩,⟨(R u53 Z2763 53),Z6262,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R Z7424 u30 30),(R u4 Z339 4)⟩,⟨Z1195,(R (R Z4794 u78 78) u115 115),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5574 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6514,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4047 u78 78),(R Z7641 u52 52),(R u68 Z574 68)⟩,⟨(R u91 Z1389 91),Z5064,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2274 112),(R Z5748 u120 120),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3242,Z6725,Z3242,Z3242⟩⟩,⟨⟨(R u32 Z772 32),Z4479,(R (R Z7764 u30 30) u52 52),(R u32 Z772 32)⟩,⟨(R u65 Z1689 65),Z5190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2501 112),Z5982,(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3472,(R Z6899 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R Z7143 u52 52),(R u68 Z165 68)⟩,⟨Z1105,(R Z4706 u115 115),Z1105,Z1105⟩,⟨Z1973,Z5388,Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z6330,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,(R Z7442 u52 52),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R Z4840 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2178 106),(R Z5659 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z6554 u30 30),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z618,(R Z4169 u115 115),(R Z7666 u64 64),Z618⟩,⟨Z1459,Z5103,Z1459,Z1459⟩,⟨Z2357,(R Z5809 u115 115),Z2357,Z2357⟩,⟨Z3319,Z6767,Z3319,Z3319⟩⟩,⟨⟨Z885,(R Z4523 u109 109),Z7797,Z885⟩,⟨Z1779,Z5233,Z1779,Z1779⟩,⟨(R Z2582 u52 52),Z6042,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40837 ok40837)
