import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s29061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 15033172012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 120956211978260) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 7969669061156398088212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8486529194683838267446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 1022435873809694758) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 738672806421889046) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 1089620) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8043744299713359953998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 5903597691702104670220) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 120957016981536) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025429) (lf 981897974504865820) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 126459138850916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038159) (lf 7969930265536739541004) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 891809487940730928) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 1022435872735952918) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 720657308400746516) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3277185) (lf 1155085) (lf 1155085)) (node (lf 1369121227708629008) (lf 113262180548666) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6107619411) (lf 1022431476971077688) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 720660606935629850) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 15033171975) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 126457662455886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 7674512144379207122956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523735103) (lf 990888686051000356) (lf 8523735103) (lf 8523735103))) (node (node (lf 14966595727) (lf 14630469660) (lf 14966595727) (lf 14966595727)) (node (lf 98531217821735768226848774) (lf 1022407284762116108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 990873291411587086) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 990900782021263416) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 9298140893534214635566) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1022413883174158368) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 6789194534027151147028) (lf 1859755) (lf 1859755))) (node (node (lf 11745239183) (lf 11678031918) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 9298185936127558189114) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 999902478013808700) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 7674692296060883664922) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 16912449620) (lf 4094009373) (lf 4094009373)) (node (lf 123160135155916) (lf 6125039685380314759180) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326211) (lf 1044956070835716132) (lf 3326211) (lf 3326211))) (node (node (lf 1297089471455658000) (lf 1144009971319816236) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4899528773) (lf 1022439170599796748) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 7969714093854136991758) (lf 843875) (lf 843875)) (node (lf 3506485) (lf 972886377069330494) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 9371783759039157452854) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945487) (lf 1022420480512458788) (lf 122609573945487) (lf 122609573945487)) (node (lf 1957999) (lf 999880487445446676) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1135009369739460666) (lf 5436219409) (lf 5436219409)) (node (lf 11363716799950965997588) (lf 117661435084876) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 118211661586583) (lf 1022431477910601798) (lf 118211661586583) (lf 118211661586583)) (node (lf 16913440996) (lf 7674638256163890004000) (lf 16913440996) (lf 16913440996))) (node (node (lf 14563942553) (lf 963870381587218460) (lf 14563942553) (lf 14563942553)) (node (lf 12617973936) (lf 138552827412566) (lf 12617973936) (lf 12617973936)) (node (lf 12913153249393756520526) (lf 6936768482219049484300) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211535) (lf 891803990382592038) (lf 3211535) (lf 3211535))) (node (node (lf 3020202019) (lf 963883575726948396) (lf 3020202019) (lf 3020202019)) (node (lf 15638012101) (lf 1022439170734014478) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 8191147080333092323342) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 15435874348) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 1044959918052671508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621353596925313064) (lf 6493947549655459119124) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 9298194941127789690934) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206735) (lf 846773493613166640) (lf 15101206735) (lf 15101206735)) (node (lf 15906709713) (lf 6936804516513626652694) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (node (lf 3825655849) (lf 9298122896727891165262) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 6936615359831718608908) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 7969930276531855818784) (lf 2056411) (lf 2056411))) (node (node (lf 33537319477261) (lf 117653516222492) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907840344261) (lf 9372081021903331885156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 8191327223218675843084) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 999895880608235568) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 9371864819434403758126) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 1044959918186889238) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 8191075026037589147668) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 113258623778844) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450153) (lf 1135009369000935482) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 103360737296444) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 8191075029336124031002) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 15301910628) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126003273486450858) (lf 9372081009808703979598) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733439131) (lf 5682272791614206427148) (lf 121510733439131) (lf 121510733439131)) (node (lf 1148555360443678942) (lf 990893084097576996) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14966513807) (lf 1144037459110920220) (lf 14966513807) (lf 14966513807)) (node (lf 127007486189767) (lf 1022418279878557708) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025179297) (lf 7305586271203111387150) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 999920075904106552) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 8486529190285791756334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 124805307678752) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 8191147083631627206676) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 1035927978779656246) (lf 13892968591) (lf 13892968591)) (node (lf 3825623077) (lf 139650460008506) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038389123694614) (lf 124807723647038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 120956614328346) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 113254932512796) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 7674566187574735667212) (lf 138553499295948) (lf 138553499295948)) (node (lf 3383707) (lf 990888686185218086) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 1135007169977434156) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 1022405085873045518) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 738668408375377934) (lf 1892579) (lf 1892579)) (node (lf 3277113) (lf 122060555403326) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3506539) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 113261912113206) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 1022431475628900388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 7969930269934786052116) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 981896877879017548) (lf 14026940559) (lf 14026940559)) (node (lf 65425170178103) (lf 123158993305676) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804116066455) (lf 1044959921408114758) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7969822190140798730272) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 1135007169977434140) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442483872) (lf 9371954915616207143002) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321435) (lf 8191147079233580695564) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 999890383050096678) (lf 3326223) (lf 3326223))) (node (node (lf 125905424130211) (lf 1144027563506122796) (lf 125905424130211) (lf 125905424130211)) (node (lf 8560262142083443769540) (lf 1022405086275698708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 990895281644470286) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8043600166933097791534) (lf 127005875298467) (lf 127005875298467)) (node (lf 12248998395249496195084) (lf 1022413882503069718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638241481) (lf 7674539170375017906196) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866342) (lf 7600977394952135344186) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101206733) (lf 1022435874480783408) (lf 15101206733) (lf 15101206733)) (node (lf 130857723298000) (lf 972859988790198294) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7748434236364146507923) (lf 1026940570734198874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 119860592590926) (lf 12416639129) (lf 12416639129)) (node (lf 119311374549144) (lf 990869992742436876) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104664395965) (lf 8191327234213792120864) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478020867438799962124) (lf 688156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026932878448541828) (lf 138001326563388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338129) (lf 5903624714399380570126) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 882806686598283320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 9298086850338686091310) (lf 7046832169) (lf 7046832169)) (node (lf 130305886822541) (lf 1022418280818081818) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 7231862348601457147924) (lf 2056429) (lf 2056429))) (node (node (lf 79174300680324) (lf 229381) (lf 79174300680324) (lf 79174300680324)) (node (lf 483379) (lf 117660227125306) (lf 483379) (lf 483379)) (node (lf 12544308436063486623812) (lf 1022425979681292348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 6789194537325686030362) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 15435874309) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 14630469716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 6125012663782550487052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443678942) (lf 8191201135623248773156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122056529363086) (lf 15435874332) (lf 122056529363086) (lf 122056529363086)) (node (lf 127008023044291) (lf 1022424876948422668) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890896033) (lf 693632412101591054) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457327) (lf 120958896029756) (lf 3457327) (lf 3457327)))) (node (node (node (lf 139271) (lf 3424615) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 9371981913024715604014) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929432590) (lf 1022435873407041568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 7674692292762348781588) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 1144014369970962486) (lf 2214731791) (lf 2214731791)) (node (lf 4094107685) (lf 113263388508236) (lf 4094107685) (lf 4094107685)) (node (lf 122610110881991) (lf 124809468690494) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 990882088712699936) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 138546786959388) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 123159664394326) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 8560009903114404757516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 828753595062485030) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 12482723884) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1022418280012775438) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 7305658328797149446158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 8560226107782356140102) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 12214501430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125265038) (lf 1044959919126413348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089199) (lf 999920073488187412) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 1144026464464650316) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 9298194953222417596492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 7231970441589584003104) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1144016568389681180) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 138553095848026) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 990895281510252556) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 828759092620623920) (lf 3162391) (lf 3162391))) (node (node (lf 125355399856260) (lf 139646433132588) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214723) (lf 1022418280415428628) (lf 5302214723) (lf 5302214723)) (node (lf 135805726957799) (lf 999877188910563342) (lf 135805726957799) (lf 135805726957799)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 9371765740242601426990) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 124804636590102) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 6125039689778361270292) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9371864826031473524794) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 1022420481854636088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 130857454665904) (lf 999920073622405142) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 83572884127876) (lf 14630838362) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115755) (lf 9371954909019137376334) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905995) (lf 6124985642184786214924) (lf 52232909905995) (lf 52232909905995)) (node (lf 1139548161054572732) (lf 747687702258040868) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805797007) (lf 1026938369496236060) (lf 10805797007) (lf 10805797007)) (node (lf 56630687948871) (lf 675616916563476492) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332287299617) (lf 6936642382528994508814) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 120958627594296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3277151) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 9298122879135705120814) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 1022431474957811738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 8191093040436098662420) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 139646903238684) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 9298140900131284402234) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 1022435875286089788) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8191147086930162090010) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 1144040758115811430) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 15033172052) (lf 8389107771) (lf 8389107771)) (node (lf 123709890977997) (lf 7674539165976971395084) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 999889283538468900) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 1144052852273938460) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714698912) (lf 6493974567954688507918) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 8191291220809935880252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3228009) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 7896044233139708969014) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 1022408385884373028) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941709) (lf 882786895388983316) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 7852040213) (lf 1144026463994544204) (lf 7852040213) (lf 7852040213)) (node (lf 119311441649815) (lf 1022435875822960708) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 747685503234785312) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1144009971319816220) (lf 10805780629) (lf 10805780629)) (node (lf 12685090977) (lf 9371972927815693402198) (lf 12685090977) (lf 12685090977)) (node (lf 52232909938767) (lf 8191093036038052151308) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195149) (lf 7231970444888118886438) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 981896874993221676) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1022425976594284558) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 6936768483318561112078) (lf 134705812644037) (lf 134705812644037)) (lf 3309887))) (node (node (node (lf 1646737) (lf 3506547) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 119858981978166) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 124805710331942) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 7969714098252183502870) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 13825515598) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 981897974504915022) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1044959922616074328) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 990895282852429856) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236565) (lf 1135019264605519900) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 9371972933313251541088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 120955674804236) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 846773491130138672) (lf 3293463) (lf 3293463))) (node (node (lf 56628003282983) (lf 1135024762163740716) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980291) (lf 1022424877485293588) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 1135030259721961516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 124809334915092) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 990874391325884436) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 125356540198966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 124809335062566) (lf 14027448525) (lf 14027448525)) (node (lf 16040927441) (lf 6936723451720333836310) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403094675) (lf 139646903238740) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 8265105228598277226574) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12691792317210438467608) (lf 6051171644292049518604) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 999887084515213344) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025421) (lf 1008919572671741980) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115941660810297348) (lf 9371981942711529554020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587351) (lf 990906276626694156) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 936845484885524528) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 9297996778346138517550) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 120956346195990) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 7674566191972782178324) (lf 909355) (lf 909355))) (node (node (lf 24740957888523) (lf 3309953) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702697) (lf 9298086856935755857978) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1022435875017654328) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 7674566195271317061658) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 15033491552) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124557991190806554) (lf 9298194954321929224270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 7969660049559096819724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523604031) (lf 8191147092427720228900) (lf 8523604031) (lf 8523604031))) (node (node (lf 10403111055) (lf 1144034160575987740) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821735768159698950) (lf 747674510601535500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212113) (lf 8191020979543525720078) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 7969930289725995352120) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 9371927869829187059758) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 1022418281220735008) (lf 44535523139599) (lf 44535523139599)) (node (lf 1663147) (lf 6936768486617095995412) (lf 1663147) (lf 1663147))) (node (node (lf 13892722831) (lf 1144009971924451374) (lf 13892722831) (lf 13892722831)) (node (lf 12550824099) (lf 9371972912422530613306) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1022439173821022268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 990895282449776666) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 95660598984732) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 17046683732) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295962) (lf 6493974566855176880140) (lf 138553499295962) (lf 138553499295962)) (node (lf 3416479) (lf 6789194543922755797030) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455625232) (lf 837769590141796396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 990879888481452046) (lf 811075) (lf 811075)) (node (lf 3522869) (lf 999907975236206654) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8486421108292781178934) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 124805576114212) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 1044916484390240276) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 1144016568860000314) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298122895628379537484) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1022435875957178438) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 990888685782564896) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1026920777309929500) (lf 14564139161) (lf 14564139161)) (node (lf 12617973920) (lf 139652339056726) (lf 12617973920) (lf 12617973920)) (node (lf 12913288357932668993614) (lf 792710504392294412) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244303) (lf 936839987327385638) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 981897974504865836) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 1044959917650018318) (lf 14564335817) (lf 14564335817)) (node (lf 8707908163813707907236) (lf 828740400922951694) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 127005875314855) (lf 16912449580) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1022405086409916438) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 6789095454835348815892) (lf 15638257893) (lf 15638257893))) (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (node (lf 97318524477583) (lf 138550679928886) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573265) (lf 1022424879364341808) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906709681) (lf 828744798969462806) (lf 15906709681) (lf 15906709681))) (node (node (lf 14161207443) (lf 14362386518) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 9371909873022863589454) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 639588117061419020) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056379) (lf 990906277968871456) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 119852807913500) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018385) (lf 999920072951316492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 999920075367235632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 8043708253324154880046) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 1022405086678351898) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 6493992585651732906004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 8926167068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450129) (lf 1144016568389894202) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 882808887701962812) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 738675005445144602) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 15301640199) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126003273486450842) (lf 981902372551442516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 5903633720499123699724) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204511772910) (lf 846766894060372004) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87971266216078) (lf 15301640220) (lf 87971266216078) (lf 87971266216078)) (node (lf 127008023060679) (lf 846753702403866636) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 990874390923231246) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506477) (lf 1044956072177893432) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 125356003328046) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 1022424878290599968) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 828743699457835028) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 1035927978913873974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 9372080998813587701818) (lf 4094058533) (lf 4094058533)) (node (lf 122610110882003) (lf 124808529051710) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 999883785980330010) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 123151745122332) (lf 3825475609) (lf 3825475609)) (node (lf 16912982202) (lf 9298140915524447191126) (lf 16912982202) (lf 16912982202)) (node (lf 1826911) (lf 7969714092754625363980) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8191147093527231856678) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 1144014369366392876) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 1022407284896333838) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 7305649321597894688782) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 7674737355146901635140) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 9298086854736732602422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8191291231262545068174) (lf 1022435873675477028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 990906277163565076) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1026932874152804428) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 125358016593996) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1022435876628267088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 990893083829141536) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404368996933625331722) (lf 1144014369366392860) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 125358956118106) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 990893082486964236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 92370051022980) (lf 117653516222508) (lf 92370051022980) (lf 92370051022980)) (node (lf 1663051) (lf 1022407285298987028) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 936826793187852302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8264961095818015064110) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531386380) (lf 1022418280549646358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638241449) (lf 7969687075554907602964) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 7896125300132025040954) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 124809335144496) (lf 14027432081) (lf 14027432081)) (node (lf 130857723297968) (lf 120956345892886) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5704458261) (lf 14630469637) (lf 5704458261) (lf 5704458261)) (node (lf 101717040758936) (lf 9298140911126400680014) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008925627905540248) (lf 5682263784414951669772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104127525053) (lf 999920074293493792) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478020865789331144716) (lf 139646433132572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026932878649892996) (lf 1022395190134030348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332689952801) (lf 6051198666989325418510) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 891813885987242040) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 9371873826633658515502) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 846761398985261082) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 7674584206371291693076) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 1089564) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 417827) (lf 9298122885732774887482) (lf 417827) (lf 417827)) (node (lf 12544308436063486623764) (lf 936852083230507068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023669) (lf 6936768489915630878746) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 15436128358) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1135026961187029076) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 6493947545257412608012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523849825) (lf 936838887815757860) (lf 8523849825) (lf 8523849825))) (node (node (lf 122056529330318) (lf 1135033558256893980) (lf 122056529330318) (lf 122056529330318)) (node (lf 127008023109831) (lf 1022425976460066828) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622460577) (lf 990876589946519566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 999902477678002236) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204807) (lf 3457383) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 138550143057966) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644899552838074382) (lf 124809335013408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 7969840197942238478356) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 918836587491065914) (lf 3288473615) (lf 3288473615)) (node (lf 4094107669) (lf 9371873843126332932172) (lf 4094107669) (lf 4094107669)) (node (lf 135804653084887) (lf 127558583386174) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 6494001599448057430048) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 139646432804892) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 9371954913417183887446) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 6936714439023520940044) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 990893084231794726) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1135009369000722476) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 846754801915494414) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 7969741115451901263886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 990910679236673616) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 8043744286519220420662) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092016033906830) (lf 1022418281623388198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 1044956069761974292) (lf 1958095) (lf 1958095))) (node (node (lf 14027071633) (lf 113258623828046) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 124809335472216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 7305757417884556427296) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111115) (lf 112155823800348) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 8191201122429109239820) (lf 17114603743) (lf 17114603743)) (node (lf 3211543) (lf 990893084902883376) (lf 3211543) (lf 3211543))) (node (node (lf 125355601207428) (lf 981902372551442476) (lf 125355601207428) (lf 125355601207428)) (node (lf 6107553867) (lf 846758100450377748) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777095) (lf 7305793436785970806798) (lf 131407277777095) (lf 131407277777095)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447494) (lf 7600896323561772761134) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121510062301387) (lf 1022424877619511318) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 6493974571253223391252) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 927843783457488954) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124806918291512) (lf 1728595) (lf 1728595)) (node (lf 129757943038128) (lf 6125039693076896153626) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 83572884127876) (lf 1144034161046044762) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 8486529207877977800782) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 6493920523659648335884) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1139548160517701820) (lf 6789194542823244169252) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14966595739) (lf 14362001436) (lf 14966595739) (lf 14966595739)) (node (lf 98530627489893313900199942) (lf 1022399588180606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288929) (lf 666610814337318926) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 999900278654746680) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 9371909855430677545006) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 124809334964250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 6936723450620822208532) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 112159112134700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 65427317923927) (lf 120958896332860) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007219) (lf 828746997992718362) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1144040758250029158) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 15301640276) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 7969687071156861091852) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195139) (lf 1044925280483262500) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 819750793317302316) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466157489772093574) (lf 120955675107340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013431976446263456) (lf 6936696425724523053070) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 8191327249606954909756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 8264979114614571089974) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 1022413883442593828) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484325) (lf 936830091722735636) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 12483338298) (lf 5435957261) (lf 5435957261)) (node (lf 11363716799950966112292) (lf 8043744298613848326220) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 135804250415255) (lf 124809335308356) (lf 135804250415255) (lf 135804250415255)) (node (lf 958565) (lf 990883188224344096) (lf 958565) (lf 958565))) (node (node (lf 12416393365) (lf 837769590141796380) (lf 12416393365) (lf 12416393365)) (node (lf 12685025441) (lf 126458199326806) (lf 12685025441) (lf 12685025441)) (node (lf 69825364451415) (lf 747674508118507532) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 990895283255083046) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 13690830892) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 1022431474152505358) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 792711603903922190) (lf 134705812644005) (lf 134705812644005)) (lf 3350935))) (node (node (node (lf 1384601) (lf 3539315) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 8412724203990356328502) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 1022424878693253158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 990879889018322966) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 119855693643860) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 13825114190) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106603593) (lf 124809469722718) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 8191201133424225517600) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236557) (lf 1144026463994478620) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 126458870415456) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 999876089398935564) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 990895283926171696) (lf 3326231) (lf 3326231))) (node (node (lf 56628540203047) (lf 1144031961552699436) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 1022425976996937748) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394310) (lf 6493929535256949604372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 15301640236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 999880487781253140) (lf 14698504387) (lf 14698504387)) (node (lf 13282128667113555558440) (lf 5903651739295679725588) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 9298185933928534933558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573321) (lf 1044959919260631078) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040927409) (lf 990883187553255446) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013707411) (lf 1008923970718318597) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 8412679181188222074958) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210304249880) (lf 6124958620587021942796) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072827) (lf 1044923081460006944) (lf 2072827) (lf 2072827))) (node (node (lf 18143888187405) (lf 13825064988) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 138553766936676) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587343) (lf 8191291194421656813580) (lf 17114587343) (lf 17114587343)) (node (lf 3178785) (lf 972874282441359408) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 9371783754641110941742) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 124809334931478) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 7969714097152671875092) (lf 811083) (lf 811083))) (node (node (lf 24740957921293) (lf 3342721) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 963872580610719802) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 124809335210040) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 1035953267547095140) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350227) (lf 990873291277369356) (lf 122610379350227) (lf 122610379350227)) (node (lf 69826975227999) (lf 6936804524210208047140) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14966546583) (lf 15033171996) (lf 14966546583) (lf 14966546583)) (node (lf 118210990497987) (lf 1022408384273760268) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212065) (lf 6051207674188580175886) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375405) (lf 990906279579484216) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 123156980039726) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 846764697520144416) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224444023323630321834) (lf 792714902438805524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 1008906381149601846) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1044938474623098940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 8191201130125690634266) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 100059182366748) (lf 2214797333) (lf 2214797333)) (node (lf 8389107741) (lf 8265123247394833252438) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232520908) (lf 6936696424625011425292) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3449251) (lf 6936768496512700645414) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164750401552) (lf 981884780365135916) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 1022398488803180558) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 8560009904213916385294) (lf 811043) (lf 811043)) (node (lf 3424567) (lf 972891874627551294) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 9298077847537477845046) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 1022424878559035428) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 990899680093700116) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 927853682350473292) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 9371909871923351961676) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 124809335324742) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 828750296527601696) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 1035927976698888220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12617908384) (lf 9372081014206750490710) (lf 12617908384) (lf 12617908384)) (node (lf 123710025195735) (lf 7674638245168773726220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 972868784883220518) (lf 3260687) (lf 3260687))) (node (node (lf 6778363941) (lf 13825065004) (lf 6778363941) (lf 6778363941)) (node (lf 15638077641) (lf 1022399588717477908) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 8191183109130111352846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 100617059360931) (lf 17046683692) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 1022407285433204758) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 6936669407425293664276) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 139650191573046) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 1022425978875985968) (lf 14027448465) (lf 14027448465)) (node (lf 15906513073) (lf 990893083158052886) (lf 15906513073) (lf 15906513073))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445192728) (lf 8265123242996786741326) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1008925627905540248) (lf 7674485122781442850828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 8191291205416773091360) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 125351037141020) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 1044956069225103372) (lf 6510338137) (lf 6510338137)) (node (lf 3293473) (lf 846777889176649784) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 8265069182209072152622) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 1022407285701640218) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 6936714443421567451156) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 119855693643804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 8043744288718243676218) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1022424880169648188) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 6494001596149522546714) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 1144039658604183652) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486385306) (lf 14362001492) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066907) (lf 990874390789013516) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204511772894) (lf 7969840206738331500580) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 999887088542466190) (lf 1135032458745249820) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 118211393151171) (lf 1022420478901846028) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961617) (lf 6125012664882062114830) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 882808885621538876) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 9371972905825460846638) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1022425977802244128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 990893083023835156) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 12214902838) (lf 1187857) (lf 1187857)) (node (lf 4094058517) (lf 8043708269816829296716) (lf 4094058517) (lf 4094058517)) (node (lf 119311441748167) (lf 124809065988158) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 999920073890840602) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 126450682658844) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 9371927891819419615318) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 990879888347234316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 8560081975002093977638) (lf 3211529) (lf 3211529))) (node (node (lf 1843361) (lf 927843783054671916) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 1022408384407977998) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 8191093037137563779086) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1026920777310175286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 124809335046180) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 990910675210141716) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 13691297868) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 9298185946023162839116) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 124809335406672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8560118000500578123808) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1026922976333217820) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 9371972930014716657754) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 8191183108030599725068) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277077) (lf 999920074696146982) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 119852807913516) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 1022408384810631188) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 972855590743687182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 100067235512366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124496039062568972) (lf 846759199962005526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1049465172316979368) (lf 990876590349172756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082866318) (lf 112162668904506) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101206729) (lf 1022439173015715888) (lf 15101206729) (lf 15101206729)) (node (lf 1071986469257216176) (lf 999881586957074454) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5704491029) (lf 14630821978) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 9371927887421373104206) (lf 1531963) (lf 1531963)) (node (lf 123159866572952) (lf 5903624713299868942348) (lf 123159866572952) (lf 123159866572952)) (node (lf 1139548161054703836) (lf 1044956070567280672) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020867438799912972) (lf 981902372551442460) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 666609717308719116) (lf 1630279) (lf 1630279)) (node (lf 6510338081) (lf 6124985643284297842702) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 936849882932035640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 11677630510) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 1022420479841370138) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 7969732111551181389844) (lf 1941675) (lf 1941675))) (node (node (lf 112159649513604) (lf 229383) (lf 112159649513604) (lf 112159649513604)) (node (lf 417811) (lf 9371909862027747311674) (lf 417811) (lf 417811)) (node (lf 12544308434414017740820) (lf 1022431477239513148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 792718200973688858) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 1144034160575987796) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 6936669403027247153164) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25770836064) (lf 972867685371592740) (lf 25770836064) (lf 25770836064))) (node (node (lf 122056126677134) (lf 16912449564) (lf 122056126677134) (lf 122056126677134)) (node (lf 7896134315035445444742) (lf 1022431474018287628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8302034753247350751392) (lf 6051252710184853962766) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244337) (lf 1044938474622795836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204805) (lf 3506535) (lf 204805) (lf 204805)) (node (lf 12550791339) (lf 139649654702126) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 1022439171941974048) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941733) (lf 990895282047123476) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 927843786745823290) (lf 5435957263) (lf 5435957263)) (node (lf 3825508373) (lf 963882476215369804) (lf 3825508373) (lf 3825508373)) (node (lf 122610110881943) (lf 1022425980218163268) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 6789149504627947126816) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 819750793317302300) (lf 12416393367) (lf 12416393367)) (node (lf 1432213954964701238) (lf 8486529212276024311894) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825498701911) (lf 738667308863750156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 8560118003799113007142) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1144016568389681196) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1022420479036063758) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 990883187016384526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 8191327260602071187536) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 846767996055027750) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 5903651740395191353366) (lf 1958063) (lf 1958063))) (node (node (lf 14027202705) (lf 981897977390645326) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 999917871176597592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 7674692299359418548256) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698373275) (lf 963882476215304220) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 9372081016405773746266) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 936825693676224524) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 8191183127821809025072) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 1008923970718318636) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 1022420479438716948) (lf 5302214667) (lf 5302214667)) (node (lf 131407277777063) (lf 8560181040999756775438) (lf 131407277777063) (lf 131407277777063)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 7896044228741662457902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1022425977131155478) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 26941189365777) (lf 8043708259921224646714) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839167571) (lf 1022424879901212728) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 6493974574551758274586) (lf 974965) (lf 974965))) (node (node (lf 10000416900) (lf 15033171973) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 125358150811726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 6936642381429482881036) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089087) (lf 6936768495413189017636) (lf 2089087) (lf 2089087))) (node (node (lf 10805764239) (lf 1144031961552699420) (lf 10805764239) (lf 10805764239)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510223393) (lf 7231790287708884205582) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 1044936275599540280) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 8265123225404600696878) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 1022407286104293408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 747678906165018644) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 1089580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 9371954898024021098554) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 124809335242812) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 990893083426488346) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 16912523388) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 15435874388) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 990876589812301836) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 990900780679086116) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164750401552) (lf 837765192095219756) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 124809334849548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013430876934635680) (lf 7231844330904412749838) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424565) (lf 999920076172542012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 837765199679471754) (lf 102266795671606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967751) (lf 1022418281489170468) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 972858889278570516) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950966112276) (lf 8412679180088710447180) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 122609976631495) (lf 1022439174357893188) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 8560036935707285307424) (lf 958549) (lf 958549))) (node (node (lf 14563877013) (lf 918834384642424860) (lf 14563877013) (lf 14563877013)) (node (lf 12416589985) (lf 9298194958719975735382) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451407) (lf 990883186882166796) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 8560136018197622521894) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1135019264605519916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1022435872199081998) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 7969786151448175050766) (lf 128108474179749) (lf 128108474179749)) (lf 3547567))) (node (node (node (lf 1646745) (lf 3252619) (lf 1646745) (lf 1646745)) (node (lf 34637770743847) (lf 123157516910646) (lf 34637770743847) (lf 34637770743847)) (node (lf 12396644407632502259728) (lf 1022425978204897318) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718415) (lf 6493992586751244533782) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 125353251864660) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 1135020364117213262) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48934106603545) (lf 127558584336488) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 936836688792502304) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 113255335444508) (lf 33537319477275) (lf 33537319477275)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 1044912086343729164) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 8191201142220318539824) (lf 3277083) (lf 3277083))) (node (node (lf 88858040197222780681601030) (lf 14630469676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 972858890016981012) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 6789077440436839301140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539277))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 1144039658134208556) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504331) (lf 1022439171136667668) (lf 14698504331) (lf 14698504331)) (node (lf 13282128667113555558440) (lf 6125012668180596998164) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 126456051843126) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 1022418282294476848) (lf 14027448521) (lf 14027448521)) (node (lf 16040730801) (lf 990888685111476246) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161191059) (lf 1026938371845161046) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 117661569302606) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 6493893502061884063756) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 990900780410650656) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477269) (lf 1144027563506122780) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161194702) (lf 990910674673270796) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211553) (lf 120958090723376) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3293529) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 112161863598126) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1022439171270885398) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 990879888884105236) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 112159112134684) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450159) (lf 12482936890) (lf 1450159) (lf 1450159)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 990879889286758426) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 1035953267681312868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399583387) (lf 139651802185806) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 8191020978444014092300) (lf 122610379350171) (lf 122610379350171)) (node (lf 115457101795695841518534718) (lf 828752495550857252) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966546575) (lf 1135030259721961500) (lf 14966546575) (lf 14966546575)) (node (lf 118211393167559) (lf 1022413881831981068) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179345) (lf 6124994650483552600078) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440941) (lf 990910677626060856) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 9371954891426951331886) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1022420480244023328) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 990888684977258516) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 1026920779524898870) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 138550948364346) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511405016791359471638) (lf 1044959920737026108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 972862187813453850) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 112155286667292) (lf 3825410069) (lf 3825410069)) (node (lf 68723570745373) (lf 8412697199984778100822) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 720652910354235404) (lf 138553297944780) (lf 138553297944780)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 12214255660) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 1022399588314824718) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 6936714440123032567822) (lf 1876195) (lf 1876195)) (node (lf 3227961) (lf 120960238354494) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 9371864823832450269238) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 1022425978070679588) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 990900779605344276) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 112159112200268) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 119860458373196) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 1022439174492110918) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 7674674284960909033504) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 12214255644) (lf 1269787) (lf 1269787)) (node (lf 12349472928) (lf 123159932829786) (lf 12349472928) (lf 12349472928)) (node (lf 123710025195727) (lf 990888684440387596) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 120957419634726) (lf 3293455) (lf 3293455))) (node (node (lf 88255274378863047984037892) (lf 1135020364117164076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 1022401787740766228) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 846754799432466446) (lf 1892455) (lf 1892455)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 1144052852273938476) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386436) (lf 1022408384944848918) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638257833) (lf 693635710636474388) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 792729753094504590) (lf 9372080996614564446262) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432137) (lf 1022431476434206768) (lf 14027432137) (lf 14027432137)) (node (lf 15638077617) (lf 846759197478977558) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161240211) (lf 1144031962157006934) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 8412697195586731589710) (lf 12416639145) (lf 12416639145)) (node (lf 123159866687640) (lf 7969633027961332547596) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347516) (lf 990910676015448096) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962132) (lf 126450682986524) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026930679425286276) (lf 139654889193596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018337) (lf 5534689832924518449166) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 990895284463042616) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 113261375242286) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 1022413882771505178) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 738671706910261268) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 125353251864604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 450611) (lf 8412679170193105797178) (lf 450611) (lf 450611)) (node (lf 48933972254741) (lf 891816086956720188) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 747682204699901978) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 1144039658738401380) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 1144031961552699476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 5903651734897633214476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204511707358) (lf 990895283120865316) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 122056529363094) (lf 1144039658134208540) (lf 122056529363094) (lf 122056529363094)) (node (lf 127007486173379) (lf 124803965501452) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709890961569) (lf 6493947546356924235790) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440943) (lf 936852081955291196) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 3959791659) (lf 126455514972206) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 1022431475360464928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 846758097967349780) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 1135007170716205110) (lf 1140973581) (lf 1140973581)) (node (lf 3422855189) (lf 8412643151291691417676) (lf 3422855189) (lf 3422855189)) (node (lf 119311441748119) (lf 15235514430) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 738678303980027936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 360476) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 8412724221582542372950) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 8191075021639542636556) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 6936804525309719674918) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 963872580610506796) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 1022413881966198798) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 6936723447322287325198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 8560226106682844512324) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1035927976699134006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297806) (lf 1022439172210409508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958119) (lf 8191327227616722354196) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 1135019265344110668) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 126457528238156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 846764695037116448) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 12482723868) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 846753699920838668) (lf 15101321431) (lf 15101321431)) (node (lf 3326229) (lf 6936804530807277813808) (lf 3326229) (lf 3326229))) (node (node (lf 1026913085091496068) (lf 688172) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 1022413882368851988) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 120955809021966) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9297978763947629002798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531337228) (lf 1022420479572934678) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893027) (lf 8191048004439824875540) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082833550) (lf 9298077849736501100602) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101206673) (lf 846777891659677752) (lf 15101206673) (lf 15101206673)) (node (lf 130857723101360) (lf 7969885235038023893014) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 83418980732527781374738436) (lf 14630469639) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 123159127523406) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 6936723459416915230756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797015) (lf 1008923970718318620) (lf 10805797015) (lf 10805797015)) (node (lf 47834058006599) (lf 1022398488668962828) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288977) (lf 6789068429939049660430) (lf 6510288977) (lf 6510288977)) (node (lf 3326245) (lf 972878680487870520) (lf 3326245) (lf 3326245)))) (node (node (node (lf 565253) (lf 3244383) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 1022424877887946778) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 990882087907393556) (lf 1958115) (lf 1958115))) (node (node (lf 112159850864772) (lf 1105948) (lf 112159850864772) (lf 112159850864772)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 972880880249536572) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 990888685379911706) (lf 2007267) (lf 2007267))) (node (node (lf 14429905047) (lf 1135033558995271782) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 1026943867054456916) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 693631312589963276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25770819680) (lf 120957285416996) (lf 25770819680) (lf 25770819680))) (node (node (lf 1318945) (lf 17046683676) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 972854491970469900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 6125039686479826386958) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260721) (lf 7969930291925018607676) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3178857) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 9372080992216517935150) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945547) (lf 1044959918857977888) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072813) (lf 8191201126827155750932) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 102263507550266) (lf 2214731789) (lf 2214731789)) (node (lf 4093943829) (lf 13690896460) (lf 4093943829) (lf 4093943829)) (node (lf 135804250415303) (lf 1022431477776384068) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024117) (lf 6936723457217891975200) (lf 1024117) (lf 1024117))) (node (node (lf 14563877015) (lf 11677319196) (lf 14563877015) (lf 14563877015)) (node (lf 12685090993) (lf 125358687682646) (lf 12685090993) (lf 12685090993)) (node (lf 69825498701903) (lf 990882087370522636) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 846767993571999782) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 963882476215304236) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 1022424877082640398) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 8191102044336818536462) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 999920078051590232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3473779) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 8486484158687564480566) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 1026933973664432206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 963883575726997582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1022439175700070488) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7969840204539308245024) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 13690830876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 125359358771296) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 972854491232059404) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 8560118009296671146032) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 14362001452) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 124804502372372) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288167) (lf 999920073085534222) (lf 135805324288167) (lf 135805324288167)) (lf 3440973)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 8264979110216524578862) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1022431474689376278) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007727) (lf 6936696429023057936404) (lf 1007727) (lf 1007727))) (node (node (lf 7453250302387237781643) (lf 3244417) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 8412643141396086767674) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107603027) (lf 1022425979412856888) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 6936696432321592819738) (lf 958563) (lf 958563))) (node (node (lf 10201768068) (lf 15033475168) (lf 10201768068) (lf 10201768068)) (node (lf 94905178124558541550600218) (lf 9371972923417646891086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844702937114) (lf 666609714825691148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8523800639) (lf 792723698531827748) (lf 8523800639) (lf 8523800639))) (node (node (lf 14966595735) (lf 1008926169741606940) (lf 14966595735) (lf 14966595735)) (node (lf 98531217821732469624815622) (lf 1022405085738827788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 7969660050658608447502) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260711) (lf 990899682509619256) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 119858445107246) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 1022408385615937568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 990883187419037716) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863934074886) (lf 139646903238700) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282388643) (lf 125356808634426) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 138003474776124) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 846761396502233114) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 16912539772) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860061) (lf 1135033558256894036) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 8191048000041778364428) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260675) (lf 990906278237306916) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455658008) (lf 11677319212) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1646665) (lf 999876089734742028) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 7674566188674247294990) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 891820483057057854) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3342697) (lf 598041) (lf 598041)) (node (lf 26941055131685) (lf 9297996782744185028662) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 846766896543399972) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 120956211675156) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 1135009369605242938) (lf 5436088337) (lf 5436088337)) (node (lf 11363716799950563344404) (lf 8486466156383682871372) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 122609976631447) (lf 1044959921273897028) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 792721499508572192) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 100061195714588) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 9371981935014948159574) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364418639) (lf 6789194529629104635916) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 882796790993633318) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1144026463994478636) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 124809334865934) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 990888684574605326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178821))) (node (node (node (lf 1646761) (lf 3449251) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9371954895824997842998) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 1022431475763118118) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 6936714444521079078934) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 126452763508820) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277846) (lf 1144027563506171982) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 103971162662587912732344344) (lf 5534662810227242549260) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 972865486348337184) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 963883575726948380) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 139653010145376) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 990900779068473356) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375389) (lf 882802288551772208) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198019) (lf 1022435872601735188) (lf 13893198019) (lf 13893198019)) (node (lf 9076843046387410583718) (lf 675621312126959636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p29061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a893c4a10ab614727d6cfad1f69201643788049f5b173c7d64d7d9cc635f40c28f049a8b34d46a2817f1d3d34d60bc81851a6944965fb8baf030a3122891c2c70d9d44863818251069a0c6a88fc2db108f211c43787bea23b09b488dc84510fe1e9a88cc63d0d2d445e3d887d29cb3396416a8f90a037406c358511584423212889c67309121a42888c66f0bf9443e338872aa21b19d4153869290a3214443f8802a21721bc42351098ae216ea883c6630bd51d3e43e874f00c5202623e880900c54416422887f1115440e0aa8080a203134426c81b2a1d705342cd83cb038643ac28150ff90421dc64408770a1fb214c4184873911221cc35850fb837a43a687487748ed7220c3b54823904621f487cc789038543de19c89d496a71e240e248c5918a1ccc4684b4581f6049258ccb190a9a153c2a88b0a96332d1458c855916a52d162ad855d16052c36586855f16892c565a6855316292c062aa855716011f1e14f830d0f8e1ed287ac49701011f1643f87c4a1e71b6c43ac87f10ea1ac2878c87d104543be3c2875f91021d7a876c1bd21d7208c874c87d0f11434e87490d3169543a62ad855f16252a3e1a68a8e903f1bac261881f0bd51d664418758a1cf0bac3e450e582c203c40404a17869e0d4450b50e381e60202404c8090e9d438623f8823101321f440450df86ae1a4a86ec04905311e4e43e8792a1b724b44978080a1b303a404050d782c6020286ac2a706cd434e2ae8b08a1a30aac1548080a19f19d414a50cd863e1f5c29150cb858a0b0c83a50278e0e409a3ebc7d70fba20d2864c7070de219dc39550a7a14e1caa40ec87f1039431e07a8080a04b1c0c0b49024a18b1f743eb485390de214a861c5731fd14306369870ea17f0a9c14a50bd854e073485dc34b06c94166381834f20b142e68078884a16f12842a6851a8fff224c3ff505f8b82417a85ac3990bd5401e32980a9200d42ce054837f082941c63859070a163120c23650af87c20202856c78b0ea31d440314fe58e16190c12c825b1fc91f1e43e87c690c7218c44488008f9720ec3e550ab8bf218523a4c7490f4942a632c8690a14f1b0419450a58cea1a5a851c34920f1219e433862aa0f31c2c38d87190c6a41e283bc53b0e321ae429748878e161b3416182c520ee14da3a1c743110d428615e9066865b1c2c12a832ca13f0954322509d819211ba415c893105520fe32b86730d211d1e3a3883e8e5f19c4397509b8cae191284cc70b06521aec84bc6570e2d425638582bd0651143e38582bd0655142e285807d0a1d424e3858730a1230d242a143318e160cc2847c70b02ea41b2279c6fb026e0c12276c4f30d7e13b2846c6730c89422e20183ff005d17be2e085eea113172433c83b30dee1802394c6f30e51421e2e485cd042d073e0e7831106c521863a488610c5542162b785baa1071c3c840c62b110a224c430507f8e160cb283ec2a706c941ee385871720f31aec19448338e8e20ca416c889105941de202802ea0eb0ff41fc802ea01340244165073a0c2225a838c2bd066141be2e585cd005d41b625185790a6d1fe643787f89ff314fc7fc506b8b8e1b7c32d85e0a0d3032412a8294a0cf1bec09b82fea0cb0bfc36684f4a0c702941374639857a18e23d7c7af20c321fc42846398c7a18e41a483289fd73fac315505f873217ba40fc85310de207a82ec62b106221bc433505b8c7a18e41945005a00a1c9a82cc2b70635415e25186fb0af204dc27a50558a36104c41588930fe9414e415889311091ec643787b08f930c3403187c90ea321b43a8505186de0eda0f6c03d046a07b2827c0d70375041e08381050d9d047e01d811e9fc31be47f0504d8996134c367504b8076056c04050498bf20f6c81b504783a607aa0f6c1d303d94116027837507ee0ed2821c1d904b941061ea83d7086940fe0b183e7207540f633c83f70c8940de0269036a077013411c80808233040c0ad8118a0730fec3225037843200b41dc5035809e0f6c04050338b921c1c37886cea063040c08c40b1807202c23c8c8830f2140b6026902ca05f08d402681d3043140b610c8017010140ae026823704351fa644087e8a0531d24442870e8d431bf43e687d50e921d1c44288330a3a147c35086190e1d409e33f872aa04b0c8435785208e8b07941a08744a0471c1432d86df0e2d40861f28080a03f1b5437f86e7093a407680e870f110a1d243e688710636189c358501d8c2e186c358831b203721d443f87d08fef040408e474586fe1b6405485bf0baa21143a287a70fee3fc43148414a03301d428650178ff618ac3a38868a02b127427c84c2a0271a04239501182de05cc017500f91261f32806c20705460a5a805c1c7025a06ca804c7431129401e23b83ed08253f8e7f185369fe3194c7f850059fe60c7a7f6c5bf0db619347f65003822a12ca800c70b06921c5c31a83288bbf171c2ef4fff8eea21f43b14ffd8df61b3a7fdc70907f614d27fcc65f0e353fde1a081e5022a38b27fac709094615d420085369fe722543e7c8890f9d3fc605482709fdf0ac418d4fed83ca1752403c75f1102201a7f5c88910c53fa6383872e9fcf1c0424f851a9123224c4484fe58a6a3f8e25484ab005d3f862e4867b042618027efc37507793f7637a87309fb7154c1f6839908993f66128824f137d) (q (ReplayFast.packedGroup 6 0x21fa8d3c6b30d76416c39551a585620c828d1c24f0641468604880b0a16b0fec85a519f876611a28cec3730715466e37886778cee1cc28ccc6dd10e9465e01282c6a32b20cc28e5193822a0d1425a870f102e223a8c8c36f0769463e32584f90db212741bf84b1081e1fe440a516d8a7e45b28c6c3e70bf5462e11d8214a3130d1438751878cb61b7c38a5185906621aa8b7c65b22dd41561bf9054a1070fb48415183852a0a5c12982188987130c40e882ea303056c08d517f84aa0ca28bed0530a3d45ee3a687b9053d174632585d0a0ab415470c5179890214fc2dc5177912a20b470c5053a0a61c3a8bac6510e1d45ce39d8760a2e3049c3b88740a2df1b7c2ef516d8cbe1c528b5c6330e290a9615282a30101216e1f7885aa2d319fc7f451678a821c528b2c65f0a7a1c5243ec47710f9458e3799026a2a30d2481151498cbe1c5a893c67d0e51441e32f871aa19b128485bc3ef0a3542d629c852ea1071bf4128833f21051f2611787c8a14f08f40f9507787e6146a82ac4b1208f204c41742a18e9a1ee415050258aca4076251852e8ba30dfc2e84fe784a20c8a7f1c24d108911ae31d846a9fb70dbc1dc4e1987de3f9a69ac70321992d163809054914b1bf480e481f8b82207a451c3ef2049224e3848fe2911300f482348838dd642d2440c70920ed21fe38390a690fb19947ed44578836115a43dc5c122a121e637f914890ef061c69a486f8e063862436c0431689219e2e0910690cb1bfc893485b8e0242da18fc703063d17462df85d08bd717042f541e7806a079a1c0c03707010e0e01b8382815f00c405740ab806202aa056c0310159049e0218126824b010c0924129808604a2091c043024502ee02080ba817b010405e40bf808202fa0ffc04503fd0806022820083fb01140fe4205808a0812101c0450405045e0198116873b011c1ce439f808e0e7a1cdc04707350e8e02383a28743011c1d045ed8b8217b2408c889102121664498864909b224c426473f90da1cfa3f1c86d0fc51e7e436879e8ebb21b43ae484190da216a3dbc86d0f6d1d964368764901721b440547ef90da1fba39ec87d0e791fb643e88588f3b21f43ce477590fa1dd23eec87d0fd91f0e3ee87c28f5b1f743d647838fba1e0a40bc841102d1fee42087fa8f0321043c0484590de219a3dec87f0f79204e43f88128fcf21fc42247db8fb61f9a42fc7db10bd20a63ed8828901b1f6c406485d8fb622923f9c7db0fe520ee41d885c8fb320ec3ec47b990761ee23d0c83b0f411e5641d879490e320ec451473b91061cea3f0c8830fc11ce644087388f3322043cc46b190f61ac2435c8790d6121a643b86b090cb21c4358462b90d618aa3aac8690c551d4e432862a80c71d54031474d8ea6018a3a5c74d00c51d063a5806280231d04008473f8e7e004239ec73d00211cee39d8010a00b0d4433586ff02d209448025161913a1c9a18dc70306350c8e3818322863b1c0c18e43218e060c82393c6ff0e4d147e380851e8a471c04291451b8e02146a28ec7010a39148638085208ba716fc2e945d58b7e17523a2c6530e890dd60278374a29f013c8a751418b964502887c707221d44462e49110a27b120c89e51378cb244da896c65922591cbe383872ea12f1c1484b47298e0e1ca28afc0ed016141460279050a0d31a048344ff98e0a3fe2836c70920d9046601d8118a09308ec8245031807640c28aec08f016108560268214842f013410b4219809a086210ec04d04390ee602783b8877b013c1de43b7809e0eda1dac04f07690eee02783ba9fbf013c7ef472d8e0e1cb2395c7070e551cc638387309fbb1c1c7ee421b809a086a299c7090a6514c638485308a6f1c2429b452f8e1214ba29ac7090a691c663828718816b00e405a41dd8b9a07721bcc5cb06f1047601d811c8197012406546018b9218023fbc03b0fed04e60258138816700e405940b7807202da08dc03b023517862e385e08bff17242ff45fd8b9217f22fdc5c90bf507ae01e81ea83e700f40f941ef807a07ba0f8c03d03e10e3601f838c871700fc1c54391807e0e421c7c03f071d0e4e01f839286531c2c194432b8e160caa197c70b065d178e2e385e28bcb171c2f2471b8e0a1c6a38bc7050e2d1c56382871496eb1bf45ba5087809a421a431c8630c551ce639c80109ceb026432243778772172c1bb86ce9a5734ac6fc817f1ce9456e367811122a54566320825b04b21b3c8abc4a5094e00ba8aad1551dea165c77b51558b3a166c7db51538c8218fc04f906e88af115c2d18498a2a3198c2f6514f88aa0dd61ba83b6852701240268292a29b19340f2826ca2970af42794b758e021bfc5ba51498cce1b94393514787da11dc22751458aae154458951439af2397c0c28f00a2830f641ef8378a27f05e40c28d3ca27b19cc1fb846ea27739c40c28d8aa273012c0268304a26f19cc2418696a26319cc24686968f9b1bf43e650298b8240a2860c6fd218140a633386ed22611f3681487cca26b0d2c1b05133839a0d9a898c1fb0bd91d263a487cc9e4b3c6413c8dc89e2f1b4c324870f8dfa1c3a73fcf251cfe0bac78b512f8f7e1ea643787a8a25b00e401f8491087d3fbe1f98fe69d3b05fc6154e9b8ce61a4a70dce9d1c3605fc6a14e1984a23fba6a0ce9b1a8205fc70c512b8ce6122434b51298cde) (ReplayFast.packedGroup 6 0x2f6a98bcbe90292314298ac7e907394c4e09e80fb02454c1e35e86cb033a0c1288ad307222a31c25ffc14d028a2ffa988c5c70b9a484a987c15d0a294c3607080d317b54c2e0d08298a6134c245fa82d117d54c2616982d518c14c1e116822718b14c1601b803518c94c0e981818702fa2f9a981cbf502f230d2980c0d701be2ed297ed2fd175a06145fa52fd830e4bf297fc08d01954bf60c48b96a5930f6496452fba5f6314462a858b189d4bee97d8ceb0b1e33ba97dc5990b2633da97cc16317f70f6428a4be597f612fc5f252f7908a1f4c19052f5895e301a979cbf7095e3322978c159023d4bbe081811ca5db033c3a852eba062019c95d52e98ebe02ea973c5c70b9a4842972d00f0f7530c601180b2985b30c461682d517cd4b8e2e78c4aa5c304fc09247e38fc61dda96fc0470086307296ec15525b71af436485c90b9613c4277845b076d4b2e061846ea58f4b1c96552d9848207ba96bd04709654b569678c4aa5a72fa42cd8bfea5a31534250851ca59f167466b52cd8b8e172c1c752cb989e165c62852c98b92172c26883b8a58f166c2ce8ceaa57700ec95d52c58d7a1b2c17f4c0998e2302416a8ca6a587056c08f52c198ba173c64e4c3b98a62ef40c2817b18064a7461d52bf8e9e43e295ec0ef09312c360b9816f20dd1c7638e8b191619339e6218c3d05aa2fa2613cce719ee12fc61352bb8206023c83752b98d6e1c5295bc835218a0c7295ac3f30a3d3f7633e85851fb942ae1ed90aaa56718b431a8294a563055c26c8138a55f055c26c92ad87b21442855c23b215524ae2e7892aa5570dbc1c744e9880211ba270c4e109d21b3a954c23904313d1613f8f44a54f0af437c82fea54b07bc0f682410bf94a8e161825906514a86300918b0bf54a7e2f282410bbd4a760ae90309efb35cc79882631ef946ae07991aa870b1964247838508714a6e34686870c894a66025804903694a5e0ba9295910e4a42949c3fb0a7214ca948c175251e0cc2443c6cd110d4a3e321825904b6224a946c3fb0a5d4a2e379910ea37346e4866469ba1a21a6634d862d0d31220e32c84910d2114b62e088828a4b1b34292852d1fca0cc2849c67d0b0a424a426c84d1109221e29b8407110d4a261d986f709d50c06108830096a71d3c5a95287a11e05d43218330a50b023c83f528382ea0caa940c349212940f62e4903ca4ff0fec836527d880211a285ac565216949ee32b871aa4f3182c3378690a4ef19c486141c9839214242dd52758ce21ca2939c8610f4949c64228868a4df442c418526d8ff62122935c24103e549a61f08392a4cf093c18d4943849e250a932c6f90d9d498e0e98214a4c30dec21e525f8d820cba92ec39506f1496e0ae850ca45f48bc1c5412b8052008c0959204a4b30e6c3b4c7f30ed1495e012802d08be0f5c06583b704a6083c92ac67b0521494e316863b087110fe21f8633086d108621984210c8949461618259065d493e0ac811aa49b055411c82f70625175e01880db0e8110962eb84250719492e31a86430875492634486830c89491e0c28116a48b03f40bc8116a487195430a52418b5a1a5a238c7f30ef511ae2358470a47f048c00781fca47b18b431d843aa47727bc27c89f6a4731f6c3b7523782c2144a216c6f50e59107637c867b042617f2181c41d085a191217dc3030d820bea91ac14901f612fc093523388be032a918c85310d148be28684810769043608686cea45b03ec08b522b83ae07ba914c5ad0a19489e2ed81eea44b17741c7522388460e2a41cc0fd02fe045a3b2c7651071488622d84e50769487e04780b2a43b0bac0e88200a4371d643b0521983d617822ecc5d9071d485e0b381aea42b10042bd8536a42708f40f75211847e07ba857c13f241603fc3b1877502493eee01f90ae90130f3c2cc80df10113ede32891929def3eec7db85931ded483e80d886ea41b1c0437f8b72a417022405e42038446080a904cce3190217a467c46098e9a20ec30452078dba2d0a902d15709dd464e36b9192a4071b34277428384a20a0a7edc3d51fb5480660482d718e13ff638582bd1ff947fe0ae811e856702a40ca41e18566078416f51fd858a0cba8fdc25520e147e627c8115093a12ca8fbc0eb016d47d633c82110c0147ce07180b6a3e319ac39351ef822a0b728f6c743103547ae24e82af236547a61a4850ea3771b548dd51e784aa409c3608330a3cb0d1c8bac6d522e9477615e91db23b91db6195907f0d8218f439545d58c9617523aec75d0ed910561f78414a3c7045425a45018ea214028f0c82b0efd14064128500a2b3456419451df84260c128eec6f50e55476e31e8330a3b3165c20751d783be0dec2f251d5815204540c951d38cf21bdc1d985faa3a3079436d85d2a34f1aa4393487f8692469c43f8716a39f1bd481351cd857e085a8e5c1e505b5472628b8542a38f127c28e45d586fe1752229c3f30cda114a8e2d08b0c89470e8ac832ea0b71cb47f486c120b5470637b86cea37f0fdc8cfc679233d46d6312851a90371b5c32891b49023204440d51bd811a00ba8c4c6d7231146ee327870ea373193c82951b78dee17f28dac3430e1d46ce2e086ed10e93f8e3368fe2a363096c83f51af90b22212856d0ad037546b603f807b0a2946ae07584388d631f0c35851a98472086a43fc62d0c6a))) (q (q (ReplayFast.packedGroup 6 0x9baa1cc0ed016550de7228eb502fe358aa1ace551ae2061477c54338ca62112a18c18b1df150be1f98522a85b1204237528fa51e221c1974eb7866218f432187310d7e14da218ce471d6e05fc6b3441f883e10c4322542b893e50a61f78520a84f4d0c059542590b2210aa11c3f72139508607680b6a83f18b431d8434a83b4d0c8af4ebd9c9a3af40bf8d6a8763013c1d8802ea8370af4833914b283308e410b518d8a224ab48c654178c7614da92ac0ef22b9477e10992549f4f1be48ef4f9f9f4e39342578f9ea82b26dc3a28af4a827012c02481b2a8232dcc593855916c5503e288815702c60bea90cd40700fe0f8490c540d82ea15a494a540b8ae2502606481b0a80f179494f81eaa80b1b9c59654038cb219cc1fb913d08d2449c9558438a13b1a0484e540184aa0cc29ffc3f70cb244f4893843a8c570fbc3158845218a20c445153fd811e02d29fdc0c308d54fe64c88ad7015227ba9fbc6e914e14fd614d8698a7e70fec29953f18952101429753ef8ce6159c23753ed8cae443c3598716a5ef1c0c97b53eb8c9616fc0f2824d068221843d28ff0a7d33f8420e83db076942d625190b4a2fb0fbc8be48818e3618cc44053e78dfe19ac1288351108a1f4c41883230d5e14829f1c33527c5354e05483411aa54a1605a8091250943d624a90f4a7cb07341b2526785620cd493353e38562093c18d87d30fa21ea43de86db03ca453416d829b27c30c1c1b04007828a001a8e1c70b23854566385915886fb05141be522f87ae48ba404c14d10110dde0278376968b0fbc5a253d78cba4f5a9d8c3d3276143ee07f90faa4cb421c93247e3878a1f8a095c06f0255415636c9054a7b70adc9ed53c1878a4f02871c04b21c54cee06a933aa65f0364997533f81aa4cfa99bc3cd266d17d611d85f4a663050c998531f81ce4c7a92bc0e524ad490e1f39242839315bc0e446778de219da9dcc3db27714ece12093b2884b0f94212445d87b61172913c241244d4d062d39340a6ef091c9bc438d87c20e329a3c23b26ed4cce2d99346a5d31004999438587f20e12296c6650a5949e632a9278a4430f5c91045d987c217628fac6f923e921ee372887a90db04f443648678dca219a3d9c0d3053e4ba43d95127811a449a931c23524c54f7e0ac90308513039c14452ab87aa4aaa97fc0e325fd46461ea9190a29f0f5c8a7505187aa41429eec68101920a629edc24f069e0c6a9ecc55d0a3d4f5e30592790846177a9eac7d706414f4e8048726a7a310ac34b53cf8df2180233bc5830ced4f361f38514a1af090c86b53cb847a07aa9e4c38b27120e3a9e3c3cf01c21d029e2c0ef016d4f0e1f18510a78312e4222839a8bff1bdc2ff53bf80fe01f410a802902714ef611385cf277707440f34e7581ce032c1448e74a77317e41db53b7889202fa9dac63308dd4ece2ee81eea76308cc0a7874ea75f03b48ae4807900e11ea9d6c63d0c8611ca9d5c0ef0856487a3dbc7b70f154ea62139362a043091481053a7813a026c32245f388164d8a22ec5f308ba0eda9a8c0ef26a14e961b79222a74703a424c53a18ce60fdc32c8644a1c7054c871440f87da103a8d7d189055e46ba9cfc5cb0b921b2435e84eb273b0f5c1db429781a243e2147c2970c7a0a3a21bc43708761974955539b857a45fa9ccc2a7219d4e5e19b831ca72b03ac8ae45258d9a149494853938cde17ea9c8c535033614ba80ec57920394e3e1e4836d088a4d3a916c13d24594e363a8938b904a140a1b8c46b1fb64d8c822867908dd043e1c5936306e211a2086c10f02194e2632e85e0a6b711149ad5387806e0f243a8538587b2020299dc08926754e0e1eb845f07694e063f98062a6ff1e2c0de535f810e4d7a923c5af0ed7058428a437d810a061402d87590ed602b41be9246824f049c91ac471073d1f8e257836d246a1f8c1c1446382c2118a9bec5270a8549960148215042e0b0493245f58bea19d410b537b804602c29bcc16306254dde2fc8218a6eb43a40e1537382fe4d729b8c3e1071d4dbe1ed83b8a6db03ac9b5c42f01654da60b183e70a214d9e07580b2a6cb03ac058536386de0f541c55361884e12629afc0db081a02b29aec08701594d6e1e1839aa1f704fc87d8124a6b3091c0405357828208cc091830d0f971f2c3bc5355810a4d4e06780bca6a3109c059534f89820e6a9a6c2412069007600a801d01014d2e009801b01014d2603a80790a294d1e1f180f309314d161238614a48b051492253438122024c322534187c6055c26a850c800f00cc0e287870f121dac3a78007022d0e362ee838ca67f112405e522587c2489299ec27f0175222611a8888a677111c05e533980ee01fc059802707154cde1b685e90739449e07180b088c700e4075808088b3116423186448aff15fc89353358caa444a999c57b0a5d4cc625f8124a65f098c0574273805a0ebc10b426b84d6186c139532d8f420802995c13f01fe43ec0915329804e032a993c15d02354c9623383b4a03301e480c52bf81ba4afa991c65908790a2604b828901954c861ea84672321408607a9020a63f0a2c10b80250195488e1ee92229a27022405d487790ee344c0be8d1ca1cf025483750af81a242ba669ccd3175e326c63c8c19046600c406b814b21cd4c76668858f19994c6e9848c5d19320b5c5f8531981a2) (ReplayFast.packedGroup 6 0x32aac4c6f70cde474c34986910bf60aac1d58498ab0f0f8c24c494384a2250aac2c16725c9560e248843b087e48f41fc9371110556062b4957f87f6197c29e9524aafb124434b557b905e20d443a90c50c4e0c82abcc48308d155de0ab94b0aaeb076410e467f8cfe430a34ac5c90cde507434a55738a9a05a48e354978cb6525a207c37f081d3fc630585e28e931d247f8557180ea1262ab7c0c92025405e1f69016881f11dc207556da18a0c82431c3ed10c549d60e48698a2430adc890456d8ada49d2ab5c2510635553e37b954ea98b1524a6255698cd250caa52c66f2949471633991c4a72f05a49cb556783a64ecaa39c64f28e55596381866b04a22112ab1c5812511475e8eb8ff0aac3059c90a555f891215c42dc5177a2ee1c9a804c5330aba40228cfc04b025e43d21b4c4890b760da489586990c66467c921c247248555762a385b8aa7b0a6ca9e48818a762202a05c1cd2815556e1539132aab30e5443355438922550aaabc657225555560b49428aaa707342b49538aaa30944a24554f876613d2854c673215145ae32b910c8a6719a42ae87268a6314c429986b922d55536334855f0e4d552e18a834aaa8319acaa055398a7254e2aa4d3c302c616daaa3c6330c761a4aaa2c07700ea0c4aaa1c65921494f0e2db93c30b7155063348a30aa7f124434c553d8caa44aa918c5c1246240a20e4c56f039216ec28390d0aa77183437b866f075617eaa9cc4910b7154de15393e4a11f05d4847864320fd543e03a950eaa6b054409c446d87ee11b2a99c2510f9947062e491c0aa4b549438a55318cde1bdc30585fa85bb045419b82dca97f1bdca5f552f825e0c4a3e6c7cd0635538633794e0aa5b090c825552b822a0d0472754dfa9be52e2a94c04b009206aaa93c51509e142061f69080a383128c8e055258d7214baa91c6032219548615591a0aa1f04bc0e394b0a75b1574a8750bf8b02032485f51b580ee03048c141c19116221443a882b236906fe0df8057038142a624190a8a17f1a041d993ad217d547e09793ccaa3b15f4397551b867e51baa8cc28f0476460aa70c65529c1545e1f28498aa2b4bbc08e82c50655544e381824f286554461fd853d203950ce1f69432aa1f19a43938895105a52e2a86c23b0435221e0ba8579110e4a1aa85c57d252d542633e85851fd1541e8ab83b109e24f342fd54538dbe1794a299406aa0b19343aa5503854e44daa80d3a702ed500e2419402a9ff446c8a65367811e4d9aa7ec29b060e0d9aa7dc1f11fed53e60f291d1108e0b7aa7bd15709e111b6339848308da4aac21a52e58562093c0f2832125ca0b7a9fac0a906fe193488587f90f52174420b943b0c0611d49fa54f583ca0d0471654f388ea429615390a4a9e34bc41b354ef8af6224aa76c875105e146aa75c4b3208e146aa74c0c90d0242743218294a4e31bfc2e0866324e1539e8078842a9cb44f42a454e38c161b82a70c60b0d25537e418947187e651c2a04c57b2811537606481b2a9b719542ef54d98d9a51542028536a9af04840d54387870e0de2a2dc5c128b5535633185eea9a70cac9778e54a9a34e6c9518216a99f13bc97c84f4a99b0ac41288320a63f08dc98f5219a432525c04054cb8df6128c09b857909dd515615f9454a9934f14a108696a98b1004a6254c78cae1c52a62c57b0a6542062e086652101530e3e7947b1fd553061d986f70cf24a82a5fc3b3254152f630591d2a4d303241474393a4d20e4c1ee8690a20f14f488354bb82ea5002a5cc55d1fdd52de23a909ca96b20b48da54b3819244f2888c6f9222111b6241846d287940268049076a96306cc0d78095019552be1f98fe2a13f19d484f54ad87be1452a54c6b909e9129627784ed094a0eda69ac83329511ca60b48d348aef15dc39454ab8dea443a75bc57d02ea3adaa54c54b238d529e1938644a7ff120c9ff54a58c161a52a1ec659090650f2a51c48329430fdc21c544da74e5132697c18b1a5d527e1d892a0a4c30284930549d87be0e4a80bd017081d526e36f865b0bc952662c2919aa92f00fc01e85e4a92b153c7f75055893e4152a49cd771dfe061472e54918b821994a47c3f3108904d609a84a70221523637c82fca917182c20e54898d7a0af48388171227205b4837446da24e11b2a43d343016952167b982631e51520e0548d78a90335c41318f2ea8ff18fc367546f856e1b54a37538d87a64e32a3ec1690a41508e2b89422a8f7189c356831aa8df1274a3744bb897621d2a3cc5cf070151de0bf8d4ca5e705d4838447b87a211ea666d2f3199951d61e5938ca8471204a11547387da2112841c64f0cda420aa38c66d108951be37788a48f3f1e7c3c5546d82d25102300c04d009e18020fec1fd0f3e1ddaa35c3ef082551a687781bca88b1704a224107820e0472891c02b005a448aa33c4012139519606080f6a8c7205c43554618b821994422545f82d250aca2ec7d7063d516e3328860a8b315bc09b81aea8af00b41c39406a8ab0b04017545391120afc27946298c520c82a28c68108021912a27c08f02ed50ae0b4942aa89b04340bb51e1a3c2064a3ecc7d90ef1512e7c792c31ca951269ea942aa88f189443a54458dd621d2a21c3df0715510624f83f30a4150b61fb942ca87f0dcc1f0838aa87b0fdc21d50398cb240e2a1dc0a90ca6)) (q (ReplayFast.packedGroup 6 0x14cc8c48b17111a222c339851916f6156ca5f8b5085870b0c12c83308a3317048d9851910891a9e35d909685d357b412fc25f16fe145c0b38a010e1621fc5be8651134a1a9c19286b510362234442882b05d21acc35f873c85d321fc5be8a010ca21c0417490930a420fcc58b473d8e021b3c81986e30de61bd45bd8b5114fa170425091ae8d4f21fc5be8a01134a0d1c04885431f61097e353825f13491a9e353855d162e152c28b854327fe26940488a0115d24ff4a4146a78d4e269235ac091140217342e381f116ee079463146a782ce1a9c12f8b7c8d4f024450084c9110a206a264c82b1122147c28e86210d4e1c9a12fc09114020d2459c92ef2a550786332905e820f479459c409183c22df436b8091055a1b0415e8a7d020e2dfc8498b172b96248c48f950b16ce28045be86510dfa2234445888505d246cc4158b7b0cee566c5a8410781220af453e81e106a629142648255057a29f437486cb0d821aec5be8a010ca21bf43858923123e097c4438b51167212744d28107022a19d481c91af0a92300212fc66904aa2df4500834316ce0fcc2ae82a70cea0a5414880c11112097c19281a722ba3df212fc2a714022df432886fd1246247cace8ae90a8a47cc4d2881b015222345dd8d671aae097c42244c9962e11b6153906886d70fcc9ec42e989422d4435591630afe2914a578b16812326940f08b7d0dae28041a186510dfa2ce408a91e511161ef40488a7d055e47bc17482e706d62d9c2a1849f235e30043fb8c2286d7248c48f950b29762dfc1a98a4481232df45008343134a2ce408a836b23ca222c40e86511246247c236950b02ea4bcca5d9291110e14945bf86350c7a190c12d82591fca152c2bd8b510dce152424e919301220dec21c8493091e032c26481ab038e0d6c1ac80810d2608ec17d44c9824204c4264925d005d11b65be8a01134a2ce48f288851056222c40981150dae19445b38543093e464c259837b0d6a566c2368b1715d23f7470c855b16fd1ad65a8906706ae0d649618e471c4e0374875446d96ce247ca338b7d1402269459c91e5110a20ac385959b162e4e8423686b50cb20964a03436ba506150ca6941e19402248c48f834910fe4a8c5bf91fd148a0d4c53e86390a1e0af4941817102ce05b44d28b67005e0dac1a08b392a2a045415a8b5103c2219405191e0856b0af409b86fb283656d4a8341e197e62d9c59c849f0dba059c5bf86ff124224745a8850b0dce156c4328e531cae20bc27e819b034e1ef443a8e1f1b32078415a873d052d47f61a492a31402248c48f825522fe0cb435d82c502e205d44d2802f068247f45749285015215046b851fd934a2804a2b8b3923fa53ec5bb55f38dba045416f51fd823a4bbc8fe55f18c9e4622af7c08f005d57b60ba8b668bdb19d415392b30d260a3c30181f5042617b45bd55eba2d210b4522834d14f957a60d7809503652c5658c8b14a17342e4190557987ee55e2a0bd4170e61218e2df864b10c6451aaf3c3db076d57562df95d4aa43075412e53d18cb212441fd85390869024631e86590122457c9e846b58d6e1ad49d094892a4244daaf2c6910d2603d424c55e38c8610d29a1d343016157862b786b90d66142409784eeabbf154c4c355dd8c6618ec34855db8cf20eccaa781a308e5576613880d904d9575e1fd901120d911b632c854308d957563268fe2aba719bc4414a1b8cd219ac50d53ef88024fbaa8fc5812a3d4fd60b391c6831f063c257859e9eb747949fa888c9bd33dec6f482791eb514d629b85a50a69574619e870eab9f28541a78a20ab9b03b490f53f5868e4fd2ae5cb39134a4794500501786fe405a829d0531fdd572630a8698ab8f127c1bf84b49f5b3eb479555c58d721acc2b784f4ab87122490851a78dfe19a41f688450fa622648d3831aa5d31524974501b8dfe0adc80d9058ab8313e45b055bf8ba2441438755bdaabe500c2a355638cea40e2a8fd1d32ac6547caa743ad875a13d2addc659213d4f4e2ad93d310c9476644894d4a31f11dc1f6918ea0ab386441887f907de0dfc32591d920a949be70c926f0ba956e61ec83b8a6b30f949ac55b7880255ba5a2c65301522d12adac12d06220bfaad9c60323a14b5ea4a8115093e4b5aad8c1e505bd56be1299450ab5b12242dd4873855e1b7443955ab82c202041ec83e308d556a62538176a47f00940148176a02703242c0840120220eb4809503d8cf21acc35a85fd207a0a1e11b81d9050e08523bac7750f3a48faad3c085017514a6367810d0a5205daad2c3f7090610d2ad1c0b527fa096c19751858e02216c2509184ab430d0488f559f8b4649e2acec65928021b2c865909eab3712842ac907683231f4c3ea87f910661e040b483ef28d6147c2c98190ab3305a495ac54f256955f62ac91b8aa9b1964abe509f8e16427aa3cc3cd28f150c60c29430a8af1974a2b54518e12514281cc70920714fbe24493eea76f03549db412b80ce04aaa52c65529495356373954ca3831c248e045d58db21752a51c6e529a9522632c94a2a8cf1904a4445d18db21742908c57b28cd474632691d083af075c9085597a06a0204024846aa35f1b5c8d7511f8c9a47440f2911eab2b19643495593a962039c0d9440f8c96103aac8c9b90676283a89dd13b1e25563e3789026ab1b15cc396558b8046) (ReplayFast.packedGroup 6 0x3fdc4814e538ade0734a584d57a1420af409b940106560d64036801315d2355a6ccc3e1021d355e06581aa90fb21f4428852c9aab1b7496b4c2389464a321fbc673009e01241fb90b098030f641f1846896ff4274083956e96fb213c416959a96f700f49a643b587b24ac426c802b07692dde11c821496cf0d244404b51822a56c259cd173017921d61bf8874962f05d475b86c10d9a505a574c581035d2aee175820094fb013c9c24a459f6235e40c58e5e9403045473749a589461004aed47c7845e1f1a491c2b1272d199e82884ec8503199c140492190561aac83b491d8ca20d1c38748a5869e51ba43ac1151cc921c635f86cd2b6921560548d728f9b06146b746118e6602422fec6230e4d0e1e250942e85df35dc2c68d7a8123024455d82ef16ce17f40608b7f0afa57aa060cb3901822df41778b67070e45940608b7d05de2d9c1c3853d134a045436e80911576280419d86b90dbe3fecac28b76870f2ce45008ae90ca62694054809115760cec2fe8351148a03045be82ef16ce0e1c3fd8781022a1d140c9819516ee059c0db865b28122c5c1f694f3082517f60608b7d05de2d9c2fe916505de2d9c2fe80c116fa14f44d2809115761ae436886df1ff62ddc59c8167066e04549728a008bfb26945748a010152024455d833b049e03041c3878116720ac493386dd022a1f4c3e881950f521ef4a1d82dd01ba052c39b81c310ba1e3a083c3d7077103061778b672a3a28043288b7f018229140488abb06a209444d2833f05621b5c3e640c18cea0a9c08385fd0caa538488680c12a3117f60838a7d16fe2ddc50086d30c92024455d834f056e269419f85ed849e1f32083c2a70cea1c344d280911576041c37c82130bfa522c500860316ee0d2c36982b127c25682083c2a7134a024455d833f0e062dec0838b770c921b4c500824f0bda19649598ae901922c5c840870e8bdb0a9c33a910d214a0f9430a93450476403417d819d06cd041e5bf86e50cc6269450080c10bda213c3a181068183195488686130c221c340488923123e030404081c7102f0d2c83e41e18dd607823e2c70928fe14da3d8c6e50e4d1d5610893ce8aef499c7f994d485df2ce40488abb05621b742bb8a01066a269459c849f01222aec3818387106605a4190851d0a421f4417794468e6b127c8cc42ef85de2dfc2ae8b170a961cd45a88923123e1b943748b7b14fa0ecc8fa86792a3e455c39ec403018e11ca39ac9a505de2dfc1c3883301222aec0b488648a470cdc25dc16923490bbe50082ef2a122c5a177c73501222aec127833509760bbc9458b5085df0e1c4198091157612842ac82ef0a4512ee0488abb05621c0c1c38817106618941f98b170afe269459c8b5102d2045424f83210966471c25d87d08e6b1b7459c44178d561a7c35286ad1149104620b861908211ad62e485c70c2917be327946a8aef024455d824f1401146688591d0870f28043ea838716ce14645bb857716fa024455d89a50ba30cf4328824f0faa223c0b4870f0d460c822bbc0911576408c19982b1134a28040b491a28a331464447884901222aec2bb8ae9140217bc5be833d0ba117bead9916a8ba3192c8604577870e2d9c28c82a701222aec89b8b1707e617bc50085bf0e06093ca8243878a32212450086b515d2196488686031802146435a8ae90cb2443430183fb0ba22c5c153867510aa248c48f85c729c240e45bd82530a5a2d442bb84a316fe219c1ca83872bad1ad628c85d1162e17bc0488abb1402093c15387030ca60fb4178875516ee1704a708b7a8bdf19a43328b7f2b1e2dea2e8c0911576280428c82a7111e44dc57486530ba2195432b8b7716fa1b4cae845d18a320a9c89b8ae914021f54424910d0ba2094c12b840101222aec1278923123e0ac419a832102ce53ba2e8c60328a2171c5bb85d1167114663ea8091157629142f78a7d069a14622f7c091157652ac5bf83510faa14669338a0086171944ae842f18b7e192c1f6875485df05a44d24281869a44840fd911705010a7635d832a81230bbc174829d065a29142878a7d16f607ec928821d012228041788f5685df0bbc5bb82e9053a49440488a01065641fc360863d254a079479582f186822692177c2e9053a143c1968923123e4944195907f0d761b0416286350c7a096ca0392a106de00ba14ec2e9012228041998349134a2df436b873d11161ef414e825506620ab433a82a7052a0a44893888905de53845bb81e51d5635540bf82de85df0a7417491e716fe0a9c12a8331055a47ec53e80910e7a222c3e286e90cea0a440fa82ef060e0d9c1788121052a1b343608885112222344298b7b0cc6528c35a8395034213d45a8429d8e7a2214448888b0f8a223442987b105d202445008921123a2914126851916fe47748648a7d16f60abc0fd866720521bb414082ef0bde08c41e38735053a0c2c438874c8e7b0d24ae58b7c8a33291433582e90586146453e86b516a2506c522866b0d6a2d441a48b7d1402093432886fd134a024439e8b67231222348858875162e474ca5e8603180347445bb48758a661a94a38473d9246247c522866b0d6a221c5a846b585d20244491891f0dce1c9c2a5855b252a2d9a28cc2e9148a19ac161834916fa280412686d70ca21bf44d280911246247c17182af0dd21c9c2a5929516ce)))) (q (q (q (ReplayFast.packedGroup 6 0x202454650dd8b92173411b821891a3234402686370c82437446850df81121eca468c6cb11a1425601d85cd0b960254081802ea07318bca914e9d856e17b260cc2db1832326a63cd05f1d3930662e685c703e20b6c40485c917ee1fdc60c82eb18f2087481c905f8b92173411d8218a07318bc88650298f0a06ea66fd0f72b222b2a5c4cc0f185217a460e4b358c6e40a2512c1e518b9243e1a68ac503f6289216dcb350c6e18bc349824305b6058c404831285b71adc59a83070c6e190436585c70c5e172c86f86910d26443484b829b055203d41948b890122220c24a8391121e171c5068b43170e425416d905e971317342e38b350c5e18dc34982a903de1b2c86f864106520d7435b909719be2e2481c8cb8921f202487e904b009e243a678ccf119c145068a08c4c99e333c42f48c7ea28330fc2f48c56a1fb17242e692a898cf33542e78c66927731ac2578bea91a342c4a0048c391a224ec0fd88c2a06740cc62b50b182da05c48375095997232b42578bf48c931b643244fb79f6e3242487c8090b92012c468893b11864b6c0fd890f1902303c25f8c7ca05319041484e9d854e0a42663cc410b363242526ccc71499337e635859b1879331e0f289c0966b17242e382471012185403e831290131adc4049097198e2cd4123884d20512cd640486b7212e331c35e86cb16f20d9c17e8b351e5d331e31b862f0d26437c5bc4cc3a3a2539c9334cb587ce2f52658ccdf0d1e4b5263bce9d17cf06140bd8be698c3091c4264bd5848a1ad243dc62f0c6e1a42404d0b110f6091c35e86370c821b2c2e3862f0b92185442690fd25ce0f6c1f393052052425466390f718c232d465c8cb1008e429434b8f2f06ba31dc1828c4704422024223844517aa06a466150298c6e18bc1ab8696998f42c497386410b8e4254814487ba16221ec8a590df2282331a8a5d0b12296437e31b862f21bd452e858887b0c821b2c2e38cc725ce31c48a592eb065e2e265c490f7868643da8a5c87b21624b9c6388cc70c822f0c1338a0f212a43da8a0d2e7240143f62e385c9048e0f8430a46498c9256fa873cb9f1882098c61e50db8476085a74ece9d17d143661f386b4a18301e403b86b4a1632de48585029a0522b2a858c6bd0d960bf431b85c70c5e172434b869307ca08ec30a50a1990e31741318ba898b708ac1178c5aa12717242e682a9054e085a5fbcc6319360b545fb50818c6e18bc34b505f866a2b2a64fcc730bd2327a5c1c5c90b9613641dc4a0798b2173c63d487b90f6281c5bcc6bd0d960aa4153908705f9281e301892f8c6e18bc349487b8c0618dc3178693060e2e3c30186bd0c6e1b2c2e3862f0b920a6c121831106ae0a9c1ae82ab0d2221ec843913905b624b45c1892f21b6281c87a83e306862de490490398b36311a16dca0d15920d0c16d492f8b8e24bc49680f504861af436586c30b921adc1eb90db21ae4b741bb5033a5c630f2814cb89141e0cd46304ffd80864afa5c4cb8903ca283a7e9c0c708dd3ede5f784af19153cbe11d90869aaf17242e595e6966b18dc3208b3525890b6e15886db049e07948a6912f05b531b663685cf19b52cfe08490e6966b067414a4b338cf20ecc9e749f185a60b54797491d822a22e243dc30f0c5e190431b909506ae1a4c34b884d87ca1ad22fac9b7096304545a143b1876216742cd8fd287633c3c2cb8f0a85d318d431e869284bf1bec15e81372296428494391390472097c3ec928b2b6a0ad42b781cd28b206cc0b3816d07625344199834906ae40a4174449b81ae05140c281ba86ab0d5409442e9a24e07342b7823903ea04dc37d90f524ea16ec2dc8603207e490c27b85070a8e490406185f524a6355c1bd84f509360ba4426891d09622cfc5998afd10f643f41b5491d902a214c43d8b8a909b2134258881513e2214c43d8b6e909b2cf44c889ef10f6213448e49f1902a203c429882b10f60dac59042e9971e0ba44f885210c320fcc57f9193130d27c659a89a31f6e27fa174c82f1066204c44784b10e1e19444f842b58fb2097c37d82bd2272428496182e928020b0c19881350c7a0ad2174d0a125861bec15e95b525161f648a58239250e05b41d894d106920d5c1ac82e91fbb14549e68eab87c61a62174c5431fba0ba44db8eab16853f762a182e90e662d044da8eab822a39b42cd8e268fb3096c0b890708763097ca33914b04221bec15e913922ae3ff409b83b12b8a00bc7ee87d91f4e0ad428a863b2281247e8a58211057a04dc7d3825f0df644e48f48349250218e40b8816d22b2247cae282b48fb3097c37d82bd227242848a5813702c63aac0b8816d1fb90d563ec8354a0531b5c36e8b40a01b0f8c87a85149fcb0f8c86c4eaba142056c0b1825f229608e437d82bd227204dc1988eab026a096c7eec6fb04220ec4a7b4eb78aa2471a755d4010586085a6abc02d04220eda48fc16d02e2097c8a590a104720c9c12c83b129a119de31693b484bf3aac33b825f27360ccc8b18d5702ce42841ab906912821ccc47c891f117a1b5c2ae95430ca245f44764eab84be4e6c1a4893c8cef0af4943891484bf3aac8508017229608e410b86771aae01b415e9287026e24f448a89410e66097c2b781cd1ca652f4ade4eab917a00ec01e8349204622cc4808ff712513996037806d007600f403988b921b6) (ReplayFast.packedGroup 6 0xdb41cd4c9d949a230a0fec1fd0245312e3bb87ef0735230e625912711851d7606b92450eba327266ac3c30ea132760bd935c931f091c7dd497d9312263c1cc897c993701045a94c998096326263dc6db29f1312e06e80d7174d30de023804518f928965128ce4984f052c6514c21843e421c88a4c1d81be4c6260dcc7322e6326a60cc2472095305e2e685cb0092023401786c90d9606740cc811097f301248684bd7869e0b6a5d8c0850f651c7622085570e392c0e5d9844b17811d9e3d0876696030bdc87e4a2599e612fc61249f58c6e18bc1ad8696905318dc3178bd50d2d208e1a882da86ef2c0438e41ef984e07bc25c84bd183907be67184c1184102ae02581091939000e00180ab07ba4b32055c003259a0f8443d40a5a43602aa001ccdb014a000c60c8c4a800707bc5fc8823186e4a7466c8003079e335c3fb8376800707bc5fc8823186e4a743b28bd719aa06dc052800319ae168c9d58cdd176228943b190f10fee305a001c1ef17f2208c61b929d19aa11d40f78bf90eca2f5c0688cd90c6e18bc5818c1b13ea07bc5fc876517ae3cbc41088290ee2000c0924829808217242e68821104a1d7c3b887510252049410f82e30012086405d81f718f5208e66a80a51052168c2d08cd701be208c797ccd919ae0f3c052858903de2fe431b862f0a061fdc60d89f593ea1a42411c0a50b12208a414c1ef17f21fdc66e8f2f19aa06dc60d90f70ef620a460bccdd1836305c66c80a50b1216ec1bb85029e5f3354052858903de2fe42d6932719ae3f4c06f937499ab07bc82f8bf8999301248de4cad87c614324fac5c90b9612dc25f936f19a902960528c4b13ea0242645c27b0f6527d60f78bf9259e166c79740a5a0720b6c4fa80a50c6e1904365862f0b92172c2bd81a1033615e41de8bd7186e0cc46648cd50112424c1a88317195a0d6c3498c8b0d2e213410f87b2a1272b145588399154140e64fa857d014927d663889f49e5f3364658c3e3261d3266080906e93eb336c2a08cdb014a07bc5fc89f5193202424fac6370c5e27d43484c99814a336c0f78bf90c6e18bc64c869713eb123c98789f49933180c0f78bf90d1e424c65849f5807617242e5848f090610ac2c383b713ea4b6c0258101034a454a581c1ef0fee2fe24fac6bd0d92161c0d484f0920b10ac9e245618162008c92741e38c5e4ae2052ccdb014a33740f78bf925e2165462540a599ba3cbc81c8cd90ac207bc5fc86bd0d921b2c35b80a50a2e1f149d58bb10eca078c5eb4765809242522b0c4b70972041c66a41e399ba17242e581e3273e2c0c1de844b19a9078e66e8441144a1d942b041078b92172c08340a5a07233647978cdd03de2fe435e86c90b8e17343fb917d18360ddc2778bb10086305c0a18503120a265c5a789f5104a02943a8821f03c6326281ccf2f03de2fe435e86c90d961adc94e87c520724bc4625503983de2fe48be8bb102ba0f8c28684b7253a30dc8ac80d721f640e28bec42b0a8145660bd854108562ec2797cf2f19ae33740f78bf90d7a1b2436586b70b26162c6258cd9253a4562797c1ef17f23cbc625917d27be30da8bec1ef17f21af436486cb0d6e059c8acc7c5212543de07f8c170249424e31f862f249e15040118439235602c2797c1ef17f23cbc82fc13f20731fdc60d4f2f99ba335c06f81ef17f2070c3c287890ee243c47978cd9264e3f4e0f78bf901f2040460d8c1725c13cbe66b8cdd03de2fe41e78503182e3cbc0808c1a9e5f33740f78bf9007618dc31f85c90b9612dc60b84b91836335402583bd1fa641ba64ec5cd0b9600e4af74c65846e0a2c84341ef83de327416a8c650b8e17340f841ef9e5e31840f7892e9e5f07bc8404c198b4a306266fc0bd08ee06f20f7c1ef18ca0b5c1ab8cac83df090c2e385cd03dd32660f78c6486ef0efc35e86cb0d86172435b8cd9078a4b6c1bb4c718d7a18dc3954c5981c20a7a60cccdd19921af431b890e982f12dc2e485cb097a130466c95b919a92fb61ad8716958704049274a4d811a457a512c0850b92172c99f935319ae1104225939d19a90dde1bb8cd492730a6486e8294921f1cc439182da9187034406e8bce901318dc317909310123cbc34948098c5e4434852835f8476213216dc80911860b6c487905f18e10b6e1af88c321ee306416d86370c821b2c0fa82ed05ca0a645128c1303460cc21afc8c321ee306416d880906be07d463c903922b10d7e561831505b6306487b8cdf1012243c86e86371186190414a893906be32640ce82e7182d24e6561954a921f230c4048c7920723212461cbed0b9a171c0f890f718320b6c1728c5d149a172440488c321ee306432086cb121e07ec198893921612fb62e485cd101208742e381f121ee306416d8c7318b20b9c60787f705aa2fb2638c809183231c487b82db207245f2638c6370c821724817931105212b0e60c90f718e22b0c1a682db1012171c2e485cd03e2466410e8a4d18ba0b9462c51998b9a171c0f890f718320b6c404903918f245f66538c0905ce1fdc6144c798c6e190463c4c718d6e18bc1a48716958743dc60c82db1012171c2e485cd1586275451282e503e207946388c59207208728b9c2ed182528964ea85c715860b6c2e681f11449456665382e5190931c662e8c7105ca417c62c514b8b66145260ccc1921ef)) (q (ReplayFast.packedGroup 6 0x48dc0d084f48a6b13fc0b083e30372033c066868f1186013c66d8bc717c60d749628bd121ba2f3417590d10006171c01e8535118d230e1ae88c30d1e4b1486e88c9120e2f8c5ec85e91799232686e803d0076232464f835b2611232601d803d1811230e34783e30b8e1724461835d258a232c483803d007624944648c09121f000c1bd85cf140e4b041758c0c920f05841f18bf891974b1400185c70b922f1c5f18bcd17a20bac4658a811192173c872823d1795230e00185c70b9231945c18be3007a249429ac5cf179513fe1f181b901b2033c02880cd00060dec2e385c9179231040248cdb0d1e319461f914109fe435c01e9033124913fe60585c918864b141758a8683a306e402881d109fe16cc2d68c5289ff036c02886bd0c6e313c2d48cef0e620b6c3918cca83a31af431b86c90c5e074427884ef0ad633646ab869083a306e402881d10a6a124446184ff181616c461248c398a216c467944ff8b120364067805100ae016c00185c70b92230c5e48c41189a1a3c632836d097e45041cf8adf16aa1fa41bf882109fd230e35e86370b5616c439882db104733ec3918cce8a6b07440dc80d9019e036c0288c4f183e33845ed8c8f19d6319425f8c7f0c7e1b2432086cb03324c1c6658331187214d41768a5912c205a453941d18372036c0288107039a313a0dcc1b9176601445cf81d1259206845c980d5176a041c3f7c3d725b507465e086bd0c6e243c5d741b997361af4364839503722e5c07d81d10a9613d43f784c10a96000c1b6839500a22e7c35e86370d921b2c35b8b3716062e4c0cc871d8e621f1438e82da8fdf13045cb80fb00060db40288b9f166e11145da85b1177907460288b9f178207440d08b9283a306e40288b9f01a62e9c5cb835b175a0b5c9888ba083732e6c0288b9f02b206e425b84c1097e2f045dc85a903a22e4c06a8cad176906e6001836d173606e45da80d517261d945ce80ff0fde2f042228b368fdf03545c981d180a206845cf41b980a22e7c001836d1736015c02d81b91726034c5d3868f178607445e0819b173a03fc09287770fde0e7c2f48ba521ba0d7496241d197260e5435e86370c7e1b242a5844b09ea11cc58341b980a22e7c001836d072a2e6c35e86370d921b2c35b8765173a03fc59b81a1178213d43e28bbd0b621c7439882da80a3016c00180d701a2230c0dc930117261a3c6328bc3174a336c5d9836d0bd201445cd8823173a03fc0e88907073e11c4970490799b62ecc25b84c1097e2f045dc85a707c6496a0e8c1b901ae01445cd805b260203445c988c318ca2e943478bc319b62ecc2f481d100060db402480cd172e1f8c25f8bb907c6435c9888ba905aa2e82411c00319b62ecc1b68765034e2e5c5e084c10fc748d4436405181ae06e446193010d1e2f0c0688b9318ca2e9466d8bb30bd207440248b3f00a1074600185c70b9200f449285cf17410146028803b193206e406b88c301a22e4c6328ba526021a3c5e18cdb176617a400193111742173c35e86370c821b2c2e385c9175e0cc456281a9018a1cc44118a4880a3035c0dc8b9d118603445c98c65174a4c043478bc319b62ecc2f4804900061af431b86410d96171c2e493111742173c028892520de2ebc1988ac5035204c43988bd7150101460dc80d7118603445c98c65174a2e840e8800326021a3c5e18b9701fa05e466d8bb30bd20db4028805b006e020c008873f0fe61df40d49337073e05ac2ac8bc0837306e44618a4d183906e62e688c30b8e484c06880030d1e32745f18bcb0b9e29ec5ec81b9120e266402690dd05c61f8c4938b1d073204dc5ab47e397ba2f640db8003178e1f8c5e292bb035526660688c9d14f62f6400188c30d1e2f8c2e685c724262f2c2e785c9179a17a45c049278b8e17245c0490781a2327453d8bd90006230c3478be30b9a171c9098bcb0b9e00e406685c907c6241c5e38b83179a17a449390d7258a2f441758a80920f0f8c0dc800301a2327453d8bd906da230c3478be30b9a171c9098bcb0b9e00e402d80cd0d7a17240258157010208dc5e685e916360e6c9a0872d0fe22f8416d855f073d0e6e02d80591076181a0dcc0d1193a29ec46185cd0b8e484c5e580390c6e18fc23981b9268200e464e85cd1186171c90980d1179629ec0dc804b08822f643478be300b603345ee848707362f3411b8b0101022f440a882d517890e6e001836d0b9e4cdc3f587e119ba0e0a0dcc44101a22f6400188c30d1e2f8c2e786bd0d92171c5e3839b07c612145ee84f1097e2d3c0dc8998873703445e3800306da230c3478be30b9e016c06685c70b92312c5ee92db097e0e6c5aa89070fd617a43f08bcd0706437411b84af258a02040ad8bc4989703445e380030b9e230c02c80cd0b8e17245c18bcd266e17a43f889270f42435c90e8bd09707013486e90d725892cde02b805b189529ee00188c30d1e034464e8be30b9a171c9098bcb0b9e0334027810707ae336422d8be1166e165453d4b3781a2230c64e80030d1e2f8c2e685c724262f2c2e783d719b2116c5f08b8317ba163c5ee8003166e337625787f717892cde2e38489166d29ee01c81b70d7a18dc36485c7178e13bc86b92c517a243745e682eb14f606b4a16921e99b7117c66c4c6780060dec63385e9140d33662e485cb2739312e625812499af) (ReplayFast.packedGroup 6 0x1c1400c803b0072004c00b803d007e195c03686732912298c45d81e506922fac469825d11be191420088e880db1b6401d803d00da239408a896529ea23d41a488df11a901b636c866b0dfe22ac03687bf106252e448a896514c622ec0f28341069222a2036c64d0b7e0934885884528e201b44b2891480db004c0368019019600ec01e807314c612648e881e51c66110c47c48ab8c9a16fc12686ff115651c4456912d11d922b629f853b11d122ae3df8831115614fc29d94b911d122ae36c912d24f6298c199834903ca22a616f82b111a5229e12687930dfe00e401f88af114e22ac2df864d12ca522445694df11511d2645986531502093433587930e0a1bfc00c803b0072004c00b80a911ae0c541a8825d0e9223f432b9267022a1f4c5cb8b952ad2211447b83eb21191d2619d81e50e92499a46bc0a900b22b7c01c803d03ca1d146a9834911ad2b7e3c9803b007223f446c811506920d0468e4a818032230253dce451ac6061476f4a738a5605da47cc03b007a00fc6c985cf1b391b4e369892c80b3016448040c18daa157482940598daa1c3401c803f01820164476948927a223e448a88b30aba0d1445e865120a5016600c88c10cd61bfc3278a7b126617045398929117a09341a19175111a214cab4884511f20fac1f780590ace245253dca6f125229ce50388bc94df195401e803f1fe129b6157891a94c704544534a0786fe281a45dc03b007a22ec7fb88a694b304dc17d4a4d869e0cf474e4a07903644147f649618ca642ca00cc8bd140e258400c870d217a0302503ca4d1202258400c870d0182550c4768a0722ea223c3c091fb02ce47544594a4d92c2240400c870d0182550c4768a0722ea2214807888d22160a9c33a801700e223349ed88db04aa0a4410c94e10f2e24a24b0c8bd12c224f2524c6e92035259632f8039007e29224b0c79312c225944944a4987f614f421e4965807600f448088ed0db207944b283491166236c08a88df122a14f471b496592ca281e1a088b292cb240401d803d12ca38b24b0c90112c224f43c9892893331a9c8bf4965822a22ca4b0c8b30e8a22f249dc0a9022a3492496c55b2371249e021917081830304399893c923b19542f2491b8b7e43ca481c1e51aa523c61328f2291c738946a5817f1d49147695b851c917f389ca3b8ea6917322fc481891d11721e4c49686dd007600f403881e51cca1d144788e370a7a246c46f834911c5237e1a0816925c9006600c89408b0b347470f817b1c19006648080190cfe024200cc06f00e6162428a91cf119a01bc0368015003201c40399169204e4324379902d12660ee409c890b09f2161447c83991ed63a5c1768fc091b323643c988de8bdb19442f64925a5664292487c5bf10c21e948a64907854e477a465d1d1066a53fa3cbc37f1fd91e4e36f9496815f013402586cd0d7e0c12006c0d904c64ef43cb87930fb61d6ca3c800d015d23260b682c52801230e07483d708be4ca41db45358062010497641d1a1d206ea0dcc0c10e6626d2053c1cd0caa12240e4912a80b34cd433984890c065564234400f80b2003c0538c1f01aa449c5e340a780a20164605800f014e10ac8fb40a7984a016600780a7278a10ac89381b9001e029c9e2842b019a02c4011801b03a2016401c85c70b9a484c34792c521ba23243f7924f020e14d44618ca491930f8c0b090d0918f0bac9ab41d1801e029c9e2842b224e01641ae81b99926034c5ef40a780b2003c0e880a7037200e460b47658d7a18dc39882db00060dec666872325ea33da053c1d10b9a171c053921300b21c761ad931a89ff18bc35b8bec814f074402c800f0072305c05341d180b2003c066856083730d74053d30d179e03546474059801e03348ae800f014e01640d5412788b63362053c00f019a4dea02cc0390b9a172c664400f837203640e880a709fe1fbc083800f191a304406c8c91097e000c1b680cf179e014462086bd0c6e1b2436586b700b21d9461780ff03422cdc38e8c9480b303640678bcf00a23104001837b17de3edc4c4817f033230ba007c051118e003c17190dd06ba302c61f82ed1891003e46381b9019e01440078c6506ba2f22007c8c709fe1a3c05387ef020e014402b805b00b2000c464835d18a230fc8a08c4d06da12fc1cf81270fe2003c99648c9918e01441ae8c0a918f13fc34780a70fde041c0dc80cf00a2172496290dd118e232c4648b89150d232e2e49141150d232696290dd0d1e1fbc08385c9150e29d490484bf03de06845ec48c7a58a437434787ef020e232498885c70b92230c6148b89121e2e02461c8c71185232696290dd1835231e001837b0b8e0bac63e8c85140e12fc5ab47ef8d7a1b243f784f09187328c1758c808a6b000c2e385c9118e24ec46192090a6a33e2463c5c70b9229b45378c671811230e00184af17ca29d227fc1d10372036406780db00a2313c60f8bdb191e319463f835d19424b14175862f0d6e0d6c638871705b6184454540a7814e0f640dc80db09fe036464786370c5e2f5434840a78372036c27f8051189e0364647835d196a06e406c80db191e033c5ed8c6519e206e406d80d9191e033c5ed8c6518fe307c001837b0c7e18bc21c85c919424b141758a63014e259229ac5cf150113fe0e881b901b2033c1f184ff0a6a2f3c66d86bd0d92))) (q (q (ReplayFast.packedGroup 6 0x150c0c785170aa217f41a484b48993162428b9090896b0ccc3998ac70e22226c3d88ac50f8221242c484b50a8228844b7866b27ae1c9c4e88abf0d3a1aa45a844b58b121504388916b03e74f5c4e8860323a22afa0c7c5fd0e6607cc56381f30bfa1544264883d101e1dfc24f9023157e1b644b78115096a12cc2cb859b031e0d044e841f3920e30745438a832046162428b85412a2a07cc502952b135507ce2a890232a2a4a041258bed03e6471c4188849185223f448f4c2992ae3fdc4df491fa0462fb40f98c29123e27da614c5bf0c9a07948e888d31e56180c1a090a913092a0e2a8889b093e195c38b86d1183e408c3e08a82983f226c37f86e90e4e1874157886a950728545418967138e19ac08a81e506821c9c35482de983b17f44838733093e212460e90090dd2307c9cd89991515307e3998ac72046297455f841d2b66274260ec5fd0e663074563855120462a8455f82a720aa44dc54a4c1d93322a1e2c491c8920f17f42a8889b0f622b14483866b11fa1c9c3748c1d150d241e2a887b1158a293c12a873321322e2a3d8c6630f6117f63ea85fd0c460ac419145fd8aa2226c3ea87270d521b9437483231fce092c1278a09137e241c4e3451d8a3a0c7c35485fc983b097c5ad4c1b86923fe260bd45d28813046382866f21353026ada900b018e2e025fcd5e91701123624692ca97df3ffc9aa4bed8416183c8884b33ab6a279a39ec9e70d2d084637c86790c022ccc1d9813704221cf456f84f48bef17dc8174beb81521fe43d491d708212f9642d816927a92f8e97891f71a452f860e581c70101064632980a902d206441904bdd8caa1a5a5edc031006a00dc0198e371a2e10bc7184bd791661b7424e946297a3222c387481f8cc60e642af881e979f1b5c496492986a624a233ec67d218511f6405847c979b15942db4bcba4da3fb25e3c2df225e09c2160c27b05812f1610d821d00fe00b41db40a78286052470140138026029a5e1c0131fc9234600988d0976b004c8584bb38026403253ec01314f92ebe00990128d37004c34d4ba9802656725d3c0132b552e9600995969743004c8e24b9b8026467a5c9c013293d072600981c89713004c94b4b8380264a3a5c0c01328a92de60099010910f004c4434b55802653625a7c01328192cfe00990f4966f004c8714b1d8026435a292c0130a492c6e0099020961b004c5864b158026470a581c01324092b7e0099156854b004c1524a818026456a537c01322a5298e00990e4949b004c86549e7802643424e6c0132115269600990749127004c4494965802640ea4a4c013207d25060099034805f004c01740818026020247ec66b11f924a60fd892884cb09941308d02927b27344f3833f129124ceae7835306a22972204c09d081124a60f0907329a912a625484a30779245600983e3218d24460a08122921f109c99c43698ad60da245dc04711751cd6380873483cf08a40f3490b8ca2293200cc2b1003124062c48b1491ff052c0e248fd8dce4f4a47dc6d520a523e63268c7a9197093c46548f786ae2de22bac575134923d636c95c685bb1b7416e48d5866a2352479c3c119ad23b62bd95b68583034468942a3819e569a09ac2c10269081e1518207051d23ae32d945291d31bf48d748e78cb2560a0e0c70103812396372927091bf1bf4a3948db8dfe55a246cc6db223d0b7615882dc91af1b748f748d58db64b92469c70128e123361b7922e9183004c1f3824521c922f611792be9177037c66a48b98bea28344db94f5170d22ce36e91f8915f019c027804b00d61acc35c9526915b3f6ca4448aba1da140a454c003175e103466548a78026515427948798c1e44a23aac01326b1079e131932f0016079a2edc6cf244e176c9a2866f0ea9214601880cf0e811f2e37d813709e117ae2f5885108991efe17d91cd05fd1e4e1e483d11f990c3611282eb02530c343e581288ea709ec13c8f668e93377c6ea82771bdd1ca6013802b02ed12b6074923284d3050c09240bf8026012c881407181aa111c05f406f85ce4c4a01fc6590cde123c01ec60d0d2100ee13f8ed280331b5c19c9532802f190c21c40159bc609e47a840138026250400a8333002e4a2c86488bd120209a436e893d0dfa1944387888b119a242c8f58932802f004ca558940802b00f41348013003201bc00a801700e2250445e893d29560d0c36b821506262334157803b1252079473f928b027100ee134893d0dfa0064460803b007a00fc32a8a6f0bc6240449986030dda07ec9188f59095a38ea315c62b0b2e166c711462b9cd216747124567830a05e4699428184a20a02227c6db239509a6459826910fe236c22787931252240445e89150e8a2594476444f8f2624a448088bd08871b6c08a88de84d3004c45c407383f60782036c7010c55016632b8696807319cc244856724f9004e02c893d117a2a04126879300b21bfc01d8039007e1d24453801311d623f44b29489122223dc1a08115093e0fcc2ae94b9106201cc46c806d06922fcc7f1407386a21ca2036c79311fa04541a0803b007a236456f834904d238b2009ca810e92229c126866b0dfe00e401f85bf0c9a004c4738965291223ec479834107e61574a388feb0ea6243c44c88010fce0a6c8e886032b2a1a64337847511fe113c13d887880272a043a488a70db2) (ReplayFast.packedGroup 6 0x351632c95a49a6f443415392b29a6715542a689a29a3b09ec86f426184c2237268ac62f0c7e10e2684c44726761da44794d039a063dcc1148f289a0708ac1178f2099ef33dc681823104463d52681ccf71e86089c7bb4cf7844a08cc1178f4c99e3089c1198ed499df3b741128eec99c30b4c16b8f2699bb06ec87780ba874312fc99884710741335e1458cd5846e0852666d1b1005d21de2c2818910ed332e37b84f091b33f849f49191005a501a465c2b1066a232ca7e88d8830706040c18d148b0b35142c2400b84f2002a186c141061900366dc8db51b8a36dc0068dbc9993357c720817f1d6132b62a88994994704bc0b244c38942130cacd4ca18dba478a64fc15f01e61d525e1c049178532761e1934e993307540f54c91888e4cec3b4839c991f10bc90f437381de0f749b041d78bba075c1b986ce991b03a402481630ea932061bf8a0483b7076c32241dd83ba00ba2eac1e5229a446c2ea4c7d9e6e3e6416a8e5e98f714ec2984b418d022d02633c16906421f5c4324c4d9c1e3a840c28d36920f3c0472f81791d910b1e01282c691bb23744834c4b869a25aa4cbc9970ab6267a61ccc390aa215544f94c3993fe15344fd491f8562247a617cd810b3a352a614c34d06a2299a483c90713a92e969fd8ba4983f05fc0bd8e2082cb071c0b24505879e141260ec0e701012f965f28ee90b2e3b9a5f2c59d0b363e8a5e6cd271ada0b546ac4bcb9b163b340bf8e709707093c5f24b7f8096013417d41db83b60974163c023058d2df629d8bcc96d31704372873496a3013411d8080968303248c14abd8d6257ca45ec14b117929fe08a88d493d70434367919702ed103e207837f179525fe250849f13d523c60c581891c51122e0cc836484cf122c242808084c33df4478826104ce35a2478c8f11ab11f362ad855d12fd1dd63ba8d471dde062c71047758f9a061c3ba4a5b8b3a166c7ea45d38db2174a47ac35312ad211e6b98e57030a3bea20ac37f106220bc3fc8813082a062c47a444f889e211c7f645cf84ce173c5024a1f897a15d24e1c2651b8e098c68449bd81924aca036c33b00d9218e1278862920f26f41a989c291bb23744834a1394262af453f834d148d284e5098a1f06a6296a509c351069e284a543c17517050dae0b4836a86ef2c641bb41fd82d207f2541cee51d9e0b547104a6194c2166c2ce8fc494c33bfc2cb8efc93973d942cd8ed8938303ec970401da69600740bb490185aa3ce21bbc37712022da2036c24f0ca601b24ddc9990b9e39624ccce6305aa3e7249ac5cf079a1822491c2af14c1247e15789c2920f272c1a689c091bb0d441a789ba90e73cac7c682d51c9d1f363e68e4e90931cd4417483d83b619123e0c1fb16fa078218fc25106a20c7a3ddc34113a91ec61a4854124f505b6162816d065509661a4902304b11dd671081891a3d0966354887f16e621fc5c387750f6209643e08091093e079436d85bf055e1c0443f89b70bea0d0416f88f90f76180c4158859292a1bbc3768b2716c6474c5c647c190fe306ca0a47b190fe2d0a12cc87f151a0d2443f928104b207c4a8a88b88eeb21fc50646af86920a7484b46a98692425c35d92828d3b0d2488346238a9a46e2310c34d003108365bf8643139a08349ee42cb8c420b2c1678e568c4338e41668f308c3b180449a42578426095a1b9c3e106e60e3a2fec427071515d60a1850321fe09a228ec5751fe9146e310861d29d907f60c785512329002e11187750ec602ec004800b03f9132607f84bd02490a6606794690545095e33c93cf075e032414c825704a62e0401781311f4d10761a891f086471ba40c788330aa21bfc24f851b0c421894393887311290c761eb845f27450ad62688586831f0ad4399818f158e1f5449189b4831f0ad4399818f063a2a2c12f8b60863b154444d87b1056a1ccc5c5818f16c21ba439385330cd62c9485f8a52831f154444d87b1056a1ccc5c5818f0faa12dc37394d50e4e2c94311866b14a60a9c18e8a8b136a0c8c8348ac686470adc0b48322863b0a9c20e82131fc2183414783af264a3f2215ac657031e1c54368871b0666461c2a8889b0f821f5442483490efe0ad455389d1157e12d408a81e50e8a180c16f8a9522d61aa48548a1b0e4d0ad60b4889b0faa0c74357851c831f154444d84c90cae063c3d88849167a0ad4153910d29c2180c59d91d113dd0ad60c78551113617f459687d50b1228d4335872727ee0ad45538923132117f62a8889b0dce1c9c335818f146a226c0c782a729aa162428b8afb226e1502264c18f03e71ccc5a0418f8b12145c2a181f30cae1c5c3689023031e059c2a8889b0f62132441e869d23d22afc2fe9055152917f60b385fc907b127c2a88c1e8d3b07cc52e8999150517f632b87170d761acc8f48ac511ba00fc5f695b5166602040e583648993063c3ea83150bf907ce0c787d5099207cc2fec1690efd07ce2fe87330aa2226c3d888490b12145c5628ac70e2215040f990a88bfb063c2a8889b0f62162426487d51092145c2a085430bfa1c443ea86ff0d3a4f5c3bf816914422afc55089d1143609342df83f32a091dfe4a7926712dd17f638887050cb20ccc8b590a50c06106c2fe869d958a05a4933894c8bfb19d432c85c927ae191412584b505620c6a25acabf23a227420c7c5890a2e)) (q (ReplayFast.packedGroup 6 0x3b240bf8d789a7f34fc7148d4f02fe3aa26d8c5951d9d36b633980589ab736b4682cd5b04ee09ec6824d5b9ab6342a6d6ca9902fe354e6a9827704f636b26a9cdb104f23aba54ccd531c7a09e46cd4a29945230a454c4d3f9a7e385c0bd8d269a7f06140bc8d3e9e37330c4b74dd58cba501a21ec6590c86096c6ea843d092602c2731c9b50e6626da088c1110586398c1984f159d5657220f9c1f316853c2e31b862f10521a4277fc6752a321a4a2fdc66f0c1e17ea239c67308e53aae1f38eaa9c430f7c7104ce980060f341e08ce89dfb183c8e94ef9861e0d9a771c6591dc53bb631f8b0d20d911ae024804f08d53ba624f94ea9dcf494c3484edf82d2305a5fccbf905fd267e4cf8ede9dcb18cc31d86969dc7494c34b4bb184f62ec20fec49f03f93b867f9841c940f0ac43728351083a3fccab549af92a625ec50389ae8c37186c8c44edd8cd2194c1279267234e43143529160818319440604ed9a24e06aa76ac67b28993b4e1fe80ca9d9f16447854ecd879a0f1c7df4ec187c6491a758c7132a0128b64c18a2c8fc70f0c3f14c918786324273fce7f0a913a9e10582fa9d4b41b47fa8ea1880e032a74ec36d07820e7a74bc59303793816436812501fe38125aac40716a93a26893915d036939fe93f854294331e1c24d4a1181fe4b82363ca110aa228620edc6c703b539e65c082fe9cef03440de4baf975e3fd269cc5731a7139ce380949092470ac44914a73813a29ca246c673091913260a684c890a301044284e478442487204bc0971c8d30c60758c30927318dc49c4d5f828a357a2fec3dd0bf930462e48c109cd708849dd4e5b8ce655e258bc23f03d515f62be8b1699bf034466f46d98db23d6a2f5c6650bd52e4e37b8b929c7338e41318d269a9b1dc44364befaa8a4572521c1b328260424017410f87be043a519c1ab09aa06c2515c6b32951136e6e18e271cf635345f7886c89a7134c26d81b293531c2c1928bb50d9d267e6a382631d9d260e4c185570aa228aa4c1ca430a9e28ca4c0c983133e261c2a88980933f153c2ab89a2930726a44c1855d133d396617382e51d09356e13c8d5a9c8f0a348214e4192663904564834d151939064998a549aff35fc73349959c821f344c0855f132939064ce89a30ab2261a70ad4111c2a15742ad8b069c2b2c442af8b488c5b18b431a8290995b2e04a464117828a045a4cbc997135234cc4ce4997932e34cc6564dfd9c8237f4713817d1c2937f672081871bf9390672a8ef902f23b0a715d3af0311387e0a28e4c9b073c2c73581851b0536ce1a582c31c3d36860b6811a9a233684688817f1b6535b601280b09a93468483f4c319862493a68dcd1b1e2934e6ac68fe90d82476a64ec4451939341e6b68d069a4334847088d391d4534866a48d3902f634826a4cd491c450a0e88b82829c430f8c21f4e1b86c6090c9bc42d385a63882700cc990c8935d69d783669a4b35d477e47938f262d4c6928e008acf159c70d4dd18a8648f2169c2d31c820b447154d8d8d6e1b2c3648a809adb03746b64d81844a3d72289c51302c60d9a45fc22f21591d4e79f8dd11cd516162c288be8e931d4c3a48e591f0d35d66ba81851cb5359e0a08d80802f18d400b4d1b9ce606146c64b9d9ace3b8a2b3cb9d0ace05ec68d4d3982f2061469c4e339c6636826b3cd67030a391a734c62f0c7e10d2732c62f0c7e10f2666d2a302da3332731c25b005d24e632089389cb309fc7a44e098a4e15126fec1811d4d0b5e080953485a7388416b82d31e353606175800a9a5f010c6c04d258f2637f45a94be780fe2f9a63bc07900ea14425f3c07b0a2121de0ab8d568b0b44fc70a817b1a49060e43b8585030634bc7024b9d8ace38225cbcc77173e2f9c5cb8179173939461228c1c9a5b34b40c28e029c7726d419c896e8ea71d4c3a44d7f830a35fa6dece5102f23b020c4c1891b7a389a0c4d4350312061c6924dbda8623532678cdbd19e138de1ec83ba9a9305fc6a44e33830a3442718c24f25ed38b60ea81f09c433c747b782d51c8526664cc8f3a9c3f0b140174e1d9d123e341768f4e9c1b05148564dfd879a0f1c7e548f38fba23ca6e8c2d51f49371e023804500823742680c1eb2456371a006c00d1a01350e6a18dfc9c033f441e08fce9b03011c6c04cf199e237e40a08e1c9a8703746a14dfd9a86038406c8d489a2f00cc01a80311a2d36fe6df822b04663d026efc2e705da3d4a2e5c5cb076d375631a95e2817b022405e45cb8b96448a6d3c0df008604fc9c3937e9177010c6d3479381be06f43c4878b0e9e22ec3c94dbd828a36f26e3c5cd0d9d231e07f88c69b4f01140208da69b7f3ca41168faa9b73013411b80809b5701046d54a5b8b2a296a6b2c085267d33c60a38145027a39da677ccf119dd30760248c1c9a87350c06b80df1ac9350e6a180db1dc1341e6838db9019e350a686cd0d1b7e036c06a8d009b7f35240678dbe9a1b035c06f80d11a1936f60a5813f1bf936de02480e3010135661ee8d589a0f035c0688d069b6b0f9c2894d5981de35626d4c67b0c01358e0a28d62871b109c1c64d9d809e0f540404d95828a06ea6c9c263140936060208da89adb034c06c8d00814b02949aa4d63829204f473c40bd817a1d7c8144d5f827e05347004d59a6964d426abc1090271354e13b827b1b29) (ReplayFast.packedGroup 6 0x83637c8256840f15c40e6941301921a0410682072016099c274420d8ae20734a09940b29ba1ca4084820c8417030c06386f9075e0ea46048cad0416020212bcda904ad09f60489277012242f4048827d16ea0c2c1b58acb1572434c5598a2315460ef452f835329aa225441686ac877b2acc2508a23154612a41de8ac507321d0c418880510a617423a1caa30d5b52e455443bd91c219bc1de8a97007e55344f3834b039d0ef61f990b7077a2b0493c8475168a274a1dec3bd106112a625086e720110dae185809104fa2e3c1b58b6121a61b9c25483871066226c71994d4895328c4254900486d72d2c3738a408617024413e8b7506162b2455b8ab10dce12842ad8aa11442566c804883110662014429888f068a3c5c55f836b152a124493c8ac5212617460f0827f08a50daeacd883107e6193cabe869f1fc62742185c30b06d617445b146a38d561a943568f3f0a411746593959b10661744506436b861609f45b9430b867e0c2c0b486a30aba0dac3508833063e17444df46a3960e0cfc373855b200a28ba185c27d16222d2451f855f0dce0cfc1a8841d112a1f3cab586a30e860c2c4fe427da17a09f2422c37f19410c6638182b10dba483a13ec27d171e09f418c43bdabaa274a18ccac72a82554c1de8b2515e62d8452983190676282a18cc55f0dce107444a87cf11320d44a3d951306310ef6aa095530ad23c4c1de8b0914722b8c5ae83510b82211443787d32a2627e21dec1cd0ad23c4c1de8b251c66157c7e183991715211619d89f8863344844e4427da17a554c13e831915922ac454a864f15422a9c36a8845068e2742422c70f1c8219b68ec888484fb0c642b481cd2a723c4c56283bd068a2ac45648a950c9e286c2e08aa10abe0e647e18a21154e1b54387888d10a6237c13e81e0863342f418c8a3716c615a40e6953906a22c1c5708ee10daa2cb218cc66d14aa15a40e69539067e1bf451786690abe299c78983bd144e193c1f68a35149e1b5424e85c107321c3c7e1888d1116211418c944494cf0cfc51a88a5142926f61a88c548cdb15a40e69539137a19b45338af516861b5484185c11719299e7898a6716861b547208ee094cf299c56c4f13839a3c4c03a812d29613c4e33786f90c022fb4789466d8cda15a40e6953904a20cfc1a894d5113222543e787432ad651ec35188df0616276a4decb27067e0d444de8afa9e27463459f85ba985302044f3887894cf30a4a8d8a669dc30cfc77043bba0820eea49eca792b3629a2254c33b12790ef671b83bd1fbe0eec2548f130b750e1e2ac83869483434c3838a409eab294c383c3371a3d115e88786bd0d661cbca5586710e0e443485282a707ca46d477f845709320684322842306ce094c6ea93449ea752247ed8e5a9ea31bbc4744f4f8c9a079485491370c060a6c88e91d09e9b0fcc82e959a8527095433a82a705262ea2468c8d104aa558a403c0d5100e482a7a5c897112a52d439a4305a8320c125c4c17525322e222f5c3990bd53d262508f3f10c93d0e1278c669e830a9c8528fe104260c741474f3f8e0655ea1c3c169070d26f6158901e884303244de8efe83eb0a9c0f0852d03ea180c20fc62d22190c0e0168408812702dc05883030842107c32c809308693c1e6bf8f069cf317249e79393274e252473c4ee1882e420a289ceab0a253afe1588c669a8f4c0c6234d1f86a23b844374c559d7e5352626c54128421612603cc55180e06145e04c1f989a307c6a381791a3d3cee43b94b09e4f14f49f947c58d921af43e248f18a82487c89d484791e2211a75fcff3063d23c64788d4f030e349a727c5f904e656e2682c2a9122a393a5fcd41317f12c3654c81851a09143e28783128f8b1b2c58687c49d2b37c47cd8f891d2a3da46b3c0d31acd3ae613d827f1e9535a675c8d6902fe3922727c67308d65774600869a9b27364c7bc4d6f9d7e393c0bf8d6e918f3afc7c68e8f1f6a231c7ab443388664d0a788c331069518ee38486330c760feca134e7996fe39e25bbcb7706c538966af8d631c493456001837b1a29027e12d809e9da33bac71382d51da13c367938ae09e131efc10d4a5b9e12296c7864f0994b63c442c88f089e5728343998a0a9b273eb47958d931add3ce61ee919c9e6f07cc39995c09e63464482293229e5f0f845a84d0b81b2034c6854f0d8b2e16347864f29a87200949e54f2789f22b5a790c0ed284d24461738910814b02140524a038fee06ba4d3d0ef0385252e877920a8687252c1a189a692970d1450143438686252a501ca030682269a107c20f27b9374e27c899a860703bc18149b984f609dc6e94993932626e2181d3c523420c0a64cc73316c12e064448c9927b9254e4dc834312a50c065c083009e3b03bc90f49af84aa4e624c9c9af13253c4e1ee83d706f13b6e188830f01013b3e629859b19e53b2e2df8703056250947f64e7b9cf63c1c25f8f0e9d9313e45a144938926123c0404eaf80fa55c2754cea90b1a16547874935845a24d2754cfd70b363c4a05ec0d10179240673089011f3538fe07495869c67294c1a88ac6951f19043658bb50661295e52b8a8f159535ee7658e6102fe35ea714c69322622d42237d127016a4f14049846e9c2f03a420d95bb019503de24980f69a5b34b473d4dc39c66370a6aecd5d1c7e061476d4d799cbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5440d42b3938a2764af8829586a619b2142c55f0cd209f437e87d9016a2b9c4fe881b0c9e0fb4054824d111a4faca308fe316d62dbc5df959f17750a0e048810f162209f62b48b8884e70d1c4f242518682283a103c67b052907ee36b8b8e821f0284a8481fb1592024408780a103f609cc10389cf1526195c33994c92aae0a6c55284890152194c37f8571039a0944aaf85bb143a14ec8ff866b049a04541a08aad28762e541f7927284e715c40e6917884a31a0406485710e0a0734a05828329ba131c49c8877021205542db83630a763ac2103c091021e02840fd8571039a45e424486570ce6557c2dd94c90a7647fc54a8aa713a22adc05481150ab6349a0fdc0a12a12028408781fb01210486127943b0f4a20ac80788a280db0fbc036833b024107ee0fd81690ae207348bc84890cae4294103833716860ac4139420784fa09444fb8a3715c20cec329820684fb2cb44f78fd906763afa139caf52aa22952128c49f02d21b9c13e886483f709440fd8571039a45e424486570ce642942dd846f23fe2dcc51f835116922b9c4fe849d0dce0cdc08a831901522e52128cb3103f715c429d84010cae5492050c09124ee028456480a11562024408780a103f62a9c24f830b0ab62a84a5c882f103a094429f918711ce12440e695430b7a4bfc27b8c77098a4574a6b4251a97220d43c1882f1026156c386825120460ccc1f9849f152a1cdc4e881150dba21745a282b31dd21e3c23c84fd0385094624f8a95108a2afa0fdc251154a2ab429d856927e255fc298918707222a4c0b781fb155d094612882732b022ada139c55f156e14ec2b4853125de07349fe913a84a32a6c54e853b0ad24fc4298957f230e0e440b78a91153e07ee08e88748143024493b810f012209cc0508b43164e0cdc5b9816928da20d486282b10642093c50640a1814209cc1288b070cd22cb45a48169093e51b40fd827d866e0ac436e8f3e83f7550c0fd4251814209cc19b82b104fa1b74142849d0dce1c0c180918704a10c0619b82b104fa1b741428b110abe127408a86e70e06195caad90a5060e4b0c2d188d7180a1ac2142c6e702d23d2213ec2b1066e2bec5988169070e20d44f7824f2ad909ce05085690a760734aa4955a84a327f45b5820f8b7e079455e41fb8d4a2d24570806d13ed028613e80a114aa28d451f8169066e1b7413940a184fa07ec5a1820f0a7e3fe48c3920706662c9c12880a102d251b441a90c5299902865b689ff11ce0ac408a81e50c9a02845e3420f9686094419b8b7302d22bd4158944883f709f41428ff906660d4412881fb063e3b7c10741fb86022c440b481fa863f0d44a02831f02d22cac2bb89ec850b09f419b8284863f0d4418f89bd218a2cac44e853286030d4457c841115ed0a161a882511c2a0a14180836b02d22d243738d1e86d70d441288c17137a2d22180d405200a2cc2142cb1115f6517c568427d8ad214ec0e685b7278631dcabb4273946e1b9c1588f4884a728345c385f511a9083e5a48b110aee27f2103c16907de04849f341fb86a2094447e8c17160d064e2df901682431a7c351410f812209f433e836b04a609f40488acb021e508c54b80c915661b9c2b881cd2816274ca6e81670152048408481fb11da48441078aa9072a11d42428207093a131c03d8155168240dc1b1829b27ba0ccc125943b0f4e1eac40e87810ff6064a0fdc8e1157248fc250855b139a52dc5a2410f86d6094c048827d0ae2043c2408256821f07345658a230cd615c41398ac50912043c2dc8a5f13a6151c1a981fb049a4fbc01c80b9072a0a143d794a284e72aa454b848924f22b043a289d284a70244129867d04f9094e13e8091060209ca107c8ed075e013ca058b7904a6083a180c489019215c484e921107fe100c0e6940b247e290a141c20d040d09ce048827d091209cc1b5841684e7024413e836b04e607345c78a530d5a10042b8846b06024fbc01c83bd018e47cc2dd91ff2b724ab401681630506224a180cb8f14a61ab4200857108d619e42748469018e030c1d783a9095200a418091f30b764ab499381630ae213a4141834b03050a0e05c866b02ce1dd4899833305360a0c18f43018a724a4c8ae843684e702440e6809104fa44242b8830117ce10042b8867300723004adc8273281d1b663918d3e8603100423586790df246342748469025a058c06383af060212a2356ca1714ad131e0d98d57036112a65bc889284170ea476d820a882f2d845c78a5316e238cc208c16911f90dae048827d0cfa024413e836b08222ad4555849d0daa12242b881cd0b76275427b91e51116204c801441186d609f404884890ae20734087955f04ae151c9088b63151a2d0c720951a86d709f4048836b091215c40e6955f04ae151c9088aa7152a28844e891e5049a0d1c44686d90f522afca9e943a877b15c429c93fe86d709f404884890ae20734aaf810f04ae151c908893306d629d44fb8b2d0daa242a1b5c33f06d6229456b8a350c9e18821b5c6e7067e105c5388a15093a0c6212bce5b280644f493c91271159043e2448571039a16ec85e8be7021e396c85483d91c9e503a087c4890ae207342dd8be72abe11ac3398547021e00e41ec92ad281e095c13983b88327131c0c984af08210c2e3738ab084af1be41888c0910e2402c10583ff06f1) (ReplayFast.packedGroup 6 0x120ca81913714420a6c2858aa7049a13e436e88b3022a3d3c40a8ee9157e1ea430c8625204609b45eb835706b60b245f243918aaa1b9c1a082b1049e1c1c6338657123228fc8b582a7214a180c8989269090e08ec5f0836711963b6c5b5860b0841065654a8195156d0e1e2c491510f62500c2858483086d0dae1a3834104d6031c0f0825906d50d1e13580c703c230e450686e713fa0d1c4e882b1066e401463389bf049603249cc43478b1245441a486af0f62500ca8a850b13de066c24181150c5509ae06381e10b1210042bd8b892afe142c135834107221bfc37385550cae0d1c0fc83f701524fe4786838715290fde3398d891ae6165c2cd8d851a9e121c1ac835b25e22f84349824117990e462bd957f1d920e440548af4872307e46c485951a9612c45f1426b83c21624285857b247609ac37f86e70aaa27bc4e8838799ea0ef2135c57b2afe09aa063c1e1018e07ee64c8b62818f078479585890682031c0fd9503059e104c1b542cfa26e0aac1fb870b151e0e449d041fb818e078479583410b1207ec1a5838708260b3a0fdc0c716ea078479583410ce611b40fd87330dce15545298b7115e6065433583ef0caa4fac5c241fb96e62e3c0fd862315e9031e0f08f2b068215ec0638b8903f20d2c20887330aaa2154579441183c2162406394c502ce15ec5c48f2b06822b241278410886f0d24357819b22a906461a08ae5156a2d34158824f0321105e5ab8ff71659082e56d8903168d031e2bd81f9080212341a3867317121c2432c84831cb644f4a598d151ea6500c32280c70416548430594a5207a17821d4c9fd16d6240c57343878d0203242a28cbf197a0a9c7bd92b324d2521c444948086d72dcc564838714190b6625082b102d20daa167caf516e62b2450683a9066e1eea135d20715ea2b245a18a0d0bea02a419b824f056222cc3a28653178e203c5c381df201e196c36f906b0bca0c84a1f9560832b12841a0885b01522d14418883508ea16743d487830d2e065414d943b04d6189c16782d92309104e3998b61158e1b9c2aa8f5488232bd45c78ac92be20ac485c440396e62d0cab9904711650ffe7ba8f2305aa39221dec2b117ad0ebe1a08337068a274a1d4c2b117050e468d0854328790e1e158824f02d20c843eb92d084a30d1412842578906095a1b5cf3f25a10d1e024804f08e50c7e35088330642223c30d43198af62a1a185cb1f15a627a43a28afe860302d41a4810e85c305140e142958ad22d9a141ce4d1dd606146b541e1812202d40f0810e84e71b6460f41e18ae2073412c83491836545494281e083f319cc893913d08dd078642387230ee902d600b810f012209f42b881cd0912557c12b8546802f024493b810f0122078400b80b504e62ca45b2855903f109ce00b81e10a2e434c08780b5012207e628b95430a8e23240e689af2ab6449c8c0913b034e161205ac017171e005c5b08091021e078400b851721a62c94529959b1062214c40286e7094240241a982e103f202d41a08a0a83f3566c41883f30e0212440fc89c91512575493c8a8483f30af40fc804d009e44e449b91110be24f3a0fcc283171502d637384a12012566c418880510a60b841a987a907e61c040fc80b513922a2412695d5168a50ec3378a8508ea0a6c5ee40b58e020fccacd88310dce12848048353100a214c17081f90fb202d4505959b106220143d486e70942402412680a911b650ec5dd8bbf053609dc13d85a122662e8c2298bb705ee12fc5cc41f994ca27744778af1057a57540fc8aec802f043c00b81e1012209cc14a830113f6206c446910b0ff2550c1538ae5015217bc23a90a50d32195430191d116b10c06acd8833111e550c40d95f113bd0a560e68255161627a4250881b110a20ac33a9543054e556c5698291219a50a4926854b242d09ce0f08017012209cc180959b1066223caa1829485670abc15942738122078400b8b070ab609cc36b91b92a862b4200bc1e1021e024400b82db0e021c2c0e6830b161628ec4fd83f30ca2206c126888d110a234c73995d510561aac5af8b5920ee1484337865529c2152c0b38e7503610c2e593959b1066223c40d8a0c802f07840878091002e2c1c180c55d068a27dc32888fb16590a163288fe2802f1284373855b050a005c80484912b3620cc447883110a620141a2881b1e2e281493c89bf14120b861cc85d08567223c36b91890c2e21aa00bc55b0dce128428b849113ca194440d86d7110a070441582af10ca24f40b387d920e22bec31e91932a9a0dec8af8016850b0a14acd8833111e0a56af8881b13b50a165688273179d0786087809103c20a12107c6dd0682083a142c27d16e10a0e37c803f0cde2cccaa641f98df22fb493c95b5167d0786087809103c209f45b941e1821e024413e828303c207e4aa18a3e83f309f45a4827d15ce28fc4fe864f07da57c405482a7111a442c3fc8853082607d423a8b6f0d3249e430191d116d5078613e8285169209f40f0849114f227f4494835316de5354ae992791132180c28c8b6a83c309f41a282e3092227f436b86511662479444291d9093a045444588130966223442987a9022a0934489891709fa13ec14a8b6b24f22dbc0f0852d03f209dc8318608852b222c3de888d0f5207948a695d90f920b82142c27d169209f414282b314f2)) (q (ReplayFast.packedGroup 6 0x90432e8e00807f07943268270802f005c0ca809106023fe406380a10cae1c5c35d95a32046063401f8259039a1abc95186ff06ca41eca8a816703e20a6c12587750e421c8c0e081e107de147c41888330ff21ea41358af713c2258458241e195aa275c7fb8adc8383082c4f94195802e0654a5585890cae00fc063887f2192547488793ed0d660ccca638457160e29d45588b49146e44843eb9598832b00fc00b81c115620d248a892a32a2a07c40ca41c1802e00fc0638b2d022a1b742c48b63160e142c19b82b1038207845a4849f292a05a40fe871f1e7d07861fd853d0566459473686b90b364e4471341c1818e005c01f8b630dfe2cb44fb8b0715c20fb42c48653200e1d1412787f516ae516c0fd8b5a831b005c0638091052a028201fc017031a16240f080c7007e21fc864951d221e195c9f686b30666531c22b81f90e060ac47ec81c12b361f5c25d41c196de1bac0e0403f802e06340f085530b12031c32b803f069209648a886af0e2e41eca8a86ff0dce142c0ba86d104aa38b42c382cb041e2cc451a89ef167612841f985bf2baa21a201fc18d03c2154c2c480c7007e161c285920d03f20cdc15884030dce083c5988f4313dd083e27c8cf517ad07e655381f9156d07065988b6f0b822f5a01fc017031a07842c480c7038200fc0fd82571166127440a87f905b22bd437f86e715d6276c54a82b1041d0b668c790071409095e5a186ff0cd22a9c56b89ef1676093c80387fb05e107ee33786570c1649e436f95e507ba177a01fc017031a162428580c707f614f4159957f22ca00fc35c8ffb272206941d892551e6239ec2cd82c88383005c0c685890a1607840e081fb167a22cc40a87f915de401c50441fb87f614f415991650d723fec9c883b124aa2cf427c82c88383005c0c681e1073207ec37585530732070455386eb0aa60e640e0865716862b5c383887d2a4628d20fdc017031a16242858657018e0fec29e82b32afe45941dd86b91ff64e440d283b124aa35fc73d41e1802e07ec0c680c7219221fc57d8aa116421c0c15881e083f7031c0c6858903f6145c2c38b19002e142c12b8cf50e020b645938afb15421b9c1de42d986925454737826f822a2bea0fdc1fb04dd0b267368f0f030a361a159d2ef023a12ac7fd426f818e063412b85890a162bec45988190f86203c4488115164e2a8437f86e70aaa107415882dd145e2f5c18382a729e22ff212bc4f915f507ee00b83492a2a06342c4850b04b2155406381fb0b0e2be427c8a0083f71aa400b418d831a043c43f8016831b043c04880170e1a0c047fc902303f6095c2ac81cd04b24a8c1b183650dce19a4851816d250a54541218183108e059c0b885a3034e343432b9097055641ec35986b90c7a190c1c9818d0d2109ae1788a05068250ea0c6d59b1062214c301852d106a1e0c4178813100a15641f984a10e6e187444f88a110ba00bc878880b0f1e0de41ca89410986113409d83cf0a0a070c23f8115194210340c64257802e0c0481180911ff2043c14a81cd25460d8c9428b17075107ee00b8301204602447fc810f052a031c18581cd06ca4a14a8a829b0306059c0fd886513ca20c41a087a90cae41ec125943b229a2b3a0fdc9e315f22b343a28b0e80e73ee42cc8efa802f01cc00b8b6083eb21247f7401783f6031c0398b07002e0d140fa854f21922d6c88794ab0d821b8c53a82af04d6095c558426b8b8227dc328881b11d22214135882b059109ae1f986fd0662092ca2d865112fd07d6a8e8b4880e707ec135826f219207d4acd883110a652ac03941f5aa3a2dc2039cb8b151607d40398a5284df07ec13590c92a3a52ac13784a12b3620cc44782b31036271a137c26f13fa47b442742b38dfa1bbc159426f96de29e40fa8073147d09ae0fd80c7002e09bc8648b230b821bac16c8aa30e060ac413542d9a1922c8c37585c1002e15f45898701295629ac157826a84df07ec06380170dae0d14137951d221e2c4455086e305b109be864857d16222c84a5584a10b8229a47a8865113c907ee063801704de07ea164c167256909be063801705920c7c37f8555127e2c94334826f08260a9c33a83470cb2565485283e506d6091c5f090ba86d70a9c89a4347854e2b1c49f8af3068e180c43e8b8b29c2183c3068b8517c2232c7954347a21a34dc32a8a0b0172218c5c2426f802e2c9437385550b1209bc79b8659127e2a3c1a38a53135e0a9c85288d1052603140cc8e170b0e144c7544347927e2a3c3858669127e155437381f3116635540e0880f16e20e541cc88910a4a2e2c393835315160af437c86cf29c64e4a137cb250cd2005c5798a0b0682401c32980a90fea1ff444887ff0f5a1c9c8a380b9135e294c126827b04dd0c7e5c782c9818e005c0f988b31026222c40d8f2a84d72f5c57e425782d20c7cacc41f989f235520f0c5c10dd62f5a0e0c8b310224052063d509018d065620b89f6832312842a681c0818f031c0f0819513ee0d040fc8191169215441c38ab10562093c0b483210faa20cc8e38b2c832327dc1a08259156a2d340c882b1049e05a41908257165e34d43ea41f983c227dc1a080c70b1215ecabf850b121a2b8459680a9022a195c0fc83f70b1a16545f18d4a832b031c0f0858904d60d1c1a0836b0dfe1b9c2aa86730cae0e1c1c88ab7032a) (ReplayFast.packedGroup 6 0x7f61b381cb018a195c00b8093041e4a2c0e686af01224bc44448bdb06c21c4402691370ab2071c282852d005a11d4211848f1d82124c48e8c2916a20edc10f81fd1c8205fe6bd82ef0b1a39740bf8ec683fb005c94581cd01224bc41b08333036e12dc2a5819f1c820ef4a1b8d0b041628d452a8a2103fa28fa105c30113320ac44378ecd0fa21f543de87470b3e082c2808609137657ca107c4a9085614b2049c367018a4bc400b8705039a072c0e38a59041e531c0f19187115e10c48d093650126009c01281f104924dc4341941e841f005c1b380c5051e4bc489b86af039a072c2ac928b041e09ac720828f1af6153ca1b426b802e0d9c062820f036a4a2c0e686af06c21c4414792f1226e1c140e5855926ca10ac2178025058e1a6402c826b0c6e13847208091051e005c25b85df0ba1083e062801725160d9c0e686af25e2072c2ac820f01220a3c720828f286e356c51a8a55142a0c8c51f420f86ce067c062801725161abc1b08711051e186c97891370e0a4d94215842f004a1a646ea81f1041e390400b84b70a661742088d097020b3f7416440c586ce072c0e381cd002e0d8430c804903420674082836b05260d2c12f82c30876500406286c10d9a044421984f5074a145221dc21d231654eca6084990d310a4e1b086590c45041600b8367039a18640ce81a106c217bc0e3928b096e0a4c8f9834b0876046c464810488770bec5e58ebd1af21c8c72c8a8c820b0b0c08d810506620ba413580911a060bec795843b089a197672c8129142a3a1c13b8e848c770bec720843b9d263e641868f668527005c30d91370c760d2c32c819d034201240e381cd052610ec461848f0a2a13b231dc47325fd18661b0801706ce072c30c88090c76005c1b381c70c320dac2f7843086d70d8408d836b020a18d478846238696097c16182930a090dae08d862311920daa218c4311d7918ee254834b23421c2c12f82c3012619bc10e46278122189600b928b096e07cc63e8f9f022a04a47014623823600a408290670a0b141410a461d8c6a4462124c2490d31186e3378483236d092612484928c330d9c0e685ef01220a3c00b928b0c2f1d242a6460b8ce619dc34b45f19f7a37a425945ef802e0d9c0e68e7e8bc309fc7a345df920212cc2c88a99002a0b5479945d19f023e0c75a8ddb1a123dfa2e5c1291b1e0b546d245878252161a2a6c54d14a5161e6fd82d51cf9028e2c380a304c6322c6d2458799fe3474694457d9aee3e141318f348a6714cc7c98de31f223aec6848f948aef39147b882d51e3d156693f906d1fea3b94a8b95468a9f356c259454d8e662952299c53305aa37247408d671e3114ce6ff8d9b1ace38f2298cea9012114b634b86990cde5432294c44b241514962ca858d11c5146652d80908a2716ec24885468a0b21e410e44e3954e1c1c51a44dd93fa27bc19189c6841f138c26e820e89fb08cc6c043ada4be0eb20cac0ed0329104609b86fb04be10443df95930a3a1ca227dd0e10a0513e670e82e705ca3a0a0cac195284d13a62fc90da898f37dc7c58e991ace3db2262c11f023a01d49bd44c39bbe396474644bb9ce2062c6c544b3945a260c51e855d148d12c6258814b1c3d12c677581471c4d12ae6a88bb11e090eb627782c90d9a2c5212dc32b0d8241fc12d832d253206d41d680ca886335e42188d11045e347464580851a7910ee925843b149a0cc2254d1a1219d123677695af175d12162bc8ff520da3a840da44838dee54ec300860f17c10b6613b82d8890352b43334479a0da3bb431d4473a24e0a3a237c6fb0f7d082e0a781431c823a2a039cef7041601ca236c137035511ae37b83b688071c2ca5343459abe100a128c34304a20d148a24129828204a222bd1ad25f2415c9bc4453a0da18fc31d417d82fa3502226d4851ad50eb6951816d005e2b7c1d644379caa27c47c7443389da013c58142c98d661ae427740a79f0e37bc7cc8e931ace3d9a005c2c9014e34b46e1800b1ab904a6173812883d3515c01781e92711105e09b81b2882746b49bc4411826e1bec5fc4399a82604dc37d83988807358c71281431bf10fde8ae8d48877b011c0208dcb1be624ac6fa43918722348c0bd8e12872306140bc8d3a82fb05f468c817b1c0d05f60c281791a6101a60be806886eb41441c8843900f20dd21ddc21d0436009403b80ca87530e9c60e4399abd20cda180ce41154e29745648323156d0bc672088c683831bec17840c7818e07046b783011306498c13d89c2872352847698438870f0d0446e41fb8df6419c17886cd03f50c2e687830b1b810d1e118938c866f48fc581813302ed0c7e2e48ed4861706146cf43018382031c6ad898285e304dc901906680d336f477a406780d2019c18942dd86820cdc4e84111869636cc088409f813e00ba168cce11c5e0b4472542d984f6373a165c5810ade1bec09a9067057e2dfc36689a5087252b427890511d4e3672159ce9f1b763bc46848ef284d709040f54187a4ca229a0bec26b02fa061c708426b9d46060471142579b763bbc13f8ed6821b17249d3810d0a522e4c539883c8257047c08e91ff0255083e1ed85ca8417163c2c58ef483f713d40fcd1ad14f907867a28dd883833b1472b817f1ae506560768432831b150ca258d7102fe3b0a063ce431ac205fc75940a1a4d6))) (q (q (ReplayFast.packedGroup 6 0x59404c8199227a19640e6804f03824a2c89a8175135e150c051852d178a21e424940a38e9212cc2638fa88133013c1b382a72b260e9c4f3401f804a005c25b85790ade16040d281a7033635d41b382ab0146007c94e91012b0e15046c180911b863c1c2ce844709b5007e01281a503360d9c153801705520aac2bc8363003e0d2404c8165003a54ec237923f043a028c2b7928b096e150431d40a3802e15e4012819b06c6007c1a48729247e195c382836705560a9c1548d75034e0694977811d0146134c0948215042e19bc73c4129802e00940d3819b0146134c26581a51aea0d9c15482ab003e4bbc08e8d2f0af20d8c1a4923f27961c14153928b14b204a44f587111c82450a094cd150d1e33a46738e4119a5028e01281a5002e066c1b382a90556007c977857906c60d24153856f2516059400e953b091e11bc0488e4114c1007e012819b06ce0aac15382a906c6005c2c0856f0af20d2c12f801f101240ac10a86f72a7619bc01681291c12126420484030d164e4c26880a2825300940cd8367003e0aac00b82a706c60d2c12f902b2a7636e440483250e160aa46ba81a50132328c08e904d2a621b8200fc017004a066c6ba81a50ade12dc04c801f1c120a0c696830d1ab9007e00f80170ade024208ec659009e13440b28d9d1282124c773401f813200940cd836306ce0d2c6ba81a5002e15bc2bc84b7003e0474347937d22860a0c68d8d2d046604a208ec659064a1c2c6e88d1508061a44826937d07f2176421f401f813200940cd836306ce0d2c193801704be1c2c1548d75034a15bc9458165003e04743f7929b0926106c8a18135050504760cd862b0b360614617401f813200940d2816503360d8c1b3834b064e1c2c1548017023a1a3c3f7929b092633bc20d8419003e4f2c312411d833615bc9be83b0822b195c382871114e64704322821b0ce601fc03b8498813f13745064099a5de0092049c729076d009600b809305520a9c15580250092449c752809906b607340e381a1033a2f8412d953b25e211bc0d68657204649ec84b8541280628ac24983748133024c01280490552005c04c856f03922e6c0d740998126009415582a7002e02643828657013e202405c8ae9263e19bc73a409f81321abc0498025002e0a9c893928b14b2045400b8093054e0aac04f8024822b390460f409f8fee0474574958a8133005c049802506c6449c02482ab054e0d2c3858887151e027c2a285850fee2ba414480cb013247fc94d80a2813f012454788870e16449c1538659059e39d43438dd0804b024c15582a70552005c04f81c7004a02e46dc953b20561bec78440258126027c0e6835b05560a9c00b8025022a408c93d9097214e150435d88af090a41b420281330c86101c0ee411581260094a108017013e29640e381cd06b60aac15382a92516045484782c31b4241fc19585450c6a18f432186bb0d9a3af46bc813517c2333490c83a507260de209ac04b1cb2082a08ac01714b24bc40d64025802e024c04f8a5906b60a9c94580250d5e4bc416e8135002e4a2c04982a7013e073452c80250d5e0b740e382a906b6425c4578493012249ec27f87050cb206543428115033e39047d985911f5d045600b8a5925160b741784025802e024c04f8a59038e07341ad82a70552045401281ad058641fc19593cb0d7639fc925843d0d1e123c24980212791082e46288ce83fb0d0c1a08f2a835b005c94583af026b39046b740258126027c9b2802527960d6c1558d49075e045400b81cd1cfe10da08ad2f1013f024c1548017013e15bc0d680c580962e6c0e4409f81260aac1538017013e06ac05cc137025e40aca9d8db8813f024c00b809f036206ac2bc87f71899027e04982a9002e06c4a9481ab06c628cc52c812f0fee137c2738493013e1c14357809107624b1c38886cf058e457c69085970b3a238a04fd52901260aa400b81ab025e124c1558081036213940998a3306c60d2c1618a8f134a02e41c2809e81731c2c32c941d0d0a0fa421780a387620242049c01706ce07340e381cb0ab2031432b80930342067408287150a82031432b801706ce07340e380930342067408287150092072c89b81fb014602e42478c2916a244341dd40b9a14a14b2051c01706ce186c062928b039a1abc0e58093033a071c0d081fb012244dc97880b90092449c1b083330cae156438884811dc611d42478ec109261294276929f0dc60e5492b88c303e245ac33a82910c06092c0bf80a3124617d450688f9170d028e39187211ad2028c71c826f08a2200c40087e720c220b43e784b510ce566482c8a76814728144f789e513fa16fc48f81f481270d9c04991f701464bc421840a38126005c1b381cd039615642a04093802e0d9c06286570396071c04981150146531c8c386bb20ce1414296802d004a123c9b28b51071e551c9914115a2d624942478b5081470d9c06292f1002e07f409a8093009a419c15f89a5039604dc0e381cd03f6152c44486af0cae082c165848f092630a45a8821f0492005c09b928b096e083c08a826b052609ec68e80a31c150a4e2e58d9684d7161c6644249802e04dc171928b041e266408a8e4b1bfe383c07f9356841f2cf45a186e509c5028e4df81290145082e8d0842b1822436c34c41fd802e0d9c062865703fa45ac33a84831dfd) (ReplayFast.packedGroup 6 0x48fc0d2909720fa1acc35c86bb115e13c472084f316660eaca0c4025a47e1ca48ae93af011e4ff492a807900ca55141b28adf114e1f2c1a583b727721c1432f86948037005c2b7801f004a006c12f841280370094058801a812f058c7ee401b803e00940b1801b002e15bc8ff81830b0a2e5c1a594ad0e220d5c3828a33183e41342b3809705c63be447582f3178605f4690822304ee31643da879d0406179c78a4097802e15bc209801e804b007c012815f06ba0d6404b850f20fe091c1744097804a005c00f835906ba025c1878135212e029c35c87ca826b005c2b7801f004a0d6400d8579060e0ebc0c64097802e160c00d8025003e0d6409a81a106ba057c1898239051e390416e8d6e804b006c00b856f0af2160c00f813503061614012825f00ce0d241ab8c1f058615142b38659175214140be827700d315340484025803604d40c180170ade15e42c1801f06ae54a403481a9012e3be418883450b0a009425b85410816124c6908d430b2e0f3c27d4097826a005c2c1801b004a01a40d48345003e005c2c1801b030601a40d483570ace307c2c2834b0e261c443828b970ade15e425b81650a82024420d8423091e166c6958e050ef21e840ca86830c8a028404b85e502fa4d1417682770bce080a0cad10d1c81059669090a502c901a660f8183003e0d5c00b81ab08da49341478e408037006c03480b1803e005c2b7835d02be3f7200dc01f00d24d9400b835906ba009c8fb819f0b02006c8a4865f0d661ae438d84f1120a02e200dc01f00d24d9407580170ade0d646a4835d23ee0ff400d802702be449c2c183af1cfe3ec432c84a91c820c3c76d8493086a1a641c4937080d3005c00f8069032a02c412f9545069235220cad127146502c60348135224e005c2b78583003e3b6409b812f09be139c9269545062602c412182c706ca0a3c04881951c82241a0cac705120a1c4496386ce80d3449c00b856f0af2160c00f806904be55146a481ab06ae49342a18195012101a609a9127002e16042b785790b0612dc1a583af1bfa24142a2842f00d202448aa859d056a0aca005cd2d00160bb46ae4195851e185a0b2c597142504d6961801e809f0b2438b8635009d024e051809282531c6c38b9247059104363f792c6818b095486740b98d321a5c1ed866f076d013e027817125460ca43608432809f13b402783ac815313e470e8e8f05d63d5a04ec729282657a40d984ed066e117c1eb846a81370b240fc8a2a813305d4848404b8aae1544588403984a62b22012c39111c5007e0128039032e0d8c00b928b003e35d41b382a9054e0aac025812f13ce031404c83492a760ccc3fb8137013655fc048809d122a3904692859d0b223c0a04ec29b02ce296c34783dd22de3904177812901524fe454a8a7f15d5026e0128039032e0d8c00b928b003e35d41b382a9054e0aac025812f13ce031404c83490cae1c143fb813302ee027404d80910172150447881e3253636c205cc49308720f7c52d4099802e02e40cb81a30fee04dc1a581750131031615480c48133150c89d9143050635746e182e504fe1b1c0484039803e005c01c809905520aac08681c706b6425c1648a7d1455043604c82a7055200e400f8025002e0d8c0d994132bd2564c208834925de04340b28135091207220b2c6730cae1c1426b84cd07b212b423283b31e1620fc0ed86150dbe1b3a09ac039002e4a2c012801f01320aa4153959306c60d249778411012219ccaf494130cae1c145158e5b0e2a15042958eed0c8a54847208a830b2a2402094c9c713a226fc1408a08821b13b40b283a8813300e432b801f002e0d9c89981c7020a1c5404c8eab248d026601283610072195c00b9133003e0d9c0e381050e2a0d240e5915d03f602642a0816f09464a2c048819909de1b0435e86f71dfe0434720811d9d2a16347488ded1f2e3d946b38f84822b1a6434986730931043632b9575022a14b2053c04f0396071c4a08be107ae1a6204cc657020a1c540cc9511227a1ca4051848101323b8c76084ec8147195c38286f70cde0c7c086409989020edc2478ee28073007c0128017013200e402784d7099a0f6405182a9054e279c531950f06c606cc339845f08ca0d2c7858403135219543704039803e005c05182a70556029c0e68e532abe00e472d8546814f028c01293af05560a9c04c929d003e005c25b80a703320d8c67895930696396c18a81750a8223c48a182831a5a1c8c1738354814f028c01293af0556026400f80170366071c0538549023a128c974901d2b0e4f34aee411d803e06cc04c80a306b600949d7929d002e071c053854914564a2c28a93cd00d60f7c68294db214e10dc12884ba814f196405385430a563b04a568438814f388428a40a381320d9c8998eab0ed5026600f8025002e13b416492ef02ca02640e681cb023a15249b180a305520d6c4a094db214e36fc21b86250685028e00b801f004a4bbc0b284ed013207340cc811d26c615240e09135135e028c9318d030c4d028e012801f002e13b40279135176a0d8419392ef02ca02640cc89af02ea1c2c0e6811d26c615240e0928b014e028c3058455249233dc0488017251612dc0f9865d1f3d047600b801f09da009497781650132072c0278659023a0aa46ce894109264e54773411d803e009400b84ed25de)) (q (ReplayFast.packedGroup 6 0x533c8a484a30a8100ee00d800d003e07341ac815f0016005c18991ad003a2e240278541032e0a748a4401d801a007c1ae815f062601fc12381cb039a007432b8114803b005c945800d039a024400f815f062646b49618239004a01fc1ac902306ba002ca88865f0252065c0ce828f02fe500c46e8387018d006e00681cd003e005c01d801b003900ee006801f06ba072c0e68359002e4a2c012815f0016019c1898247047208fc8d68e7f0a92150c0cb848b02e62e240b7809b09da0a3c0f483af255600ea017cccd02e200ba024c2d903c100ee7208d92804b0034075801f0016005c1ac81cd004a012401d871b0cbe02da024c1370df6097ca6784a3094e02bca278d6d036a023456f403b804a003400f835901d6002c00b806707ee00ec611921f08f100ee00f800d02be0c4c012835d039a0d6400b928b01d602dc00f8239001611cc89b83af224e17c2012c00d01d6002c00b8025026e3a22012c00d23ee003400f815f0626091c1ae842b0d310076a658542801b007c00681630016005c00e803b0b7200941878bc3082d0096012801d00d601240c48349002e4a2c006800b2276007c8a1872300762d0c2dc9377092245ac514893b11b90126005801f0fee04640d7401d802e007c005800d004a012438281630076141c2d6853b0a7e012c032813704be0c3ca2c95e9003a504c1b28729247e05dc56f94650e22061a025d1f3082e551405b403b802e007c005800d0092025a012c01f001a058c0058017009200ec961804b00f216e46468bc301d208e403585851876062404a834b2abe551c01280ca80f3019400b800b003e0034024825f217501ae893804b803e003400b800b009200ec96185072516058c20b954526ee2594035804b1a3644ec880828f228617fc3918d5d0e923c1c2f48a508097007c00680170016105c025406b803e003400b800b082e012401d80650b7206c42488f1c80cb007c00680170016012e024803b0b5a4ddc34c404982c6090c9bc81370df6097c0d781b32bd2039c53e90572b5213d201dc01f012e0032012c62d213d006e22b8542801b002c00685bb0092005c00d81a3012a13b425682a70092006c0d1800b001a16ec00b848b004a2df41a4809c804b006c024848b001a002c2dd80250b6d00e639185f4804b124401c85468037002c00f801700360094121952f03650096006800b0b6e00ec00b8b7d003e006caa280670b76012408c928b00d606cc1b28133025e49341a4871102ee0c4c3aa923f162e020c03f821f1a2e0a3c6838b7d0b1212dc24480931b8e0264025808f00ca01e401240999c8229ea01dc00b00762e24005800d0a2616da047cb0d029a070c3db829e80cb12ac6e2404b8616524c4dc8c8b053e02143dc8d231a961e34170403b803e019400b800b003604bc18982432175003600585310016005c024800d003e0464035803b0132005c0058049001a068c276804b011e0c7428c408faa22024404e8a5a8097007c00b800b00d6012408c800d069600ee04a803b25161dd404f804b011d027e0d182c9212d023e83e8e4080972e242a1400d801614c400f80170016006caa28065025e0c4c03f824704860d9400681150cae151401ccb890695003600f800b002e006c032812f0626091c1218699047e108c21485e3001a02440248017003e002c00d812f0626090c1b283492a224934147823f0232059c945806b227a390401c809f05de012c4cf81851cc1003600f80170016006c032812f0626091c11f806b2516012408c8243249a0a3c34c8423081600340484065801606ca024c01700d6002c00f80650092023c2dd80e9140606bc0978755003e060c1ab8567183e002c13981af002e4a2c926817d04ee107c52a408f80d6002c0478d3f0a4a0242047c00b140500ee09b86fb04be532c01d407982920d1a035d127002e002c00f801b17de019600581b0807748fc219401b84be11b4a6583988017019400b800b04be006c0d3819b003e04642c0856f0af2160c2a5803b04b20d248a8907906ca1dd42a091490cbe1aec83d917f050e024438f807906a601ac5348a7914e2166c6aa4079942a292c51f8a2f146a0abc2df81f480d7095c1a98341138d00ee2a181892286370c1ab8b9d135e09ec034400d9e5615340068b0d0b3629ec2f08ddc801b00344cf827b0075019600d800b002e097c5f7801e8017005c2b785790016007c0b1801b0336046428a9349279a45741ef83e31d5657741ab8e2b0a86150432b8438804b2a643d98d908017007c03283570696005c2bc856f0b02006c0cd81a7004a1ca432b800b1df20c440358541230e1c5435c86bb0f9613cc05c83d7215656241db406b81ee0074035848f0d32263c771400b80ca0d2c32b8705003e0d5c00b8579003648fc0d381a5033615bc048810d001619d477f828f1a6e540437b9347094e13c2005c0170ade15e400d819b034a01941a58657003e16040d3802506ae48fc08c8505001601e42a0400b9a0e002c8a14079802e160c72080788017002c5ce40798036069c0d280170af248fc032834b0cae007c1ab85051176160c2b780910b02066c0128d0702322c5c68b8345228629ec53089cb0e22123c21182230146024c48e809f268a267c6be8b0d1d9a45ea032c017003e160c2bc856f0b02006c0cd802506ca04643ba81890a86) (ReplayFast.packedGroup 6 0x13204eca8f0695024e4829080807718bc35b80930e2e00ea04dd31d189100ee04d8093004a001c01d86370d7a1cc407b4093811e4c440518025000e026c04986370c5e0aa434882a71012308404e809f122a055c00780a70366339c0af8cdb19d1027631b86bd0e62027416d40a386ae023a049ccb50d1e024a04dc08f000e009431b862f120a1a4465a8093a5f60242026c5c713563c6c4a740178006171c06381330b3633e45dc85cf18d5001e31786b701261c5c00b93110016001c0cf835d258a4374049809b0d7a18dc32086cb26364f7c194930b0e5638ec17840078016005c0588127021e001c0128cb101360134988810c809b002c04d80b1024e001c0128cb1012617249738905018e202404889b10b364822003c0930c5e1adc38b80170126001c988931a800f005c0498025001602c448281270136190436580b9012215249be92d308160cbc02681292622172406391150146001c90440b981ea0362049c01706b6005c98880250016026c001803706f6171c0498357016232c409380b9021e041a086c0b9000600dc1bd85c7020f02444d5903300a2166c67c893518d503661f18b1c8127026c058812719d2005c0879311004a002c001803706ae0aa415388091842036448a813b02ae003c856809281b3000c2e480911362264496984af241102c643d809b802e1af432086cb0d1e02c404d835d18e20a9c404832905fa4c44005931b098a05ca04dc0170d1e32d4012809a8163005c3478cb5004a0d6c04dd2c70121005e497809b004a171c30186bd0c6e1904365862f00161a5c03c8cb106be241400b819b221e0bf41488331129e25bc4d58e411985005e06c85c700f202e431b862f0d2e049c00b835f186e173496c80b10016000c01b894f215a439a07bc1b905b5028e562894d067a26ca04dc92f01360f9c35a80252359001e00184af079601442cd8006813718dc3178693001618dc3178697120a026c0cd8164813718dc3178697024e036407b86370c5e1a5c4268241043e0d7c03c8003006e005c61b8ce701364b4c66382a12142166c16a8c6a804b162401285b10b5a168c05180f5021a1254a9689e7262202e40a8868f000600dc2e4800f0fde4b1408390dd021e07bc88a8b5b28ea4822086c0a3004a1a3c317911319b2043c2d680170b4618dc44185b10b12508498880f70c6e1af439882db00060dec2e382a70eca308404e8b3b013640ca051c0250c5e18dc0518693092a1ad403d811e815740c429b40a3804a16b42d88003006e18dc31780f7092a1a4caa6912b00f2125c35a835f19b2087c1208017186e02dc06c874f0f1200942d685b101ee16240058176813f18dc35e873105b61d944c8809d980e1c8c8924025804a18bc31b809d196a1a4204ec0250c6e18bc920409b800600dc0288b52804b18bc35b8025013627d438b409b813a009431786b70e2e16ec04f86bd0c6e028c39582db21024c441a48357034a4b1404d81a71272255c5fb835106a6256a051c62f0d6e1c5c2dd86bd0c6e420498880a306920d5c3958bf7035229bc09889391c81028e31786b70e2e2e5c840931101ee04342c486bd0c6e1b2436586c3001e2a0463280a706ae046467392c510f630b4395812117ee31e416d88f52655027e29f9421210100960e68135004a027631b862f0d2220a403e811e804b027c2c480250156027407b810d0b8e1734840921310f64c6c414807d048a2c0407685c70b9a484c31b862f1282043c89394c90816028c0288c4f01aa2f22051c17d022a07143c5880b08fe028a0bec003006e018c5a9880d08fe313a012c09f0c6e171c31785cd2102484c98d8691105201f412285c90d7a1b2c31785cd062642940124177838a339a0b9cd1512ee3904454409f813e04d668a8170813f18dc317809f026905c62dd85690a8d05be19e85ec82cb1af436181a1033e363204acc93190609e45ef409399d205940498c43012a30f20b2c1650466089c6394165994e0894642415f800600dc856814502962fc209ac6410d963c42087c10f18ca30da063c0030b8e031a099c59b197103660288c4101b22e7a094c003188e32e45fa8c35175a12bc3ae4017802e000a090cc0d0442303a08cc003006e1d2c5a98759189e30ac9af8b9e822b30f41108c3e816302c462d822918b902e605c8c2718a1043e023804117b1043600183c9079633aa026c6bd0d8601346328b011b1903de5ff9316818f30f46238b9f0b9e315a05cc14f029a310a058cc5b190d02be637872318c5029e0228043181d028e63f822118d1027e9d78696813b351c9818c2b03022fa204dc5890ade043a04cc33b0241025e4e188dc80f318dc31780790d25025661f8c0b001e000c01b92df0e9a1e848a08e468127024c62181411815024e09f814b1825023e31b862f0d260d9c03ccc610d2d01ae33a918280cf4acc77f40658552124a027ca8d0e662a2a025c63503b2141201dd2fd173e311c0c58be8804b0c1417f401f85f64a9c10b401d80fa01fc189401b88564af200bc3c10796338a006c24129b607c2005c01f001a057c005801706b207340e5801b004a41e438c801d026e026a01cceab014e13b2012c01b001a007c0e68359002e4a2c012800b060e4b0c52281fd1f7a00e4a25401b801a072c0e6801f06b2057c0058017003600ec09b86fb0136)))) (q (q (q (ReplayFast.packedGroup 6 0x12a08cd1d307ce422411d86f70cf218042848267174900860108027005600b412e811883d3002c4ab41e3885e30c20b9c1730a12141c34d95470b5a409208cc7050cae04620f0c1012301077692c920a83b703444a58e7683af0f945a841cf88b646420e4c1630b424f320dac675167e0a9434b41b181fe0bb4091403b84f600ea0d6c3af1c75065604e85b6831b02742da418b8dfa0a120c4c64f0daa0ac419c873517a1061e5c08889047a49a209dc00b004902865f690a51e82124c0e3831121a9027e59f873c804b009415e8349250218d438b86b32272306c0e6813a804b06040be802504b2306c8a886ff013e257c4c48973131a0a544c584a10ab629b441790b6813f259c8a886dd04b21bfc60d818102fa266c4bb89ab093a0abc2df885910860282012c96f030205f418a89b7133626444b3809b056e1b740c389ab0dbe461c8b6853b12ee268404f8024830f12744a782b10e060c5448d80690fa20dfc93389772a8604ca0c0c181219226c20c0c6710302430c048418190fe25bc2e094ab12ce26443768181030754744d04181856e1cd441794952a1226120bfc2b103e905f604989b682ef52642bf83b882e7141c28489e682e30f9caee8c0082db168404e4165854e4294109862c826b04cc4ac8c4b12e104ce47a895b06a22552096c33d0c9102d619a8edc813b002c04e853b134249dc005809d0a7e14ec09a812d0ade02d40058135136e264424f815f01560592096c9b71322057c4b7816d12ee024c09986571c3220cc44d841d12ae556c09690a482db024c24f8165930a026c804415f891244220a6c20d11b104d604e853f026a04ee15e865722a20d2431c928106ca40040b681cf005e0e4c32182a905561ae459f837912821a4209ac09d001614fc12c813512ba0d24357836506c6425ca9b816705520c4c4ab88f52bc223f44ba4135813a002c1f780ab22a20d24357836506c6425ca9b816705520c4c4ab95e10cd604cc28f88311066442c44d872711ea257c4a2879712c504ce2a595ad0f99009624f802522ed04b624b84951db502864a787971355027604e85a30e5e028400589b481ef1bac2f540a1813a12442448495092e168c096800b0142151c5a781328143002c04e85a3092e1254244812d092203dc4d18b4f014104ce4c8896f12ce1b54485894e825b3b6c86a9133296204b44f3413186ae0ca2050c97b0c9e25ac4b88621102e2562001c003014104ae00184028253000c79041278006075a090c0030bb504660018ba0822b000c9d0410f80061162086c0030c89041e00186ce81ef027424885170a8d02760b8809d01ee14e44d040f7813a26d42dd854b013a26442b889851fde20cc44780c681b323d44b340c79036253a05ac39928b102c61b6839e815f1b545a140ab8dd2259a053c6350c7a1a42036c16900d90296420938a813f027c4d040a38ca2193c4a3402fa54600ba04fc55b133502762c490850169026e4b7834f12cd02564b7835112ad024e373899a811f2d5429b400d801a07aa03cd43d1e6101a636d8eca80970a1c0254065819e0292028c13f1ff901360a688aa8077034466e40258c3e146a007c3c50741001e32584148007005c0038003001e18dc31786910d260f8c1548a62800f0094001800f02c21af436585c70b92430465a83e71b6a4d145a88a8f221e419c59a80071c82333a001c007004a003c001837b0c7e18bc01d8e65235601342b0800719e6000c60184af19fa0dec31b85c70b9a56549098c6d16750136001837b000e399473486bd0d1e0d7c6a281e3166a443c97f809500d100ee00792f1000e00ec5de8cf30006300c25793f8804b001c001837b004a013400786370c5e16cc3484025800e000c1bd8025009b01347348050804b003c2d9802480a3001c001803b177a0134676840d001e4bc40038cf30006300c2578ad6809b003c00386bd0c7e1b242d584890e5a14bc67d939f1c2900ee8fb800f802e001c62980510076003c001837b0a164d248d684b7009a01e404083e31cd2019203cc003000e436467e83cd006e17242e6813b02ba058c0ab8c03194a309407d8233124e0b8c17582191905019600580030b8e25dc1bf89aa809b001c01d800f235a436467e85c700060dec35e86c90d861adc59d8d0118d900ee003800f1d9e0242007c00703c618dc007803b0d7a169c39882db000e208a01dc87b001e009631b862f196a1a5a007c0070b6e16f40938589000615c42b780b5004a1fdc0078c5319e628948754025800e000c2e48ce519e6300c257897c800f001c00bc00b116d001e026803b000e009431786b7011e024c00b81590f8a1c5c2a2806510f5005e049808f00f20134012887b120a02449888016812701341ad804d00f2001c01286bd0c6e1cc404882a711ee026c5478e40811f01e40268007004a1af431b863f0d921b2c35b868f17aa1cc41ed84eb08d2024497d835d0f8a2a3c153880906ee334417e8e40809b24bc01d808f02b2013400380250d7a171c2e692d901261cb416d812b001602bc4cb894f192a098c5e040798076001c01286bd0d92142c98783d90fee13d2026c007007618fc36480aa807700ec026835d26221c72026c92f009a17342e392d900f24c6a026c6370c5e1a4c04e8637000e1af439886cb0c06420403c835f0692002c59a82fd1c82) (ReplayFast.packedGroup 6 0xf3c0a7874c817f0f7407a80be84a708dc106823f05c617142e0813f18ea08043cc87850fee2fcc0198205195601140908cb700a64f1c65983dd166e02fc62280ef09362eaa106c2e30b8a170409f8c7504021e6c3c88205195608dc0aa8121196e16fc62f8e6b041a0f3c1e98cb3198a06e41238c891ab2098c5d5420d85c617142e0813f18ea08042df82370fee1e8c42f87a117e600cc1028cab02aa0114029874d019a083412942058282048465b83cb046e32a40aa813f18ea0b8c02985c50b86170425781dd0fca1f7c3ed87a10fd21dbc1008205044e088c13a827f198a32245e98e5107b6068c6578c33073a20e422092ff175508de09f8c75024232dc17185c50b82325c11282010f361f843fb8bf3046e32ac12bc3cb03b908de1718c97027e31d411285c50b8208040908cb70f46217c0f08cc50fee2fcc16a8c5f04430f842ee93b3005a0e3a0f0c5c10b7e08cc1e9860683bb170c2df84af0705053e06f80d504aa31120a5c2d517e505063fb8bf2824305040908c7505ee325c115813c824305045c882250442089c0a58c9718be331437d84cf09b20bd41f38120829708941138149992e4da466241418fee2fcc019815705c6014c2e285c1027e31d402282010f320504622813702922f4c0688741077e14420a4c1370282311417185c50b8204fc63a82010f321e143fb8bf302ae014c0d18c3302f206a4660814719660f8c2868589037d051e06f8e9682870f8c914414185c617142e0813f18ea08043cd80450fee2fcc01985c3032e30cc07e82570e7504fe3fb8bf305ee325c16a813d9112317a02fc2370231017626c8caf008e014c02b83c72701015e2e185c1096e136465783c7073d01561118227191207f4662405380a6311409f8c15028a2fcc0a581e1192d014e0298197182a04f49ef8bf280a7050c02b805f0b8630cc0298c97029e051c0a08cb717e630540cf82d71982067425b84d917a632bc22581dc80a730cc02a80530b8a170c9618bf3029204f407e8cb7182a017442b873904af022412ac19d17a501760a1805f00ba17042df937704a71814662414384a632dc0a4814317e61fdc60a425384a6305409e825084a70b8c02b805d0b8a17040cb819d186632a45e9808904a631d410087672679094e17b8c97028e09468ff8bf2849b03fc50f41839336253c328824f049a060c37e870f0d3e542488789850de23d3433289b0849b093c328888d2a1254748648985134239cc4d842098cd2523a0fac5b1013907c600589b6836b04dc57441939056403c3148192832b127c6504193893e51f20c4d5550fae148a00bc56b002e4a220bfc49f049e0ac419087d51066148209dc00b0276306c1a4887f204605fc2a59403130105fe4c883490276306c95189a104b205fc055825f012505fe1a490231356127c12c90970d7645fc4ab866b01221bfc0bf872706a61abca8a896702ce07c44a7825f238e07942858dd3105e38d479682cd123505fe24f82590dfe225c44a8a6d12ce20b49fa91e8827704ec3d890a30016004c0e6809c827704ec3d8416d8b4a05b20b2c56f032904b60488dd31321041e0058976813f002c4cb403d807a19bc1098077013d00f633784950079030630e824b05d1012e2b981948027004c2b689b68027004c13e89a1039a012c4da89910a12141c087817f06ca253c4c283330181012e00990a3002616bc12940178ad6012a009c0130dee264428485070ada043c33794e12a9a05944ab812d0c1e21e45f685fb1dfa07d400b86310c8e195c4db813312ee253c4da84cd130a11d45ba86e10cd6093436a810703260ab40b7896c825b1424283810f002619bcaa694e1132207bc34c80590c0625bc4d58977129e04b44da41658a12141c009856d132206240da81ef0cae05944db894f136a1b544b7890b12cd0626337860f041246da0bfc5090a0e043c2b58489226e0944aae40138a12141c087856d136225bc4db85c10cc61b9412a897702fe159400995570a76220463d8985230e0ccc0b383ed056226ac4a7864b1c61004e0bf80170c0615b44db86e504aa25dc2848507021e26444da818907d60fb481289850b5e0da400983330c9226aa0c4c56d136e1b9412a8977136a193c0bf80170c0617044b789910a12141c71d91bb0c9222344d595650caa184c0da895682ff15b44db86e504aa25dc2e0896f0a12141c0878991134205fc0c489b482ff555c4c2855d02fd09562b689b70a12141c08789912a8642d489b809513424eb44c2425384be0d2470d836484a3043caab404b8766012a0b9c1570415005e00b817282db005c0b6418d802e06320cac017032906d600b81b48143005c050409f802e027a04ec0170139023e00b808e805f005c01740b9802e02e2125c017193d092600b848c8433005c18c4217802e2f82109c0171851084600b952c841f005c6664013802e004a106c017131d082e00b89148407005c23141fd802e23020fdc017183107e600b8bb283eb005c34d41f3802e2e9a0f7c017167d07ae00b8b1c8373005c58d41b3802e3eea08cc01714c5043e00b89e68103005c040404b8232012caa78157279a474a025d1d3279a133c25386b923a6422437b86790c02084428e8161009611a48df8d990c6627340e985e50e62459c00581b91325012e36291d321121a240d9810f051a)) (q (ReplayFast.packedGroup 6 0x38fc01ac5ad197500be0688528800b000465583c10b8202c43ee8c4500a6068c14b8bd2800300bc6448001196603840298005006a065c0d181a5188a2f4c6548cc100e609ec4d393b6806b001465b802f1912000465980e100a630cc01a8cc1033e06a46228bd3195216644d382c0806b30cc0008cb3000a32dc1e7858b006a32bc01d819d17a611242f98806807700d465780011966001465b858b0a9600bc0908c45031a0dbc1ea8cb3079e322407080531952083c0e1878921e2140c25b919129d205dc5094035800232cc0028cb70b160f3c02985c3278212e43f488210a05001601a8c33000a050201ac001196600bc64481210b8606940848877034633049588ca9096e2f4c657827b26b61da40384005806600d462283df02ae00bc644800119660384029817900760014044808717a62eac6db821f215a0f0c0a7403b81fa00d462281790066000465980530b8a170c01d8bd3035233040a387850e72011c0a7403b82f200bc6448053007632a201ac001196600bc64481210b8a170c2e08197033e06746198ca919822f4c648827b0082022465793b725621d8407c81010e7600cc5f94001805e322409083dd000232dc01a8c45166e065c10f8c33033a32a45e9827b01a6022405d87630fba1e7407a8c75047208d411d8c9718be331416a805705ae2fca01ac001196e055c1ee80350b1214340008cb709aa16546604035828200d46578047005e322406e8001196e055c0908053006601740de87850fd21e649a08cc1009a04e46ab8119005630cc2fe8087175501360ab85c30b8212dc02b839f07463314030844b01ea2f4c63a823b178500d60008cb702ae1364466400187ba01ec000803300622fcc5d5815101de0202000c001198a0f4c0178c89046201ec0268c4501ba0f7402981bb195e0dbc9108cc10b1e00d425b812f010203bc0748bab17a614d4412807c806b048402982d727062fcc5e9805d193500060268c45005e32240908b91017e000463a813f195e00d40dd822f0452325c62f81d3244e17dc0934035806a06cc62f802d276506ee02380dd0242014c2e185c10ea21d043c587e9073e12dc16b8bf3037301746ca41b3806a00c462f838d175504fe1b7845d084a04fa000c223000102fe0178c89009a311406e812100a62e4403083c5195e0dbc910845d084a33042c7813f18ea02fc07a413fa68e17e40ec914f021903d62e285c1036501ee0178c89009a311406e80530b8a170403b807b043e04fc66281d718ea00041e28caf06de488407a41b383fe09dc654413f843e037402983d3000231d411c8c9703c21fb43c4800b0375000606e80530b8a17040008bd3035203d66608ca90b1e09dc0ff80bf8f3e070a000c0450b8a170413c81ff0f321e743a08763000202ea052c0890e7101361ee8b3701e6065c619821f02a600bc64485c50b8206746548bd301a609ec68987630f3a1fb40ff8c7504723cbc64b81e1198900be2e285c1005e0f7407a80a5192e01346228153166e06e46dc821f198a31d405f8cb703c2215c3cc820105ca32a205fc0bf0b6648da026c02f014a325c090804d05ae2fcc09f8cb702e608f40aac2d518bd04fe0db859b027e32ea0a5c68f198904fe27b809d0121013601780a5192e02fc65b859b009902fe0ab81730372087c11e8cc5040a317a052c243017d013601784b7009a01f41e98cc5025e06e203ec0530a05017e04e8cba809b13dc01783dd00be052c25b8053104e2084878883b0fd21e240f08cc5009a016c0e2404d97e6052c0db802f0b861704026839f01ae32bc16a8bab06de0e3462f405f896e03d40298151042206e40408c97198a087c11e8c5f040a32dc1e980a503c101760c28179175630cc9d58cba805f04fc64b805f188a017401784b700fa052e3fb8bf3030a05e45d58c33197603b4647407d988a32cc65b8599079e037c026ccb7188a014c28190f10f1223fa017c02f17a6010409082d717e600cc02f8c451966017465b8599079e037c09f8c9700a643e402993b10e9e3314115822518be559c63a402f82420b5c5f9805f188a32cc02e8cb70b320f3c06f813f192e32a40a5813900fa01340d48caf031a0dbc8c88177005e0324509414b80660484014810919ae30cc63a8179008a089470641198b8a170c09c80f90e721e140de405d80be311409f8c971966055c1ef805d198a091472881b317a603b45d585110b8612dc26a84d9198232bc6b2876926b501760ab80df0242014c2e285c304660f4408c8c5f047a020460e80ed17a62eac02080310bae021402e873901f204e208cc233024200d402e814a80bf04fc64b812102aa32dc1ef81fd0232017c66284fd047a317c102814b85ae052a102c0350b8216fc02b805d07361fc20aac0f102a604fc64b8cb300a60f3c0aa8db9010231d410f8245047a01146628c5f03c200d442f806301aa09520aac5c307c20f546628caf03c2215c3f493c1033e3302026ccb71966166406f81a90346330461984b902f201320a7d2af195d04fe1218155062604860298121196e04fc63a823702aa32a41028cab0fee2fcc0a7821f044e088c6628c89036606e407880e701da32cc6228bd3175616640c2827f0531053e3fb8bf3006608146558237027e31d40228121196e0b8c02985c50b8208043d0820d047e094c64480bf1966) (ReplayFast.packedGroup 6 0x20c65d936d175602140438bd3034e30ca01bc001182a03ec1e784bd0b1615d201ac0031956000460a84b7097e4c846574005996600d427b80048013170c2e084bf073d00160db805e8007170c2df8005000632dc1e5825707022fcc2058cbb001232cc2068bab1862311404e80358b320242004c003196e000460a85c1006a30cc07f8009006e32ba01ac005000632dc12b8bf3006a056462285bf0b860f2c65d8381081602742a08527012200ee2c78cc0801300140018cb704ae2fcc01a8159188a170c2df83cb0702102c0008c1500760c747578bd30882116c004403b800632dc1e58cbb000230542c485a3049a330201bd33108e200ea01ac005000632dc12b811f17e5002666084bd215d000e0048cb307c6000c62281612295006e0aa8c96800700246598035001232cc1f18003192e058c28a40039976170c2df800500362eac01b840b07020f3466280091966106c8ff8bf317220b5462f8683000500de06b80091966000460a91ff17e603ec01b8041078232bc18e8bd306fa286200dd1ff17e60024659805d07c600dc02993ab0856006c6198441008a01041e08caf063a02f45e9404180ba000460a804300a622fc0208c890466052a022c67317220374644868d0251010602e8001182a010c7064009a3fe2fcc00285c30b7e0f241c0840b081a32ec5d58009192e00a4622859d01be170c2df800507920e042068bab081600dc0008c15008622f464495cd186605e499583091b4d00262e185bf000a0f241c0840d175632ec2058009188a00a607585af26ce1504229850a8013058c2e185bf000a0f241c0840d175647fc5f98cbb0002305406f8009198a0f9c0e4824726d214546db8cc1096e16245e98449138211f43bb40098b8616fc00283c9070210345d591ff17e600dc2058001182a03ec02180530b8a170c8f98bd3001202cc90f808318661cec0bc87870ec2337a004c001182a03b49a48c890b1208c402840058fca1f7c3f087a10ebe1e1c0028c4500120efc030805b07960f241e683c1196e32cc6628caf005232240dc8bf3005e03a40778bd317560a8c9aa827504f2110463a93b9005a13a2017c001182a17142e0815d03f62d4464b8abb18e900a600483cd198a0f243478cb2801300a45f9800923fe32da014c0370fb6002465b87df0ee21fa40008c150086014c2e285c30b8203ec39c886d096e00bc031802900222f4c6448085175603b40208c97017207ac65983d9195e111c1ce4041800230540378ca8805f001462280dd01ae037c6448bab196602e464b8cbb05aa10ac7948c5e8053000460a886d096e010c02980630022322465480e70002305498982e301f624441768c9718ea0a2c4a49263198a08b462f4011845e08c40a44009800a31143ed876f000230540048bf301f612bc0058116801317040008c150fbe1fa401d8caf006e1f6c0028c45002230cc3b8875f0fca20ec0218053005201d40ad8c9703c233140178063045608941178c5f18ea32240e984e904ea0a2c6548bd31222002405d403b897e3a72017c0d722ba2eaa014c0370fbe1f6c0028c45002240c461940118ee2000460a804300a617142e18a1101fe132425b84bf02461ce46608caf05c6020c044808717a62eac23380e3019632a40d88c75051641246448cc501ba08c40314005806e00a40028cb7095e2fcc0ac9031002230ca002c7e50f4200bc3ed8037000230540218053000a0334078806319120154114813d18e9001601d8cb302c21f943d0802f0fbe1fa401b8001182a0104657938f000a3302020c7db0fca000460a804300a617042df83d914fa087c03180d501c22f4c6448e510736331201dc16107c6452a017c001182a17041e583c9079a0f0465b8cb3198a32bc0b080f303ae092c5bd8c75192e391c62f40298fb61dbc0008c1500522fcc005922c80531f7c3b880370002305402180530b8a170c0ac924f01f2040c39c8c3301122f4c0728005024a048c6608ca909820b9c17684bd195e325c63a8cb7047229f2008c7df0002305402185c50b8603fc39c8089010e2f4c8938baa800b000460a80430b8a170c0cd81a118662f4c07f80a4800300140008ac317e5000600281971866054c0008cab006e17142e180fd033a2f4c02080890e721cec3ef876104ae32dc65d85af002248dc0a183d919664cec6574011800232ac2e18037000a065c61980fd033a2f4c02085c501121ce43ef8257196e00443f985c1096e136474e8cae800b000465580370b8a170c62287f717e6001466081a9034a2f4c619804101a2022407e81790e721e146ca4005800a16546224005828200a461981a503462f4c0008cab000a32dc1e58c4500a607743f087871cee01740c68090805300046558005196e0f2c62287f717e612bc0ee9239248900166228001195600dc090805302ae001416b8d5717e630cc0bc8029198206a45e9804101a2022408c402982ae04840028d571866311416b8bf302f204e4014802b000232ac01b8053005e32bc1da83d90882076c5e993830186032465980810792037c10f8b53008a2ddc63a402f80a6170c2e083c11976050c6598147088a4c543c24005988a000465585c30b8216fc25b84d509b2330465783c101621fac3ee87e10ec620dc1c0840b000a30cc0178bd3195200ec3918562807732bc22084451966))) (q (q (ReplayFast.packedGroup 6 0x9e008823912ca0bdc10d953b277d0076008819d0012071c0e5828f12ca0bdc00e4015833a065c0cf81cd0012071c0e5835900161fdc013805b051e00544ab405b8016060404888891202163401a89811e4e156428580b713360bbc6f6857d0aa6019201ac6571b5a121c01a4015804e07340058181001206741ac87f70cae065c0cf81cb00ba016c2bb8f2515320b5400a405d8ab204b42858f651f0a09e46f6405b8122017402f82791be216344c0805b1bd9017e0488f890b1a260402d8f8480bb02447b4858d13023d9402dc67300b607ca013c19f0e5e009a02dc2410d25015e75c8dd704ee378202ac6590871010e0218daa80a702742de40518df64192027d5d9015a09c2026cf691f1209e46f8404782d2064a00bc0172a3d01162d681f480831a7409d403b8d9a023a008c01106c100de24f8f4a806b19cc714401186c600260088009004e52ac005896680130024019c6a90275009e0e6802e80130d6c01392f12046429c9f682a706ba0024018c8b900160252013c011039a009c017c00b0035009ea55928b0016256c013818312d100a60278090804f256c4b4833d12890046978800b005e002c008819b032e0b8c1ad835d004e00a4951817502760a9c47a8cd512a602a2013c00b004d00460058011004e00be864928b13365424a8e89a1054e26c44c287c112ad009e1ad802720460d6c1ae8008804f073400dce63012100461ad800b00360044013832d11ea26da008c35d06b600a4008819f030206b4054401b80160b8c00d4011854e0042014c2a70e5e0042013d05b03361db2008c95711ea0042004d0a70011006e1ad828720fe0a9c815813312ae4324008c34d12e100162618004801f2d9c09d400985a221ca002cf6709863a4c1758f988007108ca4e90230a9100060008011000a07d465d4001800230540048bf301f6004465b802904d21dcc0018cab000a170400d8441001e32bc01893a91755006e2e185c5000230540048bf301f6006c021873b000632ac00283dd06e62eac0428cbb17a6108c9d14011802200245f98005006e311402e80271756035c0198caf0002305402985890b4e06f4660878509823532008c005005e00445e98003195600d471f4037805e000c6558005266600d62118cba805f00140088bd3006632bc0008c1500122fcc2e185c10882118466084c107461fcc3bd886c8023170c2e28001182a00245f980fb0036010c0138bab010a1cec3b987610e7200cc657800500a600bc4369313054612dc1cb82e304ea21440fb8c7524c6317c008822b191202e464b402f800230540048bf301f6006c0218027005e2eaa019c003195600149d28cba8063000460a800917e603ec00d80050086110422f8bd3005f033c0428044804f000c65580050bfa009c002800326a232aa004d1ff000a000c6558001182a014c65b80291976108c9d29223195e00ac1e28009249e1fa43f98c4510421dec5088c33013a15042818527007500a625b8005000632ac0008c15097a12fc66081cf195d006e0018cab000a00cc5f980311756006c65b84270b8224c40008c1527523ce46578ccb097e242200dc0ef07ba05744878080800b001465b801b0066094200dccb30052311406f8005196e000c6558001182a014c2e18041175600dc6608593005e2fcc07d8185037a1e143c587e90ee2202c64e92e1195e12dc00d402f806a00ba01bc037034e00ba020c02f000632ac01b80e3191e32ea00dc36f23224d8c220840b08f633149129369003500de0178cb3000230545e9803517e603ec0208085175632ec0028cb71966000c6558001182a10bc6479363195e011c26084b71982168480c4035800a4a7465b402f9966000460a8c3301fe00bc5e98089008100be619802f0106021c5d580e3000600d4655402f805231140008c1501fe000c655804300a617142e1873b0f0e00bc5d580e3011a00d69b58cba805f05ec8274029800632ac0028cb707be32cc0008c150086014c2e285c302c200dc61980ff00522eac01880db010e1cec39c8757009a2f4c0728081043e00bc3a58bf3078600d49b9404d8002305407f8040805f170c2e28001182a00dc61980ff00522eac0188043010e1cec3cd8cb301b6000c6558005196e0f7c0298077043e1d2c01783d1198900a60018cab000a32dc65d842f005100de0018cab000a32dc1ef8001182a00dc25b92370b5233042608caf232206641b84037800230549ef8bf301f600cc02185c50b8621b43b987770e7601340288bab010a00da028c0031956001465b93df17e600cc1ef8cb30002305402180530406066410f8bd301aa1d42026c0031956000460a8cb3000a32dc9ef8bf3008e32bc9b1840b06de21b43b987590ef21e542df83d1198a07f49128c8918be079c9ca8baa808f170c2e087e2806f06645e9403588164d8c6574005800a311465980031956000460a804300a617142e1803717e632ec9ef81e3249e30cc5d580f90062021c39d80410ee62f4c0928001182a12f401a8cc0808303540018cab0002305402180530b8a170c39d80450ee611042238125195e12dc8c84037800632ac0008c15008600cc07d80371982010425b84bf006a32bc5e9919101aa11040228089033630ca022c5c50b862ce2020c0371982000460a80fb0066000c65580430b8a170c43687730e76) (ReplayFast.packedGroup 6 0xae00389ac805316dc10585b8804f001c2a3402587e6206c44688851242062a00ec01d004a4a2c0058182804b0cfc010c33d129d00763868589003a00a415b8275062a3904399870d015e05bc795401da9561ccc0f84017903e26c200ac1cd0095003e0a281d1262500362a58995039a004c2db40078016001c00791490d723fe40488015008206044c8896f134200344db801d0dca024c00b89b0803b15441588037083a0082007c015000e0104199800b030226444a7896f134226dc90686dd093e0ac4127800f02ce0074048916d0a7e073435986bb0dbe26ac2df864d1492259cada9459278605f42b888690412261200ec00b002a2684003804112de0ccc0c089b7001e059c00680250126007405540258aa2347c010d50312ad007600181b4801f253c4b7824f056226844c883210faa20cc0078eb70121003e4b7894f1322197c8b6853f0dbe003c1f5817e802b001c020865f220e459429e83fb06661ae436f8ffb02ce002c007c96f129e26ac12782b106421f4c88587a91fda498401f4007800e0054005896f001e00942b2813a802b001c00a85170276002c4b74015800e0054005800712de0d2404882190019005609d8ab6800f002c4a7800b030226dc4c881070ca6093c18a82b1066a1b7400389ab0f2e0dfc0f285d51086212c227900f0f5a1f0c3bf93db2bb20b7c1a881130f8d001e19a800b030226dc00389a1020e093c18a91870a76024400684010dbe196c3298705002a1dfc3e987a9003a077c1368021280e0754339810c80430a6c1108e9a803b41aca4d936307c223b4010838a802b15ec20086df0cb6025404d8187049255bc0a68fdb2935001e28b8007230e150400a8107049e0ac48c3902306660fbc329801d030226444db8045093e1b7447292791361007612786df0cb6148c03680990fa6198414d8beb08ea016200ac00b129d001e00a8007003a253c1588047101e065464089da803b005400e818112ee26ac4db85bf06fe0fbc325824f093e1c0c3cb81e500d2210c937872510c100761278015093e110c0c48aea802b002c4c84007802a001c4c8833b13dd00564d5833b1409001e19a894f13b6001ca15400d801a00cc4b7400d801a26140c089b70cd2264445a88b1056200544bb910722ca14f419986b90dbe3fec4a789ab02ce093c2df81e50c9a0c8446a8e310fa6044c1fa910b0f52013c2e98fed229a57643ad83cd04621d3a00ac94f001a26141f6847708160c540c089b70aae264432b8589016a103c04d809513560284852916b0c2626c4757860301ee07e4a65899a801b0034158813b0cae16244c28181134226444db9495105e20cc0c78095013602845b489b0801b04ec4b74003802a15e4945800d0006073400481c7022200ba00ad28b039a00bc00e800d2516009c00181cd0012071c0e59023212e4bc40f6800b020a25bc0d08015129e26ac01893e2803b4a2c013801d251600340e684f30d4e00ba013c1cd027600ba00ec1cd003a024400589911342259c04d8322803b4a2c0f8400d839a002c048928b1cc6009c10b800d0342152c005928b066600240e381cb06920054a9d801d12ad009e00681a10a960734005809125160ccc00481c7039600544ab8e630692195c43c801d936e25bc50389b0801b07340058359000600240e3801d0692009c32b803900fe21e48d6928b020a0244276800d006a108489b8dad026a0c7408e400d89da26141db9051005600b408d800d136e155c04d89008073000c0048039042d009e0e08bfb00a100760e6800b01224a2c7314015851e016c69b4003839a00240cf819d0006005400e8137009a4a2c005828f12ae009c09a8b89130253943a44027830204d45c4813a803b0734048819d001200541478003032e067c013804d0016255c02b805d132e00745c4803b0d7e266c17e855506b225c418b804880bb067c216401d8122265c90a801c80af354c756827f1b5d01360ce8009002a0a3c001819f0099009e0ce8009002a0a3c001819f004e013602b81e8804f071c09c810b039a000c0cb819f00161c8c397899d001601340484015833e1cbc00a8027033a00240e381cb00ba4acc02f806722d61834109405f818a0d2a02ec1cd001600540138003026a0d240174015804e0d64001819d033e073400481c7026e10b4048800b0fee01744ab8889005e266c01a801500be09ec1ff405f9bca368c16a8dcc80bb009c17c819d032e00240e381cb28020d2c8b5805b83ae2492013c02705ee0042013c19f004e017402d80270006065c0cf80090396017c10a82390021017e9318d6d0586098202dc027033e016c02ed19b2352004202dc027000606740cb819f039a00240e381cb249a498c3fb800b12ae0b4c13d805b043a01744c08b8902690176a608139013e042c90a405ba4c635b41618096804f071c0e5802712ca0042026c09f0aaa154c0264027804e0042026d215130d009e0ce800900fe01ac060953b040e4efa001c00b000500764cd80158aaa577a001c19f0e5e00240ce8015003a255c0e581c7032e0734013805d002a00744ab819d0012072c0e3819f032e07340488027009a1d242c8858d002226044cb8d330882016c0018de71bda37ac0f9823f120a09944a7405b80123e148d681f28007354c13c80d31eca3d8c905800309b21d8c7af88f31ec1)) (q (ReplayFast.packedGroup 5 0x259c250892d1df20c444bb81ef0cb2003c0048053007a261430184f7002d004e009800105c6000c01c81cd0022003419986d7125a25dc004849126ee014a009c0071341000e001800100261842000c9b724ee024400a896f0002458c00e4015802a26da003c5691712001a008c00527c9001e0058001251600ac0008013000d003e00286732a9900360029132801354fc002c00b0042001c005800900260004385827d004a0034002955f003215c401381af064e0452006c025001a002c0048013000209f415481570046043c8af83df07ce029caee8055004e00a48388331058a04e2002c00b00420024012800d23fe0a9c15482ab296205b4008937900763f1c7808c7d1cbe3a4c06f8889000a003a008c009054e0aaca58816d0016004c0008025001a47fc2c487d922be032c68680110816388403c81eb281e22243a98ed1037e1e2c405847f07863e8479e82d51ccd004600482ab054e002c00980010fb2032c0d5800d04fa0aa4016801b0d0a1a2c008801f060604aa016c2ab054e002c004801300021f6406594b102da010c012915f1a1a0af400691ff0b120aa4053813109624a9c00f82fb1c6e00b444494431a2e36fc3c98ed0804b003415382a9001212242d381732b25003600580090026000413e8021054e255c04e815f001a261401b894f004a2682014c157034a00a2008c2a90556006c008402b80060002010d28b002a0006000899a80330aac33980090ae216ec0b881eb0021000601089b70042001c00c86e712de00ac24889850cd2157c01b894f12ee0cf40008899008900064b7894f049e1c0ca19802f000100ae00c86e712de1c0c01f89850cd2157c02080350062093c32983ed008a2264a1994610b7e00cc93c802a808b25bc20e8957005e54da020c6690e06028c4a78977067a093c020888d23762642020c3ed286651842df89b124f226aa01fc7032a86255c4a183510cd600dc45a88b1129e261419e865129aa26f444a87cf29860c6c1f9808b07e20aec15c873f0efa05aa00cc0370032255cae1801912ae25bca818489214a19544a789a112ee26ac19e86d2803325bc4a7865106a20062010c037096e25bc0108182803b00744ab401380260592011c0230fb204e201dc0d9136d00e6005899a802b443c01c8d39007600e433e86f50de600fc2b98015039a551479d403f807600e433e86f50de615cc00a81cd10ee564c1b3403b8cfe00e6a8e800b134200ec0058091006e00e437182af0dae0644063403b80161bd44b3403980161bcc4cd401b87ce058c0404007800e006a01bc007136900d600389508067001c4d94031800e25e2017c0070695) (ReplayFast.packedGroup 0 0x2c01b80010c22001c0018001002600140e68011001a1b5c19980391342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29061 : (runProg 6 (evenMask 217) (s29061,get4 s29061 0) p29061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h26 h46 h60 h64 h78 h79 h86 h90 h95 h96 h106 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R (R Z5175 u60 60) u86 86) u124 124),Z941,Z941⟩,⟨(R u117 Z1911 117),(R Z6153 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,Z7048,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,Z5494,Z1151,Z1151⟩,⟨Z2058,Z6430,Z2058,Z2058⟩,⟨(R u117 Z2848 117),(R Z7206 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5717,Z1391,Z1391⟩,⟨(R Z2266 u60 60),Z6716,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7457 u46 46) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z658,(R Z4851 u78 78),Z658,Z658⟩,⟨Z1735,(R (R Z5854 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u79 Z2445 79),Z6869,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3456,(R Z7653 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R Z5232 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z6214,Z1959,Z1959⟩,⟨(R u53 Z2728 53),(R Z7073 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3890,Z228,Z228⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5539 u60 60) u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R Z7298 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,(R (R Z4663 u60 60) u124 124),Z493,Z493⟩,⟨Z1472,(R (R Z5744 u60 60) u124 124),Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z6742,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u64 Z3220 64),(R Z7508 u46 46),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1790,Z5974,Z1790,Z1790⟩,⟨Z2481,(R Z6897 u46 46),Z2481,Z2481⟩,⟨Z3505,(R Z7714 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z5290,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z6302,Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z7107,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4242 u60 60) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1277 121),Z5575,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6557,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z7356,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4726 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u26 Z1517 26),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6780,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3327,(R Z7562 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5072 u86 86),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),Z6018,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6941,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3569,(R Z7777 u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z5430,Z1087,Z1087⟩,⟨Z2012,Z6362,Z2012,Z2012⟩,⟨Z2806,(R Z7142 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4416,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1314 26),(R (R Z5677 u60 60) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z7428,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4804 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5814 u60 60) u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2423 u15 15),Z6819,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3384,(R Z7598 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u26 Z869 26),(R Z5139 u86 86),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u68 Z1860 68),Z6090,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z6979,Z2608,Z2608⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R (R (R Z5184 u60 60) u86 86) u124 124),Z950,Z950⟩,⟨Z1919,Z6162,Z1919,Z1919⟩,⟨(R (R Z2692 u56 56) u60 60),Z7056,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,Z5501,Z1158,Z1158⟩,⟨(R u120 Z2064 120),Z6453,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2897 120),Z7238,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4609 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z1396 26),Z5723,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2275,Z6721,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7474,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z666,(R (R Z4859 u78 78) u106 106),Z666,Z666⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨Z2454,Z6875,Z2454,Z2454⟩,⟨Z3471,(R Z7657 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5257,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,Z6226,Z1964,Z1964⟩,⟨(R u53 Z2735 53),Z7079,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,(R Z4006 u78 78),Z248,Z248⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5549 u106 106),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u121 Z2126 121),(R Z6533 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z7304,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4682 u60 60) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1495 u95 95),Z5752,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2328,Z6748,Z2328,Z2328⟩,⟨(R Z3258 u128 128),(R Z7518 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4888 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,Z5986,Z1797,Z1797⟩,⟨Z2487,Z6910,Z2487,Z2487⟩,⟨Z3531,(R Z7727 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z5298,Z1018,Z1018⟩,⟨Z1986,(R Z6314 u95 95),Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z7115,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4350,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u26 Z1290 26),(R (R Z5585 u60 60) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2215,(R Z6570 u95 95),Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4757 u78 78) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1530 96),(R (R Z5793 u60 60) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6787,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3341,(R Z7574 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z791 79),(R Z5100 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1831 4),Z6042,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6950 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3585,(R (R Z7791 u46 46) u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3808,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R (R Z5461 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2024,Z6378,Z2024,Z2024⟩,⟨(R u53 Z2820 53),Z7158,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4482,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1348,(R (R Z5690 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2235,Z6646,Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z7439,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z609,(R Z4811 u78 78),Z609,Z609⟩,⟨(R (R u96 Z1658 96) u128 128),Z5822,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2431 79),Z6826,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3390,(R Z7602 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z894,(R Z5147 u86 86),Z894,Z894⟩,⟨Z1865,Z6110,Z1865,Z1865⟩,⟨Z2623,(R Z6997 u46 46),Z2623,Z2623⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5214,Z958,Z958⟩,⟨(R Z1946 u46 46),Z6186,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2704 120),Z7062,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1177 u95 95),Z5521,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u120 Z2070 120),Z6474,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7260 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z436,Z4626,Z436,Z436⟩,⟨(R u96 Z1426 96),(R (R Z5729 u60 60) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6727 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3203,Z7480,Z3203,Z3203⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1763 u106 106),Z5914,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2462 64),Z6886,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3489,(R Z7697 u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z5266,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1969,Z6250,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z7087,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4037 u60 60) u78 78) u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5556 u60 60) u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2157 u46 46),Z6542,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2929 57),Z7332,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4697 u60 60) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5765 u60 60) u106 106) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2344,Z6766,Z2344,Z2344⟩,⟨(R Z3263 u95 95),Z7528,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R (R Z4895 u60 60) u78 78) u124 124),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨Z2495,(R Z6923 u95 95),Z2495,Z2495⟩,⟨Z3540,(R (R Z7737 u46 46) u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z5306,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2002,Z6330,Z2002,Z2002⟩,⟨(R u53 Z2762 53),Z7131,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4368,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1299 26),(R (R Z5660 u60 60) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2220,(R Z6590 u95 95),Z2220,Z2220⟩,⟨Z2946,(R Z7407 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4766 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,(R (R Z5799 u60 60) u124 124),Z1568,Z1568⟩,⟨Z2404,Z6791,Z2404,Z2404⟩,⟨Z3355,(R Z7579 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z6058,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z6964,Z2581,Z2581⟩,⟨Z3593,Z7821,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1101,Z1101⟩,⟨Z2028,Z6394,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7167 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4510,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,Z5700,Z1367,Z1367⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z7445,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4825 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1692 65),(R (R Z5835 u60 60) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2436 79),(R Z6844 u46 46),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3422,(R Z7634 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5156 u86 86) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u53 Z1883 53),Z6126,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2644,(R Z7006 u95 95),Z2644,Z2644⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5221,Z967,Z967⟩,⟨Z1951,(R Z6198 u95 95),Z1951,Z1951⟩,⟨(R u53 Z2724 53),Z7069,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1181 u95 95),Z5531,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z6494,Z2078,Z2078⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z7287 u46 46),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4640 u60 60) u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1458,Z5737,Z1458,Z1458⟩,⟨Z2306,Z6735,Z2306,Z2306⟩,⟨(R Z3207 u128 128),(R Z7492 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4870 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1782,Z5961,Z1782,Z1782⟩,⟨Z2472,Z6891,Z2472,Z2472⟩,⟨Z3498,(R (R Z7701 u46 46) u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3754,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z5283,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z6270,Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z7092,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,(R Z4046 u78 78),Z281,Z281⟩,⟨(R u57 Z1253 57),Z5564,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,Z6550,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z7340,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z543,Z4706,Z543,Z543⟩,⟨(R u26 Z1507 26),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2376,Z6773,Z2376,Z2376⟩,⟨Z3317,(R Z7536 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z773,(R Z4903 u78 78),Z773,Z773⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R Z2504 u128 128),Z6934,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,Z7756,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5422,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z6350,Z2007,Z2007⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7137 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1308 26),(R Z5671 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨(R u57 Z2954 57),(R Z7414 u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4783 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1644 96),Z5806,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2412,Z6803,Z2412,Z2412⟩,⟨Z3373,Z7589,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z5130 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z6074,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z6972,Z2600,Z2600⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R (R Z5485 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2034,(R Z6414 u95 95),Z2034,Z2034⟩,⟨(R u117 Z2844 117),Z7197,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R (R Z4542 u60 60) u124 124),Z387,Z387⟩,⟨Z1381,(R Z5709 u106 106),Z1381,Z1381⟩,⟨Z2243,Z6682,Z2243,Z2243⟩,⟨(R u121 Z3040 121),(R Z7449 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z653,(R Z4847 u78 78),Z653,Z653⟩,⟨Z1706,Z5842,Z1706,Z1706⟩,⟨(R u79 Z2440 79),(R (R Z6852 u46 46) u95 95),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3428,(R Z7643 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z924,(R Z5163 u86 86),Z924,Z924⟩,⟨(R u117 Z1903 117),Z6138,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5176 u86 86),Z942,Z942⟩,⟨(R u117 Z1913 117),(R Z6154 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,(R Z7049 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1153,(R (R Z5496 u60 60) u124 124),Z1153,Z1153⟩,⟨(R u120 Z2059 120),(R Z6434 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2891 120),Z7217,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4586 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u95 95),Z5718,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2267 u60 60),Z6717,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7458 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z660,(R Z4852 u78 78),Z660,Z660⟩,⟨Z1736,Z5856,Z1736,Z1736⟩,⟨(R u79 Z2446 79),(R Z6870 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3458,(R Z7654 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z5233,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,(R Z6217 u46 46),Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z7076,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z236,Z3891,Z236,Z236⟩,⟨(R u96 Z1213 96),Z5540,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z6514,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7301,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4664 u60 60) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1473,Z5745,Z1473,Z1473⟩,⟨Z2321,Z6743,Z2321,Z2321⟩,⟨(R u64 Z3221 64),Z7509,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4882 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z5977,Z1791,Z1791⟩,⟨Z2482,Z6898,Z2482,Z2482⟩,⟨Z3506,Z7718,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z5291,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,Z6306,Z1981,Z1981⟩,⟨(R u117 Z2751 117),Z7108,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4252,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),Z5576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6558,Z2210,Z2210⟩,⟨(R u121 Z2939 121),(R Z7358 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4751 u78 78) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u26 Z1518 26),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6781,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3331,Z7567,Z3331,Z3331⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5088 u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3570,(R Z7779 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5449,Z1088,Z1088⟩,⟨Z2013,(R Z6366 u95 95),Z2013,Z2013⟩,⟨(R u53 Z2817 53),(R Z7143 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4418,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5678,Z1341,Z1341⟩,⟨Z2232,Z6634,Z2232,Z2232⟩,⟨Z2999,(R Z7430 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R Z4807 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5815 u60 60) u124 124),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2426 u15 15),(R Z6820 u95 95),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3385,(R Z7599 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z877,(R Z5140 u86 86),Z877,Z877⟩,⟨(R u68 Z1862 68),Z6094,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2609,(R Z6983 u95 95),Z2609,Z2609⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z952,(R (R (R Z5190 u60 60) u86 86) u124 124),Z952,Z952⟩,⟨Z1924,Z6174,Z1924,Z1924⟩,⟨(R u120 Z2693 120),Z7057,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1161,(R (R Z5506 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2065,Z6462,Z2065,Z2065⟩,⟨(R u120 Z2898 120),(R Z7239 u95 95),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4610 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u26 Z1397 26),Z5724,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6722 u95 95),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7475 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,(R (R Z4860 u78 78) u106 106),Z669,Z669⟩,⟨(R Z1760 u106 106),(R (R Z5866 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2459,(R Z6878 u46 46),Z2459,Z2459⟩,⟨Z3472,(R Z7682 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z5260,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,Z6234,Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z7083,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,(R (R Z4010 u78 78) u106 106),Z249,Z249⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5550 u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2128 121),Z6537,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z7311 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z523,(R (R Z4683 u60 60) u124 124),Z523,Z523⟩,⟨(R Z1496 u95 95),(R Z5753 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2330,Z6749,Z2330,Z2330⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7522 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R (R Z4891 u60 60) u78 78) u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1799,Z5989,Z1799,Z1799⟩,⟨Z2489,(R Z6913 u46 46),Z2489,Z2489⟩,⟨Z3533,(R Z7728 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R Z5300 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1995,Z6318,Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R Z7119 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,Z4352,Z330,Z330⟩,⟨(R u26 Z1293 26),Z5586,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2216,(R Z6578 u95 95),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z7367 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4761 u78 78) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5794,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2401,Z6788,Z2401,Z2401⟩,⟨Z3351,Z7575,Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5101 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1833 4),Z6046,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6952,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,Z7797,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1097,Z5462,Z1097,Z1097⟩,⟨Z2025,Z6382,Z2025,Z2025⟩,⟨(R u53 Z2821 53),(R Z7159 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4490,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5695 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨(R u57 Z3013 57),(R Z7440 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4812 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,(R (R Z5825 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2432,(R Z6835 u46 46),Z2432,Z2432⟩,⟨Z3413,Z7613,Z3413,Z3413⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5148 u86 86) u106 106),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨Z2634,(R Z7003 u95 95),Z2634,Z2634⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5215,Z961,Z961⟩,⟨(R Z1948 u46 46),Z6190,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2705 120),Z7063,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,Z5523,Z1178,Z1178⟩,⟨(R u120 Z2072 120),(R Z6478 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7261 u46 46) u95 95),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4637 u60 60) u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5730,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R Z2293 u124 124),Z6732,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3204,(R Z7483 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4867 u78 78) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1764 u106 106),Z5954,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,⟨Z3491,(R Z7698 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z5267,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1970,Z6253,Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z7089,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5557,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2159 u46 46),Z6545,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2930 121),Z7333,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4698 u60 60) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,(R Z5766 u106 106),Z1500,Z1500⟩,⟨Z2345,Z6767,Z2345,Z2345⟩,⟨(R u64 Z3267 64),(R Z7533 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4896 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1808,Z6002,Z1808,Z1808⟩,⟨Z2498,(R Z6928 u46 46),Z2498,Z2498⟩,⟨Z3545,(R Z7738 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R Z5310 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2003,(R Z6334 u46 46),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z7132,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4374,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1300 26),Z5662,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2221,(R Z6594 u95 95),Z2221,Z2221⟩,⟨(R u57 Z2951 57),Z7411,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4767 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1571,Z5801,Z1571,Z1571⟩,⟨Z2406,Z6796,Z2406,Z2406⟩,⟨Z3357,(R Z7584 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z5113 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z6061,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,Z6966,Z2582,Z2582⟩,⟨Z3594,(R Z7833 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1102,Z5473,Z1102,Z1102⟩,⟨Z2029,Z6406,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7168 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4514 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1369,(R (R Z5705 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2240,(R Z6674 u46 46),Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z7446,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4839 u78 78) u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1694 65),(R (R Z5836 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2437 79),Z6845,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3424,(R Z7639 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5157 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u53 Z1885 53),Z6129,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2645,Z7009,Z2645,Z2645⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,Z5224,Z968,Z968⟩,⟨Z1952,Z6202,Z1952,Z1952⟩,⟨(R u53 Z2725 53),Z7070,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5532 u106 106),Z1182,Z1182⟩,⟨Z2083,(R Z6498 u95 95),Z2083,Z2083⟩,⟨(R (R u120 Z2911 120) u128 128),Z7294,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4646,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1469,Z5738,Z1469,Z1469⟩,⟨(R Z2316 u46 46),Z6736,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3208 u128 128),Z7501,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z735 79),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R u64 Z2473 64),(R Z6892 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3500,(R Z7702 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z5284,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,(R Z6278 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z7097,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4142 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5569 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2195,(R Z6553 u46 46),Z2195,Z2195⟩,⟨(R u121 Z2934 121),(R Z7344 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4708,Z546,Z546⟩,⟨Z1508,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1508,Z1508⟩,⟨Z2377,Z6774,Z2377,Z2377⟩,⟨Z3319,(R Z7537 u95 95),Z3319,Z3319⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5058 u86 86),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1816,(R Z6013 u46 46),Z1816,Z1816⟩,⟨(R Z2505 u128 128),Z6936,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3563,Z7760,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5424,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,Z6354,Z2008,Z2008⟩,⟨(R u117 Z2784 117),(R Z7139 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4410 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u26 Z1310 26),Z5672,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2225,(R Z6614 u46 46),Z2225,Z2225⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7419 u46 46),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4799 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1646 96),(R (R Z5808 u60 60) u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2413,(R Z6809 u95 95),Z2413,Z2413⟩,⟨Z3375,(R Z7593 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,(R Z6973 u95 95),Z2601,Z2601⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z5488,Z1137,Z1137⟩,⟨Z2052,Z6418,Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R Z7198 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4558 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),(R (R (R Z5714 u60 60) u106 106) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2244,(R Z6690 u46 46),Z2244,Z2244⟩,⟨(R u121 Z3041 121),Z7450,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z654,(R Z4848 u78 78),Z654,Z654⟩,⟨Z1712,(R (R Z5844 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u79 Z2442 79),(R Z6853 u95 95),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3430,(R Z7648 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z935,(R Z5164 u86 86),Z935,Z935⟩,⟨(R u117 Z1905 117),Z6142,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2660,Z7041,Z2660,Z2660⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z943,(R (R (R Z5180 u60 60) u86 86) u124 124),Z943,Z943⟩,⟨(R u117 Z1914 117),Z6157,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2689 u56 56),Z7053,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,Z5497,Z1155,Z1155⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨(R u120 Z2892 120),(R Z7223 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4593,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),Z5719,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2268 u60 60),Z6718,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7459 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z663,(R (R (R Z4856 u60 60) u78 78) u124 124),Z663,Z663⟩,⟨Z1739,(R (R Z5860 u60 60) u124 124),Z1739,Z1739⟩,⟨(R u79 Z2447 79),Z6871,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3469,(R Z7655 u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z5234,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,(R Z6218 u46 46),Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z7077,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z242,Z3892,Z242,Z242⟩,⟨(R u96 Z1216 96),(R Z5542 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),(R Z6518 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4674,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1479,(R (R Z5750 u60 60) u124 124),Z1479,Z1479⟩,⟨Z2322,(R Z6744 u46 46),Z2322,Z2322⟩,⟨Z3228,Z7512,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1793,Z5978,Z1793,Z1793⟩,⟨Z2484,Z6903,Z2484,Z2484⟩,⟨Z3527,(R Z7719 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5295 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,Z6309,Z1982,Z1982⟩,⟨(R u117 Z2752 117),(R Z7109 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4344,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1280 121),(R (R Z5578 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6561,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z7359,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4753 u78 78) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u26 Z1519 26),Z5789,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2398 u78 78),Z6783,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3333,Z7568,Z3333,Z3333⟩⟩,⟨⟨(R Z784 u32 32),(R Z5094 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1827 4),Z6030,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6944,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3575,(R Z7782 u95 95),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,Z5452,Z1090,Z1090⟩,⟨Z2016,Z6370,Z2016,Z2016⟩,⟨(R u53 Z2818 53),(R Z7148 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4470,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,Z5679,Z1346,Z1346⟩,⟨Z2233,(R Z6638 u46 46),Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R Z7435 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z595,(R Z4808 u78 78),Z595,Z595⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5816,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩,⟨Z3386,(R Z7600 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5145 u60 60) u86 86) u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1863 68),Z6102,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z6989,Z2611,Z2611⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,(R (R (R Z5191 u60 60) u86 86) u124 124),Z954,Z954⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u120 Z2698 120),Z7058,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5507 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u120 Z2066 120),Z6466,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2901 120),(R Z7244 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4612 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5725,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2290 u106 106),Z6725,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3158,Z7476,Z3158,Z3158⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4862 u78 78) u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1761,(R (R Z5867 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u64 Z2460 64),(R Z6879 u46 46),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3473,(R Z7688 u95 95),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z5261,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,Z6238,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z7085,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,(R Z4018 u78 78),Z250,Z250⟩,⟨Z1235,Z5551,Z1235,Z1235⟩,⟨Z2145,Z6538,Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z7320,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4690,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5758 u60 60) u106 106) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2334,(R Z6760 u46 46),Z2334,Z2334⟩,⟨(R (R Z3260 u95 95) u128 128),Z7526,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4892 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1802,Z5990,Z1802,Z1802⟩,⟨Z2491,Z6919,Z2491,Z2491⟩,⟨Z3534,(R Z7733 u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z5302,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,Z6322,Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R Z7124 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R (R Z4358 u60 60) u124 124),Z334,Z334⟩,⟨(R u26 Z1294 26),Z5655,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2217,(R Z6582 u95 95),Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7392 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4763 u78 78) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z5795,Z1564,Z1564⟩,⟨Z2402,(R Z6789 u46 46),Z2402,Z2402⟩,⟨Z3352,Z7576,Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5104 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1834 4),Z6050,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6956,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R Z5467 u106 106),Z1098,Z1098⟩,⟨Z2026,(R Z6386 u46 46),Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R Z7163 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4502 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨Z2237,(R Z6658 u46 46),Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7442,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4820 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1663 1),Z5827,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z6836,Z2433,Z2433⟩,⟨Z3417,(R Z7627 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5149 u86 86) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),Z6118,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,(R Z7004 u95 95),Z2635,Z2635⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R Z5219 u60 60) u124 124),Z964,Z964⟩,⟨(R Z1949 u46 46),Z6193,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2716 u124 124),(R Z7064 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1179 u95 95),(R (R Z5529 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u120 Z2073 120),Z6482,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2908 120),(R Z7262 u95 95),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4638 u60 60) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1447,Z5731,Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u124 124),Z6733,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3205 u128 128),(R Z7484 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4868 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1765,Z5957,Z1765,Z1765⟩,⟨(R u64 Z2464 64),Z6888,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3495,(R Z7699 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,Z6254,Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z7090,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4039 u60 60) u78 78) u124 124),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5558,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2161 u46 46),Z6546,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7334 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z535,(R (R Z4700 u60 60) u124 124),Z535,Z535⟩,⟨(R u26 Z1505 26),(R Z5767 u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2346,Z6769,Z2346,Z2346⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R Z7534 u95 95),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4901 u60 60) u78 78) u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1813,Z6006,Z1813,Z1813⟩,⟨Z2502,Z6932,Z2502,Z2502⟩,⟨Z3547,(R Z7739 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3791,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R (R Z5311 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,Z6338,Z2004,Z2004⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7133 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4378,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1302 26),(R Z5663 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2222,Z6602,Z2222,Z2222⟩,⟨(R u57 Z2952 57),Z7412,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4769 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5802,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2407,(R Z6797 u95 95),Z2407,Z2407⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z5114 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z6062,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,(R Z6967 u46 46),Z2585,Z2585⟩,⟨Z3595,Z7834,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R (R Z5478 u60 60) u124 124),Z1129,Z1129⟩,⟨Z2030,Z6409,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7173,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4522,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1370,(R (R Z5706 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2241,Z6677,Z2241,Z2241⟩,⟨(R u121 Z3038 121),Z7447,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4840 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1698 65),Z5837,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,(R Z6850 u95 95),Z2438,Z2438⟩,⟨Z3425,Z7640,Z3425,Z3425⟩⟩,⟨⟨Z917,(R Z5158 u86 86),Z917,Z917⟩,⟨(R u53 Z1887 53),Z6130,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2646,Z7020,Z2646,Z2646⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5226,Z969,Z969⟩,⟨Z1954,Z6206,Z1954,Z1954⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1185,Z5534,Z1185,Z1185⟩,⟨(R u57 Z2086 57),Z6502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z7295,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4661 u60 60) u124 124),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1470,(R (R Z5740 u60 60) u124 124),Z1470,Z1470⟩,⟨(R Z2318 u46 46),Z6738,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3211,Z7502,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z736 79),(R Z4875 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u64 Z2474 64),Z6893,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3501,(R Z7703 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z5285,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,Z6294,Z1975,Z1975⟩,⟨(R u117 Z2745 117),(R Z7098 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),Z5571,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z6554 u46 46),Z2196,Z2196⟩,⟨(R u121 Z2936 121),(R Z7349 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4722 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1509,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1509,Z1509⟩,⟨Z2382,(R Z6775 u46 46),Z2382,Z2382⟩,⟨Z3321,(R Z7548 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R Z780 u15 15),(R Z5059 u86 86),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1817,(R Z6014 u46 46),Z1817,Z1817⟩,⟨(R Z2506 u128 128),Z6938,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3566,(R Z7763 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1070 u86 86),(R (R Z5428 u60 60) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2009,Z6358,Z2009,Z2009⟩,⟨(R u117 Z2785 117),(R Z7140 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4412 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u26 Z1311 26),Z5674,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2226,Z6618,Z2226,Z2226⟩,⟨(R u57 (R u26 Z2956 26) 57),Z7421,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4801 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1649 96),Z5809,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2415,(R Z6814 u46 46),Z2415,Z2415⟩,⟨Z3376,Z7595,Z3376,Z3376⟩⟩,⟨⟨Z859,(R Z5136 u86 86),Z859,Z859⟩,⟨(R u68 Z1857 68),Z6082,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z6977,Z2602,Z2602⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1140,(R (R Z5491 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z2055 u56 56),Z6422,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2846 117),Z7203,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4566 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u95 95),(R Z5715 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2246,(R Z6694 u46 46),Z2246,Z2246⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7455 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,(R (R Z4849 u78 78) u106 106),Z655,Z655⟩,⟨Z1723,(R (R Z5850 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u79 Z2443 79),(R Z6854 u95 95),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3446,Z7649,Z3446,Z3446⟩⟩,⟨⟨Z938,(R (R (R Z5169 u60 60) u86 86) u124 124),Z938,Z938⟩,⟨(R u117 Z1907 117),Z6149,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,Z7042,Z2661,Z2661⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R Z5182 u86 86),Z948,Z948⟩,⟨(R u117 Z1917 117),Z6158,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2690 u60 60),Z7055,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,(R (R Z5500 u60 60) u124 124),Z1156,Z1156⟩,⟨(R u120 Z2062 120),Z6450,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2895 120),(R Z7234 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4600,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5722 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2273,Z6719,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7470 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z664,(R Z4858 u78 78),Z664,Z664⟩,⟨Z1744,(R (R Z5861 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2448,(R Z6874 u46 46),Z2448,Z2448⟩,⟨Z3470,(R (R Z7656 u46 46) u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z5255 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6222,Z1963,Z1963⟩,⟨(R u53 Z2732 53),(R Z7078 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,(R Z4002 u78 78),Z243,Z243⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7303 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,Z4676,Z517,Z517⟩,⟨Z1481,(R (R Z5751 u60 60) u124 124),Z1481,Z1481⟩,⟨Z2325,Z6745,Z2325,Z2325⟩,⟨Z3237,(R Z7513 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z746 79),(R Z4887 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z5982,Z1796,Z1796⟩,⟨Z2485,Z6904,Z2485,Z2485⟩,⟨Z3530,(R Z7723 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z5297,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z6310,Z1984,Z1984⟩,⟨Z2753,(R Z7114 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z322 79),Z4346,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1282 u90 90),(R (R Z5584 u60 60) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2213,Z6562,Z2213,Z2213⟩,⟨(R u121 Z2941 121),(R Z7365 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4756 u78 78) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1520,Z5790,Z1520,Z1520⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6784 u95 95),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3337,Z7573,Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1828 4),Z6034,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6949,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3583,(R (R Z7783 u46 46) u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,Z5453,Z1093,Z1093⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨(R u53 Z2819 53),(R Z7154 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4474 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R (R Z5684 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2234,Z6642,Z2234,Z2234⟩,⟨(R u57 Z3011 57),Z7438,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,(R (R (R Z4810 u60 60) u78 78) u124 124),Z599,Z599⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5820 u60 60) u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2429,(R Z6825 u46 46),Z2429,Z2429⟩,⟨Z3388,(R (R Z7601 u46 46) u95 95),Z3388,Z3388⟩⟩,⟨⟨Z887,(R Z5146 u86 86),Z887,Z887⟩,⟨(R u68 Z1864 68),Z6106,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,(R Z6992 u95 95),Z2613,Z2613⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R Z5192 u86 86),Z956,Z956⟩,⟨(R Z1945 u46 46),Z6182,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2699 120),(R Z7059 u95 95),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1176 u95 95),Z5508,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u120 Z2068 120),Z6470,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2904 120),(R Z7248 u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4620,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1425 96),Z5726,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6726,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3183 u46 46),(R Z7479 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4863 u78 78) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1762 u106 106),(R (R Z5872 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2461,Z6884,Z2461,Z2461⟩,⟨Z3475,(R Z7693 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z5265 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,Z6246,Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R Z7086 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R Z4026 u78 78),Z251,Z251⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5553,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2151,Z6541,Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R Z7323 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4692,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1498,(R Z5760 u106 106),Z1498,Z1498⟩,⟨Z2342,Z6764,Z2342,Z2342⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7527 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4893 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1803,(R Z5994 u95 95),Z1803,Z1803⟩,⟨Z2493,Z6920,Z2493,Z2493⟩,⟨Z3539,(R Z7735 u95 95),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5304 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,Z6326,Z2001,Z2001⟩,⟨(R u53 Z2761 53),(R Z7128 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4364,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1296 26),Z5657,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2219,(R (R Z6586 u46 46) u95 95),Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z7402 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,Z5796,Z1566,Z1566⟩,⟨Z2403,Z6790,Z2403,Z2403⟩,⟨Z3353,Z7578,Z3353,Z3353⟩⟩,⟨⟨(R u96 Z803 96),(R Z5106 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),Z6054,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6961,Z2576,Z2576⟩,⟨Z3591,Z7806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1100,(R Z5468 u106 106),Z1100,Z1100⟩,⟨Z2027,Z6390,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7164,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4508,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R (R Z5699 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R Z7444 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1689 65),(R (R Z5829 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2434 79),(R Z6839 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3420,Z7633,Z3420,Z3420⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R (R Z5154 u60 60) u86 86) u106 106) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1879 53),Z6122,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,(R (R Z7005 u46 46) u95 95),Z2639,Z2639⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5220,Z966,Z966⟩,⟨(R Z1950 u46 46),Z6194,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2722 53),Z7065,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1180 u95 95),Z5530,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2076 120),Z6493,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2909 120) u128 128),Z7273,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4639 u60 60) u124 124),Z462,Z462⟩,⟨Z1450,(R (R Z5735 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨(R Z3206 u128 128),Z7491,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4869 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u64 Z2471 64),Z6890,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3496,(R Z7700 u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3753,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5282 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,Z6262,Z1972,Z1972⟩,⟨(R u117 Z2742 117),(R Z7091 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4040 u60 60) u78 78) u124 124),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z5563 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6549,Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R Z7339 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4704,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u26 Z1506 26),(R Z5768 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2347,(R Z6770 u95 95),Z2347,Z2347⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R (R Z7535 u46 46) u95 95),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u60 60) 64)⟩⟩,⟨⟨Z758,(R (R (R Z4902 u60 60) u78 78) u124 124),Z758,Z758⟩,⟨Z1814,Z6009,Z1814,Z1814⟩,⟨(R Z2503 u128 128),Z6933,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3548,Z7754,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z5312,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2005,Z6342,Z2005,Z2005⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7134,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4382 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1305 26),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2223,Z6606,Z2223,Z2223⟩,⟨(R u57 (R u26 Z2953 26) 57),Z7413,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1643 96),(R (R Z5804 u60 60) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2409,(R Z6802 u46 46),Z2409,Z2409⟩,⟨Z3372,(R Z7588 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z5129 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z6070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,Z6968,Z2598,Z2598⟩,⟨Z3596,(R Z7843 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,Z5483,Z1134,Z1134⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,Z4530,Z384,Z384⟩,⟨Z1375,(R Z5708 u106 106),Z1375,Z1375⟩,⟨Z2242,Z6678,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7448,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4846 u60 60) u78 78) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5840 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,(R Z6851 u95 95),Z2439,Z2439⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩,⟨⟨Z922,(R (R (R Z5162 u60 60) u86 86) u124 124),Z922,Z922⟩,⟨(R u117 Z1900 117),(R Z6134 u95 95),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2648,(R Z7031 u46 46),Z2648,Z2648⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z5228,Z970,Z970⟩,⟨Z1957,Z6210,Z1957,Z1957⟩,⟨(R u53 Z2727 53),Z7072,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z225,Z3889,Z225,Z225⟩,⟨(R (R Z1207 u32 32) u56 56),Z5536,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2089 57),Z6506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z7297,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4662 u60 60) u124 124),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1471,Z5742,Z1471,Z1471⟩,⟨(R Z2319 u46 46),(R Z6739 u95 95),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u64 Z3218 64),(R Z7503 u95 95),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4876 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1789,Z5970,Z1789,Z1789⟩,⟨(R Z2476 u46 46),Z6896,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3503,(R Z7708 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5289 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,Z6298,Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R Z7103 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4186 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z5574 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6556 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7353 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4724 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1510,(R Z5781 u106 106),Z1510,Z1510⟩,⟨Z2388,Z6776,Z2388,Z2388⟩,⟨Z3323,(R Z7553 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z5070 u60 60) u86 86) u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1818,Z6017,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6940,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,(R Z7769 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3800,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨Z2010,Z6361,Z2010,Z2010⟩,⟨(R u117 Z2787 117),(R (R Z7141 u46 46) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4414,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u26 Z1313 26),Z5675,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2228,Z6622,Z2228,Z2228⟩,⟨(R u121 Z2977 121),(R Z7425 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4803 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5810,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2418,Z6818,Z2418,Z2418⟩,⟨Z3382,(R Z7597 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z5137 u86 86),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z6086 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,(R Z6978 u46 46),Z2607,Z2607⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5493,Z1146,Z1146⟩,⟨(R Z2056 u56 56),Z6426,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2847 117),Z7205,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4570 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u95 95),(R Z5716 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2264,Z6714,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7456 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,(R Z4850 u78 78),Z657,Z657⟩,⟨Z1729,(R (R Z5851 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2444,(R Z6865 u46 46),Z2444,Z2444⟩,⟨Z3451,(R Z7652 u95 95),Z3451,Z3451⟩⟩,⟨⟨Z940,(R Z5171 u86 86),Z940,Z940⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2663,(R Z7044 u95 95),Z2663,Z2663⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29061 ok29061)
