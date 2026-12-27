import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24916 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646903238710) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 8265060175009817395246) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298454544) (lf 7010510426915794632724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1024123)) (node (node (lf 10403029131) (lf 11677384750) (lf 10403029131) (lf 10403029131)) (node (lf 12416606357) (lf 138546787582006) (lf 12416606357) (lf 12416606357)) (node (lf 119311441764505) (lf 1044936280431329328) (lf 119311441764505) (lf 119311441764505)) (lf 3162391)) (node (node (lf 14295408787) (lf 126458065109076) (lf 14295408787) (lf 14295408787)) (node (lf 4228309039) (lf 1008923971792142422) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 972886377472131142) (lf 1859747) (lf 1859747)) (lf 3178833)) (node (node (lf 105014032031887) (lf 963857189192777758) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 855787289937690684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439) (lf 3187075))) (node (node (node (lf 1597587) (lf 963886877416013908) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 963865985822670894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385237) (lf 7010555464011580047382) (lf 5973385237) (lf 5973385237)) (lf 1139548161054703804)) (node (node (lf 774698310208405636) (lf 13825065014) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638441930803) (lf 963872582355566650) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510305357) (lf 96763332132912) (lf 6510305357) (lf 6510305357)) (lf 3211559)) (node (node (lf 1677910037) (lf 917594) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866543) (lf 138546787582042) (lf 140200551866543) (lf 140200551866543)) (lf 15638003880) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 9297942734051098345516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 127558584303704) (lf 5302231115) (lf 5302231115)) (lf 974899) (lf 11543085063))) (node (node (node (lf 1237127) (lf 139646903238776) (lf 1237127) (lf 1237127)) (node (lf 131404458762415) (lf 102262098051126) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 140753058840598) (lf 1761367) (lf 1761367)) (lf 17249059040)) (node (node (lf 7600842271574514024582) (lf 123157785346106) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064487963) (lf 963882478497087564) (lf 33539064487963) (lf 33539064487963)) (node (lf 69825498701911) (lf 7969885253729721565240) (lf 69825498701911) (lf 69825498701911)) (lf 3522871)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1022413881966198798) (lf 4765294659) (lf 4765294659)) (lf 1958115) (lf 3391845)) (node (node (lf 783718705347707014) (lf 9298086849239174463532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112713566560397) (lf 1153029266142167052) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 1106010))) (node (node (node (lf 1253509) (lf 139648580960286) (lf 1253509) (lf 1253509)) (node (lf 97318524526737) (lf 1135023662652096566) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068102) (lf 7010591501604692099110) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149)) (node (node (lf 1812111379) (lf 138552156323916) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 9298194954321929224270) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186910) (lf 140753059151932) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3195205)) (node (node (lf 52228882915351) (lf 954849988058726430) (lf 52228882915351) (lf 52228882915351)) (node (lf 7822338331541218279556) (lf 1022408385213284378) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389500973) (lf 3441009)) (node (node (lf 12416524453) (lf 1144008871808794668) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 7010591488410552565774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121147479) (lf 86870345056286)))) (node (node (node (node (lf 548875) (lf 102263507779642) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 7896134300734210031662) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7010591491709087449108) (lf 6107603027) (lf 6107603027)) (lf 2072827)) (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 12685090965) (lf 918836586081779770) (lf 12685090965) (lf 12685090965)) (node (lf 1008925627905638600) (lf 7969849220534656024624) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326231)) (node (node (lf 47830836371475) (lf 139652204838996) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341871) (lf 1035945569556414550) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219142) (lf 118753564754000) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673)) (node (node (lf 15100797073) (lf 1035914783767707678) (lf 15100797073) (lf 15100797073)) (node (lf 5436416071) (lf 972880880249536572) (lf 5436416071) (lf 5436416071)) (lf 17114718383) (lf 3416479))) (node (node (node (lf 172037) (lf 116557159006292) (lf 172037) (lf 172037)) (node (lf 34637904994343) (lf 1135002771931217966) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530389) (lf 828744800177422358) (lf 119311307530389) (lf 119311307530389)) (lf 14093884496544902398014)) (node (node (lf 1171471) (lf 15033172022) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 1008908578629353530) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389353549) (lf 1044953872617635888) (lf 8389353549) (lf 8389353549)) (lf 3391789)) (node (node (lf 5972893717) (lf 15033204832) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 1135030259722092640) (lf 139650796044462) (lf 139650796044462)) (lf 892971) (lf 3539291)) (node (node (lf 10773348923200854310916) (lf 1035922479140749356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980291) (lf 17181769955) (lf 13758980291) (lf 13758980291)) (lf 2023669) (lf 1089590))) (node (node (node (lf 204805) (lf 102265185058846) (lf 204805) (lf 204805)) (node (lf 8781442908838841073806) (lf 1135019264605519926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 828747000140202010) (lf 48934106488855) (lf 48934106488855)) (lf 3260675)) (node (node (lf 5435957263) (lf 12483231802) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550600218) (lf 1135019264605716556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701855) (lf 140749837041720) (lf 69825498701855) (lf 69825498701855)) (lf 3473723)) (node (node (lf 10404368998033136959498) (lf 17046683760) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 124804099866638) (lf 14161584323) (lf 14161584323)) (lf 1859755) (lf 3359079)) (node (node (lf 1384489) (lf 963864884297777196) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 7010438366023221690382) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389599349) (lf 15436144742))) (node (node (node (lf 1384593) (lf 112161729380396) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 117655261069366) (lf 97318457376912) (lf 97318457376912)) (node (lf 1108004270018969750) (lf 1153024869840420902) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326221)) (node (node (lf 12013707411) (lf 13825163342) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 1008922871206723668) (lf 8389107757) (lf 8389107757)) (node (lf 6510338129) (lf 972881979022901310) (lf 6510338129) (lf 6510338129)) (lf 3162439)) (node (node (lf 34636696838159) (lf 837756398820868126) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 1022420479841370138) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 3359091)) (node (node (lf 15637881001) (lf 95663551856686) (lf 15637881001) (lf 15637881001)) (node (lf 1071970524325265550) (lf 1153022669206519822) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800631) (lf 94566926286892)))) (node (node (node (node (lf 1204357) (lf 963882479369502796) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 9298086850338686091310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 882786897133862932) (lf 14295916691) (lf 14295916691)) (lf 8389566525)) (node (node (lf 7453250302387237781643) (lf 11677761582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187349) (lf 9298086856935755857978) (lf 16443187349) (lf 16443187349)) (node (lf 1008925627905540248) (lf 882802289357127728) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277083)) (node (node (lf 84023517546408279848181766) (lf 126458199326806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 1144031961552912470) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 127557845106776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490135)) (node (node (lf 15033680016) (lf 783720896786710572) (lf 15033680016) (lf 15033680016)) (node (lf 5973352521) (lf 140754334220348) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510795824) (lf 3359103))) (node (node (node (lf 1220741) (lf 7516930055) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 9298194936729743179822) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771093) (lf 1153024868766679062) (lf 134704738771093) (lf 134704738771093)) (lf 141304358887615)) (node (node (lf 81605370723245044590043142) (lf 983094) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855638) (lf 927853679464792140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389304397) (lf 140753059053616) (lf 8389304397) (lf 8389304397)) (lf 3408175)) (node (node (lf 12416393367) (lf 138553498501216) (lf 12416393367) (lf 12416393367)) (node (lf 4228358193) (lf 1135033558256975974) (lf 4228358193) (lf 4228358193)) (lf 811083) (lf 3342685)) (node (node (lf 774711505958748292) (lf 837764096207568940) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 1153012773467504652) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 12483338298))) (node (node (node (lf 598041) (lf 117658348077086) (lf 598041) (lf 598041)) (node (lf 1450033) (lf 113257214492726) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 140747823890458) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3547567)) (node (node (lf 9731956877) (lf 116561923440716) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 9298113889528636407886) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 140753059119160) (lf 69825364451407) (lf 69825364451407)) (lf 3350935)) (node (node (lf 102815008776331) (lf 6420241643651337650206) (lf 102815008776331) (lf 102815008776331)) (node (lf 8338874188302428700867) (lf 846758100450377748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584194661) (lf 3506535)) (node (node (lf 3288670245) (lf 94565516918828) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 6494001589552452780046) (lf 1695823) (lf 1695823)) (lf 8389566549) (lf 1106040))) (node (node (node (lf 1646761) (lf 11543461932) (lf 1646761) (lf 1646761)) (node (lf 3959840803) (lf 126450683035702) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882133) (lf 140748629082150) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 14161207443) (lf 13825343566) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021037) (lf 116555749556308) (lf 139100906021037) (lf 139100906021037)) (node (lf 17181712600) (lf 1153040264614051902) (lf 17181712600) (lf 17181712600)) (lf 3342663)) (node (node (lf 10671579287) (lf 927828390697353246) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 846767996055027750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211023) (lf 3252619)) (node (node (lf 3959808043) (lf 1135002771930923054) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 140747018469390) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975) (lf 95665565057029)))) (node (node (node (node (lf 1204363) (lf 112159112495180) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 963865983809404974) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 140753058824212) (lf 1744981) (lf 1744981)) (lf 1153060609606975724)) (node (node (lf 81000834017446539126980612) (lf 138550143057966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675520901268) (lf 954865383100809274) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6376087579) (lf 891809489551409200) (lf 6376087579) (lf 6376087579)) (lf 3227941)) (node (node (lf 963853893275631750) (lf 139652339056726) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216672815) (lf 126451354222682) (lf 69823216672815) (lf 69823216672815)) (lf 15638249640) (lf 3277145)) (node (node (lf 2885984291) (lf 783720899202629676) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 124807858077766) (lf 14564270277) (lf 14564270277)) (lf 958547) (lf 3473791))) (node (node (node (lf 188423) (lf 8926462052) (lf 188423) (lf 188423)) (node (lf 91277957943850287122137102) (lf 954865381221548086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098997070630109332) (lf 140747555340310) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1153061709118554302)) (node (node (lf 6420178585566483398790) (lf 113262180548666) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639543) (lf 8265096220299510841420) (lf 8120639543) (lf 8120639543)) (node (lf 53332690034767) (lf 1153025970560024632) (lf 53332690034767) (lf 53332690034767)) (lf 3359031)) (node (node (lf 14563877013) (lf 16912449636) (lf 14563877013) (lf 14563877013)) (node (lf 175926021685304) (lf 124803965648908) (lf 175926021685304) (lf 175926021685304)) (lf 1958125) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1153018271025725452) (lf 44535388872717) (lf 44535388872717)) (lf 2056419) (lf 13825064965))) (node (node (node (lf 1253511) (lf 126454441230366) (lf 1253511) (lf 1253511)) (node (lf 62125695688721) (lf 116554273030198) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1153024869706203172) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 11879456909) (lf 13691027532) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029082) (lf 9298122896727891165262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641437727) (lf 140750105477180) (lf 52232641437727) (lf 52232641437727)) (lf 3473729)) (node (node (lf 102264984453258) (lf 783713204097630238) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 1022435872735952918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501029) (lf 3457387)) (node (node (lf 11879653543) (lf 1144008871808630828) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 7010555459613533536270) (lf 52232104501263) (lf 52232104501263)) (lf 2007253) (lf 16912539772))) (node (node (node (lf 1812045835) (lf 11543642156) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 126451354222646) (lf 1466515) (lf 1466515)) (node (lf 103972048137830297584074776) (lf 7231952435987167510576) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227925)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 1135023662652325972) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 1044953873959813188) (lf 811075) (lf 811075)) (lf 3440975)) (node (node (lf 12819095703) (lf 954849989938020382) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 855780694478536752) (lf 127008023044291) (lf 127008023044291)) (lf 7449927727) (lf 3449251)) (node (node (lf 11611234443) (lf 9297996778346138517550) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 6124994653782087483412) (lf 62128917192781) (lf 62128917192781)) (lf 1693419988264583224) (lf 8926298166))))) (node (node (node (node (node (lf 155653) (lf 918836587491065914) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 918829989012013102) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 6789194534027151147028) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1040507)) (node (node (lf 11476770955) (lf 102266258800686) (lf 11476770955) (lf 11476770955)) (node (lf 12685041829) (lf 7600977394952135344186) (lf 12685041829) (lf 12685041829)) (node (lf 123709622509769) (lf 1153022671488221232) (lf 123709622509769) (lf 123709622509769)) (lf 3211543)) (node (node (lf 14295441557) (lf 14227996756) (lf 14295441557) (lf 14295441557)) (node (lf 4228309023) (lf 1035945568885309526) (lf 4228309023) (lf 4228309023)) (node (lf 13134604257418382426180) (lf 1044953874094030918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211601)) (node (node (lf 105014031999119) (lf 9298122870339612098590) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489772093574) (lf 882808887701962812) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911055) (lf 3219847))) (node (node (node (lf 1597603) (lf 116557158760532) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 9298122879135705120814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 792716003158392854) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 918813498284261508) (lf 14227767350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930791) (lf 9298122885732774887482) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402715) (lf 127555160637488) (lf 8389402715) (lf 8389402715)) (lf 3227943)) (node (node (lf 3825410071) (lf 983130) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866527) (lf 1144052852273938522) (lf 140200551866527) (lf 140200551866527)) (lf 909421) (lf 3440987)) (node (node (lf 1351717) (lf 837764092583657516) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 140751984681048) (lf 6107537483) (lf 6107537483)) (lf 811059) (lf 11543830572))) (node (node (node (lf 1368199) (lf 94568603549726) (lf 1368199) (lf 1368199)) (node (lf 105015105872015) (lf 927853678659469366) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 6789194537325686030362) (lf 48934106587159) (lf 48934106587159)) (lf 17249042656)) (node (node (lf 1187857) (lf 12483067962) (lf 1187857) (lf 1187857)) (node (lf 34638576115739) (lf 9298122895628379537484) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690001951) (lf 891813887597920312) (lf 53332690001951) (lf 53332690001951)) (lf 3359035)) (node (node (lf 50031738740763) (lf 139653412798566) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1022418280012775438) (lf 5033730115) (lf 5033730115)) (lf 1958091) (lf 3424613)) (node (node (lf 1035920284480454790) (lf 954857686519414828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 140746884251660) (lf 130305886822541) (lf 130305886822541)) (lf 1728691) (lf 15033491552))) (node (node (node (lf 1384581) (lf 95669054717996) (lf 1384581) (lf 1384581)) (node (lf 797232803100295312) (lf 117653784674358) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972895731106496662) (lf 828753596270444582) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 1135020364117442638) (lf 4094124077) (lf 4094124077)) (node (lf 105785658228184424664121374) (lf 882809985938522174) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227973)) (node (node (lf 34636696870927) (lf 86869472100382) (lf 34636696870927) (lf 34636696870927)) (node (lf 918844288368394372) (lf 1022413882771505178) (lf 918844288368394372) (lf 918844288368394372)) (lf 7315497005) (lf 3457393)) (node (node (lf 15637749925) (lf 927837185984872494) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 7305739393590442262542) (lf 113813078204559) (lf 113813078204559)) (lf 8121147447) (lf 94566925910060)))) (node (node (node (node (lf 286739) (lf 102263507845178) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 927837186790375470) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 1044936278552281108) (lf 6107619411) (lf 6107619411)) (lf 2089211)) (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (node (lf 16443220153) (lf 9298077849736501100602) (lf 16443220153) (lf 16443220153)) (node (lf 8265118743802991411352) (lf 855780692532379696) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162395)) (node (node (lf 47832447049751) (lf 14362034262) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1035945570093285462) (lf 8523341855) (lf 8523341855)) (node (lf 13208400242012121219110) (lf 15570026576) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 10604445840) (lf 9298194927933650157598) (lf 10604445840) (lf 10604445840)) (node (lf 5973286983) (lf 103360737558588) (lf 5973286983) (lf 5973286983)) (lf 16040714415) (lf 3441021))) (node (node (node (lf 303109) (lf 1135023663256404052) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 1144009971320176686) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 7969822184643240591382) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544365527102)) (node (node (lf 43433863667727) (lf 819254) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680279) (lf 102262635266106) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510256205) (lf 1153040263674527792) (lf 6510256205) (lf 6510256205)) (lf 3457325)) (node (node (lf 5973155865) (lf 126458870415456) (lf 5973155865) (lf 5973155865)) (node (lf 139650796044446) (lf 126451354222692) (lf 139650796044446) (lf 139650796044446)) (lf 909411) (lf 3178845)) (node (node (lf 11342749859) (lf 1135001672419295276) (lf 11342749859) (lf 11342749859)) (node (lf 13758980235) (lf 6493893502061884063756) (lf 13758980235) (lf 13758980235)) (lf 2056437) (lf 442375))) (node (node (node (lf 204817) (lf 112160789856286) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 954876376337989686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641372183) (lf 1153024869035114522) (lf 52232641372183) (lf 52232641372183)) (lf 3293443)) (node (node (lf 3288473613) (lf 138550948364346) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124557991190806554) (lf 9298194953222417596492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 972878680890736696) (lf 52232909938767) (lf 52232909938767)) (lf 3506491)) (node (node (lf 10404369013426501148690) (lf 16912449656) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 13624729795) (lf 1022435872199081998) (lf 13624729795) (lf 13624729795)) (lf 1663147) (lf 3408231)) (node (node (lf 2751782949) (lf 8265105209906579554348) (lf 2751782949) (lf 2751782949)) (node (lf 129756131049612) (lf 7305586271203111387150) (lf 129756131049612) (lf 129756131049612)) (lf 8121131109) (lf 1089648))) (node (node (node (lf 1646737) (lf 113261241024556) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 117655797940278) (lf 97318323159184) (lf 97318323159184)) (node (lf 1108003719927611542) (lf 855775194034716710) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656064114732) (lf 116555749474388) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332690018385) (lf 127556100161598) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 52228882882575) (lf 9297996769550045495326) (lf 52228882882575) (lf 52228882882575)) (node (lf 56630151028807) (lf 1022435873004388378) (lf 56630151028807) (lf 56630151028807)) (lf 1957999) (lf 3391859)) (node (node (lf 1400875) (lf 1035923578652377134) (lf 1400875) (lf 1400875)) (node (lf 130855776895118) (lf 1153024868229808142) (lf 130855776895118) (lf 130855776895118)) (lf 7986798679) (lf 94566926385196)))) (node (node (node (node (lf 1335429) (lf 112159112249420) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 954858786031042606) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 140747421122580) (lf 14430134467) (lf 14430134467)) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 126455514972206) (lf 1155085) (lf 1155085)) (node (lf 12684927125) (lf 7896161328929044070458) (lf 12684927125) (lf 12684927125)) (node (lf 1008925627771322520) (lf 1153029268558086192) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3359007)) (node (node (lf 118208171532435) (lf 14362214486) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576082975) (lf 1135030259721961562) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 140751984640088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178841)) (node (node (lf 123155906756752) (lf 7527055302971760164908) (lf 123155906756752) (lf 123155906756752)) (node (lf 13490512069) (lf 127558584090686) (lf 13490512069) (lf 13490512069)) (lf 1657386792527724592) (lf 3383707))) (node (node (node (lf 1351813) (lf 8926462042) (lf 1351813) (lf 1351813)) (node (lf 91276186993368266130636814) (lf 1135002771931398190) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470204565) (lf 855766397941694486) (lf 134704470204565) (lf 134704470204565)) (lf 1153061709118619886)) (node (node (lf 113810124972175) (lf 16912449590) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 927853680135880780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305452923551820) (lf 1153024871048380472) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3440943)) (node (node (lf 14563877015) (lf 139653010145376) (lf 14563877015) (lf 14563877015)) (node (lf 4228325425) (lf 1135033558257041510) (lf 4228325425) (lf 4228325425)) (lf 811051) (lf 3162463)) (node (node (lf 1368103) (lf 918828888023990316) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7231916387398939181068) (lf 44535388921869) (lf 44535388921869)) (lf 2023651) (lf 12482723847))) (node (node (node (lf 598057) (lf 10603937822) (lf 598057) (lf 598057)) (node (lf 3288719405) (lf 113257751363638) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748167) (lf 140753058873370) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 1187983) (lf 117661435084876) (lf 1187983) (lf 1187983)) (node (lf 103916399583387) (lf 963883575995449422) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909873183) (lf 1153025970828460092) (lf 52232909873183) (lf 52232909873183)) (lf 3375425)) (node (node (lf 86871821664394) (lf 774706000950558750) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 127558583746580) (lf 1613893) (lf 1613893)) (lf 8389533805) (lf 3539303)) (node (node (lf 3825541157) (lf 1135001672419590188) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784583) (lf 7010510423617259749390) (lf 52232238784583) (lf 52232238784583)) (lf 7852564565) (lf 16912449541))) (node (node (node (lf 7379454317793767374980) (lf 123156845821996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840787) (lf 7516930102) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 140748629196838) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 12013756563) (lf 13825409102) (lf 12013756563) (lf 12013756563)) (node (lf 16980091053) (lf 1135023662652227668) (lf 16980091053) (lf 16980091053)) (node (lf 1859683) (lf 140750239809598) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 10671579279) (lf 927828392710619166) (lf 10671579279) (lf 10671579279)) (node (lf 98531217785703672605851654) (lf 1022425978204897318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584210991) (lf 3375481)) (node (node (lf 11745468587) (lf 7822257252446690033710) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434573) (lf 972855591146553358) (lf 62127843434573) (lf 62127843434573)) (lf 17114783959) (lf 102263507337270)))) (node (node (node (node (lf 1335435) (lf 1135019265209892940) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 8265105211006091182126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385299) (lf 693636812295585814) (lf 5973385299) (lf 5973385299)) (lf 9445872513900345131196)) (node (node (lf 9887797121270128132100) (lf 139649654702126) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098979476094877844) (lf 954865383637680186) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6107521051) (lf 1044943977012838448) (lf 6107521051) (lf 6107521051)) (lf 3309861)) (node (node (lf 963857191877664902) (lf 15033172058) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216672799) (lf 1135033558256894042) (lf 69823216672799) (lf 69823216672799)) (lf 128108541313192) (lf 3293529)) (node (node (lf 11208532131) (lf 8264925065921484406828) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 127558584156230) (lf 15638012101) (lf 15638012101)) (lf 958515) (lf 3506559))) (node (node (node (lf 319495) (lf 138547391594596) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 963872580610506806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9002984002601856041108) (lf 972859989193064470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443678910)) (node (node (lf 7600770206283894702214) (lf 116560715481146) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 954875279242330188) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701915) (lf 882806688343162936) (lf 69825498701915) (lf 69825498701915)) (lf 3408183)) (node (node (lf 1515673) (lf 17046683748) (lf 1515673) (lf 1515673)) (node (lf 175926021685296) (lf 127558583681036) (lf 175926021685296) (lf 175926021685296)) (lf 1941731) (lf 3342687)) (node (node (lf 88859811120682653817520134) (lf 7822347323339725979692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436448781) (lf 7231952416195958210572) (lf 5436448781) (lf 5436448781)) (lf 2056403) (lf 13825531982))) (node (node (node (lf 1384583) (lf 10604118046) (lf 1384583) (lf 1384583)) (node (lf 62125695672361) (lf 1035944469373550646) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 7305703377987562766374) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 1450129) (lf 126457528238156) (lf 1450129) (lf 1450129)) (node (lf 9224227824150619963546) (lf 113257214591054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418591) (lf 1044953873422942268) (lf 69825364418591) (lf 69825364418591)) (lf 3522881)) (node (node (lf 1302559) (lf 783713204634501150) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 124804636852246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693645) (lf 3285391)) (node (node (lf 12416524455) (lf 1035922479812231212) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 792711606051405838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023543) (lf 17046741118))) (node (node (node (lf 1812062219) (lf 11543707692) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 1135033558256894006) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297449857048) (lf 828759093828583472) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3277077)) (node (node (lf 1243006692703223812) (lf 14227816532) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228341807) (lf 1135023662652391508) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 140753059217476) (lf 811043) (lf 811043)) (lf 3457359)) (node (node (lf 12819095695) (lf 954849990474891294) (lf 12819095695) (lf 12819095695)) (node (lf 127008023109831) (lf 1022425978875985968) (lf 127008023109831) (lf 127008023109831)) (lf 8523735119) (lf 3473785)) (node (node (lf 11745452195) (lf 7600977388355065577518) (lf 11745452195) (lf 11745452195)) (node (lf 62127843418129) (lf 6789077440436839301140) (lf 62127843418129) (lf 62127843418129)) (lf 13872496543863466033208) (lf 8926396470))))) (node (node (node (node (node (lf 155659) (lf 954865384510095418) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 918829989548884014) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 7010555462912068419604) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 13624254603) (lf 112161863598126) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 7822338323837052616762) (lf 12685041813) (lf 12685041813)) (node (lf 123709622509721) (lf 1153024870511509552) (lf 123709622509721) (lf 123709622509721)) (lf 3227927)) (node (node (lf 954846693886673028) (lf 14228062292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341879) (lf 117655798054998) (lf 8523341879) (lf 8523341879)) (node (lf 13134604257418382426148) (lf 140750776680518) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244369)) (node (node (lf 855771350710796430) (lf 86868935524382) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489704943750) (lf 891816086956720188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911023) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1008922873689800788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 1035923578652672046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704818709) (lf 1153018271696814102) (lf 5704818709) (lf 5704818709)) (lf 14093884496544902529118)) (node (node (lf 918828891447050372) (lf 14362001462) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930775) (lf 1008908577555562554) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107603021) (lf 140749300170800) (lf 6107603021) (lf 6107603021)) (lf 3260711)) (node (node (lf 5972893719) (lf 16912449626) (lf 5972893719) (lf 5972893719)) (node (lf 140200551768223) (lf 1135030259721994336) (lf 140200551768223) (lf 140200551768223)) (lf 893027) (lf 3473755)) (node (node (lf 10773096719422698307588) (lf 927836086473244716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107553867) (lf 15571116126) (lf 6107553867) (lf 6107553867)) (lf 679987) (lf 11678031918))) (node (node (node (lf 1630343) (lf 95668115193886) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 954875276826345526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 792718202181648410) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 1140973581) (lf 126456320278586) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 1035940071327088716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701903) (lf 101161378644024) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 50031738707987) (lf 983152) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 846754801915494414) (lf 13356277955) (lf 13356277955)) (lf 1958059) (lf 3457381)) (node (node (lf 1035923583082487942) (lf 954857687056285740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129756131049668) (lf 140746884366348) (lf 129756131049668) (lf 129756131049668)) (lf 9224480056518695862450) (lf 1089636))) (node (node (node (lf 1646725) (lf 11543167020) (lf 1646725) (lf 1646725)) (node (lf 97318457409704) (lf 1008923970718318646) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108004270019068054) (lf 1044936279760240678) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260685)) (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 1135020364117508174) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 891817186132803646) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 52228882915343) (lf 1134993975837900830) (lf 52228882915343) (lf 52228882915343)) (node (lf 954873085387358340) (lf 1022418280818081818) (lf 954873085387358340) (lf 954873085387358340)) (lf 16980484301) (lf 3482023)) (node (node (lf 12416589993) (lf 954858784151748654) (lf 12416589993) (lf 12416589993)) (node (lf 130855776895174) (lf 828740402130911246) (lf 130855776895174) (lf 130855776895174)) (lf 8523800679) (lf 837764097616855084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369605242938) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 8265069182209072152622) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 1153024868632461332) (lf 14430150867) (lf 14430150867)) (lf 2056379)) (node (node (lf 11476885643) (lf 11677679662) (lf 11476885643) (lf 11476885643)) (node (lf 12416491669) (lf 7822347331036307374138) (lf 12416491669) (lf 12416491669)) (node (lf 1008925627905638552) (lf 1044939578966261808) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 123159664394326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 9298194958719975735382) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 17180639312) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599)) (node (node (lf 123155906756752) (lf 1134993975838375966) (lf 123155906756752) (lf 123155906756752)) (node (lf 5436416069) (lf 127555966099516) (lf 5436416069) (lf 5436416069)) (lf 1657386792662171728) (lf 3473789))) (node (node (node (lf 565253) (lf 1144030862511161428) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 1008901981559586862) (lf 34637904994319) (lf 34637904994319)) (node (lf 134704738771141) (lf 828744801116946454) (lf 134704738771141) (lf 134704738771141)) (lf 115457101795695841518534718)) (node (node (lf 81604190059559036492267526) (lf 15435874358) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307581975) (lf 1135009369001164858) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389402709) (lf 127555160752176) (lf 8389402709) (lf 8389402709)) (lf 3522861)) (node (node (lf 10268893333) (lf 15033303136) (lf 10268893333) (lf 10268893333)) (node (lf 139650795946142) (lf 1135033558256894052) (lf 139650795946142) (lf 139650795946142)) (lf 909387) (lf 3244381)) (node (node (lf 11611185315) (lf 1144008871808253996) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 1152999579327774732) (lf 13893198019) (lf 13893198019)) (lf 2007267) (lf 1105974))) (node (node (node (lf 598033) (lf 113260301500446) (lf 598033) (lf 598033)) (node (lf 8781505959783715618958) (lf 963883575726948406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 1153025968546758682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559979) (lf 7896161339924160348238) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451415) (lf 127555697623096) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 10404369013426501148682) (lf 17046683768) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161600707) (lf 127558583697422) (lf 14161600707) (lf 14161600707)) (lf 9224444023323630321834) (lf 3424615)) (node (node (lf 3288670247) (lf 963864885774172204) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 1153003977508569102) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131093) (lf 1106032))) (node (node (node (lf 1384601) (lf 116559775957036) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 1135024762163740726) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1153025969352065062) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 10403111059) (lf 13825245262) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 1135023662652145748) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 140750239694910) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 52231030431767) (lf 7822347315643144585246) (lf 52231030431767) (lf 52231030431767)) (node (lf 47834057990211) (lf 127558583795738) (lf 47834057990211) (lf 47834057990211)) (lf 7584211047) (lf 3424627)) (node (node (lf 3154485291) (lf 95665028251694) (lf 3154485291) (lf 3154485291)) (node (lf 130855776862350) (lf 1153025967741452302) (lf 130855776862350) (lf 130855776862350)) (lf 7986798647) (lf 94566926450732)))) (node (node (node (node (lf 1138823) (lf 112159112331340) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 954858786567913518) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1044953870738587668) (lf 14430134419) (lf 14430134419)) (lf 141304224719037)) (node (node (lf 9887652990688889487364) (lf 11677859886) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846777896962130068) (lf 954865381624414266) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6376087635) (lf 891809488611885104) (lf 6376087635) (lf 6376087635)) (lf 3178789)) (node (node (lf 711652314142883974) (lf 14362280022) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705583) (lf 7517012058) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 140753059381336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609)) (node (node (lf 15033630864) (lf 7822203208151649861676) (lf 15033630864) (lf 15033630864)) (node (lf 14564270279) (lf 127558584139844) (lf 14564270279) (lf 14564270279)) (lf 974965) (lf 3408255))) (node (node (node (lf 1613957) (lf 123154228772960) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 1135002771931463726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098997070630109380) (lf 1153025968278323222) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445881521099734106302)) (node (node (lf 113810124955787) (lf 17046683702) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730988573316399126) (lf 9298086866831360507980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1567320846488993868) (lf 855785089639366712) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3457327)) (node (node (lf 1253525) (lf 917604) (lf 1253525) (lf 1253525)) (node (lf 4094107697) (lf 138001326563388) (lf 4094107697) (lf 4094107697)) (lf 614443) (lf 3244383)) (node (node (lf 56628540203047) (lf 918828889500385324) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 792710505600253964) (lf 5167996941) (lf 5167996941)) (lf 2023635) (lf 12483354682))) (node (node (node (lf 79791760605869320014184452) (lf 123155906297886) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 1135020364117164086) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1153018272636338212) (lf 119311441748119) (lf 119311441748119)) (lf 3211529)) (node (node (lf 11879456911) (lf 13690945612) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 8486466157483194499150) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 1153029269363392572) (lf 69825364451359) (lf 69825364451359)) (lf 3408193)) (node (node (lf 102265185853586) (lf 7822194193255813709854) (lf 102265185853586) (lf 102265185853586)) (node (lf 55531042086981) (lf 846759199962005526) (lf 55531042086981) (lf 55531042086981)) (lf 7584194637) (lf 3359083)) (node (node (lf 3825606697) (lf 1144008871808548908) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1153012773601722382) (lf 44535523106831) (lf 44535523106831)) (lf 16980549845) (lf 16912523388))) (node (node (node (lf 1138699) (lf 11543543852) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 138546787336246) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 140753058971686) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198956) (lf 1035944470044786772) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 140753059168318) (lf 827491) (lf 827491)) (lf 3359055)) (node (node (lf 12819095707) (lf 9298086841542593069086) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821732469624815622) (lf 846773493613166640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735143) (lf 3408249)) (node (node (lf 11611234467) (lf 837765194242801710) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 140747018584078) (lf 62128917192783) (lf 62128917192783)) (lf 16577781975) (lf 112159112134710)))) (node (node (node (node (lf 1597579) (lf 113258758176846) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 8486466139891008454702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369477) (lf 1153006177068728342) (lf 48933972369477) (lf 48933972369477)) (lf 1153060609606975676)) (node (node (lf 112711552835723) (lf 12482723894) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675118133396) (lf 9298113878533520130106) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825607806998102042) (lf 1153030368069730352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326245)) (node (node (lf 963857191810515078) (lf 819290) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216607263) (lf 138546787516506) (lf 69823216607263) (lf 69823216607263)) (lf 128108541313192) (lf 3342681)) (node (node (lf 11476983971) (lf 783720900679024684) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 15571116112) (lf 15638143177) (lf 15638143177)) (lf 1007735) (lf 3539327))) (node (node (node (lf 581639) (lf 138547391594608) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 102260621656118) (lf 105015240155307) (lf 105015240155307)) (node (lf 1098995421161226388) (lf 1044953870872805398) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304359002337)) (node (node (lf 7600842263877932630150) (lf 117660227125306) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416516248) (lf 9298113888429124780108) (lf 12416516248) (lf 12416516248)) (node (lf 53332690034719) (lf 1153029269094957112) (lf 53332690034719) (lf 53332690034719)) (lf 3424567)) (node (node (lf 1777817) (lf 15435956326) (lf 1777817) (lf 1777817)) (node (lf 175926021652528) (lf 1022399588314824718) (lf 175926021652528) (lf 175926021652528)) (lf 1941707) (lf 3514795)) (node (node (lf 127005338443943) (lf 927836087278747692) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167947789) (lf 1153022669072302092) (lf 5167947789) (lf 5167947789)) (lf 2056371) (lf 14228168788))) (node (node (node (lf 1646727) (lf 10604183582) (lf 1646727) (lf 1646727)) (node (lf 7583703085) (lf 116555749425206) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 1044931881713664038) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 1204243) (lf 13691125836) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 1135020364117262414) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364353055) (lf 1153040264479834172) (lf 69825364353055) (lf 69825364353055)) (lf 3547567)) (node (node (lf 17044242358287) (lf 9297942726354516951070) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747289283) (lf 127558583762966) (lf 117111747289283) (lf 117111747289283)) (lf 7315693613) (lf 3375473)) (node (node (lf 15637749927) (lf 1135001672419770412) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1044931880103051278) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523817079) (lf 17046757502))) (node (node (node (lf 5033385995) (lf 138550008840236) (lf 5033385995) (lf 5033385995)) (node (lf 12550824083) (lf 1144040757645852726) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 7969822198936891752496) (lf 123709622509781) (lf 123709622509781)) (lf 3293461)) (node (node (lf 10182981044251920580612) (lf 123159530176596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341791) (lf 117655261102166) (lf 4228341791) (lf 4228341791)) (node (lf 1892579) (lf 127556637032518) (lf 1892579) (lf 1892579)) (lf 3490127)) (node (node (lf 87421577519247) (lf 9298113863140357341214) (lf 87421577519247) (lf 87421577519247)) (node (lf 7896134315035445444742) (lf 140754334122032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735087) (lf 3506553)) (node (node (lf 12550791339) (lf 7822338317239982850094) (lf 12550791339) (lf 12550791339)) (node (lf 101553310987325458780586000) (lf 7010438369321756573716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1693419988264353848) (lf 8926462006))))) (node (node (node (node (node (lf 286731) (lf 102263507681338) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 9298077843139431333934) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 1153018271562596372) (lf 5839167571) (lf 5839167571)) (lf 1007675)) (node (node (lf 10403045515) (lf 113261375242286) (lf 10403045515) (lf 10403045515)) (node (lf 12685090981) (lf 918836584605384762) (lf 12685090981) (lf 12685090981)) (node (lf 123709622493385) (lf 855780691592855600) (lf 123709622493385) (lf 123709622493385)) (lf 3277079)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1135024762163855446) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 140753059233862) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 15100797081) (lf 1134993975838195742) (lf 15100797081) (lf 15100797081)) (node (lf 4899528773) (lf 103360737443900) (lf 4899528773) (lf 4899528773)) (lf 17114718415) (lf 3391869))) (node (node (node (lf 106501) (lf 116557158842452) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 95665028546606) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 7305739397988488773654) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902529086)) (node (node (lf 918828891648401540) (lf 737334) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 102262098313274) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389353557) (lf 972874282844225584) (lf 8389353557) (lf 8389353557)) (lf 3375405)) (node (node (lf 3825410069) (lf 17046683738) (lf 3825410069) (lf 3825410069)) (node (lf 105015844126878) (lf 9298194964217533874272) (lf 105015844126878) (lf 105015844126878)) (lf 1007725) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 954857684640120876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 17180680286) (lf 13893214411) (lf 13893214411)) (lf 111830139851395718072385586) (lf 11678048302))) (node (node (node (lf 204807) (lf 10603642910) (lf 204807) (lf 204807)) (node (lf 8781505959783715651750) (lf 112156226453558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1153018271965249562) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 3288473615) (lf 12483166266) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550665754) (lf 1144026463994593356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689936415) (lf 127555697508408) (lf 53332689936415) (lf 53332689936415)) (lf 3440955)) (node (node (lf 50031738707979) (lf 16912449648) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 1022421578547707918) (lf 13624713411) (lf 13624713411)) (lf 1859787) (lf 3539301)) (node (node (lf 1035923583015338118) (lf 9298113870836938735660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 140753058758668) (lf 112713499443340) (lf 112713499443340)) (lf 2007157) (lf 1106020))) (node (node (node (lf 1253521) (lf 102266124582956) (lf 1253521) (lf 1253521)) (node (lf 97318457409680) (lf 1035945568885194806) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076770979996205891734) (lf 1153022670817132582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 963886876006727764) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338137) (lf 1153030369009254462) (lf 6510338137) (lf 6510338137)) (lf 3342661)) (node (node (lf 52231030431771) (lf 7822257243650597011486) (lf 52231030431771) (lf 52231030431771)) (node (lf 954875284410613892) (lf 846761398985261082) (lf 954875284410613892) (lf 954875284410613892)) (lf 16980484269) (lf 3539313)) (node (node (lf 15637815465) (lf 963865983540707374) (lf 15637815465) (lf 15637815465)) (node (lf 113813011087502) (lf 828740403070435342) (lf 113813011087502) (lf 113813011087502)) (lf 8523800663) (lf 954857684640038919)))) (node (node (node (node (lf 1138821) (lf 1144016568860000314) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 927837188803641390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916739) (lf 855765298430066708) (lf 14295916739) (lf 14295916739)) (lf 2072701)) (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (node (lf 16443187365) (lf 927843783860142138) (lf 16443187365) (lf 16443187365)) (node (lf 977398781112287384) (lf 1153025970023153712) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 14362116182) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 1135024762163953750) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 17181769808) (lf 128108608413863) (lf 128108608413863)) (lf 3473751)) (node (node (lf 15033680024) (lf 1144001175227334686) (lf 15033680024) (lf 15033680024)) (node (lf 5973286981) (lf 140750105632828) (lf 5973286981) (lf 5973286981)) (lf 1657386792662171696) (lf 3539325))) (node (node (node (lf 1155205) (lf 117656670634070) (lf 1155205) (lf 1155205)) (node (lf 25841409253391) (lf 9298167915131978907694) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307415701) (lf 1153022669743390742) (lf 119311307415701) (lf 119311307415701)) (lf 141304358953151)) (node (node (lf 81605370651179753903570950) (lf 917558) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855654) (lf 1135009369001230394) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402701) (lf 140749300285488) (lf 8389402701) (lf 8389402701)) (lf 3359023)) (node (node (lf 1253527) (lf 15033368672) (lf 1253527) (lf 1253527)) (node (lf 4228358201) (lf 138546787582052) (lf 4228358201) (lf 4228358201)) (lf 909355) (lf 3277149)) (node (node (lf 11611218085) (lf 7822257251347178405932) (lf 11611218085) (lf 11611218085)) (node (lf 13893197963) (lf 1153011673955860492) (lf 13893197963) (lf 13893197963)) (lf 2007251) (lf 12482723845))) (node (node (node (lf 335897) (lf 116558836432926) (lf 335897) (lf 335897)) (node (lf 8781505959233624260750) (lf 113255738097718) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 140747823775770) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 5436219409) (lf 113263388508236) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 954876378217087054) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 140749837156408) (lf 52232909938719) (lf 52232909938719)) (lf 3277117)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161633475) (lf 1022401787740766228) (lf 14161633475) (lf 14161633475)) (lf 1941613) (lf 3457383)) (node (node (lf 3825541159) (lf 1008900880974168108) (lf 3825541159) (lf 3825541159)) (node (lf 129756131000460) (lf 1153006176531857422) (lf 129756131000460) (lf 129756131000460)) (lf 8389566565) (lf 1089656))) (node (node (node (lf 1646745) (lf 117659287601196) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 123151745499190) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1153030367398641702) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 1008922872280514644) (lf 16980091067) (lf 16980091067)) (node (lf 17248821465) (lf 972881979425620030) (lf 17248821465) (lf 17248821465)) (lf 3260743)) (node (node (lf 10551960982613777399822) (lf 7896134291938117009438) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 56630687948871) (lf 846766896543399972) (lf 56630687948871) (lf 56630687948871)) (lf 8523751535) (lf 3539315)) (node (node (lf 3959791659) (lf 95665565122606) (lf 3959791659) (lf 3959791659)) (node (lf 1071970524325265550) (lf 1153030365788028942) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986667575) (lf 1135001673023848492)))) (node (node (node (node (lf 1204359) (lf 112159112429644) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 9298113871936450363438) (lf 103915728511117) (lf 103915728511117)) (node (lf 963886882651390098) (lf 140747421237268) (lf 963886882651390098) (lf 963886882651390098)) (lf 141304224653501)) (node (node (lf 9887797105876965343236) (lf 11677925422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098981675520901284) (lf 954865382295502906) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6376087627) (lf 7969885249331675054128) (lf 6376087627) (lf 6376087627)) (lf 3195173)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307647519) (lf 139646433263706) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638249672) (lf 17181769822) (lf 15638249672) (lf 15638249672)) (lf 3227993)) (node (node (lf 2617548835) (lf 7895990184446622285868) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022435875957178438) (lf 15638012103) (lf 15638012103)) (lf 958563) (lf 3441023))) (node (node (node (lf 122887) (lf 8926396516) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169870) (lf 918836583665713206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972894631594852500) (lf 1044943975268007958) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153061709118619838)) (node (node (lf 113811198828687) (lf 112162668904506) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 7896161338824648720460) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1044939579503132728) (lf 53332690034775) (lf 53332690034775)) (lf 3522863)) (node (node (lf 12416393365) (lf 983140) (lf 12416393365) (lf 12416393365)) (node (lf 1441185969646010416) (lf 846753702403866636) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 109412288176133264657432618) (lf 3277151)) (node (node (lf 88858040197222780681601030) (lf 918828890037256236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448837) (lf 1044931879968833548) (lf 5436448837) (lf 5436448837)) (lf 2023603) (lf 13691314252))) (node (node (node (lf 1187975) (lf 10604019742) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 963886874261880886) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415303) (lf 7231952429390097743908) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 1187981) (lf 123158993305676) (lf 1187981) (lf 1187981)) (node (lf 9224227824150620029098) (lf 963883577471844430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 1153030368875036732) (lf 69825364418639) (lf 69825364418639)) (lf 3440961)) (node (node (lf 102265185853578) (lf 774706004842872862) (lf 102265185853578) (lf 102265185853578)) (node (lf 97926090784102505085681668) (lf 1022425977131155478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584194605) (lf 3391851)) (node (node (lf 11342766245) (lf 1008900882047959084) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 6789194530728616263694) (lf 52232238784527) (lf 52232238784527)) (lf 2072821) (lf 16912449543))) (node (node (node (lf 1006739467) (lf 126455380754476) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 1135030259721961526) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 7010591507102250238000) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 139651802185806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9298194957620464107604) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 140750642348100) (lf 843875) (lf 843875)) (lf 3408207)) (node (node (lf 10671546511) (lf 7896161313535881281566) (lf 10671546511) (lf 10671546511)) (node (lf 127007486173379) (lf 855780692867924016) (lf 127007486173379) (lf 127007486173379)) (lf 7449927759) (lf 3424633)) (node (node (lf 12550774955) (lf 837765195719196718) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434513) (lf 140753058775054) (lf 62127843434513) (lf 62127843434513)) (lf 1693419988264583256) (lf 116557158711350)))) (node (node (node (node (lf 1335443) (lf 113258624122958) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 963865985285799982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973385285) (lf 747680006884605974) (lf 5973385285) (lf 5973385285)) (lf 1153060609606910140)) (node (node (lf 112711552868493) (lf 13690830902) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520786580) (lf 963872580879171642) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510305365) (lf 972874282441506864) (lf 6510305365) (lf 6510305365)) (lf 3162407)) (node (node (lf 1253401) (lf 15435874394) (lf 1253401) (lf 1253401)) (node (lf 105015911243935) (lf 139646433362010) (lf 105015911243935) (lf 105015911243935)) (lf 128108541313192) (lf 3359067)) (node (node (lf 12013854883) (lf 783720901215895596) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 124809066037336) (lf 1663051) (lf 1663051)) (lf 974947) (lf 11543814188))) (node (node (node (lf 1171591) (lf 138547391594616) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 102261292744758) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098997070629994644) (lf 140747555454998) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17249059068)) (node (node (lf 7600842271574581174406) (lf 12482986042) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1531963) (lf 963882476483821644) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 891813886658396216) (lf 53332690001999) (lf 53332690001999)) (lf 3473719)) (node (node (lf 14564139161) (lf 15436021862) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 1022401787338113038) (lf 1597507) (lf 1597507)) (lf 1941675) (lf 3375461)) (node (node (lf 127005338427555) (lf 927836088755142700) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827885064449117683724) (lf 1153024868095590412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1859795) (lf 14228185172))) (node (node (node (lf 1187973) (lf 138549069316126) (lf 1187973) (lf 1187973)) (node (lf 7583703057) (lf 116556286296118) (lf 7583703057) (lf 7583703057)) (node (lf 135804116066455) (lf 1153018272770555942) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 1543675923) (lf 13691191372) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 113257214672974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105784551419033653416149022) (lf 140750105591868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 34636696870935) (lf 927828389891850270) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 1022407285701640218) (lf 117111747322053) (lf 117111747322053)) (lf 8389501005) (lf 3408241)) (node (node (lf 11879653541) (lf 1135001672419835948) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 1153018271159943182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147495) (lf 954849991347306526))) (node (node (node (lf 9597722763) (lf 139649520484396) (lf 9597722763) (lf 9597722763)) (node (lf 12416606373) (lf 138546787516470) (lf 12416606373) (lf 12416606373)) (node (lf 119311441764553) (lf 828759094768107568) (lf 119311441764553) (lf 119311441764553)) (lf 3326229)) (node (node (lf 1243039678052057092) (lf 14227898452) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341883) (lf 1135024762163773526) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 140750776565830) (lf 1859779) (lf 1859779)) (lf 3539279)) (node (node (lf 105014032031895) (lf 8265105202209998159902) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486430125394151096454) (lf 846777891659677752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449731119) (lf 3539321)) (node (node (lf 12550758563) (lf 7896125293534955274286) (lf 12550758563) (lf 12550758563)) (node (lf 101553901283135817486237712) (lf 6789149498030877360148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1693419988130136120) (lf 138547391594550))))))
set_option maxRecDepth 524288 in
private def p24916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc28547218f2a1e24390849c9b4f180c6d342c58c0e0b12165c60705950b1e30382c69a3f180468f462d8c0618b224ec6050939141627a8504869701141a54db58082377a6c1c5891b691e1e3058786832318240c84295808a0a526b7c58b1add36063048d809ab315ec6c14d558c1a35625d7c1d71aa9070602181c08387010c0e141c78086071a1c0c04507010e16022838486ff01141bf437d808a0df21c1c045070518de30586368c73182c31c46338c1618ca31dc60b0c75071602181c4836300cc0d842df8c1a0b7a30ec6090c39029601780a4814700bc05141a18a0206821a8c4ff06a104160188104817b00fc05e40c1807e030228ac4fd0a29045e02081168233010408c411d8082047208dc041023502fe01f80be817300fc05c40bb807e02ea053c02f014d045602081148a2713f4289451189fa14421b1c03506c50d8601a836086cf00d41b34365806a0d9216bc60d05ad0b6630682d885b7183416d42dd8c1a0b7230fc6090c3d186e304861a8c33182430c420b8416081c5d746458c8a00324eec9dd04ae09744d049dd9466094c4ee4e018a9208040ff85c51bff104c20a80249b0b15242a380911b0937f62ba850a86970d2c1bf4b2d89ea13dc5964c6d97da08ac6364dfb827a06526facdf511c137e61d383ea9bef005400b81529beb241c25289249be7346439f46c389ee15e42f681b50a15189e30086268ca7194c3614df18b9e1564309c6010c251aae3b286aa98c306d463046b583e2372a313c6130d6a189a37dc7650df537be26686249b3b18046ce861288a7114c2e24ded83de0b8c6e54deb8cb21b2269acd350b4d1abe3c986ae9bd334c4369474d8e9a1de437c47458eca1d1268dc5750a11195e3b8865700a910062008d1b00a9379e3a187790f15379638986818f021a026ecc13b1bb11dae3c4876b0b4d378e38a86778f0619da6f0c0df021d377e09981148d7b1de435e476d8ef21db42d347178ee21c5a335c7810cd52b666ef8ad915fd377e26684d715b9377638186618f0619826edc13d1bb3036c0394dd7894e247223dc47b053f015414f87189a37195c3b887048d331dc434c41579a360cda0aac1570032055256cc4d115b137560f782e7059110fe091812b089d10de21b85af087d370e1a683450869365630585891b291b3636686dd0e5118d630585f10b0218d26bcc6070622368a6adc5ef1b851d563048d5a8e1b1de438645378a6e16346bc87548dfb1cf437e4d938ade13342f38d929ba71b743664dd18d7e1d3e3b2874e9ac314dc6b086c89abf181c1888d5e9b9f094c11b47918c0e09bc18782c48c4f1e4436185a18c06189c2d082c49b9b34c43c24dcb8c0e0be46af4dc985fa34726e3c5571ae11bd63c986f49ac713dc6b14dc58bca15d43124dc382160ad26e0c36f0a1136fe1748253067536f61d383c49b770e6c039468b8f021a2a6dcc29f00a936de205844e9b5711f46d54db58c1a0c8431c450f8a1e1472329c6530d4d36ce2b786248eb31d6429b47878be618ca326c64d0f0d36c61f985909b5f18340fe83210b1218ec2db82de9b5b02dc1f54dab881a11926d4c60d03fa0c842c482d70b6e18ea38fc7930e3d18ae301862a9b4f15ec3154da58f0e1e2436a4da38bd218a2246c5d508711226244806f091911a620784110049099e30683230c750996133806904c9118e23485b508c536862be86030bd20c643134d9f875e0eb40124d9d8d6e366e30185e50aea189a286c4f70a19366627e858306f617d428a4d97874e35da6cac3210c69364e69186248eaf194c3aa85368d6314dc11a87570f121ac2393c5370f0a1e4c3aa464f8c9e1c9a6c8c7890e410ea61d583a90049363e01081529b1b17141a7c08f069e03d40124d8b84ba163a6c4c5d508fa10e26c3cd690f2d361627f85010049360e2f384d70c4936062b2861e9aff1e1c3c4875e9afb34643ae4d658aae35942c78d7b8d5e35e63c9875c9aef15a46a74d758ade35ce30186269ae309742c84d6f816e07f418f824a9adb07f412546b78d6a1e42328c6510d6d35ae19a82ae8d671acc6b4c7790e99359e0f882349acb07b412a82349a43348429b4d6386de14326b0c7650eb1357e13782c49abb07c413782ca8c4b180c3124d5b8baa186235ac7930f0919663b286b4853f1d6c32c4295868a0dfa0a6c2950b620a7a0a5c0db032903ae0a68005029503a607580e90b89356613a82d69aaf00c409b80729aab066c0d84d5383c614726a8c04506960e9c1be4d4f8c1a07dc2a64d4d8b06352e1d3854c80030024000842506ad352602181db00e5351e19385890655351609d818a9a8701141cb80729a8303d40a94d3f89fa182c2f885c49a7b02840518d3b8ad20872050c02f01411a5e3c186968027010c0094d3983ae010c0cd81c28027070c00980728dd31e043744d378f0a194c3618769058a14cc2d345258a4a14a42d382c51a6b1db43bc86c68917019c2454d338b160fba698c7930d8534be13a829c8db7194436d4d2d82860b2a694c2c70b3634a2695c7950d8b1e2436246218c121882694c2c90a52184a693c66b0f021c02692c6030afa07b43138d238a6e1e54690c7890ead347e2e4855f0c25347630281430591346e3698d198f261e420c8c5d50c41063e0c7806703211466033806d04d5145e28b80710a31) (q (ReplayFast.packedGroup 6 0x281609d819493ff28144ff8e2f1de201ac0348ef29de328144ff8e2f09ca3bc40ca806d1de7147c7864ef189ca3bfa502cef109ca3c524ffcef109ca27fc780839d1a2d27fe77b8ef11df2343468983f909ca3bcc7848257140a11cc4ff4ef989ca3c3c0c74ef79de2139477c822704ae3c5477b8f089df33bc4272818f1e223c3c7178ef91e3b145c68b4f118b0e0e9c7884f1b82f60faa78cc5871bf13c5e2d485b508713c5609e8f011e2701ac0ca4f1187d605ec31c4f0f8b120c9431c4f0d9a1e13ac68a4f0b8a72150c1e54f09995e32ac783c4eb19493c162b48e7a9e0713940ca4f01827a124277fc06f03293be677c84b7097e282a77cca1909722822778cef104ae368c6b28ef91a1a221c25c888c9df33bc412b8da31aca3be277ec39d0a3d3bee09f82bc9df30fd44434ef19b463bc477bc4e51de53bd60768db49de7036c134806d03293bc66578eef89d23292776c0d71bf53bae03882689dd3159c773c5d70c413b9624c88e881e703cc2e24ee381be03f233ec0fd1d421d920ebc1d70381199e2178104809b01440268053034a1a6c33e86671dc303ec00280949dbf116408c4edd80d2147276dc0e702093b6674b80fc9daf038407e4ed58ce21cda769c08101453b4603b80af012e3b3e330866c8d1f038c0a4810f0d0a1a3a766c1490d16197a765c07f01a202ea2d0cd191a621682764c6070b3e1d0c36487990b41167e2cf85a31d8f35cc695cd2b05893b166cf8e9e9d8707840d84ec18952235a6ddc0351b751df639c85f88e231c443be4ebf8816101c576444d8bc211cc25b844c9d7b148c6b94ebb8bc617845364eb98cb61dca6f3cde70a053ade03d80ae9d6b0e445ce4eb3826e0a72757c0691d5d1b4636886889d6337fc2324d878bca366c6c387629d5f019c15e4ead83e208da3c4c3930f113aae2f28d9b0ea23aa639c8796832f065c0d24e4184ea0b7472082d89d4f035c0534ea5825e046a751c0d3017d3a8633b86829d3f160c2a64e9d8102054a74dc08702a53a662eb82ef04ea186c29f82dc9d2f199433d4e9580ce09a2749c1fd05bd3a462ee8628882f03d420b801d02a53a3e2b382f10c3537766ee80989d1b151416f477785ca1dda745c5670c353a262ec85c49d0f068c2824e858b0617d41bd85109d070e742904e8186361d0273fc57d0c5539f618981f10edd39ee0f9854c9cf31624190863a9cef0ae42fd4e75874e38ce2c18e329ce717d428a444f821611c42274e71825a0452737cd870d8537462f681b50d8637441574e6d89ee17b43b64e6b84ea0b62734c20105b5399e39c85fa9ccb042c6db4e638a960882730c10b0bde36da72fc3a5015615fc1ef4e5d84de0b1a72dc133023536360ed81c49a9f18c43178d8d1a9d39661b184369caf14d424e4e55881a10e2729c13b057939461ae84349c9f09d414c4e3189ba38c2726c12f0229392e17786209c930b8c0f782c89c8f162c2a64e4583ee0b5a721c2750b8939060fe832c9c7f02240604e3d83ee355271dc1ff1c7308042344e3781060282715c5dd1c5538d60d6821c9c670dec1f24e318616369a717c5f10b0218ca716c56105d2184a715c30b0c5138a623685f69c4f1adc3094e2583660da428a4e23868a0df2710c6131b9a0b1a70fc5810be214542888e1d83ba148270dc40d086938660ee81c09c2f172c2814e158ee2384e2fb8e118e161dca707c1fd049d383615b82969c17021c05c4e098c9a1dd2703c1e1057938160768e03826204523a8c5cb0bf11bf61d2840b0e961d446c886fd0e2212741f0815d08a107ee125824d03f6070a6fec1fd05ad378604380c09bb3191c3364dd5810e02ea6e0c3a707c9368e2c487869b27162431c4d658b0e1e1a6aec5650c3135061b4835a9a7b15941e54d2d81da0452694c4a714e5346e0f3851e8f27161c31946f98df21c3422643e78a860f9a3c4c34507011e0e23885f68f03180c6c9477984aa3592293c02f1a79149629385248eef180469447718bd637023b7c6071a591da627b8dfc8ecb00e46f0476389ee346a3adc1e51bb11d663038dd48e930c346ae47418c06368a284c0811a810b2630382c88a0713d428140fb805203ea1adc4f70a1106a601581a8834f00ac0d341a5805606921acc02d06b10d5e0168356837300b41ad4099804e026204dc027013502560138094812f009c04b410f8072043a088c0390221043601c810c815b00dc05640af806e02ba058c037016100ee01d81b8837700ec0dd41b7807606da07fc02901fd03f601480fc86e700f41b94375807a0dd21b8c03d06e118a630186288d531e24354473d8f121d0232dc7930cb51c2e3c987488e0f1e4c38546b98f261ae2349c7930d2500363ad800c8d4b1d6c35246658eb61992338c75b0ce11bbe3ad87068ddb1d6c37746e38ee21b8a351c7710d451a163b886848cf31dc433c46dd8ee21bb2360c6dd0d811ab636e86ac8e231cf438847438eca1d6239dc7650ec51ce63bc87768e671de43a146d18da21cea398c6d10e611b9e36886e68e3b1b4438e47098da21c22378c6d10de11a6e39c869a8c8f1e0c32346e18f061b82346c7830d1919163c086448d3f1e04399465d8f021a7a2d3c76f0b4d196e3b485a680ab197402a46558cb60152324c65500a90036324800c8c97192c00646478c8e00326efc56d0a17) (ReplayFast.packedGroup 6 0x123a22ec45d08be17127c7c0e5025a04627c6c5d51ab91136205844c9f1709ec0ff82d68a23145470c85109f130fe41fa89fa9f0f15a41114f8581ae0f2a7c1c0d31c153e06020803f03093dfe06d8dfa9efb102c24e4e67860a1d0415c8e670f2d3dee2f48d7289af135c44a4f7385de3b9a744c5591c19385627e85f510891a4633886909a970bbc30f4845881a3a223b8ce270c491cf627b877089af22344228d4b0e7a135c44d8587110e132c70a48459a961cf42da84d71136099c42284cf1c2b38544454d4b9eaa352c3c587391102225c7b8c5e3057217e26a5cd4b076a22642a9873d0b7e170c2d784d711363d543d287a70c1a38b430984a70952218c1708889110a07dc2b48d55081a104471c83231116054c440811d108a006c0858d4f187d352e6a588969e8f161c1334d4b911e1cf426b889b1ee622647a3888b0bc211cc7b88f7b110e16fc3d287a70c1a127c2508889110a38ec2b28d4a9ef73d542b8849f094222244428565032217dc178877b10c63de639d8d8a9ee317847aa85870b02221c6f788929e8f1cf470ac40d1c293cb63218d648e7b1cf479688929a8338b46bf8d8a8e7b3dc444c88971e8e222c2f0888d09ae226c7aa856d0e7a221c2c38881057212a42fc88850ef60e9c3a78d4107c91cf62b684f70bc2154c7aa87711bde129c3a5846d11121cf42ec8f7a9ee7128c4474f7185de0ed4447888d093e222425085d50c4215944424f47912e3cb4449856d09ae226c2f98f47111a3d544408f710c6e0ae42fc877b0e9e1cec1ad8d8b06d2218c2308f7305e23ba27b9c8990c86129c23e88889ee3220444b8f2d112615b426b889b0be63d1c7aa8323057217e43bd874f0e760d6c6c5836910c6118423581f71b6a09f40768f6f85da0b72796c4d71136223413a8f2d1a7d3cbe1bd8e851e9211ac28a8db503ba007c0e04f2d8bb238567b488889bdf15c427b8e14826304c408d4d778e161e12448c78d0e76163226bc88d09ae3cb444783b51132154c7aa8f6f0c2612a444283a71122224c27e85831aee0ba443148918ade3cb444783b511323cbc26b8f550aa63dbc448888b1b8a1e5c39c87990e8a1e5420585e7095222141d384a71112184c17086030f4a1e9c27b8f790ed609b47b984351b7a0f1c71d84111c7214e404082d702a606041f54891876a22642548885074e2244719873f112634646f74f6f8ade3cb444787851a3237144458f2f0f1a1d144484f4986f617d42304def9e96366a448c3b51132154c7aa84a71112103423e843506a622426e2c5e71bdd135e796888f076a22642a98f55110e37144468f69111210344458d590f2a135c326861289af3d5425384d711113716796888f076a22642a98f2f110e3dbc7b888930bca37143cc87970e8a1ce47a488891ef23dee7b984349ef33d5423685f7112d3dde1d083da9ee70d4c7aa88918a0622427b8cf2d111e0ed444c8f2f110e3dc444585e71ab23dcc2db88970aa63d543ca864d0c260b847aa8e0d11213dd639c8e289ee73cbc27e8e438c1a390a7b8c4fd0c1a17d47214f6f89a222327a4cf6911193cbe796888f076a22642ec888d094e2222796cf2f112e15bc7a486251e5a22643cb87390f321cec177856f1b163dbc2b388629edf17741da888f1eaa17dc23a81911111353627e8d4c9edb050c60e479d9ba61e746b94f6b83be098a7b4c4a7093e223c7b3c3b511313d9679a85f69ec717dc708835a9ec309e4074829c876b175c1da4f5d9ae614bc16243b5876a22327adcd8b1eb317e4725c7390ec11aa612e820e876b0ed444a88970c7a226c35488831eb2392a6c5c5571b153d662b785dd0a7e153c2b3861710c609742c7875d1a3235cc17b8d548d530ed444a863d113615bc44b85dd05fe35cc3cc873b0d52153c2b38d8b10c51aa61da863d1136225c2ee88950ade0bfc6b987950d8a1aa429a862105c2126c16446a9876a18f444d88950c423d640f786a89eb30b847ac85570d530bcc43143b5912a18746ae888505c218642b3886305de220c30381ef112213d443185551eba097428b8f5b0b1e1d7c3548d21076a08427afc7570d4d3d76431826504ba32c27adc56f1c5e226a672c36f19c93d662b782ff1d913d5e0a1810b18393d5644885cb112d3d4e4ff88949ea30ae417c8ded1e9f37a419b4f4d84ba0cda7a5c30511011d5631e87549e9312ec4464f478bc622027a2c56f0bba3cac6b944d78f2a36443cb860105c21e943d38405081a222c44685e709ae0e9424e81411c72220c160876d09ea224271cc5c31e1238e416e4e0d8f321e5c3a287390a0a17e40d18e0c9e8716dc14b4f419e621e6279fc2751a5e0a5c09b81049e7b1cf43af477d8efa1e5a79dc5051e733cd42fc4f37881a124279ac73d0ee93a1e3a28e869e671ab43b34f318e76163a797c5e911013cb6251888c9e5735f42c642b58ea61b0415a4f2982f236d2793c15d1da13c960748efe9d3f0e041be8d511d3d3c8e08c80f181e203bc2e24f2180fe034405080a31d9602e478fc3a70b163c12788c3710ce71bc433945858b0a091a786c5390a860f221e7c3cf0a7a0f1a784c27b03fe0b7277fc13502093be6324867701f93bde29f854b079536ee09d80d31b750fb6378868887cf0f9c1f64ef38b0218ea778c07100da124274ac06d1d29002e086800b036d))) (q (ReplayFast.packedGroup 6 0x3dee1828f7aa14b07f418f82dea1470c2c26a8628a1430c2c26a862aa13f41ac761509d8102029284dcd8b0eae1d722c9c5510e8a1aac39d905f04220ee42c94e878b9615447a08f9504a21e64743821c9d8709d476150998bae3e2c13a8e3d05b23b0e84c80e71a5e3b0c14c509984ea3cfc0d8806d03c2041414c5097872e148284ac1f104de06d4849c2af046a424632c86be9e8716a47a14e3583ea38d2847c1fd1aa9423612b8f40a11702cc1f3508997d204c45e650879bc2030404482dc822f039408b50858b9e420e83390819c963dc283fc5e91a3234c46b9852f1b95297e2ee85e914bd41f62ac85cf0a093af62ee85c90daa1b4c3268d191d7a184a833c57320cd41ee01980630062018415e814c9d673acc14b5057804a011482b5079835a068283bc5510e8a1cec82f83b70b191e463098dcd0f2141d67a085dd066a41ca784d06b1e1141ce3be8f949e8315bc2a88f411f2941c617281f11be237346e5506f85ca184c3c28d3105fe17a46e5852f1c4d41b61cb837c9d03184c35b8e80a0d7006c00f81529ebf09540f68f5f04213d667ac858ea0d33aa47ca4e279c4e35ca4bcc97909aa2baa762c4fd1d893f960668fe49ccf177473346fd89a61bf2227c5ef089d38063068e008f3b17a43ce50318aa640c2833c5532059168617185a0a01b032480644e380f6138a684c5dd1a11403e064900e9e4f03147934e7181ca39c277ec1e91df9167e295859e8ef315cc3bc50578b02415a7bdc56f1ef53f660648fd89f8b04947e24ed1818a3b426ddc1e91b753b062518ec0a0cb177c3a8505381b2414a831c1e3209940ae177902a9a030eac68046678272199a7e1c1e31f8541862f98e78832f072c0cb505f8aa2385a39ec5770e793ca60778f288ed317943b4476582421d923b1c5e50ec51d2630387489107135c4414dd581a237527e8c07f1fa1417609a8eda9f230e4c7c84fa381a23e8a779c5f11de5416e2b281909c470e4c711429587260a525d7c033175d41662c580b7049d1e76188879d1abd415e2f88510a06b09e481a4de38252378a72fc4d31cbd4156179861e95d3407c5744ec783e6091a291c5230a523b1a829c1df042a09aa828c76b0d760aba09bc13705220a3a827c5650c4141361cd851c9c1710ac21985c49bab01fc765858b017105f60be8dd50b16382a6eac17d1ba9412e038806b04d541261eb816b0161411e29e83eaa08b079474a82bca087349c1fe50418a8a152c1f7503f9c3e145a81ec5390a8a087281dd01f123623ec81cc4ad12490236047808d0a9940de1a28362a06b09dc01241d7a03e246a0cdc19b03ad3d461718f50a06709dc13c8d9ea0630974716902f9afe1642816c2570b1d093609a818a848b09342a28244846f15cc11b502b9aaa175c814c53f0c41408681083c4878f3e441e3502789fe0d92812c0d31ba9408e06b80810141407e80f849f0946241a6f7c5eb08e237ba684c5c90ee1340604e81f901212fce5f98d0907aa3402810c56901420f3a7d9c0df1f65407e49884a711f940761c6834107a63fb2771c1211dc53f967f183d31fc90d1e2c183ea81eb0d8476a834707c902161be8085070103ce07a80f2a0370eec80cc07720313e660368f98a033031404b4ff786823fda80bc3d31fed4056274849909bd404e0368069031540461ca80729fb301ec7ec500f87763c9a806c1631fb1402e1d883fc8de31bc402a4225827a124a10dc21b0a7e0892804c441091d0fb61f68374a00f106407e5005827a3772801c1731e41400606b80a29fff035c0504ffd80420cfc08b844106e13b561a2839306c1138e06483d709d212640578ed509c53fee03c80969ff317cc7e54fe58e0a1c0c36e86611fca3fde1c483709feb04f47dfc0d303253ece0908fbf1f653fce03b80c5015d3fc607681189fdf01fc06880a29fdb112c1b84d4383c6350a7f5c3fd0e0a1c04371866b06ae00240574fe98b0e18e27f3c44b0cf93f9600480968a4f0204293428f81d2041213fc28f04fe17127f1c38907a60ff27f0c3bd012d3f7e1a38362810b160c2894083810602142a64fdd87360d927edc23101593f661ea80ae9faf057475b4ef980523be27eac1811c15199e07386669fa7175430e4fd181a202827e7c40d08d5377601780d700e50ffe1c680c9077201dc6ee83fe9f9b0e1c1a0837106ae1b843754fcb8b0e18ea7d8c3e7074e0f94785858b1f613f262e486128b430bfc0f785a09f8f0bcc7744df59bea3f1c7e484b111a93f2647d8fc7894e12a44684fc58892043a7e1c39b0a413f0607081290842378e07e8de308ed122e035848a8cfb048406f81610cf93efe75080fc9f7b019c035848e9f7700b41c78db89f7301ec0564fb7843a088c06c80a29f6b04847d9c0df02193ec603f80b89f5f00cc01782229e2701bc7894fad826a035c0ca4fab8ace0bcc2d686209d673acc15e4ee19d52366a33bc6570c92198c33b8ee09f53005402b80a29f4f079415e4fa59f3604127d1c07f01793e86343810e9e8b15447a24f9f824a111c7cec10f1bca11da7cdc01901452e7e05983ea973313f428b47a78f4a1e9c0394b5b97322e7c2248b5a9f3301a40ca4f9785f237b46f4833a9f2b15bc2ee8d728a1f0e5c287429f853e11da7c9c5390a7e092a76fc1331dbd143e0ee850e9f230d141b2445f872a) (q (ReplayFast.packedGroup 6 0x18fa841c4a7124d17ee0119083221a17ec17c8d288bf72514457841b85ca106c88585291f91106e17285d10572178c1378dcb22161b1c7e487390a4a106c2fd51198afe1d0a886c023221a440a88bc5890c7510762fb841d20bd443601190830ba20b942a986130f1e1b6c8869115894e229a889c043008a1452352c54b043d06de0db86a50d0d444612b833aa21f15b42c7510d85720be419c510b8f1e1b6c884c2b9067125662538aa692af255c1298958a20f27441298a26a107420c0119105894e2482841c0232106440e2538922a2030c0c7a6450b8ada177c28550f98e8a43c2841d0f9004622fc84188a69e9b38b46d28f4ca1fb11c448550838ba2420c87e90ffa1b21e2a87ec55321fa3f22543c4b1150d43f617090fb9b52135a87cc4a7004543de2ef85f89e9b0ba47a650b185ee3bca011d0b10046253287ac60704de37b42f78d34804742c401189488d570bec0f882c8842315743a286ab21ea08441a98093079d43d62ae8502a1b7436c6f647838b9a1e0a4e0c5cd138143862e690e0a1e715c487350f186aa417a877c019020943b60ba818a8f0717843c1474781e60562356c5570a0a1d1c39986ad0ec2083c875c52f0b1d43a62a8858ca1cf0fcc2c650bd8ae215441aa83f31e7b417c79e858c804742c445a90bd2162008c872d0d110fd438e28c8fa6a17b42c485e50978a26425c28a4023804642c446650818ada4202359c2350d66142a7a7c1f104ae3d3c16250e189ee177c85b507984ee41e286fc5810be2144a86ec7751ee1436e36390d98e723dc2394c6070e461ca43b68dd30a660b2a86bc39906c143562c986c88dfb0dbc37e873ca1a73d3c6e5507983ea41e27cbc25d1f2d42c631e894b0046432431e89250b9a18f420488b3216224e2868c25d1ea1433e12e833aa19b17341aa8f711e6a417a858c4f50c0e09bc85850cb82862492864c63d1195430e1f5839f0e850ece1d98590a17f0b8c43e4ac98aaa1544564509b874e0f2a822c3552131300e180833a9343158c3a1449783ca098a011c9a1004618f424b909b0642251c12b8898892f125c6018c0b86423a4a601d09b092e18f420c90c3059e0b5460190451d2a3b6c0a681af04d201ac29090c9217e302a601c63d180643264a590c7857222ca601c32318063abc6a24c03883213bc82e8c02a17f03e40a68299128e252c45981a30b8e178c85f50c39ede125a85fcc7d12713dbe0fb82751edd426e24b8e9385da38f26d8c5711b612de615c89d9836a42fa24bc63d13b218f424b832110fa251c44c894b11660ae44ef86d90679277e2b98f78892f125c8478b7904ca277a16dc32103fa0b6a5bcc49716f20c8431e887d128e22642b98d8b0ec21ce48614b7985b60b642a28b778b6e18ea4ecc87d04ba251a24bc4970b12276416982cf0c7a09d420c8ef31cf216a45bb85191db63e9c597829a96ef091c0d989471296250445985cd057242fa24bc9d9059e18f413289dd16ee2de4645887d1132249424b894703da155c2b9909a93b318f413a8e9313ba2762862c3c107861532861c94b116643062e68f7093b318f4170894b0b9a27644594e9386423a4a011c023217b3f1c31f4c3786de30da79dce95198131f62a88f3a980731f42108c02a16b1d8439c8f71116942ce2d88620a163178c75c8f70a15b25342f188b4a13f3edc0408222a133154482f8f3d0b1d008e011863ea0530e9c6d640d981b2029a7b4c5390a860f127add09f05b9008e7ad802305de09942eb8ddf0832427a7adc02305de09940fe827505b932462b28dbc80472784177802293b30ae47b889ad866e1b6c3bf40238832175c761904f0c42008c00d854f06ce02944d6894904ba24ec4718355176626e61dd8c90935b27644dc85d306aa140c3a2877b1359278617782750bae40a416e49ad93c23dc44d64def8ae6163a6c7c01d1b1d377e18f908e93bf106482e89de980b015438483fc960f01ac037818a93bf301421084ef191127062f084710bf5268617b89c113be18f485e8e3d1341277e4e0894f05ee106484c4379808a0de401249c185de42cc17682f71ed2270486088b2938307f42c48b2f04ea0b7c20c814f1de639e42d485db0be642b44e08def128242c40d989470aee2c1c2e98ddf1ad21d3c3b0877b1b163dc44ef4b2f975e091c12781df1eb52c1e5978ae1160d42ce177863e8e171c2c3ae4c9b97ba0f6464d4ccb8a32330606d818a9857332c615844b1981023e047808107952b960798152935709ec83582de93430bdc31f8ef31b5227748598ae5134227046d482f7216a3bcc5728ae11aaa151431d89ab0be629b285ec63f1b5242f4180830312b94306181885ea17f177c2b6850b1c2217e285ec965060e27c285dc55704213f961dd8fe4a10342046c550b980420d9285bc60508121daa85aca3506022a027b4c8b313570c047b48a28934315b417b8ff91e8e176c4d58301134228d42ab85cd05723d624d5c56d150226ac53685cd0aae11c42c78e4b0bed42ce519830114fd2b96518830114f5270652a8ae50bc62702858c247049e146406a810504d6079414d50af857a0a6a7adc0d504d537be53f8a8114f629b4570c5cd1bdd27064e08a5515c62b9457082b90b9a15b47ad50ad83fa35bc82c90ab83b242a606d826aa14f1d3c28643c99f220f226d6c58b1b59) (ReplayFast.packedGroup 6 0x2e9a19ec5cd0322178c13786070a56075c23a919f0eea1dcc3628ded093e167c170833d083226fc6b284891746196c2eb84070c36159c4e449bfa0aa275219ec52b03220ae417c81d7233e1dd43628ded093e1dfc36d8609227221c44908fab1e3e223412b833c8b3f11d42e6914a8a7f17344e0452b8a56064401182f9057217342f1826f0c0e456c170853f21a23d3c2cf8d651382242a2cfc60913aa2c5c5158fab1e3e4334563453f963e2c546b284f5225e2bf2295c4090322008c17c82b90b9a178c137915b05c20c668a982af8daa0ce20c8c1910b9a0c442f191a31ae614ac297826f0c0e352c18891a31f2a24820c8c3110bc6468c18c8d9b1af23e544df819115d62bd44bc8a13099a02dc573837b07cd064656f89bf1652468c6bc83110bc635cc2b583191f2a41fc13781910a7e159c15c8aef099a13542cf9183143e27344c08ded1ea202dc3638251055e09222cfd1a31af22ca483f83111f2a366c0c8856715de178c13789db16560b8c2e5859e95df0c448d18f95162a27442e590da95bf0c448d18d791f2a2b7c57584bb15dd2b7e83f8b290c462cc24dfc31123463e542f18d730af62b3c594907f0622178c8d18d730af63e540c88adf0ace172c86d89be966317548ae4b29a30e2ca42e683110bc6468c6b9857b0ad614ac6cd8d791f2a0ae4571831104de181c58e8b31081213348288e73161d2ca68c391a306223e545948af922fe2c722adcf350ab52ca68c391a3062235e47ca8b1d09762ca22cfc4950b3d468e3ca86c51bda468c86c85cb10e9468e8d1907f0ace43642e38620a1b343643cb51a58ace06428d1d1a3230f0b948c351a38f2e1ce449c91a18b963dc28cfc5cd08ea39da8cec3f50b21466e1fc85550b213dde1f88f769f3b04947ce51938bb210d421c835f2325462e21c843d090e0d8a8bfc3110bc635e46cd918b22fd466682f919706a611b421a51978b9617da80fc609203d46561cc843c9ce706cc7395193820601ca8c8c3530879156e2e5855b0a09463e23e84f0a0ab159c82a518d88e617f28c5c4cd161e103423e8f4916610ac615c82b08a5b14b424e518988ca17d414a51878bc617242915185894221c283fc31105720b8483f86d3067126fe7ca8d730af626fa8c1c40d08fa3d228c0c47503ad45fe7ca8d730af62b8a739c37b1ce518b62bd84d10c59148e13783110a4545f60f98248855f06cc15750e1894e22fa80fc58b1cf53bae2e68eea861f133c1874f3f84ea0a740738f3e86330c6480f50a7a1c21dd487b441d883a3e527b2c1ef0f390abe35e82ae9aab429c38742a1854217e23abc1f10ead352e20490b70eda1e543638d790597126416549a19eca417a3b7c2ef1aaa14fc6a547298c0e07bc1d089a08a630b8430f430f861e09bc303840902861ca424e85350a6234d43b74729861e09bc0a187289b6717746d9517b8ade3712897c5cd080e44ba5d4c4fd0a2e2ea2800c081200145e618e8d72883b13d42ee86030b9a1e643cb87450e7210743b65177816e162c8bacdad0a96092a3abc57f07421d5a88cc3a5223145ce2a282209c5338a47a451718aea14328b7c6430c6945b62a887428177034c05d516b918245a61728930a2cf17cc2e251658b421a9a8b1c2830b8904b63218636822f04b408b516186f617d42c18510a2af0c2480f5135a2ae21ca0ebd13503ad457e5bb82de8d6313dc2bc81b50d614576320861ca2b7175c30e427384e609c432286950349075e0eb88d693af266c4eb82531459456606b8a04a2af0ba44984a6f8aca3dca0ebc1d714dd167e301859e8a47148c83749c1880e27048a9c6070d8a454a80fc57d1ae53d762b785531c4d3bae82f841f0bed32ee7c88cba83af075c3208b138aca455a2cfc59f0b4e1db46e987971eb9167e299859e8d9b1b3424e4aa58ac20ba4713409980ee031404c4a6f883240ea209c46508c6104c1bf49c18eea27024e7c06b1dd5075e0eb862314de10644e78aa5203e15946a588c0954b2c4c55285651a95273e49689cf0832451480f49cf925a075c4e78b12a2af175c30c41d78832183c0eb515599be2fac0b58c30a2a7168c3b5515185fa0b128a7c5f304cd2b9686888a89337097412b899a94df008c89c8a6f093e248424f8643229e2b928a5c2b905f2452c73b514f914e43448a6cfc710e12b9624f84750c8615942e68643117e0bbc13a913315ca135c43888a71cee277c3bd514b8efe1b6c19c51499092451e1928fcaa27b0bbc6d44a6f8046451c89e49cf94de43447e389cea28f24b48a286428e8f02343a351459152450e86891419f8e21ca89ec023227944fe7578a049c7b0de42884ae58bae182c7d58e3d1ede18bc3188323011a2b9289ec64308323d6c4605139804644e424f84ab11a944ee6fd813d00d6124a89cd13511ad44de1788e44a26b129448d4f5b9f8e175c177902b04ea1884191853f1eb544ce1908dfca263181c13785e31d7239da897c5e11d721e0a73dc5671f5639ea896c2571bdd44ae2f99120a253095c2b98590a24f0c0c19e51258be61182891c303067144862c483250c7539de2f18e76a23f0ae445a45038bee107c281511d84a2088269bc6790e091496172860105f209bc2f785251a6e184a88dcd310b4714cc2d182c4a21b050c493510b84ea0b7a2fdc3011105008e011860f0bf6)))) (q (q (ReplayFast.packedGroup 6 0x6cc3b442a98542375c59089790bba13d42eb85c70bee1da43ba8773216e34646cd82a913e10a862ba8dd7164225e42ee84f50bae171c2d785a908da11841b4835b0e9635a43a790b70f2e1dec6c3902913e217741508d9a9b0f3dc45244a8b92f20a4426885d713f22a4481484a515150a2e4bc84a7117e171c6eb8b2112f20a2c65cc5590bba15bc6088df1217e0cc483a4c118ade17743c6878b0f0a1cec39c8d190b1e17e41998f9485172bb41458ddf144d0a2e513828b1642175c18f8a730c460c1415c863f19712bb64bc8b210bba375c2e38aed0ab2455c281c7990f2e1d1439c850295db2c842ee85c722ae1e5c39c8f711642375c57a85d714fd2b462be9178938f271c6c34a59860a0c244f249c786d21e5c7ba846092fb162c2d785a91e920dec74284831c3a14524bcd1ab16420a446eb85d70bb225e457684d109aa2b444be9029142e2bd457c4979938e0a442ec8a59182215bc4bc4a598bb20c2c1828960938f171c2ec8b210bba375c2ac89c714b246a46088309110530466eb8559164217742ec85c7234e389a52cc2e505fe46a471349c785222c842ec902914b206444e34a59a0520a442ec8a59063e2a542688a8c94b317641489029138e0c144728291164217742e3857b09a22a9460849c794b213445254291938e46ac1488dd721b22c842ec85c71cce1564684890320ea0cbc3be4e678ade15ec8d49029159d1ade2eb86b69977074c83e4c11982222fa148d0d905224452608ce9310e10a461488b2121b2129c2e390fd1ccd0a4665d82911642171c73385d90b5e16a4236841f084211847c88c1099772c842ec85c70b5e16a415c8e6708da107c65d8460a1b32c842e39187060a436474851b383ae46c624f8a74a35f064453a51ad8bb22962523c4b1148d38ae2548a84938f375c59089c7235a38ac2eb8946946328445118e75146146b67758db29c572c844e385dd1bae129c7158e879dd62482715c62906160c144234abd832222ca4e3cb21138e06442ec88a2938f271c2ec88ba938f17642eb8e2b1bae2c844e381f705da3a4c17b8af91b6615bc74387990ad241dc55e49c79c562c842eb85d9138e2be46d9856f1ef21e628d5c5d70bb237d28d4c56f0afa284a715c5d9109e2c846eb85d90b8e38ac3ca864d1be20c2c8d3d075120538ae7158b20a34717746d98ea9232d461e2eb88b29cff0c2473f46b78bb240ea315c6b70c550b2618982c8a2eb07b4690510384a2092a6d3c1f122312c8659085d922062412187c5ef061d357e2d785a908d535562688da688a335542284d358c0609bc69a8d5e964345d42eb8b20a2ff389422851758bb224142eb84a7129545c63218d948f2307bc17387908dfb17ac37e51538ec2419a8a5c55105ca37c43c6912f8e7644b2874c0230c85439617286ab1b9a3f226ebcdd70bb223fa714c5c70b5e38a2797c39703c614822c1c5831e5d425e0cd81af212d436e2a2863a9d7b12b40eb4e1385723af419c4dd79bae436a3b4c5df1c261da22f2c3690366179286ec57b09a2189286dc5d71271430619186369dd71e643cb87450e723baa85fc551217d1df62ee877d1b6542fe2c790990ec2107c39c9196a14f1cec833508d8c46175c2ec802320a2241a83fc7391ee22982828c5d91206241447f85a90c7616244449049a10a228a806c8bf055e229a775c5dd1dd53cd62c383e49df315bc26d85e70c493afe1ca83809d2f095c29f4e899d2e3b8a73dc25d0a7d39ce2ee86249c9704f4039839507cd391e05b858b01b645d2706c63d1ab90f8637d83e08d470c2c466400b8d0a1a8c0054e0980ee02b26ddc2f1234936c601181d69af307f47234d618942238a6a5cd4b0322253c6a7c5c9165243726a5cfc7032243944a44d4781be3be2594c2e5165134ce1d18742974f102c2924ba38b9239dc3ba8b298d8a19346e585290c252c8e1728f711c1237c24d5c1ff13552c5e17290be95eb0c248464aef81924122575c07b2019138e0b284e28bcb17948b84ae18be618da56fc6091cf52b262a98ac8958f00fc6dd4a2b8c1a353a4eac5cf1d1127262e58e0c938301a4290455b8ab641924dfc1f11ac21ad230dc6331a8e18da0cec19d038d0b1632982c48b3f02dc699452b8aa2106e8cb8e4b0ae20fd42c642cb89ea3ae48cb42af855e0b2c0eb849f0b3e0b94492431983e20b12165c61b06320ae417c8191004614ac15782cb0836270458e461b85ca0644011852b055e0b2c15c826f0c3627044df8e2f1281270656e85cd1c5e2c6c4ec8ae11452368c57f49bf8b9a429a30dc2e5055e251a29fc5551b6114ae15781910a7e14ac591453f855e0644253894e855f0abc0eb859f05c2456c0c882af03ae167c170913909131594773433d8ae20fd487442af84de178c15c82f9067a064401184890c3614fc4858da3055e1b1416281f107690abe15c82ae8c370b8c82a887089130644493833d8322127c0eb802306320b848ad431988120be415c85cd0bc609bc18c42cb8b9a10642f1826f0c0e0cf416581d70c8611d48cf849f0b3e1dd4172861b1aca12245d1876b080e2bfa30dc2cb03ae167c19e81910a670b944a742cb85960cf417c841b0322008c2e68419164635947178aff16363afc23884f7226114ae17c841a8597064401182f90b9a178c13790c10eea1b1485b85330596) (q (ReplayFast.packedGroup 6 0x16a44ba8a1f14d236541578aa092eb13242eb8da3146625d451344dd85ce0a2c01184dd0b06175c51982e705162c842eb802303ae26f48d88b2105ce175c15788ca937b13242d48e7892fb29fc1578aac8b07160c59082e709920a2c2eb85a921d225f46b28da3144a27c45148a1109a60abc4ae90c113f125f65118a6d1b2a0abc55145838b8e2c846eb84c905ce25d42eb828b21d213744be85711a8215442d489bd1b460c6c4f489990bc60abc15c89f518fa3d6417681a30b0526f650c8a631b2a0abc54f497d8b521e4c5058da315a5137626e82e692eb129c17349678b020c6a3abc6430f251ade1728ba28bb30bf488442e785ce1ada1e4c64313fd0b9e3ab85d905ce2a5459089bd1bae15641728fc916421e2c39c85c71ee246b4173cb21137a0b9c6eb85590eae13242ec85c70b520f2489088bb05ca3f243c587850e721c7c4b38f7112c1259e17283a505fa050c26989c71c410f263ab85d91bae2c844de82e7079222ea3acc40b028612721e4c4f50c0215641728fc90f1a369c44442e79642375c4de855907920b947e4878b0e72171c7b882e723590f2617387570bb22a52173c9bd0eae13245908dd70bb216a417383c912ce2a348a389f31532421451c43c985ce26f42648b211bae17642e385a9079244845918960879315641e48a1305ca25d47e443c98ab20b948388fc912ea2972173c9bd0bb2171c0ad875912fa102c518814305ce149452542e7881626f42648dd70bb216b42d585a90b0e3f2c17b84a905ce29144ca83c913f929164de85d90b8e16b42d58525148a3c7c4d34a318eb226f43ab84c9164217642e385ad0b5616a44f98a8d1f960bdc2548a3915322a1415c8f1f1e9a26ba4bec759137a1d5c59085d90b8e16b42d58a3113e62a34549897d1532231451c9081135e3c7c7154a319bae26f42ac85d90b8e050c51882e505fa38841378a4a9463050c6eb89bd0ab2132459085d90b8e16b42d585a90b0e3f2c17b82e705ca3f24710878504de34c46e481eb095229141d3854d0ad2269a3acc15b1bae26f42ac8b210eb2050c8724759844e1d5c26485d90b522a341938fca87930e9c6fc856907ca3c841e442e785ce1d646e68df0944b38bc78e4a0784ae15cc7ac49d185c637b46f49122938f169424e49bd8bae1764483498b8bc20dbc2bb8f6293070ae44bcc0ab021642224bac78d0f161cec39c90671ee227923b4ce2d1b4a36fa3abc7570bb2240a3abcb211bae175c2ec85c70aa21d5c3b4912d20fe1d823b4cb210eae375c2ec90488eaf0afc264875711060c8482847578992175c2ec85a9142e0c846ca908d22e1160e128903c899313242ec828b121115d628b8ce08a07181c3ab41a584ae42fa0ccc1d1040a06640d244dd9d7a2c82264c28b0bae253c1459082863b05cc812431b804618ca150c3550bba15bc82f90450e7e1d1468c877b1ae60ccc2fc42918bba28c2145c4c90b0615f4311828b065a0a4428184dd09aa2c842ee85d70b8e0a8456e89751d260c6a150cb2105421774264858322ae1e5c39c8dd715ea0a4428184db09aa38a457e42a18992160c148850309aa25e45908dd70b8e0c7415044c9964225e414885030992075c26e84db09aa175c2e3857514ea2b7457f897d140e2c6a2c1c2910a06137426d84d505162c842e385af0b5227a45058a190b06281c51245758a060a4426a897909ba260c52382910a06135426d8b2112f213240eb85c70bba1da44c1830b137a15d44c549bd89622a944d9431b949e0c6c4de498393061da459089790522140c26a85dd1bae171c65c88af13a20c6e18d8aa493070a4428184dd09b613542ba856f15b60e9c58c8e3315f91da6148850309ba13542d685ab13061da42ba89c71e3e23a24e3c29109ba13544bc89c7148f12c455849c7964225e414884c903ae136c26a898b89622afc4be8ac493072c844bc82910a06137426a85ad0b5625d478f8a870322291a4baca4f03222a3a3b4cb211bae25e414884d50bba3a4c17b8e871ae5140e14589791642375c2eb85c70a06261c65c89848a070a2c4bc8b211bae175c28184a715ea2632281c9790516175c28184a712c9140e5908979052212ec0eb84cd09a20a2c2eb85c7149225d44c1895d12fa281c4c5431d8ab217742818ad085430a2c1488b210bba175c2e385af0b52261c58d84db063a2b444e38afe851729cc3b48b210542375c2ac828b032217742e382e505fe36746f88e2714e21e2c2bd87391c52293a539c2a11493129c4bc476996420a84145819112f2375c2e38769197229a23b4c2a105160a4426682ff05ca1da2518d069232d1da659082a11bae156414581910bba171c713856f14e50aa6253890a85432c844bc82910542134414581910bba375c2eb8a550552292481489f10afa0c5453f8eeb1ae50a8659085d7235e0a2e150828b0ed1281e1828ee11ee11da62eb8b210bba171c53a8305057241cc58e42a185162bb414885d709a2133454582a105521da45188a068ed30a4426684d10bae16bc3b4902911e91da618f81fd156a2b0c5658d6f20b23a147a481d91d050aa6252897885432bb41458a8b12f20a4426685d70542288c56c9029094a2b0a150c29109a225e45908dd70bae0aa425282a0855315d42ee8a55060a0ae46b98ea920c90a8659085c705420aa40fe831f20b2) (ReplayFast.packedGroup 6 0x35c01a83b106be0ff46ee870503921a6432b812b16ca0a343ad8d4905122d7c5b18b6116d2081c0cb44dd89fe3f745b644678a8e0da42a080a907d216cc2df902309ba3eac47a84f308ce2b7447344f391da173c27e88ef0b6616fc236846b11ce17ac47989a111e1126e2a383690a8202a41f48b210936128c474449b8a8e0da42a080a907d223a459084ed09ca181424d849f0942151c1b4854101520fa429d88cf11ca0f2c1af88f111da23d47d5886b0aba024c29d85ad0c420b8427e88ef0a821524279856d1ebe221c5ac851b1a3607741244b599dda2e82590c54706d2150405483e909fe2c841d883bb06c601ac1cd88e9095223d47d580a716752d5e25488e896430da41c480c907fa1c043358b211fb12c8e06b824c9643151c2a080a907d2151c29d8b210796233a590c15b01ae019c0c54aff81ae04f40c54aed8a82151c27e83eb052901be02c819480cf00d42df84ff00de01b402c8067027a409c8c9836295c716fc2d6843895bb2d6c56e8445088e2d5a56ecb9708962d6256dc12f1fe1137602080ed09b92b6606b818c95a716fc27f85ad08723f72568cecf01292b2e3488148958b13f428b8b94814343bc0504ac39d8224c425088e0957f249425788d4956305dc7df4aa588ee460423c44dd8a0213fc01784dc847f08fc7ea413b81ae04ec8764aa38276330254fc58f1afe1e0a54ac2f911692a468868860861b17b42bc830d21292a3e4a68a8b916a352c4664a879d6a2e824aec1e712b92a1627e81e92099098e031805f04c5298e2178a6294ff04bc0c54a7580d63b72539c56d1a8129c60ec826a94c70e648134a4f81a6062a524c40d1b11125e06d8496948f075c4974a458ac23f22519c539208d20960eb8824946310342464a2997e20f6467f4a279a1a34141ea8bf48af715ec7394a198b0217c4889432f8b92154c2b785dd1422286419783311eb1286650885c90aa615bc2ee8f9520e61e6419a8f309423154c2e48c111f91282e2b0917493fb00cc6a149f583da373a4f4c041008a11aa4eece7108c9274e6ec80ae8ec71d8c46249c78ad236f24c6c445089230fa4c3c3bb07ae3b423a9c1250d1d06ee15381ba8d6b011480846938afe09bc17c85ef036a1a4c3a587530d8a194436086b51ad6359a11dc5670c4108e66ad9091047508ce11c852f0465260e0d682e6856b0ad428642358af208d2313c57d0c4d25ae177908e8d2717ac34947918ac21e4205ac3af016a0fba4b3c4f522d90b162ab82c50d51259630386130f1a1e1488d8da68e4f13d42ac87271be10b260f882c892bb13f428e49518b9e41ba313c62712a2166c69549519ae6165431347838aa6184a11ac30d0d6a06d46f5823484f705bc0cd81c103b60a5a0ffc27b03fe0b7a3b6c16f053a0a640f08e528eaf07b412986b08a5b346438f840b099a14b46e246938aee358a2ebc40b0ed9160e18b8c608a67190430f44dd81020092264c533119912b60b7803300620a6a227c16f00c600cc0188061215d04de0b78297026e0a72173cbaf0a2a3cbc289428b84ba25420d2cdcd063105be173844f094e2c84173816f08e217840d284c90516375c2eb85c70b5217dc3bd873b21d212b44c68551225a25746ca84dc895b0b9c590816f0bc2171c23885f70ee61c1c22784cf1cca461a227c44f16420b9c0eb85d72071113e22784c90b5212b43c988e8895b0b9c1458022889f2c84173816f08e217842e3844f0e7217da227c5c71bae2c84173816f089e12b40eb85590f16184c170869307a211040d284c9051616c401182e50b0644cc84388831306229a2c1c44f0b8e375c2ac878b0b06184a349c1a510a513764b582af12c9113e6eb8b2105ce05bc23884070bc206942eb91970ee61c1c4c384d9089e29d20d2cdd716420b9c0b781a50992137419187830eea19342538df10b070b9445f44dd85ce132414585d70b5243a431b41a58b52175c590828b09920b9c0d281d70b0605bc2e38023218238bc26e82af144a29d42658a548b0743a43c944dd88e223144c58a90834b0b9c24f85d7124905be59082e7034a075c256816f0bae0b9c59082af034a46ca0b7c5d705ce2c840d281d72362069426485d70b5205bc26e8323025913762eb88ca82df175c46585d70b0623d459082e7034a075c26e85d702de127c4c3416f8156131c24f8317233e0ae43b9877f0d261b6c0b791270282094c7b789d28b07069426485d70b521d5a0d2c4c909ba0b9c1458b211bae16a40d2896713ba160c18d856b138e42fc8a585df1189160e4b381a509ba0b9c5908dd70bae171c4be89e9218e160a4eec1a509ba0b9c59085d713ba095c4be49dd834a13741738b2104ae271e69482af12b1259e26482e7051616a44b349bd83ee0bb469d49758572160a0d2c97509921374173828b1642375c2eb85a9034a26f401182270c6638bc6b28637218214e42b58517138e289424c8c5313d20b3c6f090bf17ee09444ee822b1c6a071c63a49e98bbe178c53d49c795c626342698a24937b069426484dd05ce0a2c59085d70b8e43a47178b1b163a2de453a41a585ce0a2c01182e7094e132426e8b211bae16a43198e2f0ad626f40d29085220906960d288ae937b177c2f18a7092eb0b9c15485d716423aec53684dd1bae171c15c8b0f0b07154450344dd89ba160c17384c91642))) (q (q (ReplayFast.packedGroup 6 0x8d60f8823480bf003c030805f00c601943d3800f00be018c13482ab04ae1f2a155c2ab00c601942908cb085570aac31e87da895f0b8c7b242ab8f960aac2578af50f8912be15584af1b421ff2257c945055620e42a8912f0f31101e2a883090afa40b46be8d9a862b05bc69742ab801e018402f806300ca1e9a150c31503e2189a0abc30504ba055c7bd42078bd20b9429140358ade163a019c56f1b1500c601c8206805f1764413400f80621f3c01785c91c5a1e2c39c800f1ee21fea007c00f00621f3c01785c91c5a1e1468c856f1ef6168440387f2805f00c43e785c9001e0aac017803319721fa2019c7eb005f0aac00780310f9e183c3118061006a018c31f82a1005e15a440b883706aa0af43fd82b9197900be150800f006207cc3e7802f0066087c7d7825105c220dc6f8878f0db61ffc3fd42a183e6003c01887cf0b9200bc019856f0aa60a8410f8faf04a20b8454f42a18556003c01887cf0b9215a465c82ab006212c440a40318f9e0a84018800f20f60bbc17987e30fc90a8601882a1001e00bc019883f10361fbc0f98f870ad2087c41e825105da20ec40682ff1e8100c60188203100e1f7a018c7c509ea00c400784071052174c83d82ef05c2202c0f7883308121ff42f48d34880f41ec20385cb001e177417787f305720c148398808880f00c400781910fee003c227819104da0bfc20e87fa85431f543e287cf05560d540318061057a003c02f82a1080e080c13582b9005e00cc01a8c571776082463c42a18ba60a843fd4407855e4334404880f0fd50aae018800f10521fdc0c88807100900c601882ab001e188c03180650c7e148440f4031806200d42ea843d0b86113a155c02f006a0aac1e7881885570aac2038814855712bc0178035079e172c27a800f0bba2004236847d05561dcc8cb42ab9022003c3018d190e0e204c569840b1b6e18a432d82ab0fe912be2578821080e1fd40078191100e200a410c00f0c46018c03285210c82207e0178035178e33ec1dc8d0e900f09d42274801806200d421b47e383221f8a257c407125e206440084af107d20062ea87e08fff0c1415c83368fdb13142bd47e180c200c401a80650fc1101e0178035079d003e203800e8fc310dc79b843c8fbf0bd483d47a9881a10f2256c031006a10f2203c06300c20af4187c031006a05bc25682478b8610f20c9c5a90b6a10f2009c2e31f2d003e009800f1001004605b904120b1003e00981930022003c0ac41938026064c12388050fee01840088da31e1e046441087df02163db44114247848e202c3fe8da31e1e20bc3f088391066174c18742478f620abc3d441938026091c3ff880b0ffa008c41a8807106a1624030805f0c86101c417912b0325101e41c85d309ea101c25590f510321fb41d38ade900f207c030806509ca124c4a283f509ca018402f82f9100e0c940c94807806200d46718ce90846303a3ffc013048e36c403180650a42004c123806100ca13942498475006200d460a842519f11fe63ff82af101917663fc82af100d091e4028829048e0c943fb87df105a18f441582e50b922ca436a85d8905b018402f8192848f20143fb882900c2018c15c82f9057a018c0328521196d004e3de8add0b120c840fe806100be018c0328d931b523bcc009824721d2017c03182f104d5203e1788ac4900320044168841055e203a568c077018a2b447044add908220042278d4b04ea203a569c811099a204a562c1f30ace3eba543c393206d2a160b18fb894c705bc147410580da01c485c8104885310a421885c492bb291c47e46998d3222ea3ddc4a3117d1a6624f88be8d1f438445d43ed826a06321b3c3ed0ec908fe1a08370836f06dc08640f781aa08fa053c8f912020dbc4724067958a2ea407b80a700ce034c2d985410b7e13f40c5819502f605dc0b984e509de119431d878915ba0d9a280c8a5032222f21b3ca870a8e14ec27f863f1f563f441e5836708322e845c98b6d0a022d72053c0a701ee2d322a4c2a51f651406071815f1f390aa6154891681ef029c56284ff07363f741b1841901ee140434785490d3204d45a58195031613940ad817902ea2d245768b3d167e0e4456e87b981c63e7234cc39b12ba2d045428b4306662d1a347cac515a6140654285c109fa16b45319063053503de5d48ac5073613fc1b180350a8e14ec06985010d1e04f427783cb01ee064a347cac515a6140601f839b09fe0d8c7ee80350a8e14ec28083cb00fe0404012455d83d2355a2a4c5470a763e1207bc50109fe00fc03f80250b7e17040bb817301ed13ce2768fc0814f13cc053451b8aa23cf2279cac509fa0f4414a8517173a0f545cd42498f6a1f440c887ac814f029c12444dd8a82151c1f5449b9ce210e2124c0a9158a2bb42a3854101520fa4562849b073613f428e80a90a8215240f381dd16f62dcc124822b110d126e0548aed1735119e3328094814f029c5cc8b9c86bf05e470142078242351a0cbc49908961a3a053cac50936151c1b4854101520fa4562853b09fe029c1e58363119e0e6c1dd8b3a814f2b14033854706d2150405483e90712032401b80d708ce23a40538207032e1372103c0d71e05065e03387bb06be37740e483b10f720ff43828657032e2d3c0938b65150a2db20cbca63032e2daa053c8cf014e12a47d588f4832f) (ReplayFast.packedGroup 6 0x186e13a889d0c36232224dc275113a232415c8495119617ec2d885651f8e188443382e104ba0cdc24d86d68cb709d44648495119622742db85b1118e196c4668e0d0c7a22dc82a879310ce22e42b883f315a6126c3b0465b84ea231c464889d0bf63e543cb849b8e72186a0abc2b902ad125613a868f04ea230c13a88c90b92227424d88cd0bd218042fd85c304da16c427a84950e7e1dcc8cc88c6892b17a468c865b0e82125445f46c1895222fa286c35d0049126e13a849b0f76230224dc275113a17ec24d88b91192231c2e482b91e9a219c45f850d16ca220a286c5c10b7a3c7c5bd449b96c6188c3078275113a143446490e9118e22ec5b28883064a09d42e185b70b621b0445e8dab08fa126a360c275109222742fd826d02160ac4360877f0c374684461450d96c609d42db850d11060c9430d4b7b895222da286c275118e09d444e82771c5e23140da85ed044e071c2bf85fb0aa6095c639850d18de0f4c1ec91291af608ca286c8c506d214346b49152847306d426c836f04712d8e13a889d16c6220c4638b65919242144614b638b6e445a2fdc27516ca22742fd8b6504ea2d8c2db889d060a44844664b798946229a5b5c2f911612d962db8b6316ca0be45b54b7385f20bec4404b6b85f644844404b69914222a445788a5114e22b41edc3f507b52216446888f094222125b2c2f905fe22d25b1cb6305fa0be44234b6384ea2124181889c8e3f050c38f8d311cae34724cac25d13292d8625488d896bf05bc8b14b5d9cde36821f0c0e71d3908e6055857f1ab608e435f853507c11cb606287ce80030edc1c680cd07fa1c1438186e30cc200047f0472b89661cb439586e30d160d5c00481488f730e247f6447981c60e443dc918108f12d6e2d885c308692bae1ea8aeb0ce60dca33bc0290ced10fe21f83388dfb1bf44374b598bde22d25a7c53b0c312d3648684cd1235035606a8072945b215446081431235077602181dd00e5283651683f314190fc61fc83f111e12d2e49688d707e623aa5a4c927117e0c4618888a6968f09dc0d84b4382160ac25a0c2270a0e06d46c68ea317a92cfe0b782ef22b92cf614a91249643171421a835300cd2bb631e8f8c829f09f40a782d893ab172c39987390a0a17e40d182b7052d0ece2b781ef04ba0bfc17185a113aa3b243ae83b295bb078c0f4829a95a7158c6b84ac5a32a10e21a4c34906c907860f281e10435084e06d82131ed511e609284791bca0182531c5dd09761892501c56f1b8a06de83b8798815b038c0ae8148801709741298a02800b0734005866f015a001400381b6948b0f5c0584a2b83be0a5a3cdc4bb0f361d0474888b09417169416349d583de15bc12e91652175272631e8755137314e4319495185f625424d0c2e50ae6095c2a98f310d921e3418c898b8b361e0a4a8c2e512c9210612a8dee907f181469946f985f63d3a353c5a10d4e1aa235ac187031201ca1edc5eb06de15dc26583a508161be41ed400f801e1ad241ec00f1c9520ee00791929073003c71e4379801e0de241bc00f20ad20d600790329067003c81a482f801e38ea416c00f1c7120ae0078ec49053003c7584827801e28aa412c00f1c01208e0078d84869f003c1a7475b801e1d6a410c00f1b3d0ea600783a888d3003c2344025801e0092039c00f00e5207e40f83bd1371207e5da83b717651bf6435887710e21bf44214209977e082462c481b8b7e464403348198c16459a315c62b0f05205e1eb84e902d60ff46938ff284e700ac13948158c4644e2017c391005d204e09c8a629023180450547278c021c9a407c55121e520362e5898a8637188c18d42b18bc60ac23f9c5510fe5202e3068d78901315644a84807874e2e7a37ec5770df920162678e608fc3172c3f040fb824203ea11fc387047d0c3e13a830e80bf05bc02f480385d22912400c0c51c111ffe0b78e4e8ffb05bc721429782de0a5a14ec16f05390a660b782988ff705cc7c14313862644423fcc16f13a91fde0b789c88feb05bc76146ad8b961ab23f9c56d20591fbe0b78f3e8fd7172c4d047e98c0a4462354c5570d511f962e58c7c8fc7172c83a47e18bba41ca3efc16f1ec11f6e007839d03ce376a3eac1711ce103ee06f80fa8f9f05ac09080df08960dc47d0402f89d600ba3e5cdb31be6417a3e2cdc107ce375478542d185ea0b4414dc16f05351ef624c83bb11a910a609c842914c51ec64a587a591be12a449143718ce21bb4057800906e11e7e1a0838703711d3630682751c29189e2f0857106de167e1ad874d07b506fe05b858b063e383a05ac00f0b1617d41bd85150b3e02d40df8d9f1bfe044e089846a883715442f08473083517662b8873b21cd174e2088152841f155c0f68255041d12b60f782e322a1113e00e802102b10c3e0b782ed052d018e0b7827905390186092810e80bf0bbc697402f8252111c0b58aa51bca1d92007c00f0f4a00bc40387b0805f201c02f806100c60b9417d84ad089e0af413683191ba61e3c6f8830f005d12b641c805f20e21ff202fc80700be20fc0b7844f0ff2170c256882a8a472f74646823118b912c667a823118e9098e17b863480cb32145dc820d18a9017e83d805f00c201940b782f30fc2124c258806300ca148400782630f9e1e943cf87bd04a611d465444b1904a20d2155c37d1c3d)) (q (ReplayFast.packedGroup 6 0x314c7fd866917822f0c3848d06832f3ef40c540cb8196065a1b1c0cb019a329214ecd270c6d025609e809518ca38bc0c580d314ea2f1c6328e2f184617fc04a82471cb62f0a123c2090776233a04ac09518ca38bc63b8fbd00e231f409e8073178e30641cc872d19f5025663280951c5e311404a8c65048e1e4c2db829d027e0a62123cc651c5e17fc04a8f0f08da04f40b7829d0b6e170c1238637158a1d041b1429d8532381c14e409598ca02542c38e2f0f26064c3c485b50b522b147ef83e481ff05ec611409598ca02540c9863702f23c3c3a08e2f0bfe33a41058bc30412233a04ac13d18ca38bc2ff8f0f08da0e64213842d1e02062404a80bd003a462a04ac419012a03fc0ba86390a72150c30c85fd05e903fe20c809509ca056c71785410c1e145c5e38c1918a601e407080ff0cea19fc3458731029212d424c83bb1a151506717860b05ea0d8c68d8a0d0b6e1504319436386a60d8c01081191786082447988ed18de1faa04acf0f04ea0bb46948a0d04ca3fc45e38c19012a135c12a8bc117be309464e86a9195d02565e384d717ba0252694c3232182349e31c85b71d192f0e5e08c391786304c67f8d0d0d522fc23dcc3d30f7134762a9902f0f05341e10483fc99f337ac7564cf599ea123a638cc3918e20a9c66443e987322a1c7ef83e899eb0e641e74ce9873a40fa5d5c0cd019e03245d54239862e08e2671c85d109e211c1578848962f2c5c43382e9119532fe42984a7109d32e62b4822098b7035c7854005994a31c46648c3917e2031c091800497a32f441ea8c5a8e5f1cbc25a4cb7884a0edc4684cb5980e10946494cad842e0362018cc3918262f04018409584ae025264dd10b05e932568358df7010f054c4108086814b3f442c383eb1e320ebc0524c8d874e34f2048c3ab012123be2b6857111dd32068688846988b3bf4622814c968f080405e43c58a76151c1e24ac395860a62286c3a90a1a0d424e8cf8b029e2742561cb4702992afe5618abf123531ae4cc881f11a91d1e30580f318d61d1a5cac83305312d7e01c8b9480e301c45af4c7d80ba01642474c7984ee0a6a63bc39d0a3e2d7e036848e939f273c74a848e8a8314e42a2854116be087a63ac285085131ce1428d3e81ab079c06a45d38102174a637c5e10bbe2442635c32302a531962778f1498c712a442540a3a042028a406c85910ae2144426880d10b9318629e8e62988714e48b94c3396960fc41fa88ce8bff0e541c145fd8bfa113c1b145fd8ad20f2a2cac5fd0b2a17fa4cfc25d133d1a9629e86a497af0c0463b4a0198fe310c2718bd686a3009423483509337091450085231866266a62ecc9b1959315e0998ff0988b0e746a94b95807a2e520e7c1c9038a073a619c2571f1130a616a85c498470f9c1ca8c10810f021c1f54c1f933630564cc825704ba12844c9481b8b5a206a2d8c5b1196a30cc1538c6a8b6316c461482a3183d16c615282ad18c5091e2d8824681a3034403f8ecb017a0c94763428b84ae0a2a608c587181f0fac1f383ad07012fbe1ec8cbe83f73bcc2c481fa88d73fe42f98ef3052a11aa568c25d04ae2b420ecc04303b201ca5eec0cd018a2fc25e5c38d0371035601f80d4832f03346228079009603346118c95032e32825e0cd0f0712341a0cbc161032d2eee0ef81e502992ed633a867b0cd619947f983f3203112ce24c84b29767112c7e64baf83be079414d4095980e30945dc809500ee2f7a54fc5530b922a7a5d1cc9d180e311c6128fe7195d266612e825713312b766f885cf1bcd267e12b899e941b05bc56e8d3f0a3d28067c48a0d14012e7e1c48d02973701141c980729733038c0b08f9e972f20642a0863a972b00dc5e54b93898212dc4934b7b8922124c220841916c71d947508ee28ce70ec420c8ed4847f0f547ec8673047d29260bf8e70839f073c52481cd18c9292664081cf839e075462e49d19cd20092002c22b00091f3e1ec87ce8e8305ec751473f87120f4c3e740959d120252396c425077a2342354c3d90e59082e10583bb076e2f02105ccf7077a2f0a104ca2707ae0f4c5f7406580ca082c10445a79f8e169a353c1911291169e2d388ae8ca70abc47245a78b4e240c24a82af1289169e3298495115e21e46f68dd30b4e18f46a589448b4f22bc24a860704da3f4c1428935149213d44898945124217bc20585cb0b4d196e15c89d08ca712544578879125a25140c885e312920ae46f68f5113a21b1c129885b0e722254895918d12250a0e24a82830ca622bc0c889448ca73f1c14181a3092a196c24a828303223f1c0d1865310f5196e2b7886503de0b8c35342c58976242a141c1a3050622d43d688af058a415431e88ab116222a42e585510a0a1ccc3b0833d225a22844408835203d0b1614188af034612542fd826d10ca07bc17182c485070a0c24a81a3128a194c7e3887a8ca707bc1718ded0ca61aa2141c2830b62187424a865b0c7a352a32dc73f0aca196a39fc2832165196e39f85e30346196c46e82b90fca236239fc5e3034624b415c87e51251196e2f181a30cb60ae43f284a11241196e250891c8c3722d424dcd4b1299125613a88c704ea126c45b889d11920ae432d88c10bc6125446585fb0b6e3f1c433861b04ba0fe42aa877b0ee61dfc39d8d190db639ec8948d75224e22e444191491199) (ReplayFast.packedGroup 6 0x2b62149c5731e6109260ad8978842f0b5441342098b960b2a0ecc5df0ff1070e2bb859e832f0c043ab41678bea20e20a4cc8f188e059c657411385fa1a8a068d13f1dda070c55f80d10292070c89d81130862182430c82090a7214f43c38c750bea115c28b83e503b1044e321843108fe10343048dfb0c82015c06985f318e6065c63a821709fe208c1bf8112841316b45a741c3829204e41e78399085e124a0a4c1c322760524240819500d2034c55f840d0baa186421e8e830a720fa43c381d9986607646854149838644ec20c80d1076237ec0ad806901863a0c6298bc7183201e404b80e10cc6197c33c868b1dae052409384991999070e89d881b081a070c6fd82090c82015c06988190b0e20d41f5421f90f6219c0c888648387070c6fd8641043e3bcc53a8c33198e328c1998cea843f44ec32085f3081a082421e81c302f22a1c7e741c3a27603441e7835d085a103477b881b038600fc32086431032185c1e583ab1065070e20680910c8217cc40c89e91065064e1f38459030903460b98eed2276087c06886090baa3e3430c85390a7614f40c983ef2276034430485d5043e3e3430c853b0326159c0b881751f9e3e4c2fa85171bf6307c03481c51336328a0c9c40d08ae2a1c63a843c81a3064c55f80d11bf5064e89d847f043e064c2f98ae11c5e0b3c0bf8fcf089e0dfa0c9c1930cce0f3c55f419382b6087c89d841902e205d40ec8193178a2fd45da81c2848f323c61282a51905087e0ba8209043e417420682850c8217cc5cb421f841205d40b8913b081a10f42358640842f0f9c26e84528413185432141d983b2082447b84bb11d1082625c84c5124d076649988eb09a2246a056c07b0159070e60b8ee3187d065e2de85c118e9064e6098ced1992152461c40ff99e6333c1998cae81a3316c40340cb84921f72063cd751afa00d2053cfef138e3f42050c25704ba265a04ac09512662e4c48c4095969a2e4c16240718336071c13b8296806315442ab8874800b00c40028c651fd204e471780ff149e308a018c07118ca00c404a80050272065a04acf0f139d01c6038800516463194002842f00e200c409c8f0f04ca414c7d38217012a3da47a18632812b0254038c0050062036c6328e2f019604e40c5800518ca3c3c2178431006238bc2ff80a102ea05cc31c85390c320994749807081430f3c6298bc71a2e1ef46874071879e082c0638a4313f62a0c5599071156900c66328005027200c47178193014e123c1cc8fbd00e217fc0508eff1ed22c4c00f81c301a2031c0584193814e001409c803119e9029e0188fbd000a04e47d280a683033e6c77f40a7800a04e4018848f073231947de80a6829b187430f85a91371029e82e813902de37d430c818b1e1e029a018c031029a2c8c002414d98ca38bc28b8031000a31947c78f0f1f4610bc20c8e2f0bfe188c04a83b11ed218e40ba8c53018e053467f8c391a1a2ecc67b414d9a2e138c5fb409581ae31947878fa31c5e17fc2368ed31d4e3bb4694825f0f62031c45088b90d6e23d2018cc65000a04e4018846d031638bc53a8117096900c663280310a7218e40ad8e2f012a060428b8426812b319401885390c720c8c71780950a2e15942b482f5162e3382053ce2f0ace145c0a68c52812b319478780310a7218e43a080051f1e10bc71785ff0a2e2f1c62982470416031c61c8f2717e100c60188005014e10bc7868c651c5e145c0ad85ff02e62f1c1238bf10416031c7684031812a0014053842f1e1a319471785171e1e0a740188c531886053663584991449029e6328639012b001421783cf18ca3c3c6328e2f0a2e17fc3a08bc7048e343a018c00518ca3c3c71785ff08621864217813905ea0404149821f0d4a07e40fa835100ba016c02b80310f690016002809502f2396a04acc651c5e145c00280950c46364c7f48c571f46029a065c39d1a35001604a80d7027a00140c540c7841228a451340318f4e1f1c8a587d8800b319404a80cb027a00c47178623000a31dc24783991ed218e40ba80a68163239447a84a711d1001663280950196035c09e80310762056c717814d02ea18dc7f485a90b6a145c2ff8ac51e02139400281d91a1e2fdc5e0820901920ff4380866b096202c2002cc65029a05d431b85a90b6a2b1478084e50062064c1a98e2f1fd217fc28b85db012a032c1d88f0f02b630640148b5f1782031c00281c9090e048462040059df60012063cbc117e233fc61c8d0d194a031c3e744878412301410ac0c9019e2f7a002c46d038a401400287d104121fac40e414d98ca02540658e2f0c46145c053cc5317ee343c2718d16800b31c40024031812a319406580d7027a00c47178c7d00e231dc247845f107a0e6460c8cfb196e10940538cfc80630254632803101973c3c0bd8fe91f4500c66328e2f0a2e31947878e2f184617fc04a813d0196121c7d48ddd0392035c7538ed31f5210640188cad042a1d6c0a6403180622e8a12fc5670ea900c612f82570062082444340cb9dda02560658e5b0196319404a81791e1618e2065c09518ca38bc28b813d01960f3c78587891b8211b425ace2f031620340698bf7188205ac512442799622fdc5688bc6819731947878e2f012a145c1d88f0b079e18cc31c83990f1216dc0bd81751e0213940c480cb175e09a2065cbc70196))))) (q (q (q (ReplayFast.packedGroup 6 0x3c924cdc0671d3d265e0338f04842f019c10b40e980ce03a22a6c0670a99171603385c493270c7c0df8d6f1d2629c22dcc5b9120914ee29d88ae903705bc13a881a902f0c247a545e98bba17a445845f9902e17e443043e98b0e0fa22a5c5871de6457c3c4854b1e6925f6033860b0c5e30a24bccb1f099e2c421dec5a507791ef65f08bd3054e2f222fcc7bd10a2133442942bb8bbe0aec2fc4087a0d6021a4abc1031f4d0ace2f082b9021645fc159483d86060ac22e8c5d10bbe0d6a14fc12b053d205e3de8919099e249a3dec4d509b6242a396cd9509ad16e64518191117516b68748af886b715b41ad45498046241a2a3c023120914ee15c89448a3b0bfc44e44fd9ee2228a228d0e915f50f366b98d9b0bd222b210cc21901b10f16011890883af0eec0eb423f8bba08fa124c44104910ef62f5845083af033440b406783ae1cb403383530a8e14ec2d683c50c423bb478a83cd077a034446e43c58e5a019c1a983c5157d109e213892e83af1cb42dc854920763c4c27e8f990a3a3eac3de8ea717422e7427681d68e5b1cb43dec06706a60f12396c72d09de2ea2396c5b909fa152441e8fab1d4e145c0338b9d16762e9439687bd16a641745b6483d8b7215246fa41d780ce20f40eb488790e60b8c460483d907a2e72420c85f05ca212241ec3b9167520e649c82e5118520de18288a2906b066c63c81c090570bd464d8275214a2d1a145c28b12ad0a3e705828e857b11a421c413f827e3bc415e482999ba13b466c482787222e7a412c0d10009208e06d83ec9037209416f423f8bc6206a118c23f194908a61148c8f18be08c45ef423f993a2f7c649823f188d20862d78e54903b2fec5ff82ad1811206e2ef8a7c901b13ac14f480188c6011441440a7879e3da40538df88b5f16a42d784648ff3159c2b2909c8fbf071c0e2801b00d202f23abcfab0ead1f3e50b89f1055e27e23d3c97d15f11e064fb8a13055e27b214fc391053d1d6e59e84368eaf07dc2b38c4318c215323a4cae3218a10da390c257180501be02b806e8df31a1c08646cd86463d1c2db91368d77280463d400b801626d2354c25313991a9e0bb83ea8c5b0ae4180862c8d4b0ae418083368bff17fc6e183848c4f132c31346a3a1a216f44c9462b959e0abc52845ef83de07c44ce45d19c2243da2c2cf0b079e1e246e0443b9f1e3c8c2da843a8a5b095c2aa80c686a30be41a845258b9217da221c5d10b922a6a008c56d0a160d6c0d9836900210d462e4835086ef1b2418c435184de110c35b425584aa24341a888a906ee23041918f471de616dc4958525226e24b4439856d1b161d846b4913d0d86223a292c90d04aa0d441bb852d11810dde45485ef0a4a22a449782b905f209bc305892d21a221cc7d5856706ee24ac6e8888f064a18aa1bbc8a9125e24b4868887305720be413785870f86182c2f89147111e07c42b982570df2424c17081b3212e145483c87df06ee20ac0fc88368a4b22a41378931125e1adc2e482f90887149459484430d760ac21a8c90d04aa1a8c1a8832320550d4649688eb1236132c1d2840b12620d44495892f0e7a17243a58d910c9a12743c181410b091a8e475890d125a15c4351892b0d4a1cf46b487611b164502352c92d1262154c351892b118223ac4869169125e1cf46bb8fc88d4724b446082550d460c94454888f0d4a450c49746a58d2224c2351c92d11821a8c8a2892e8d4745bc12a469185f62682316cdd10b362762315c567203e3c7c0f982f3075e416469c8fb68c4b1d84896461f88160e9436687488b7b09bc15c86f88a5b0c8c2de4351864645ba12ac42d06a224cc48685e7125a15bc1778ddf111e025431285fd0f3221cc32c873b0aae09542c8830913ea02a44ae82ef20b63dcc5198b4a86a3246c1a88275126624342f3861f10e618ac3c28d190a5a455c0a090a5111d18ae4988803125d187e1a885fd9ede05d474945d9881e39422e0c0c920863ada2dfccdd1862111c66f45b38aaa17622a4c5b30a9116f63218fe88b0b3dbc89a41bd837a1612178c2f10475167e6f889288aef112c66b45498b5a17042df8b2088eb11bc55b84751581150e1cd81dc88df11cc2378aba8a8302b43488fd6804b11a472880248a1b1e5c39c87990e8a1fdc2e19198885b10b4497450190f611cc43744ff8b6a10d226ec5011229131e2f385e9114913162a9855710f901ae03589c0887b232c21e894a890f0e8c24341f583ea009225ac3a50e4218b2258c64f0939121e27a85510f010d468b58931118224bc04a85c912660bfc1a8892c89030b9446043ef87de2532235c945118e1a9c4574453813a1432227c4a1124510f655e894e885b24cc213c8a9032223021f7c909119a0abc45a43bd80ce0ef41db8b3887d320841f543cb86462b8218cc2fb06310d9e24f884e84834064767880081a33dfc068423d847a09042a6422998da08a41168bd482d30e241b3416387122baa0afc3cb02d2057c0b18bcc82d32f3c0b48c1c87972fb461a815d1899075e49781d715710ece1a0838706e90b1e13684950bf60b1a1d5c25704690e761ce88eb09a6246a068c0d1031d0e7625e84c711d10d7642e88611092064442343518ade18aa038cd8d00e10cce2ac8adc8637032452242d58aae2102165c55507650b162f9831a8303035c0c0429d826a) (q (ReplayFast.packedGroup 6 0x3b946234087837a32ac6528caf001230941a58459193a0f4c1c4803d0906010427280ed0932311c3ea8087180e0c740148bdf042a0a541fe8c050e060724330900520362ee2076c1bd1956002461280f91dea311a043c0ed00820f9c069817d010d03e60de8cab194a32bc0048c250696116464e83d30712120c23e844102660d8c80a89710e6a1f1436e8ff701f10d8e0a08009184a06f4655834b08aa116c5be81491e520d860b785c4869732bc6528009184a2b6c62384990696301c07080a302b605dc5ef821500f60f5c1abcacb015d0d2e0048f8f18490a561d883bb157106f623684f081f33ff41b08c92814700247528c24812f05c4696407f81da05c4726400989e203e460381350012311c0718ca509ca32bc0b08499012e2ee406b8357193a0e5400781bd06c61104051807f1fdd028e623849917be08542a0407f872a354403f80a3085e117a0dec0d7194a2df41e883d717be01fc7f789b51fa23e8c0bd81f3037a0a541a5902086c7058407190150e6a1cdc34286ef0ce2043c028804b1fae0ff45ef83b11fdd0d5e0b080e307120f4c22590150e6a1cdc34286ef06e2043c5ef804b20163fba07cc009188e3294657816101f232741e9844b202a1b443b240f986ae03e465a84191f210d5e0908009188e038c07e867f0e6232942728caf0cfa12cc22583b1076e32745438c92801332940048c9306c62f7c10a83570786301c65784f10e7e32741e38e22878700241e18c9286af00246498357180e0f0e33384f086af32941b18bdf06ae00246498b7d0242037c5608bb920020f041e183eb07ce13c42a28393068a266c1e3c47d1f210d8e1ab8ca509ca2df40698173139a0c745dc83d1049a0d8c603812101be0f1c64e838907c70eec1fe8d3701f90f1e0b98b7d139a0c740048c9307c632bc1e38a87231e20842fc43c78012324c1c983c71da90d5e0048c9316fa106482e8c07084232ac1cc835702e627343fd831d0b1603d41d383c70f890d5e20c905d180e32bc6528bdf042a1cfc64e841900123e44649400986a62af465a8abd180e32942728b7d158a00244e68001177100266528ac515760e342728bdf042a0ff438287010dc619ac1ab8009015e05ac6574ac587a20c745ef83d7195d2b0676c901a957b32bc82e8419194a2aec1c684e5156e2f7c10a816b07ae3faa55dc3b107722ae68008bb8956f039c0b98e9a812f0d8c03c83bb1d9a025a3a9c49900f21d4a55ac08120463a4c0ac43ff99922ef465e83ff17d12ace5598be7198a0f546614ab395662f8c1e98be495670f5c5f74a7194e230aa4b1c963036a256a541c44b088a30f2506c3d7201d1ace2bc81b50d651e063c08944941703c46da431385ca1e0c3c786db062526fe078811c92a310342ea8818846b0abc496892b04ae08d445447e985f633e418c471f9a62050c17e8a0b0e3d0dde17281f112a2165c2cd87e906ed263e30389be931722dc46f90d1113d26162b68a9e913718f4787489784ba21a2449c5c90bba3d72447c7f71f29223617190ce91170c1c3b448838d8a19344c5831891030b940f88dcb0d8e1ce42e48f70818338fc50680c08a6f13d429b4863912e0abc4418d4b11010abe15782071ea6223a157c897112a22041038883055e43443218863110a0bcc82d4889840e063a204c40b099e1c7a103c88d1ece220c44a855316e6220c103826f1101081e7aa88831ece0b94309878b076a081c2208898840f1af44418f671eaa222c4c288890812224c103889a9127220c3038f55058a16044498e6d110126164c2889b110217cc6d581070562225a4c2c8831ece3d54103c207110125e64c28979131d254e1828952890f175427786190ace187423e8487000a2484489894510f224d42e584f515060bbc4634a83881643d445744878baa13bc30c85670c3a0b847c6847d08da2a5455982ef08d6121c54a8ab5156e133445e8a8310dd2ade43888bf0596235255ad1a310ea236416588c2890f251448a887b11be24dc49188c903de121a559c94d129221fc471893b14eb09748cb8a750ef614bc7bc4aab9f8e210a54ac4c716b22462548cded11612a0e12e855705fe031a53ecdbb151529d68cb85930ef5208671785848b7704d409788208b5716ac2dd843883eb07e40fa437181920f541b84a718892111c6614a5195222332527ce77122925e65278978930b293c4c084db099a2612527c4d509b62bf2522ca95119925de0b78eb292db29144b684cb12ed0a8617282a0948b133c2698acc933326648834a438c0a251446f88b1127e095c1d185550d6128fe46388c9113a28a631688c4944f240c48288a30c5a2402506c08b0a9928062aa856310f127ee55582b9147d265612b89948feb0bbc78487f51d3127e649f88b1119223cc349891493db1a4c45748999132222c4418f5511022e9c44649e9928222cc316894693b321744e7c85106a2211a329c8a10ca622e2157c88911060abc440432b881a4492147c32b1899019e033828e8877019c21d423d80ce08f23a3c0670e8d273603390029017019c405481980ce2062214c0670851204e0338812826f019c09b49c780ce365a046c067011927060338f1e9373019c70547fd80ce1ff2041c067010503ce03380f284ff019c13f445d80ce1172422c067108903c603380f0936b019c79049a180ce) (ReplayFast.packedGroup 6 0x95c0544311874e0c42183cfcb0bb63bcc2c388b1046f004445640a985ca154c303857303e20bec11b86130b2e166c3f483190152430c364423783e215cc303878d0f0a196469882370b4602a486142c593d2252a035c06b058a27fc7178f0f12960d2c1b18306858b252c321806b06c60a5430385871d760b1418383251de600445968b0d14f62c6c7b8840b04de3ae21b1c55112710c1e1628ebb11660ae45038206858b172c49c406b8c46161c3c3912b1e5a0b140358ff9060e2b241b1840d224a2a1c0b7843486c711445798a61142e178c15c85cb140d01ae242848308fa01ac2288a6106c3285c3168af686bf05bc41985c4869729dc5178b27056a2c92188c5690a990c1e2c3817b1bf10a5614a84e507910b6e2f682570d861acc6b485290c490ad6361870b0fe50a762f681b505690a5611882950aa618042c3829d118a0b6c19291470bb6004446442db85b6190c6b2825485b708c414e8a3f040d0a7611882950c4617c471791210c8643a414e918311322d9444e429d93e628e454d9085152d0a5611888ca850712dc5534011802235a43b080b70506443c0f59102850713dc2b680110e9634841cf8dac846b229c254889e84633d1c2da85a90b0e0c8c7f48ef3229e188c32182310312264c431823504d3008c5134235886a10e42a58789156e0f9a118c587229e08d411880051242091e25488dc846b0c8c7498ef30b0e453c052858484630c8c2c38fe91de6252c11888070c8627a44c98f668463249430283231d2621f47798941116623841d18563032e135c6b790ab037d088e5838380842f154c1bb4215874a0b940a1871f05fa1e143bb87830d96166425841cb88c616bc20691891c3506f62f989c8834b07542c7406b9b323a1403581dc82cf099402940838106052612a818e8107020c4ae85d5029221540b38933061618642b38929125a21cc12e8f41125d059e4ae80831aca3e344a8826d0baa17cc0a4891b11d62154041892d169615c40b3872d02aa28b4627416781060c1c0558e5f0dee1bfc36286511cfa27d44608e8f10e505260418149079638bc3c3912b118214e42988234829324cc49785dd0106291c47e8f8d11ae24cc4548427060a1dbc18f892d0a5a218a068cd991d0a09dc70c40838c8203440d2892d125e09540a4849504aa44ac43181490c120afc141827904ee22a42de862d110e24ac2b3858102ce020c0fc8222829325444ae40d185de23047e3887303de069412a861505c224b40688149126615bc3ce88a8829305244ae41a5925e24b40d282f305de21cc57288c0834b24b442a895d125e069451681bc834b1904496895d125e06943e1882d05b622a4444862d125617c43fe41bda0b6235c2ea88c105fa230411d892910e6221c72481ef04ba43520d2c15510aa25742ea8641034a0bbc0de41a592360694267897d081a24320dec95d20b6235c32085d5125e246c1d18155028206f424e8f7d080a243413a8818837b1c8c39c88a9234224a20d2c91b073a133c7fc890c82fb0bbc720414992a20a1472a413385de3c242b38e931ede37dc10b40f19c9a3a942f980f08263282c22d8e5a822f069430941118b5213fa051c26900a5025e1c8812b0ca9021e46a88b70286212a037c2550539014e0048086805f3c4475b4009995e025c6128131005e32ac09e8053188e00245ef803f01a6003c0398ca5193a0e642258c93203a1b7439a80a28013002403784411dde0952037c0a900a600bc655815b00de0e641ca823080df025c6128053188e00bc655813100de40145dc8a0d194901be0298097184a311c071815b0012011402b8c9d00de1a1c08b8a05190501be3388fd91949014e0178cab027a025c6128131001205cc5ef8ca507ae014c603905d0cce106414a84e9192609541c6844108fe075c7e68bb9193a01146ee405382e62f7c65283d7042a00bc655813d012e3094098815b0012048406f873f193a01141ca800f200a2ee47f9866f0cf21a140878441200e122a017c097184a00240888c4702e62f7c0298135005d014e0048f1300de04446238097184a111c0928039026204cc02981951bba41740618bb908323294013880c8223025c612815b0012329422384eb08f1014e0298175012e3094223812502b600240a4824702221a2438e8f0715490526099846d012e00241468c55039632c462f8ca509d609542878462826705cc5ef8097184a0024017cc07005e3292098c06d00d200240ca4117812e3094091815b021e112c65740f9894223ea051c15b202a32741e98cae812f002404b8bdf025e021c0ca8caf02b6035c5dc89871949025e0978ab0810f063c004c009184a021c08f80a3195604a460380e5023200246128087014632ac0958c830252301c072835f0146021c655812b1906025c6238caf093204a46038c8f15c20a247358b488147025c6238087009600246128ca5195e1264051815b02ee05e45ef8c8f09c60f5c75b80ed8cda1a3418880ea8147025c6238caf093232940438051023e002461284e501da0524051844108fa116464e83d309be25c439a87c50dba3fdc7fe90d7192503b60438009184a3ca407681170262301c0938c8281db00246128b7d08b611541b04097810e047c00480971849021e0de8cab001230946528caf0696116464e83d3010e05c40bb81790326))) (q (q (ReplayFast.packedGroup 6 0x56642985890412217c305827904ee318c0ac899687872124104885f10ba2204423435f86be28921dacc6310a50d7e1da88511aca21341af88550972214a1afcd650be60d7c2068e2f1b5611f4738875a876b216c71788590412217c42984cb109a161c42e88470b9242041a884a910860f0c424435f909e0d7c104c85b04120f1c2b3884310ae0ed42f8885d108e21642e59080876b08241da89c9109d082642a8fc704110f1e3aa83b5109d082642e884304120d9e64088488413082442e82bf02de125489e8d3f10c6211c316885884130824429836710ba214c4318257081a21440028473096e329c7e382648413214c302885d0b6a101473c884719c621242f1826f081a2144239820910ad0f0e4e3884a876b0ed41afc35f10bd0ed631180230832217442380b310b218b46718d8307690d7e2538852802b00541af41f5802a07d21d7c01507d10eb600a881a857b005415e43a9802a1ad2012c01500490e7e00a8452870300545ca434f802a274205ac01501690c5e00a9004861b00543ed4283802a157211bc015107508ae00a8ddc83e70054417418b802a0d3a0acc0150751032e00a846880e7005403940a396f222ca02ec9150572229202dc8451236129c574405988e6329a02bc8911f91011621482988087344c4c68d0480830b942e482571a3900fe1158052806702ac18b87bc802f16843ae80328017002c64c401580b2015c01f87d9032a005400b80410c7a032a020c05700b2065401f87d90082121c27840418f7e016402b8195007e1f643e080450082017427884a50f6e35746af848e802b005402b80590316010c192831f0195010e02c8057032a00fc3ec8863008618f43e887cd0fba2bd43e34043807e1f647e98d8100b61f0200bc03f05de1f6200ac04300b2015c00b8015031605647c0405b8f6e12943df4043807e40ac3ec403f80b2015c0c581f30f9a183c01f88630c7e028a01fc2370f6a015c021803f00b60c7c1228e9304d508de3d681f30fba20243e341f38f9a1f4450c87c903e6218c31687ac83e71f442e48a190f9229cc3d1856d008600fc2c481f322fa093c1288321153e0b943da40a380ae016c11382570145065e2b8919c829b3c5c21b8a8708c10346431885710b62bd442e40b38c7a38ba005cbdb07aa3282004c009016602a44a2800b01a204fe2f188791242231c2d389350c0a09bc6f6895109ea172c36385d71225034606882ef0151002e00580a90b0e37047c88c9081a3002c24480a8801702a411b819705c2002c31e814c801700240598237032e251415c826501a2002c1868ef3064604fc1718878827f25145508aa908e60a0c63f813f194d0c3600480b3046e251415c800b07020c8c1868f51118d0c364ce89b1061a276a1c0c009015202cc11b826501a2002c4a282b90702225409f8bd68703244c44a808308e60c04644423781a2451c2f88236832f02cc1c081971de60c8c463419781660024490819711b90e0600482f9001602cc4a285ef0572434a068c00b016600243058d65225617cc4a28815070202a46b280b3102a3fe417b8587229e44ac005800913ee2a9c4d88a89153207b430283a30ac6254435880d111890e0615c8f51133a270c18689db01a22112005c0b300120e047178f0f001626640cbc3a30c0a065a1c0c0a904a202cc31e8381064a45da1c0c00b13ae12844cc41b384a621e20cfc6a9143d065e49e886310f228040cb40b3815202cc6b2912b1ff20bdc2c3914f00220024431838122c236640d9819f0ef2254440a886c873b095c4314381873a218a1a5c63d01050b6e437891521a222f2059c2db07ce0da451980a901663bcc19282651c5e18f40028011001209540b7862105c230541a588d307f206760ce8ca0869722142b987210db21b5c39d89df0e1a466c4db844d13650b6e059817b1de502ce0598237816e0c948bb904b182106762738c9e8167001400880a900120ebc31e825501660eb47898f99070230440e2851f1ca6422c0bb817b0b6206541fc813511a63964237834a816702a400883af0c7a001400485870c1608dc16d8fcb0222067430b83eb01663e645028195026a2b0a0cec25504ca15340ce8f990d4e145c72985b107f211d460f8ca885b7218c19182f700120e7c16d893e875f02a42c386330c7216a430c853d1e350e7651f839d073f28fc868862d10ed0e760f88a4312450d2e1328d111a0632a454180a0846f1e241f240118152161c40385650c160e9c1a5854c801322c42c38009064a451c2f888af073a181c2ed80110aae08da008c60b0b0e002419291470be222bc054839f073a181c2ed89a9006200421cfc0b703e627042b38adf049e0ebc69c82f31f6d0e7645780a90012182c458839f10ca27043668a370aaa0e721cfc8af0aae0e7600488af0152451c2f885db064a161c89e8a3d118a181400843638942225a004c0a9115e0d8c82a826510ca09740044363815218f40418363113e12844534363815215942c3860b074e15344038fc7069738dc646431985ca2272183ca5d142641c4578429d95ce0d4452e40a980d608c4054912b128a22bc4a388c706a2244a054c06b0152251a14ac579053902a6118806b118e01ac05488af11022512054c89500d702a40358553052a181c19280b71e320c1c6a787b08153161c14a806b055e) (ReplayFast.packedGroup 6 0x21fc28d825d06a60362105c623006a02d4320879920ee082a178c0d102cf183c22780c681a302dc2b8810301a2059c02f86190ace24dc43d84f505e20bbc46442f18e521b2454841678ae2155417840d1816e15c4081855501a2059c178cf2b0169082e30c856710e9059e1d085710aaa017c30c856702ce21d440787610e72468443241678c0e43440f7820a81a302dc12f805f0c32159c17788cd10ce03440b3425f806a02d43cc873b101e230c1788874841714dc45540d98762082c06c8ca4826721c401a8926816f23cc09988f7016e2d5c7e388f482672d5c47a825f0266040c184886b15a61d8439c88a1234223b212fcb5711ea0bcc45c88a10ca6434412f886a86132d5c47a856f11ee23bc2f8857306121cb402f82f2861322845ab88f50ade23dc45c865321a221ac12f82f391d61284474420da2560762102c4b711d106fe68c80b48207040c1f98b5682070fcc47983f311ea0fc41d88c330206017c47b905510d609740b3913d05e63d44450410387e623d47e380b7802e21aa05ac0b71ef600d44328103113a02d443183a71f8e22ca05ac56f1ef6040c44e82ff1ae6131c1e68205114202d40df42059ef6040c44e82ff0409040e01a8f7b10ca0c244318103114238c40ec831f1d25040e7bd803510ca15bc08183cd05ee3a4a081c30910c63dec081856f016a0832184c5e922ad08360ec90a1114d08166aa88a6816f02dc7bd851d1f2a22c205bc0b70ade06fe0ec90a1040902de7bd856f040a37144528f7b040a1d2c2f4915721ba218c45080b5016e06fc45685e507cd08167bd88a683a70c144584103914a45ec45340358aae097401a875d1a323dec00b88b0818f020c49840178aae09742ee8017018e0c141848863065e22cc44e855704ba177406382f712d5017e31e83c51292040c43f825d215a017c31e911f1299040e53e894c80bf25344a48a8f057e36ec24a887f1ee62784177902b0aca1fe417b893b11c61f9410281a3041a017c14b897702063e9c0f48bb6809b15b47ac40078072074c33b80fb009a19ec003846685b7244c15dc2db09ba0aea16dc913114a3f1c16d43438b0e271a15dc91504e7246448b82bb0f161ce413942bb8aa63f2417082e5117a1254899890f114a42144314273914a4684487415782ae44f448b415784e621bc12e8557122a200c2e4878d0e76443c4888157123217c489081d9114a0174880415785d2055c45242739816246426e890f0aa23a4c17b82ed04ea188c48a8a95111d045e250890a80fb37c43c28d310d561e2c39c878d0e8a173c17d8559022e07c42bc82bb0e4e0ccc83e807d068609ca1e3c6d305950cde267875884fb26fc72d8e711e2d02f60c280d3017907b6208827d0b8903e64818fc711fe07b407c8908840b09742a886ad03460a5c15b83370db21cec875859281f303e447e863d0ede0c8c3fa40f981f20f220f6c8fb040a0fe40f642058aa223ec0f685dd040a00d43b083a385de09d44ea420583da172c12883c7132a097410284d509a225546b789ba83db154427a89c5078e0e8c17781ed09aa25ec6ef8a1514b2297c69241ed874609742b7855109ea18141fd8a1503da348c73f43fb8aa2423c17b8a5f018d0816501855109ea15bc6d991a30f961df43cc838f02561d1439d883f08ee14142c68035034a1c641fd82050fce3eea1fcc4bb0aa215bc53191a30f321cec276858c85e7230406886c121910ace181810b107a169415940d19e1e0344202413f9a2a31042238d1681a323241fc80d10bc222ec0b788c308e2186430e856705c2231c53a886681a33f4c17982e11192227415c80d1118604fc4338303234209744d644058d82232a1fccda311790fa6895840d08fa17cc0a6c9dd0299059e12e816687cb0da43b143c991a23f1c43689050aca3dcc45d90d111450f1e4688a6f0b710f0e1918e9284930ae412440178ade005a1dac9a7032227121d3c2e511050b2e17e888c852326640b342078aa6172439e836f0e9635a42e8864d0ec21e0c19a910e826705bc7499055064604ca059c47d05222424482846d059622ec0598901040e368c451863d0d6e241a103c903040e095c1ae89070c7a41540b3435d8ada0b9454f40b38166241c35b88a2859711f4148890908da41841038903120a228c51382b90166165448390a70ef50a4623e8837120a11b4481829111fd08261c88cfc83b3216c068885f03b21e1468c820907862182068caab06ba212c1da820910c2216c12e82cb10920bbc42e885b0412218442b80d1074e3d021e1cf7b108d0ed610488610b4e12542b784af108d0d761048a6f06b90e9e17b8dfc83b30ed410488610c1e215c2e78df11c5a0b8442088430c1a15a40fb81d9109a0e9c4058d4d10b6218c203885883b3076442b431583ee3dbc18a83e11f0d076674982f70c1a09d42ac820910c2076442c8cbf1c2a21442f38d590fee21720ecc275041221846cd81d910b90d9e0b7850c84130564104885f05d221041e1884282b30564421885b10ba0d9c423820910be0564421856110b6097442e8fc90f1a1cec88788590be21e3c36d86a51cf2218a0acc20910be05641e1c27505da44cc423885710c6216c842885c811b02343a3415990920f0c43181590412217c2f989d882b32174305816f02b21714429820910be129c427840d139d)) (q (ReplayFast.packedGroup 6 0x11c2238050806f00bc5aa8039008e0fb441180c316ea01540ea81d116fe0a345b7402f808e13e427a802f17062e2c01b8b5101ca3e3c2208049170a3b7c5c4838f007a06e4370871500a100f601b8b5101ca00f2024c03716a23e3c22080e5005e2e0c27b84f507661bac370879f007b106477f403780fe2d9c0178b83005a13ec27c80e1007a05dc5a2803700f6191436f8425009100f65c5802f1706011c27b8ea5088200f4375871507662e1422c8b89071e108c028c47709d62e1a01ec07f16ce03840178b83005a13ec27c84f50dc201445c48459170a00f41c3864706b201ec03c83b1168a3fbc59b402f805e393400c80211d4a39c459a8b8d07021054031827f0bea418a017c07f17162d9c5c3812317120e440ad84eb005e2e140bb8b4507ae170408fc3b1150d00be5c3812317120e440ad811f16ea033c27c83d3088a00bc0bb8b448247056c5c3811f16ea13ec27c84f700fe05e40bb8b6717022e2c5a28163045a00dc03d8b8506363b7c33680dd01ca191c0148b50807700ec5b885431719047e06d812f023e01cc0f38b8c823f0e6c5c64051871e13e427a84230371013e2778b8e809313e427a8bcb170d011e028804f09f213d4023807f16aa04840918b5116fe41740ce84190d3a1b9c0db40478096014427c8b67008e2dfc095812702462e245a88b551ce23e3c5c5815b02ee110422c8b45170a0f64017404796ce047c5a8812116aa04a45c480e100960124023804f166a13ec27c84f502de04c40ad817902ee2e045a2807b0c8e192c336869b150a3f6c0d3822716e2066c5b7411f80a22cd427c84f703861bac08f8b551f1e11040b7828106ea11745c2411f8092011c028804f023e13ec27c84f5024a038c5c4819d0d2a1a7432286e700f601e45a28b3701a63fbc1d88359170610bc1cc810500e5070e0278697033906de09281b9171210bc5c1419d89f613d414681a716dd05265d7826a818f2f640b58c8a81073d444a2405b818e020c496855302ae23040b3805b10c6052405488eb06ee246a0a4c157036e07640ce805b10c6055c46082c91ba61e3c2cf80c680b7031c0e1805b0f0a167a02dc167029244ac0ce85f30c16020c0638d31058e016a0e1c157036f1204063419d82ae28b20b3c42d02af22a4041892f0c86059c0ab887282cf0ae406385c9125a00d48408f4d1266098c495415782ae218c49788a9057224b474982f7064224a43f0893282af24bc454892d018e4214494414d841e3ccc16a40b7816e15c42e490310aa616343b087391ee2219205bc5710b92154c05b90b50b190236305816f1d2602347b740b78ae217242a9858d0ec21d7c3ae864d0dea02dc3c141038e721ccc0b791990b86275205bc2e10e7217247b882e5092a0c6474991330646218c72f81d8812702dc0498041029a040c254832f124505364a789251296177486e87990e76203c49c4103808225342e480b70aaa42d48794041876201040498abe81b308e408584d906de0ef2020c0d90832024c05b8103008205344a585df02ce0da41b7891701660caa0a6c15702b6040c05b809301b2010420c83b1033a06dc48a85f3016610340a641b7874213642f5836f0385067631185550bbe059c879836906de1d8439c852508da0cac139415783b2040c05b809301b2010428384e50832055c43182c50aaa13dc74b875d0a061bd43af87610e7235a412b81d90c460e842b88601102234840ce85df0b920d6c39e850b09523d64292836b045e04ac1ef847709c21a7c389419d91920f0c43d4157820602dc04980d900820e841d891212256176c0ab82db06de059e2aa835b0e1643ca0abd12b02ae059c4a586271249059e10387b0808301040b389410952247a0b3c5f10b023bcc73c826705ee218c0ec80ab074215c412b8e970eba1abc37a82331c4a0f72020c3a10762101402082af0b12059c2f8912107d2076416d84d90b661afc38787250f1a0cdc0db82e5033906de4a582b31165067668f892282cf24fc4a08d4f115901062b88167127e01044a041679de60bdc12b81f10c0e0e842b885550a7e0a4c3af86c91a4213d441c85a2822f188c2a340d981260ec46fa4093816e040c30780d90126059c0ce80c7036e172c255833d0ec21ce427e85d502ce02dc307810301b2024c0ce80c7036e0cf43b087390e6615c41d08555234a045c4a8840d233216742f1849510ca07bc29b411781b2024c08181670c1e02dc0ce80c7036e106c08b41b7833a247430784a1018d067631e8fd305e242f431e8fd301f222ec10582f31d15059e04980d902ce18f44918fd3094a2412049c0d9016e040c0ce894d012624148d281be812724dc27a894d0c060e842b8855506aa06dc1df8093006a02d443d87990ace1cec3a1859103d644720dfc03510f506de0df86f2833b036405b8103036e06742b8823b0baa02d43cc907705e108ee12f816f047600d417f8f4510e9067602f8fd3033906de05b80d90c1e031c59884ab0ae2242447f81b70fd9036606c85d5061224142528922861303642ea80b705e20bce2ea880f217a1d8439c91a111450bc647f84a51239082e30383a10ae2155485e853703de21b20cec93b217a242206cc0b70206034417880d91f8e183c8c280c681b315c406c88250c1e031c101825d1f3242a40ce40d98416190430c85671276) (ReplayFast.packedGroup 6 0xbc00c815b1f8a335c7118cd5079e107c4684019989600546188eff03b200640ae80bb17d500ee414802f09e201ba01bc02f026a005466f84e9006e00ec2df84f112fe06340699154807700dc1f08bbf19be417400a8c31085e33541c681d7156e2faa01bccdf09d2039c82e802f002a30c412a817502e613c45f5842f19aa0e340eb8ab5177d00be01b803b007a00bc82e403d806e335401d8cdd071e00546188c4b19be00f420f8b98807b20a401dc03b0862187401b847d157e3bb41e7403b9722204c82e8c4b006e335422080151862115c66f8cd702c20d0466c87b907a61b7439a9014806f110400a8c31006e10bc3338c4b01c600ec2728cd919be058401e845719ae0f4c80a87350e6e1b7434286ef202e043c19f804b21ae0ec47f1403d806e2e442178812807700dc2178399026a124a01bc4f1002a118c66f8cdd088230c47d68bbf006e312c82e81cb06f615d201bc1610ea5003e1ca800f1d7d005600a84f1002a337466c8cdf09d6016a017c16f1c35005666f8cd9002a2b6c6258499006e056c0bb817917d6334c03d80c907ae138c07680ae802b00bc66c84e5025e337c220848308b2335c00a803b045607a4670401599be336422c8cd707a600f400a817102ee064c7728c4a802b115422d8b911c9a008400c8014807b05e47948e71053100ee7f28bbe805f01fc625802f08b2335c2208cdf19b20e241e9803702b605dc5f583710e6e405201bcb9102de04c2017c12f0232396c56d8c4b005e2efc03c80dd19be056c0bb8179029e2fac062805b05b612fc25b8356805f035c0978194805b0e44670830d19b900ae4a3814d10f900962f98daa801f17d42474003801e2e0c0018b8907322e1c0178b550072011c27d84f9027a00945b380e300562cdc01380cd00f2191c32286750cbe00dc5a280d300e60724016864916a20e247fd8ed70ce62e1201bc02f16aa038c0ae8062805b13e427d802f16aa00945b380e300562cdc013803900f2191c350800f1706000c5c4839900d207240278b8c8057000c5c4800f17060e6418b802b16a210bc082402b801e2e0c0178b55004a2d9c0718b87008e00ac20c80fd0cfe1cc40168b8b09d2112c259811f170900b60178b550cfa2e2a015c003171200945b3802d001e2e0c5c3802f16aa2e2c0b0802a805b04f40078b8307324022012c0031712009401b8b37005a11f4776403780062e240078b83004a10640178b550cce2d4406f813d07322e1c02384fb09ee2b0407e8b450cea034c3fd865d00e6089c0e4803a805b000c5c4800f1706199c5a8802907322e1c0178b550072011c59a8317139a40041e081c9168a03240168b8507121bc4024402d9c460d1c3c44025801e2e0c0178b55004a2e2c2258076804b00bc5aa800f1706000c5c4866716a22e1c012802b80ee13e427b8168804b056c0078b8300062e241cc802f16aa2e2c0b58b4501a60c743fd858b06ca03d41a28fb080072e1c0178b5508da000c012802d01be038c0848b5100562d9a016c003005e2d540168b4502d62e2a016cb87000600b401e8b67008e00dc5a88b35139a2cdc18e83d1019a0e44276842107c500f601b8b51072213ca01bc46d004a00bc5aa802b16ce05845c5402b89da04d41c8804720ba106401e8476804b056c0078b83005e2d5459a80290056009c5a88b6f166e035c4da8b4502ba2d9c82e80e7200202042848433046e06ac0124003970e01445a88135072200bc5aa804709da018400180e316ce417420c8037007b13b41c8800f170600bc5aa8039008e1c4c38a87190dd21984377803d170a0e4c02a822b17362cdc06180db01a60eec6dc8b75168a100c12d809880ab1c6c34d871d005e2d5401c804709f613d40e48055034e033c5b781df16e901865c384ed0722003c5c1802f16aa00b40308f9d0d0e1064376803d00ef3e445c2402d805e00b45aa40638192003c5c1802f16aa00e402384fb09f2191c031868307a20f540878b850882388a028c0511715018e27d84f913a501460178b5501be0e4422384eb08423e7201ec4f909ee11241ba400f970e13e427a800f007a2d442128bca807b2e1c27a84f9001e00f40dc841906b20ec41dc8181166d013e0178b5509f613dc09c828303ba2dfc0dd8b70809313e427b83d506e500de23b802d888e2e2a007c02d007a00dc20c800f1712108c5a881351db601245b3400f807a1b9c36f802d005e2d5401c804709f613e400780c301b6034c06b805516ea2d1459b81d503a201dc5bf8b6f0c8a0a3406f8b50801f2e1c09e803d0dbe1ba4016802f16aa003c5c2901d1715003e373802f16aa00e40238395001e072402a80c9019e2d145ba80d5171900f61c68b86806f1b9c33f802f16aa00dc7718b50806f1b7c340802d005e2d5401c8047166a13ec27c8135006e0374073864516ce01ec03c8b45166e034c4da815b02f6043c0868b8b1702112c15282ad088e2e145bf8b711712076c0074037805a04d4372869b0dce3bfc01e8b8900922d9c0288b3700c6013c01b4063805e2d540b98b8b168a075c5c3405189f613d406b90232002080c0d48b6f035e06b4007839e80931b7c34086e50d3600bc5aa8039008e2cd427d84f909ea038c322807b00f22d1459b8fd1136a080c0ad817b035204345c08b6f054a0a345bf403d97161b8438a802f16aa)))) (q (q (ReplayFast.packedGroup 6 0x2ee17a8000816f2914182851c815f218c40b8301116902b6122822910c5020679c8e16809339c472a403d97e62acc095803d08f5011e7b7802b80563a4c0ba813b07c21ffa022c96d11f500ae10d81f7008a16dc16e82d70056078c2908175160d00ae0158047015e0122022c0af005607dc65c804704ea183431f804509e22afa024c63f015a0002015c1f71972310c101802b064601242d485b70b6a17cc31785f105ba0204057c1e11ca502066d48080815b014c19a8cd081031fec0c784f1160e063c09e80051846123c4a288af0706363c8c5842f05722acc1ff4049988600ac0fb827505ba0c8c0248a491c0a1ffa024cc430c66011c01581f70c860c8c10d8c61197209d416e8d8f1b52066c27787fb160e404c1f5852121be0dfc20981d910c602b404988d9113e0ad446d402b96ee3912013c02b029a0ccc49a401184ea26e43ff400390f2000c02d801110d615c41fa8875004e0d4c28d887a804f21ac02d80af013a009c43e808110f5009e02d80af10fe175482d882510f6386c20d886e802302bc43f8009031e000e057887f15da21f4262800310d6029c43d835310ea417c199873305c21d8458b912d21f5001e6ca806480070274057887f000e000c002886f00220f4437e816f0bb22c1c1554011806221d443d85cb144a18f443e820710ee17c42c08ef32242099c17b886310ce2c5c4b24003813a0e94057887f0c1610342f98025139200c4024816f108a1ff40138865092a2c5c0014007815e21fc04e801100b6001c43a4011897a12e40ec801110d5001e057887f013a001c43584d309960764437912b037a218c43e8865210a21ea003c0af10fe02740048f1903b2133c4378007004902be04e80af09aa134426681d910d621bc8148e75016e218a057c879015e21f4262856f10ea21ec2ee8db30f96468c684835308da0b845ad87f6816f21945ae8876815f21d405785cb10f502be43c80af006221d42ea860f0ade1e841d8841910f636cc3e591a30efa1e641a9812b0e76386c2c6858f034a14040678fbb0e5d02be43a846d234621ea056c8af11e2244c70f903f021630dc49e409d9242248c0508927013a24942b28f8d0696027c48585e108e6247420d87eb11d20d4c6de409f8aca1d5482d882512a20a14518409d9242248c438809d013e097454f409d9242248c2e480a1124e21c42b9856d0ae2218c48f88e90be200240ec8e79013a229a050c921006a21c204fc2e105d2416c492409d8f2222fa04cc00903b1020643583f5016d000e89588630afe263c17a800280f70834431407982de17642b4816f1c6a01e40fc81f502020af203cc5691c6a087411081af013a027c065823680ef128402d40738946016a037cd8310c5018628a906d0a25005e8ad82ef16263f1c0308017131621a200bc0611f8e019400b8da3000a01ba00bc01700c2456c7e382ef07de02d401a879910f621d487c886c802f456c0b786190a7a005c7e3806500c203442438dad05de01bc0ec815502260a3c0ec813314a2050c01a886680df3f1c0b78065002e456c177889b1b4638bc02582db0a2e04fa030cfc702de019400b915b05de1824463892100c211ac44d8da3115e0d7c0aa827d1eae0b6a030c921162623742528902802f456c1778b131f8e018400b846b02ce1284099406180c23f1c0328069864a063a032c26500c6014a00bc8df11ba21a400b88e280c7218c1ce81b280c301840b38fc71f3242a4589806122b60bbc235805306c604ca030c16f0c3214e431c405589a60852028c0a1033d013e0838a708097182c0784049827a16ea023c60d0ead00f61c58208807718340f640398d9a08c201bc15b168100be2d58748805b20740168c01054e2ff2016c2a505462fe2013c115023610540778818802b15a43058f19213602a44da400781a605dc53f4001800e00044144007800233740078c0d000e10840008cdd002a30c40078c0d01be378c1c88cd8800f000400a85be8003009c27280151862003c6068121005200e45c8813d19b2337c016915502c205b40698c4b19a61fec4e6831d01ee090c5df83d100a631a406683bb000207346028cd50712335c6708ac713fa32cc62c8065000d00b60138cdf19b20054618800f181a00bc33a86810eca112c66b839503b2337c00a8c31001e303433a86811f6a1a2c1d481c9005a312c24c80ad01d62fac17c817b19a500b633a866b0cf60054618800f181a0484014803902e605d45f58cd301922bbc6dc822d005a3212017c00f181a005407d8c30804f00546188cdf005e312c0b08027001e303409e8b630882112c66b8395092100be0078c0d002a30c466c803719be05cc5f580c90e7e335c1ca813d005d00de7fa8cdf19b200548aa84e910a9009e0078c0d006e0e64013403788320892017c15b16f5009e2128cd48033245c251890a801f336400780d7177e034c5f58037189600546188a0d19bd003e00c8cdf09d200dc6258499002a30c40b080e3001e10642178cd5071a0edc395400f805e04d400a8c3117223bfc40988fb0042456c00785770551006666e8391002a30c40928037189604d401c882900762efc01383bb019a3fec33187170cae07240398019083211dc2248cd7072e338200cccdd07222efc06683bb105200dc6258ffb0cd21c241fe83d1002a30c4331868501c6) (q (ReplayFast.packedGroup 6 0xce2658ce4805318f400a894b05ca00a42e387830f0a34c449182e511620be472e814303b100a60058023002a00ec305802504fa248c458891503b2050c01e4015801618f400a804f005223244658b1710ce09744c288c50be2448401988628053002c46480230c7a002c00a804f005200ec02a816f004901562a985c9162e0bd43c1878b00aa27ec4b488ab220221d202ac739234228ec2f08102809f25145568a411362172487f8802802b008c005863d002a231c44e803b11920ae42f188cb0b92154c46190850102218c1a98111224100560058015119100f6085803c802b002c44e800b118e076400588bf004600ec0b7802500160b6c011803b02de00a4305802504fa002c31e810b007a12a42678087002a22e44618207234223143b985810be21ae438382b28053002c86440238c46008c00588bb022e00a431180230c7a182c02788af12c229842a985c905ca184c189878513ca34c42c488fb05ca0bf402a81431b92292c72484a903d6269c18888d0809f045c311863d1a9e1522014c117009e18f405486230046002c014912b00ae2a7454c8a8d118a081c5494057805244ac027863d0152188c01180570a92353c5258a5b040e295a02bc29d0b5900a602786230046002c31e805700520c1c2d6402980ce296c530802913c9019e6a7836080af2a6451c8a2910c5013e311863d0016008c779832500ae152402788ba80af251454d84510d222852027cd4f14ba1a444f2404984ee41e40d6829703b625da01ec4cf02aa306a012c049004900ee23e80048067154c12b880305261e32017c559126900b64a2821711e500a612b835c8023154c02b400b8022002c03f80291c9a02fc75240298022002c03f81ff09de18f40c4808b0179002e008802904ea00b416c908f02e6002a016c01100523a4c0c4863d015200b418e882a805b00440148e93030a002c1698589049e42ac052400b802200a4017863d015200b431180230a7602a47798863144e095c0b78e93004a17fc132805d0016132c04e80d4805b23cc15c88a080530044017863d00762c1c8098e931996013c04881fb005201c445082b9060225144b9899f018e3082014c63d002200bc277803b0052417420c824d01860adc7798d8f160e3a4c665804f0122404c0fd81c506fe147c0e784e5007a00cc4578257005900ce15b85b100660a2c15c8bd112c6262201ec46316be0adc03382b90fe2256c51084d90079019e45789f113de27ac10389e68053139431e8011005e13bc01d8ef3160e404c28f8d8f1d26332c811804f012207ec1bf81c5056e073c0148063005b004477990131b1e2c1c7498ccb009e02441bf8066805301c4014895f14a6269452a85c9111500a65af82b7005a16c401481271756209c6028093080101c64f182b9141d013e13a802f056e1fec55b8085053500ee0448ef31b5e07fc0e38b0720263cec28f8e931cd6326c2a2863b0be602c2017c011007605bc13a804b009e022416f90130a8a394c017404f807605bc02580111d2613bc31e90131996013c72981fb211e021455b82d0809f1fec7798d8f160e404c048837f1ca607142318ab300e2013c50440bf81de17cc86d82de805f36bc311863b22be17cc0fb802e811336bc06980bf0172161c044915e81233bcc7fc8c1080e30dfc231804f15662b54526858312dd00ee00880cf02e601c40c48e9304ea0524052815102e200ec1698090814b16246b6409182de18f40548ef309de024401282bd0bfe037405240919de6024443140dd850e36340d040cf80e2062431e801109de07fc05ec16f1d2639ac64d82011c6e3bdc15e8df480e318f4054801100e236bc0458185017a0074044834f050a0b7a045cf8f0be60eb2038c63d0152004477984ef02e205cc82e816f1d2609d401285ff014a0a24146808b00e2033c24b80b180c6148c44c40a5809e2acc47340918c4609a2027c04f185630b42228c26811707f42c490e3049502160088e9303fa1624597404588fa3c2c6fa403b84ea1db2017c2650d7626641458051099e31245f3815d1859009e2e585e312e9006e73b871110090046190803b0e820c8c8098e53160e13bc31786310c1605bc13a87fd009600444d087ff05360bb416782cd0426006c031802680373ffc00d81b0804f18f40178027016100be1a68df506fe0df404889831001009e231800b0c46008c0224011864618bc3fe8275064200ec3a090131ca62c1c27786310c7a182c422840f06fa009c167906b0ba61db40088511026a0f3c28f8cc101b6018c62e8084804f0c8c583862f0ffa09d40f983210e82404c72986311ede0b7413282e1005e018c013402f9d4e2c8c0174027881e182c422837d004e019e2908c5c804f019c1a9842b0536068c431802710d5021606a88f50952233a033c3cf103e233a01dc3232026394c58384ef064218bc318863d0c1605bc13a87fd01ba211401d840f192a3dbc13280a5010a37e460783af13060a6c09a80670f62018c40f886311c2237446c9085113d021630588451ca6034c05c824d01160a6c41a84371e6a3f0c04240dd864605bc3fe90131ca62c1c30589a10ffe0bb40528349079e37d206dc2ed008d035e815817513c1000e001886c81ab2354049892081a312fc10240cf852e07a44bb40cd83ca28aa064c8c30fc2231a062c305115d) (ReplayFast.packedGroup 6 0x2454c8959155900f6004800b08fa00cc4a28e2f05c20bdc01e88fb16322c7441885cd0ed201f458a403d8016359423e8033128a18ac00481f1128a002c23e846d0f0e15ac17083a50f4e1c9c35b88aa80670024005847d1c5e368c17082f7006600f44f487ce80670b8417b8033007b218c88886d50c9a0e9c22187828067002451a8aaf16660eac5404031801638ba016ceff02de03a2010c009004100a600485c9044e0adc2a982570042014c132912d0ec222ac399850503460c3c44e40238066086a00cc0090031005e0048022802702a4004c02d00b6004c0048fc7093e12840014013a29a00267e38029006203e445d8017121223ec00988f9005a016c481803d03b2002489588e500a2218a018c017006222d402085651ee6126c46640418062005c493802d1ac2016a018c02d00b6004c02b8fc712a209b42d3849505c6013c04f81d9001244ac02080310d46227a02bc2db12160bbc82d84a111a5005e311802d0c82005a014c02d00ba00a2028c2fb00a100a64918029201900561328014807b0b8c25e803c805310640168028807b1c7c1e3401380e2004c17b805900ae00f47e3802d00ca089c0ad805b01fe45645028bc51c8e034c6868bf507e2090201ec2f703b20bf4181803c80af015c034806d0025015e0388069002600b402d8fc7128a248c43d840b0aae0974030800911e6065c1d2875f1b2212740a089e100ad01c6016805b08823f1c04a80d109860262034c02d00b611cc02c8013088201c42b286170c8201dc28b807f000a248403488dc80ff32a41988cda80ef00b432086170a7217ec0b78fc70c1217c469f82e7026e01842078f1300120aaa038c07100ee42c4009407780e200b402d8473002611047e38ee705de01840048077005a016c5b482f90d3101de7e380090882004c01682ef00ee05bc02d847300fe17fc2468b691f1e0a2415c8c2a80ff103c2da8441002601dc016805b08e63f1c0048385224201640098fc710c6018c17d8c97118a0dbc45c4077800a231c17c88ae80e3004c17b80af12d602da036c1d31299019e062894880af2dac464403d8ede2272009c05700263f1c01e401380ae3f1c4388013005a016c2208921000a0974491847300b2322202bc02d08823c5401680570882004c0348067128a016c25b847319dd019e016805b1f8e0014033850104ba01642768c8680cf00b402d8fc700b2322412e806680b300b47e385190295015e02b805880d300b403b4059802600b402d84b719e5004e016805b00b212847e3801300cf127c0014013805a004c311805b00b2128401a88dd0aca14cc17085e7098218a43ca86c500d201b429a803500ce231a034c0130c4600b402d80590f36193c250803511ba159429982e10bce130431487950d8a3df40a089e1118e07bc033cdcb115d000e001886880b3004c7e380a08027004c49389231f8e21c402c886304a60184191806680b30c8402c4067917e3d444534059864a22fc453865b03b1004e0338141002601644f0832880b3019c009894d028201640be8a5080b30c7c5454013805a016c25b807100d200b402d84411f8e0994031805900fe0014653850108e6004c458407f90f2020c45740598882231c464800500b1019e0338061064a00b402d84b700e211047e38863064e002403f847304ca018c78a8ca680ff22c4464861f11e501c60168323031d019e016805b093e1284471890920b6019c466806d859e2782033c02d00b61284471849f1212416c1708fc710fe392469886d3219e2522030c02d031d017e1918e4480bb127c02d4057805a190202ac1af20790146171857107ea09746e387670db60cea027c4ad1bd20b2a01cc039001101362ef804c807b0284493402d805a005a01dc8e3006a21a2016c05f005a25147e381be806703344bb40318126237a016cfc7006200b443c4031807600b40198fc705fe3e5443a80310f2e177408182ff1f2a21d401885dd0fee09b420e83b4806700ec774803b005a21d40188033009e00f44d1404f85720c143f0403d95ea17741d18ddf0f2e3dec4c84033807600b443a80310bba05bc82780331f2a3d043cc879706ce225c3a283a321e226ba01dc6171ee63f1c016821e80670c2c4a9402d80660bbc01980350406002c7b989e10a7200b401d80d7205624d417b8f730a9e09d42ee89790fee3a4201dc74d0bea0b9c3f7402d805a00cc81582f71ee6153c13a80350bba00ec15c8a790fee366a01dc03320560bdc01a8eab127900b6019902b05ee3dcc2a780350bba2cac6cd802d0f2d00ce01a800b08d500b61d1893480533d6c59f40218c7e002c321401f823604740368021003e07040304025960e404c28f4023962e02ea00ac05100a5002e31e80150016251c4a28d4f115d002e00a8023001618f4305803b005200b40198d4f02de009413e804f21960b6c01e8924809f21040ac40338c7a22cc014800b0c7a008c00a802d007605bc01282e50aa63f243c2878f0db6056417e8339114e0bf4172840900b900b601688a71a9e2492016c0a9005a22cc450855306ee218c192912b1de60b6c10388ac805b0be46a7802d10c6009c49c402d815223d4192912b22423bcc16d85a90bfe00cc4a0402980460054005863d129600a405488f311620be4491802d10c60c9489591211de60b6c2d485ff127e))) (q (q (ReplayFast.packedGroup 6 0x2282006c0c11799001601c801100ee003c0028057001a002c038801305b6368c717809510c5004e1d2801905ee004c0ec83370e461af4034826f1685004e0058019064a00b4034400d80b6005c008800500ae00e43058077001e003416d85f3005e01c425c801308da460402e840d108a01a4136827704f2021c195846506d2041c15886bf0df600f40ec912b02fe060c431857f052a3ddc02c80551a020de2009c05b00ee01a42f180330a560142006c01100ee016c01985cb09ea001402b84bf0bc211cc0278085001e181c2fb87750ee61dfc6c887070db601c41d2840b089a3df46db833722621dac1b68145028e0b0413882c3001a10fc37c4005800a07640098038800b00e4008815b007a002c0188d6500a205bc00282da807b056c0c7403980220262017c2fb05fa01ea016ce2f10c61a4c02c40258aa600ba008c02d002200e402d800f007a00840b78a8b1b463c3c01882db06a222bc002c005004a012c09f403d805a003c17282ff1126003c0c888ae805b003c172802d129a251405a87950c9a37c449b402d802200e402d800b1b460b6c78781d91162042c0188ea5004a3102008c03900b6004400c803d005a0b6a01ec03900b60044005801910c6005c101800f05ca110419380131c5e27e41a888ab0f5601f44564011801e186c4318011001d00e600784a31246353c45340178042005a008c2e503e20a842be85590f3a22aa007c00f116e1b04030400f801e2324030801100722334463806b007900e6021800f008e00e445c902910c615f446485dd00c217243d987af083222fc05388c306a6156446387cb0fd6426428d8081099a075412c829e807323242ee801100c201044634011918e003c023805b0022233400c800b1c5e0c9451f88628023018450888c8801f013445c804700b6018446388c90b9200e43c1800f05b61e3445f83a50f16178439c87450ae218043d987af1186465c4b3875120fa32ec54f801103320fdc34d8096801f018446388c90b92011c02d804d00721e0c3c28d19117207640b788bf094e134c45d80b30af610344668e551032002c142800e809b231c0ec88c9008e016c030804d119a014c16d88bf09aa129c2548db3117622dc3cc91830f8a1d3c1f24053918e0134466856f11921774030855303b2172477c84db0ee20b8424a87f7118501360ec804700b605bc0058d65113a0b6c025810b187e133c45f40478f760182021c68f00c100f6021803d008600e402d88e905c2154c453891d0bc60cf40818760808700e40394041917e154c17084a721ba22ec1b388c2807b403447d403985ca0c6445c82b9007202dc064808a8073008401b82db040e38bc4624037805a0062015c87100da129c254800280530c8c00c4027864200660058d9300162b8431b80270c6a029400c82db11e2231c43189ed127900760ec88f1127a244c04e88628033002c57080050c6a029430580190c6e16a4013818710c60aec51f89f916e633cc6788445088e11c46738c35144e388c21d4019803a002c052815b1d4618d400c89ab1e76071c056401980162b84052815b1d46055400c40159242091c0284009804e0c8400a82cf064600240058f3b00a600ac0314015802a009c1918009003b002c1af4015804e0c8c2f98ea50642002400580150be200a40028039006e133c628804302ba2fd406980b9003a088a01ccc3f099e00de7b7829080532514457810b183a30fc0b28bcd01a60ae46a28c2e804f00240058d830012002c01380531d26018a013ce9304c90066752815e8013055c00480190786063a00cc0190112024200cc0150be217cc028807700b200142398019007201c41ed8056803316a40ec84c30216012c61d40158032005449785f314ca028c4e585f11d260c8450d8027160100560058d83007a17cc2f8800b01520c8c00a8041057e00dc0418a6714d217242a982570052013201bc2b9004e260456b8b09015606d401b40278c5a009c58140158be617c400a807f13ce28745108a1f0b920ae42a9804d21ee09443ba80470c9a0b847e4403d90c617cc2f8803d00830284535403d8be617c40578083008218b401e40af857e02bc15c8029115d02be2f985f1002a0d0c469855f0b9202bc5338a6904ae0132057c5f30be224442f9862d122500de01b8c670fbe2fa2054c5f31d260052052c00b1fd1028e10185f3002a0c840108d92803317cc00c401580420052050cb0b1442251415a8b048047008c0b78045127615644a685c90e9a22d411f82b91ee202043bd83530e8a41f40d187a9061e255c4de402392762534471861b119a12540fb874d1ede0bb44a188b50572156c0d1830f0046427c75782190a4d02760da857901b1022602d80890946027204fc03500d9002600480a280d700240354099801210f204ac00913d102460048abe811700242644089801240ea043c0090259021600487d281070024536407f8012288a03bc009129501c6004892480db002443e4069801222ca030c00911950176004890680b300244a04057801223d202ac00911c101460048946809f00243eb40458012253a020c009161900f60048b0e8067002449c402d805a002c278402d8012002c3c3802d15fe0112016c47d0906002c3c385f30c160ea4191802d002e00cc5dd80548067002c23e8da30066010401e87808083) (ReplayFast.packedGroup 4 0x22bc03380168037002486040138016004a00cc0090646021a00bc00f1c25004e0048792801f005c00282e905ca0b8424a802b001e00840168013124e0024013805f0f2601bc01b88a703b2421c47482491215004e00b800f000a0ba401582e5092a0b84009893b16c215a40174013895200b4007802105d200ac00280130ad20062009c4a9005a003c010800500260066471823500de421400a401385c20ba401580050092129c0168017001e18441728495005e242445a8023123200644318ddf00260764236801a8033003c45a8019005900be0248f6f0012017c01b87fd082e023c065402d801e008400282e900561e944a689370ad200240378945011a22c415a8581127d003e00282e900563a4c17b802f001e188c00282e900563a4c016832d05c23c2417b84a9094e00c4019801311b21f8c00a40339d260bdc47f87e31205004e7498f6f0c1a004a018cf091d263dbc30687a500262412007c5e90c460014174802b1d2600b419681d905ee3dbc0a08611002e1834236802f094e135485180b30f2e1c3439c800f100a293a007c00f114a102c25a402f923a248c3f18920805b001417485fd005500668428948802f001400b8e931ede05d40c74017800a0ba40ab84a310e1004e2b4831500f206bc11e8261031608da007c2351382)) (q (ReplayFast.packedGroup 3 0x2e0058004801b00140008045013e002e17685fd01b62a8c66081350ffd002612e800f1be21e342e782110a5e3502000c0211b06218c010800d031e001c00882270012183415f801b00163a8c0b787fd04ea0194049820305da3dbc024800101e609ec20b81530ba601d400986cf0cca026c5d88bad1e7600fa009c00f05d5004601b83cb031d003601480188017002c3c9400780a20044011894912420144039801702b622bc004860d0026009c0058037002a244c00388f1003a218c2b4810b0b02007c055800c8047005c49084d500a222bc49a80250b9e003c740401783b2008400b801b0009005e02889451292) (ReplayFast.packedGroup 0 0x1c00680050002002c09984a90076000c43f80091275000e01a84a70005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24916 : (runProg 6 (evenMask 217) (s24916,get4 s24916 0) p24916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h52 h64 h78 h80 h90 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24916 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4366 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),Z5251,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2055,Z7098,Z2055,Z2055⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u90 Z1317 90),(R (R Z5506 u91 91) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2272,(R Z7641 u52 52),Z2272,Z2272⟩,Z3422⟩,⟨⟨(R u90 Z476 90),(R (R Z4863 u14 14) u78 78),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u32 Z1558 32),(R Z5798 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7824 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3689⟩,⟨⟨Z745,(R Z5025 u120 120),Z745,Z745⟩,⟨Z1815,Z6533,Z1815,Z1815⟩,(R u117 Z2843 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4554,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R Z5282 u124 124),Z1126,Z1126⟩,⟨(R u46 Z2149 46),Z7229,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1342,(R Z5555 u120 120),Z1342,Z1342⟩,⟨(R u46 Z2350 46),(R (R Z7675 u104 104) u111 111),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3500⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1594,(R (R Z5835 u109 109) u124 124),Z1594,Z1594⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),Z3735⟩,⟨⟨Z859,Z5071,Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z6682 u52 52),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2922 57),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4726 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,(R (R Z5427 u91 91) u120 120),Z1164,Z1164⟩,⟨Z2189,(R (R Z7292 u52 52) u64 64),Z2189,Z2189⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z333,(R (R Z4819 u14 14) u78 78),Z333,Z333⟩,⟨Z1453,(R Z5677 u124 124),Z1453,Z1453⟩,⟨Z2407,Z7713,Z2407,Z2407⟩,Z3579⟩,⟨⟨Z599,(R (R Z4896 u14 14) u78 78),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2742 117),Z3776⟩,⟨⟨(R Z964 u91 91),Z5146,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1957,(R Z6862 u64 64),Z1957,Z1957⟩,(R u121 Z2943 121),(R (R (R Z4020 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4750 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1211,(R Z5471 u91 91),Z1211,Z1211⟩,⟨(R Z2236 u111 111),Z7579,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z4847 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1500,Z5745,Z1500,Z1500⟩,⟨Z2424,(R (R Z7768 u52 52) u64 64),Z2424,Z2424⟩,Z3633⟩,⟨⟨Z718,(R Z4956 u91 91),Z718,Z718⟩,⟨Z1760,Z6242,Z1760,Z1760⟩,(R u53 Z2762 53),Z3828⟩,⟨⟨(R u68 Z1010 68),(R Z5191 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2003,Z6983,Z2003,Z2003⟩,(R u57 Z3002 57),(R Z4110 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4406 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z5259,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7119,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z4774 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1326 90),(R Z5528 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2289 u124 124),Z7655,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3430⟩,⟨⟨Z506,(R (R Z4867 u14 14) u78 78),Z506,Z506⟩,⟨(R u32 Z1562 32),(R Z5807 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2634 u52 52),(R (R Z7834 u104 104) u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩,⟨⟨(R u80 Z793 80),(R Z5048 u124 124),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u4 Z1825 4),Z6549,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2847 117),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4578 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1134,(R Z5290 u109 109),Z1134,Z1134⟩,⟨Z2166,(R Z7242 u104 104),Z2166,Z2166⟩,(R Z3234 u64 64)⟩,⟨⟨Z281,(R (R (R Z4806 u14 14) u78 78) u91 91),Z281,Z281⟩,⟨Z1352,(R Z5568 u120 120),Z1352,Z1352⟩,⟨(R u46 Z2356 46),(R Z7680 u52 52),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3528⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4883 u14 14) u78 78) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5848 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2725 53),Z3741⟩,⟨⟨(R Z889 u26 26),(R Z5097 u91 91),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u117 Z1903 117),(R (R Z6710 u52 52) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2930 121),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4737 u14 14) u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1178,(R Z5452 u91 91),Z1178,Z1178⟩,⟨Z2198,(R Z7350 u111 111),Z2198,Z2198⟩,Z3323⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1471,(R Z5696 u114 114),Z1471,Z1471⟩,⟨Z2411,(R (R Z7722 u64 64) u104 104),Z2411,Z2411⟩,Z3594⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4900 u14 14) u78 78) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1694 65),(R Z6078 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2748 117),Z3784⟩,⟨⟨Z970,(R Z5157 u109 109),Z970,Z970⟩,⟨(R Z1973 u104 104),Z6908,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2947 57),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4756 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5477 u91 91) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2240 u111 111),(R Z7596 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3380⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1515 32),(R Z5761 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2456 46),(R Z7782 u104 104),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3642⟩,⟨⟨Z722,(R Z4973 u114 114),Z722,Z722⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,(R u117 Z2789 117),Z3833⟩,⟨⟨(R u68 Z1016 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2026 u104 104),(R Z6991 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z3012 57),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨(R u121 Z2119 121),(R Z7149 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u46 Z3177 46)⟩,⟨⟨Z225,(R (R (R Z4778 u14 14) u78 78) u114 114),Z225,Z225⟩,⟨(R u90 Z1330 90),Z5540,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2293 u124 124),(R Z7661 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3446⟩,⟨⟨Z518,(R (R Z4871 u14 14) u78 78),Z518,Z518⟩,⟨Z1566,(R Z5813 u120 120),Z1566,Z1566⟩,⟨Z2660,(R (R Z7846 u52 52) u111 111),Z2660,Z2660⟩,Z3722⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z5058 u91 91),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨(R u4 Z1836 4),(R Z6568 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2883 u64 64),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4635 u109 109) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨Z2178,(R Z7256 u64 64),Z2178,Z2178⟩,Z3246⟩,⟨⟨Z306,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z306,Z306⟩,⟨Z1364,(R Z5655 u109 109),Z1364,Z1364⟩,⟨(R u46 Z2365 46),(R (R Z7687 u52 52) u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3538⟩,⟨⟨(R u68 Z580 68),(R (R Z4887 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1608 32),(R Z5864 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2731 53),Z3749⟩,⟨⟨(R Z913 u114 114),(R Z5111 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,(R Z6817 u64 64),Z1924,Z1924⟩,(R u121 Z2934 121),(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4742 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1182,(R (R Z5460 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2215,(R (R Z7396 u64 64) u111 111),Z2215,Z2215⟩,Z3339⟩,⟨⟨(R u68 Z361 68),(R (R Z4839 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1479,Z5715,Z1479,Z1479⟩,⟨Z2415,(R (R Z7732 u52 52) u64 64),Z2415,Z2415⟩,Z3613⟩,⟨⟨Z639,Z4904,Z639,Z639⟩,⟨Z1706,Z6129,Z1706,Z1706⟩,(R u53 Z2754 53),Z3791⟩,⟨⟨(R u4 Z982 4),(R (R Z5168 u109 109) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,Z6959,Z1977,Z1977⟩,(R u57 Z2952 57),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),(R (R Z5483 u91 91) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2245,(R (R Z7622 u64 64) u104 104),Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1535,(R (R Z5775 u114 114) u120 120),Z1535,Z1535⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R Z7790 u64 64),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,Z3651⟩,⟨⟨(R u80 Z732 80),(R Z5004 u109 109),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1787,Z6409,Z1787,Z1787⟩,(R u53 Z2809 53),Z3854⟩,⟨⟨(R u53 Z1038 53),(R Z5220 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,(R (R Z7026 u64 64) u104 104),Z2032,Z2032⟩,(R u121 Z3036 121),(R Z4241 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4502 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z5277 u109 109),Z1118,Z1118⟩,⟨Z2136,(R (R Z7172 u52 52) u64 64),Z2136,Z2136⟩,(R Z3205 u110 110)⟩,⟨⟨Z251,(R (R Z4782 u14 14) u78 78),Z251,Z251⟩,⟨(R u90 Z1337 90),(R Z5547 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u46 Z2299 46),(R Z7670 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3491⟩,⟨⟨(R Z543 u91 91),(R (R Z4875 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1571,(R (R Z5828 u109 109) u120 120),Z1571,Z1571⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),Z3729⟩,⟨⟨(R u1 Z817 1),(R Z5065 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),(R Z6642 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2917 57),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4682 u114 114) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1154,(R Z5421 u91 91),Z1154,Z1154⟩,⟨(R Z2185 u110 110),(R (R Z7282 u64 64) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3261 u111 111)⟩,⟨⟨Z328,(R (R Z4815 u14 14) u78 78),Z328,Z328⟩,⟨(R u32 Z1401 32),Z5665,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2403,(R Z7704 u64 64),Z2403,Z2403⟩,Z3572⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6006 u104 104),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,(R u117 Z2737 117),Z3756⟩,⟨⟨Z940,Z5137,Z940,Z940⟩,⟨Z1937,(R Z6828 u64 64),Z1937,Z1937⟩,(R u121 Z2939 121),(R (R Z4005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4746 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1192,(R (R Z5465 u91 91) u109 109),Z1192,Z1192⟩,⟨Z2224,(R Z7530 u64 64),Z2224,Z2224⟩,Z3355⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1496,Z5723,Z1496,Z1496⟩,⟨Z2419,(R (R Z7758 u64 64) u104 104),Z2419,Z2419⟩,Z3617⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4933 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,(R u53 Z2758 53),Z3806⟩,⟨⟨(R u68 Z1002 68),(R Z5182 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6973,Z1995,Z1995⟩,(R u121 (R u90 Z2982 90) 121),(R (R Z4044 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5499 u91 91) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2267,Z7635,Z2267,Z2267⟩,Z3415⟩,⟨⟨Z440,(R (R Z4859 u14 14) u78 78),Z440,Z440⟩,⟨(R u32 Z1554 32),(R Z5784 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7810 u52 52),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3683⟩,⟨⟨(R u80 Z737 80),(R Z5017 u120 120),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1805,Z6459,Z1805,Z1805⟩,(R u53 Z2819 53),Z3861⟩,⟨⟨(R u117 Z1059 117),Z5233,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2044,Z7040,Z2044,Z2044⟩,(R (R Z3074 u52 52) u64 64),(R (R Z4346 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4374,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5254 u120 120),Z1076,Z1076⟩,⟨Z2056,Z7107,Z2056,Z2056⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z4770 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1319 90),Z5521,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2273,(R Z7642 u64 64),Z2273,Z2273⟩,Z3424⟩,⟨⟨(R u90 Z482 90),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u32 Z1559 32),(R Z5802 u114 114),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2581 u52 52),(R Z7825 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3690⟩,⟨⟨Z748,Z5027,Z748,Z748⟩,⟨Z1816,Z6537,Z1816,Z1816⟩,(R u117 Z2844 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4558 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,Z5283,Z1127,Z1127⟩,⟨Z2151,(R Z7232 u104 104),Z2151,Z2151⟩,Z3211⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4803 u14 14) u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1346,Z5557,Z1346,Z1346⟩,⟨(R u46 Z2351 46),(R (R Z7676 u52 52) u104 104),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3501⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1595,(R Z5837 u109 109),Z1595,Z1595⟩,(R u53 Z2721 53),Z3737⟩,⟨⟨Z864,(R Z5088 u91 91),Z864,Z864⟩,⟨(R u53 Z1879 53),(R Z6685 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2927 57),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4733 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1172,(R Z5443 u91 91),Z1172,Z1172⟩,⟨Z2193,Z7332,Z2193,Z2193⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z334,(R (R (R Z4820 u14 14) u78 78) u114 114),Z334,Z334⟩,⟨Z1459,Z5678,Z1459,Z1459⟩,⟨Z2408,(R Z7715 u111 111),Z2408,Z2408⟩,Z3589⟩,⟨⟨Z615,(R (R Z4897 u14 14) u78 78),Z615,Z615⟩,⟨(R u1 Z1666 1),Z6058,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2744 117),Z3778⟩,⟨⟨(R Z967 u91 91),(R Z5153 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,(R (R Z6873 u64 64) u104 104),Z1969,Z1969⟩,(R u121 Z2944 121),(R (R Z4024 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4751 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1229 u96 96),(R (R Z5473 u91 91) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u111 111),(R Z7582 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R Z4848 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1502 32),(R Z5748 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2425,(R Z7770 u104 104),Z2425,Z2425⟩,Z3635⟩,⟨⟨Z719,(R (R Z4963 u91 91) u124 124),Z719,Z719⟩,⟨(R Z1761 u114 114),Z6246,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u53 Z2763 53),Z3829⟩,⟨⟨(R u68 Z1012 68),(R Z5211 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,Z6985,Z2016,Z2016⟩,(R u57 Z3003 57),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4410 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R Z5260 u109 109),Z1090,Z1090⟩,⟨(R u57 Z2095 57),(R Z7126 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z4775 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1327 90),Z5530,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2290,(R Z7657 u111 111),Z2290,Z2290⟩,Z3441⟩,⟨⟨Z512,(R (R (R Z4868 u14 14) u78 78) u109 109),Z512,Z512⟩,⟨(R u32 Z1563 32),(R Z5808 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2635 u52 52),(R (R (R Z7840 u52 52) u104 104) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),Z5049,(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u4 Z1827 4),(R Z6557 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2848 117),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4582,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,(R Z5291 u109 109),Z1135,Z1135⟩,⟨Z2171,Z7243,Z2171,Z2171⟩,(R Z3235 u64 64)⟩,⟨⟨Z301,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z301,Z301⟩,⟨Z1353,(R (R Z5574 u114 114) u124 124),Z1353,Z1353⟩,⟨(R u46 Z2359 46),(R Z7681 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3531⟩,⟨⟨(R u4 Z566 4),(R (R Z4884 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5853 u114 114) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2726 53),Z3742⟩,⟨⟨(R u90 Z892 90),(R Z5100 u91 91),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u117 Z1907 117),Z6719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2931 121),(R (R (R Z3991 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4739 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,(R Z5454 u91 91),Z1179,Z1179⟩,⟨Z2207,(R Z7361 u64 64),Z2207,Z2207⟩,Z3325⟩,⟨⟨(R u4 Z346 4),(R (R Z4824 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1473,Z5700,Z1473,Z1473⟩,⟨Z2412,(R Z7724 u111 111),Z2412,Z2412⟩,Z3595⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4901 u14 14) u78 78) u124 124),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u65 Z1698 65),Z6082,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2751 117),Z3786⟩,⟨⟨(R u4 Z973 4),Z5158,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6910,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2948 57),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4757 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5478 u91 91) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2241 u111 111),(R Z7599 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R Z4852 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1525 u14 14) u26 26),(R (R Z5764 u109 109) u120 120),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨Z2459,(R (R Z7785 u52 52) u104 104),Z2459,Z2459⟩,Z3644⟩,⟨⟨Z723,Z4977,Z723,Z723⟩,⟨Z1771,Z6274,Z1771,Z1771⟩,Z2806,Z3835⟩,⟨⟨Z1023,(R Z5217 u91 91),Z1023,Z1023⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7000 u64 64),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 Z3013 57),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4482 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5273 u120 120),Z1113,Z1113⟩,⟨(R u121 Z2123 121),(R (R Z7162 u64 64) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3180 u64 64)⟩,⟨⟨Z228,(R (R Z4779 u14 14) u78 78),Z228,Z228⟩,⟨(R u90 Z1331 90),Z5542,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2294 u124 124),(R Z7666 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3460⟩,⟨⟨Z532,(R (R (R Z4872 u14 14) u78 78) u120 120),Z532,Z532⟩,⟨Z1567,(R Z5821 u109 109),Z1567,Z1567⟩,⟨Z2661,(R (R Z7847 u64 64) u111 111),Z2661,Z2661⟩,Z3725⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z5061,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u68 Z1848 68),(R Z6594 u52 52),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2885 u52 52) u64 64),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4638 u109 109) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1150,(R Z5308 u120 120),Z1150,Z1150⟩,⟨Z2182,(R Z7259 u104 104),Z2182,Z2182⟩,(R Z3258 u111 111)⟩,⟨⟨Z316,(R (R (R Z4811 u14 14) u78 78) u91 91),Z316,Z316⟩,⟨Z1366,(R Z5657 u114 114),Z1366,Z1366⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7696 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3539⟩,⟨⟨(R u68 Z581 68),(R (R Z4888 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1611 32),(R Z5866 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2732 53),Z3750⟩,⟨⟨Z917,(R Z5130 u109 109),Z917,Z917⟩,⟨Z1928,Z6821,Z1928,Z1928⟩,(R u121 Z2936 121),(R (R Z3995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1184 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2217,(R (R Z7397 u52 52) u64 64),Z2217,Z2217⟩,Z3341⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R Z4840 u14 14) u78 78),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1481,(R Z5717 u109 109),Z1481,Z1481⟩,⟨Z2416,(R Z7740 u64 64),Z2416,Z2416⟩,Z3614⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4906 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1712,(R Z6162 u52 52),Z1712,Z1712⟩,(R u53 Z2755 53),Z3792⟩,⟨⟨(R u4 Z984 4),(R Z5170 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1982,Z6962,Z1982,Z1982⟩,(R u57 Z2954 57),(R (R Z4041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4761 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,(R (R Z7631 u64 64) u111 111),Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1544 90),(R Z5777 u114 114),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2507,(R (R Z7795 u64 64) u111 111),Z2507,Z2507⟩,Z3671⟩,⟨⟨(R u80 Z733 80),(R Z5009 u124 124),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1788,Z6422,Z1788,Z1788⟩,(R u53 Z2810 53),Z3858⟩,⟨⟨(R u117 Z1053 117),Z5225,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2033,(R Z7028 u111 111),Z2033,Z2033⟩,(R u121 Z3037 121),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,Z5278,Z1123,Z1123⟩,⟨(R u46 Z2137 46),(R Z7185 u111 111),(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z3206⟩,⟨⟨(R Z253 u14 14),(R (R Z4783 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u90 Z1338 90),(R Z5548 u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u46 Z2304 46),(R Z7671 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3495⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4876 u14 14) u78 78) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1572,(R Z5830 u109 109),Z1572,Z1572⟩,(R (R Z2715 u114 114) u120 120),Z3730⟩,⟨⟨(R u65 Z840 65),Z5066,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R Z6646 u52 52),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2918 57),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4686 u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,(R Z5422 u91 91),Z1155,Z1155⟩,⟨Z2186,(R Z7284 u111 111),Z2186,Z2186⟩,(R Z3263 u111 111)⟩,⟨⟨Z329,(R (R Z4816 u14 14) u78 78),Z329,Z329⟩,⟨(R u32 Z1412 32),(R Z5669 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2404,(R Z7709 u111 111),Z2404,Z2404⟩,Z3574⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6022 u52 52),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R u117 Z2738 117),Z3757⟩,⟨⟨Z941,Z5138,Z941,Z941⟩,⟨(R u46 Z1939 46),Z6831,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2940 121),(R (R Z4008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1195,(R Z5468 u91 91),Z1195,Z1195⟩,⟨Z2225,Z7571,Z2225,Z2225⟩,Z3357⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z4844 u14 14) u78 78),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1497,(R (R Z5728 u109 109) u120 120),Z1497,Z1497⟩,⟨Z2420,(R Z7761 u52 52),Z2420,Z2420⟩,Z3619⟩,⟨⟨Z705,(R Z4934 u124 124),Z705,Z705⟩,⟨Z1736,(R Z6222 u111 111),Z1736,Z1736⟩,(R u53 Z2759 53),Z3823⟩,⟨⟨(R u68 Z1004 68),(R Z5183 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,(R Z6979 u111 111),Z1998,Z1998⟩,Z2999,(R (R Z4046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z5501 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2268,(R Z7637 u104 104),Z2268,Z2268⟩,Z3417⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z4860 u14 14) u78 78) u109 109),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u32 Z1555 32),(R Z5786 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7817 u52 52) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3684⟩,⟨⟨(R u80 Z739 80),(R Z5018 u124 124),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1808,Z6466,Z1808,Z1808⟩,(R u53 Z2820 53),Z3862⟩,⟨⟨(R u117 Z1062 117),Z5247,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2046,Z7042,Z2046,Z2046⟩,(R Z3075 u64 64),(R (R Z4354 u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z5255 u124 124),Z1077,Z1077⟩,⟨Z2083,Z7109,Z2083,Z2083⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z4772 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1320 90),Z5522,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2275,(R Z7651 u64 64),Z2275,Z2275⟩,Z3425⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4865 u14 14) u78 78) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1560 32),(R (R Z5804 u114 114) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2582 u52 52),(R (R Z7831 u64 64) u111 111),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3691⟩,⟨⟨(R Z757 u111 111),(R (R Z5032 u109 109) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1817,Z6541,Z1817,Z1817⟩,(R u117 Z2845 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5287 u109 109),Z1128,Z1128⟩,⟨(R u46 Z2154 46),(R Z7237 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4804 u14 14) u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1347,(R Z5559 u109 109),Z1347,Z1347⟩,⟨(R u46 Z2353 46),(R (R Z7677 u64 64) u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3503⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1599,(R Z5841 u114 114),Z1599,Z1599⟩,(R u53 Z2722 53),Z3738⟩,⟨⟨(R Z885 u26 26),(R Z5091 u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u53 Z1885 53),(R (R Z6702 u52 52) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2928 57),(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4734 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,(R Z5444 u91 91),Z1176,Z1176⟩,⟨Z2194,(R Z7337 u104 104),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u4 Z335 4),(R (R Z4821 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1469,(R Z5682 u109 109),Z1469,Z1469⟩,⟨Z2409,(R (R Z7720 u104 104) u111 111),Z2409,Z2409⟩,Z3591⟩,⟨⟨Z618,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z618,Z618⟩,⟨(R u65 Z1689 65),Z6061,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2745 117),Z3780⟩,⟨⟨(R Z968 u91 91),(R Z5154 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6882 u64 64) u111 111),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2945 121),(R (R (R Z4026 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5474 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2238 u111 111),(R Z7586 u52 52),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3376⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1504 32),(R Z5750 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,(R Z7779 u111 111),Z2454,Z2454⟩,Z3639⟩,⟨⟨Z720,(R Z4964 u91 91),Z720,Z720⟩,⟨(R Z1762 u114 114),Z6250,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u117 Z2787 117),Z3830⟩,⟨⟨(R u68 Z1013 68),(R Z5212 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6986 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u57 Z3010 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4414,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5261,Z1093,Z1093⟩,⟨(R u121 Z2112 121),(R Z7136 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1328 90),Z5532,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2291 u124 124),(R Z7658 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3443⟩,⟨⟨Z514,(R (R Z4869 u14 14) u78 78),Z514,Z514⟩,⟨Z1564,Z5809,Z1564,Z1564⟩,⟨Z2639,(R (R (R Z7841 u64 64) u104 104) u111 111),Z2639,Z2639⟩,Z3719⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z5052 u120 120),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u4 Z1831 4),(R Z6561 u52 52),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z2880 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4586,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,(R Z5294 u120 120),Z1137,Z1137⟩,⟨Z2176,(R Z7245 u111 111),Z2176,Z2176⟩,Z3237⟩,⟨⟨Z302,(R (R (R Z4808 u14 14) u78 78) u91 91),Z302,Z302⟩,⟨Z1358,(R Z5582 u120 120),Z1358,Z1358⟩,⟨(R u46 Z2360 46),(R (R Z7685 u52 52) u111 111),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3534⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4885 u14 14) u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5855 u114 114),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2728 53),Z3745⟩,⟨⟨(R u90 Z895 90),(R Z5101 u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1909 117),(R Z6730 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2932 121),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4740 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1180,(R Z5455 u91 91),Z1180,Z1180⟩,⟨Z2210,(R Z7369 u64 64),Z2210,Z2210⟩,Z3331⟩,⟨⟨(R u4 Z347 4),(R (R Z4825 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1475,Z5708,Z1475,Z1475⟩,⟨Z2413,(R (R Z7730 u52 52) u111 111),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4902 u14 14) u78 78) u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1700 65),(R Z6094 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2752 117),Z3787⟩,⟨⟨(R u4 Z976 4),(R Z5161 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1975 u110 110),(R Z6916 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2949 57),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4758 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z5479 u91 91),Z1235,Z1235⟩,⟨Z2242,(R Z7604 u64 64),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1531 90),(R Z5766 u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u46 Z2465 46),(R (R Z7786 u64 64) u104 104),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3645⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨Z1776,(R Z6286 u52 52),Z1776,Z1776⟩,(R u53 Z2807 53),Z3837⟩,⟨⟨(R u53 Z1027 53),(R (R Z5218 u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7008 u64 64),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 Z3014 57),(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4490 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z5274 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z7165 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3197⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4780 u14 14) u78 78) u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u90 Z1335 90),(R Z5543 u109 109),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u46 Z2296 46),(R Z7667 u104 104),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3488⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4873 u14 14) u78 78) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1568,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1568,Z1568⟩,⟨Z2665,(R (R Z7848 u52 52) u64 64),Z2665,Z2665⟩,Z3726⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),Z5063,(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R u68 Z1853 68),(R Z6622 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2914 57),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4662 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R Z5310 u124 124),Z1151,Z1151⟩,⟨(R Z2183 u110 110),(R Z7264 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3259⟩,⟨⟨Z322,(R (R (R Z4812 u14 14) u78 78) u91 91),Z322,Z322⟩,⟨Z1367,Z5661,Z1367,Z1367⟩,⟨(R u46 (R Z2374 u14 14) 46),(R Z7699 u104 104),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3540⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u32 Z1617 32),Z5914,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2735 53),Z3753⟩,⟨⟨Z935,(R Z5134 u120 120),Z935,Z935⟩,⟨(R u46 Z1933 46),(R Z6823 u104 104),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z2937 121),(R (R Z3996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4744 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,(R Z5462 u91 91),Z1186,Z1186⟩,⟨Z2219,(R Z7511 u64 64),Z2219,Z2219⟩,Z3352⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,Z5720,Z1485,Z1485⟩,⟨Z2417,(R Z7747 u64 64),Z2417,Z2417⟩,Z3615⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4911,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1729,Z6193,Z1729,Z1729⟩,(R u53 Z2756 53),Z3801⟩,⟨⟨(R u4 Z987 4),(R Z5171 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z6970 u64 64),Z1984,Z1984⟩,(R u121 Z2978 121),(R (R Z4042 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4762 u14 14) u78 78) u114 114),Z175,Z175⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5486 u91 91) u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2254,(R (R Z7632 u52 52) u64 64),Z2254,Z2254⟩,Z3412⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5779 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7796 u52 52) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3680⟩,⟨⟨(R u80 Z734 80),Z5010,(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1789,Z6453,Z1789,Z1789⟩,(R u53 Z2817 53),Z3859⟩,⟨⟨(R u117 Z1056 117),(R Z5227 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,(R (R Z7035 u64 64) u111 111),Z2038,Z2038⟩,(R u121 Z3039 121),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4532 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z5280,Z1124,Z1124⟩,⟨Z2138,(R Z7187 u64 64),Z2138,Z2138⟩,(R Z3207 u110 110)⟩,⟨⟨Z264,(R (R (R Z4799 u14 14) u78 78) u91 91),Z264,Z264⟩,⟨(R u90 Z1339 90),Z5549,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2321,(R Z7672 u64 64),Z2321,Z2321⟩,Z3496⟩,⟨⟨(R Z545 u91 91),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1573,(R (R Z5833 u109 109) u120 120),Z1573,Z1573⟩,(R (R Z2716 u114 114) u124 124),Z3732⟩,⟨⟨(R u65 Z849 65),(R Z5069 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R (R Z6666 u52 52) u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2919 57),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4714 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,(R (R Z5423 u91 91) u109 109),Z1157,Z1157⟩,⟨(R Z2187 u110 110),(R Z7285 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3293⟩,⟨⟨Z330,(R (R Z4817 u14 14) u78 78),Z330,Z330⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5670,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2405,(R Z7711 u64 64),Z2405,Z2405⟩,Z3575⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6034,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u117 Z2740 117),Z3763⟩,⟨⟨Z950,(R Z5140 u109 109),Z950,Z950⟩,⟨(R u46 Z1942 46),(R Z6838 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2941 121),(R (R Z4010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1197 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2230,(R Z7576 u52 52),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z387,(R (R (R Z4845 u14 14) u78 78) u120 120),Z387,Z387⟩,⟨Z1498,(R Z5730 u109 109),Z1498,Z1498⟩,⟨Z2421,(R Z7762 u64 64),Z2421,Z2421⟩,Z3620⟩,⟨⟨Z716,Z4935,Z716,Z716⟩,⟨Z1743,(R Z6226 u52 52),Z1743,Z1743⟩,(R u53 Z2760 53),Z3826⟩,⟨⟨(R u68 Z1006 68),(R Z5188 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z6980 u52 52),Z2000,Z2000⟩,(R u57 Z3000 57),(R (R Z4048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4766 u14 14) u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1280 121),(R Z5502 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z7638,Z2269,Z2269⟩,Z3418⟩,⟨⟨(R Z462 u14 14),(R (R Z4861 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1556 32),(R (R Z5792 u109 109) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7821 u52 52) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3686⟩,⟨⟨Z742,Z5019,Z742,Z742⟩,⟨Z1813,(R Z6492 u64 64),Z1813,Z1813⟩,(R u53 Z2821 53),Z3863⟩,⟨⟨(R u117 Z1064 117),Z5248,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2052,Z7044,Z2052,Z2052⟩,(R (R Z3077 u52 52) u64 64),(R (R Z4358 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4398 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,Z5256,Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R Z7117 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z4773 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1325 90),(R Z5524 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2279,(R Z7654 u104 104),Z2279,Z2279⟩,Z3427⟩,⟨⟨Z493,(R (R Z4866 u14 14) u78 78),Z493,Z493⟩,⟨(R u32 Z1561 32),(R Z5805 u114 114),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2613,(R (R Z7832 u52 52) u64 64),Z2613,Z2613⟩,Z3692⟩,⟨⟨(R u80 Z791 80),(R Z5034 u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u4 Z1822 4),(R Z6545 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2846 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4566 u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R (R Z5288 u109 109) u120 120),Z1129,Z1129⟩,⟨Z2164,Z7241,Z2164,Z2164⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z280 u78 78),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1349,(R (R Z5562 u109 109) u120 120),Z1349,Z1349⟩,⟨(R u46 Z2354 46),(R Z7679 u111 111),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3527⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5845,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2723 53),Z3739⟩,⟨⟨(R Z888 u26 26),(R Z5092 u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1900 117),(R (R Z6705 u64 64) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2929 57),(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1177,(R (R Z5446 u91 91) u109 109),Z1177,Z1177⟩,⟨Z2196,(R Z7342 u64 64),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1470,(R Z5686 u109 109),Z1470,Z1470⟩,⟨Z2410,(R (R Z7721 u52 52) u104 104),Z2410,Z2410⟩,Z3593⟩,⟨⟨Z619,(R (R (R Z4899 u14 14) u78 78) u120 120),Z619,Z619⟩,⟨(R u65 Z1692 65),Z6066,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2747 117),Z3783⟩,⟨⟨(R Z969 u91 91),Z5155,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6883 u52 52) u64 64),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z2946,(R (R (R Z4028 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4754 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5476 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2239,(R Z7587 u64 64),Z2239,Z2239⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,(R Z5757 u120 120),Z1509,Z1509⟩,⟨(R u46 Z2455 46),(R Z7781 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3641⟩,⟨⟨Z721,Z4969,Z721,Z721⟩,⟨(R Z1763 u114 114),Z6253,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u117 Z2788 117),Z3832⟩,⟨⟨(R u68 Z1015 68),(R Z5213 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6989 u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u57 Z3011 57),Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R Z5265 u124 124),Z1098,Z1098⟩,⟨(R u121 Z2117 121),(R Z7139 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3158⟩,⟨⟨(R u65 Z219 65),(R (R Z4777 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1329 90),(R Z5534 u109 109),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2292 u124 124),(R Z7659 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3445⟩,⟨⟨Z515,(R (R (R Z4870 u14 14) u78 78) u114 114),Z515,Z515⟩,⟨Z1565,(R Z5812 u120 120),Z1565,Z1565⟩,⟨Z2649,(R (R (R Z7842 u52 52) u64 64) u104 104),Z2649,Z2649⟩,Z3721⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z5053 u120 120),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R u4 Z1833 4),(R Z6565 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R Z2881 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4610 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨Z2177,(R Z7247 u64 64),Z2177,Z2177⟩,Z3244⟩,⟨⟨Z303,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z303,Z303⟩,⟨Z1363,(R Z5584 u124 124),Z1363,Z1363⟩,⟨(R u46 Z2362 46),(R (R Z7686 u64 64) u111 111),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3536⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u32 Z1607 32),(R (R Z5860 u114 114) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2729 53),Z3746⟩,⟨⟨(R u90 Z901 90),Z5105,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1913 117),(R Z6805 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2933 121),(R (R Z3993 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4741 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1181,(R (R Z5456 u91 91) u109 109),Z1181,Z1181⟩,⟨Z2212,(R (R Z7387 u64 64) u104 104),Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u4 Z353 4),(R (R Z4838 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1476,(R Z5713 u120 120),Z1476,Z1476⟩,⟨Z2414,(R (R Z7731 u64 64) u111 111),Z2414,Z2414⟩,Z3602⟩,⟨⟨Z637,(R (R Z4903 u14 14) u78 78),Z637,Z637⟩,⟨(R u65 Z1703 65),Z6106,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2753,Z3789⟩,⟨⟨(R u4 Z978 4),(R Z5165 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6931 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2951 57),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4759 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R (R Z5481 u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z7617 u64 64),Z2243,Z2243⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R (R Z4854 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1533 90),(R Z5770 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u80 Z2499 80),(R Z7788 u111 111),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3647⟩,⟨⟨(R Z729 u16 16),Z5003,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1782,Z6361,Z1782,Z1782⟩,(R u53 Z2808 53),Z3841⟩,⟨⟨(R u53 Z1032 53),(R (R Z5219 u91 91) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2029 u111 111),(R Z7021 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3015 57),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4498 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,Z5275,Z1116,Z1116⟩,⟨(R Z2131 u109 109),(R (R Z7171 u64 64) u111 111),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3199⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4781 u14 14) u78 78) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u90 Z1336 90),(R Z5545 u114 114),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u46 Z2297 46),Z7668,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3489⟩,⟨⟨Z541,(R (R Z4874 u14 14) u78 78),Z541,Z541⟩,⟨Z1570,(R (R Z5827 u109 109) u114 114),Z1570,Z1570⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z7852 u52 52) u64 64) u111 111),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3727⟩,⟨⟨(R u1 Z814 1),Z5064,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6634,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2916 57),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4678 u114 114) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R Z5419 u91 91),Z1153,Z1153⟩,⟨(R Z2184 u110 110),(R Z7276 u52 52),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R Z3260 u111 111)⟩,⟨⟨Z327,(R (R Z4814 u14 14) u78 78),Z327,Z327⟩,⟨Z1394,Z5663,Z1394,Z1394⟩,⟨Z2402,(R Z7703 u52 52),Z2402,Z2402⟩,Z3543⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5989,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2736 53),Z3754⟩,⟨⟨Z938,(R Z5135 u124 124),Z938,Z938⟩,⟨(R u46 Z1935 46),(R Z6827 u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2938 121),(R (R Z4004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1191 32),(R Z5464 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2223,Z7514,Z2223,Z2223⟩,Z3353⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4842 u14 14) u78 78),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1495,(R Z5721 u120 120),Z1495,Z1495⟩,⟨Z2418,(R Z7753 u64 64),Z2418,Z2418⟩,Z3616⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4917 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1734,Z6206,Z1734,Z1734⟩,(R u53 Z2757 53),Z3803⟩,⟨⟨(R u68 Z999 68),(R Z5174 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,Z6971,Z1986,Z1986⟩,(R u121 (R u90 Z2979 90) 121),(R (R Z4043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4763 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5492 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2264,Z7634,Z2264,Z2264⟩,Z3413⟩,⟨⟨Z436,(R (R Z4858 u14 14) u78 78),Z436,Z436⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7807 u64 64) u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3682⟩,⟨⟨(R u80 Z736 80),Z5012,(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1803,Z6457,Z1803,Z1803⟩,(R u53 Z2818 53),Z3860⟩,⟨⟨(R u117 Z1058 117),(R Z5231 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2040,(R (R Z7036 u52 52) u64 64),Z2040,Z2040⟩,(R (R Z3073 u52 52) u64 64),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4542 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R Z5281 u120 120),Z1125,Z1125⟩,⟨(R u46 Z2147 46),(R Z7221 u104 104),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3208 u110 110)⟩,⟨⟨Z270,(R (R (R Z4801 u14 14) u78 78) u91 91),Z270,Z270⟩,⟨(R u90 Z1340 90),(R Z5551 u109 109),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u46 Z2349 46),(R Z7673 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3498⟩,⟨⟨Z546,(R (R (R Z4878 u14 14) u78 78) u109 109),Z546,Z546⟩,⟨Z1593,(R (R Z5834 u109 109) u120 120),Z1593,Z1593⟩,(R (R Z2717 u120 120) u124 124),Z3733⟩,⟨⟨(R u65 Z851 65),(R Z5070 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6678 u111 111),Z1871,Z1871⟩,(R u57 Z2920 57),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4722 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R (R Z5425 u91 91) u114 114),Z1163,Z1163⟩,⟨(R Z2188 u110 110),(R (R Z7291 u64 64) u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z332,(R (R (R Z4818 u14 14) u78 78) u109 109),Z332,Z332⟩,⟨Z1447,(R Z5672 u109 109),Z1447,Z1447⟩,⟨Z2406,(R Z7712 u104 104),Z2406,Z2406⟩,Z3577⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z6038,Z1659,Z1659⟩,(R u117 Z2741 117),Z3775⟩,⟨⟨Z956,(R Z5144 u120 120),Z956,Z956⟩,⟨Z1947,(R Z6847 u64 64),Z1947,Z1947⟩,(R u121 Z2942 121),(R (R Z4012 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4749 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1202 32),(R (R Z5470 u91 91) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2235,(R Z7577 u64 64),Z2235,Z2235⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1499,(R (R Z5739 u114 114) u120 120),Z1499,Z1499⟩,⟨Z2423,(R (R Z7767 u64 64) u111 111),Z2423,Z2423⟩,Z3632⟩,⟨⟨Z717,(R Z4955 u91 91),Z717,Z717⟩,⟨Z1749,Z6238,Z1749,Z1749⟩,(R u53 Z2761 53),Z3827⟩,⟨⟨(R u68 Z1008 68),(R Z5190 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,(R Z6981 u64 64),Z2001,Z2001⟩,(R u57 Z3001 57),Z4082⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4767 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u90 Z1316 90),(R (R Z5504 u91 91) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2270,(R Z7640 u111 111),Z2270,Z2270⟩,Z3420⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R (R Z4862 u14 14) u78 78) u114 114),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u32 Z1557 32),(R Z5794 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7822 u64 64) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3688⟩,⟨⟨Z743,Z5022,Z743,Z743⟩,⟨Z1814,Z6493,Z1814,Z1814⟩,(R u53 Z2822 53),Z3864⟩,⟨⟨(R u117 Z1067 117),Z5249,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2053,Z7096,Z2053,Z2053⟩,(R (R Z3078 u52 52) u64 64),(R Z4362 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24916 ok24916)
