import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919680013271092) (lf 90117) (lf 90117)) (node (lf 90671650296583557193433100) (lf 124809334849548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1153012774004375572) (lf 114912724082829) (lf 114912724082829)) (lf 17114718415)) (node (node (lf 9597722763) (lf 17046683655) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 1044959918455324698) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430150867) (lf 1153035864151556122) (lf 14430150867) (lf 14430150867)) (lf 1153060609606910172)) (node (node (lf 954862087250813060) (lf 11543461932) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064504365) (lf 1022439174357893188) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564368537) (lf 1153049059767681072) (lf 14564368537) (lf 14564368537)) (lf 3424565)) (node (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 7674692288364302270476) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227529) (lf 999920077514719312) (lf 62129454227529) (lf 62129454227529)) (lf 3408241))) (node (node (node (lf 1204359) (lf 138547391594550) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1022435872199081998) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 7969840197942238478356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811059)) (node (node (lf 774698310208405636) (lf 837768497341087796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 1022420480646676518) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785941) (lf 7231952429390097743908) (lf 121510330785941) (lf 121510330785941)) (lf 1153061709118423230)) (node (node (lf 12416393365) (lf 125356405981236) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 1022439175700070488) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 990906279579484216) (lf 69825364451407) (lf 69825364451407)) (lf 3408193)) (node (node (lf 8412526040113757855876) (lf 1135023662652145748) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393167559) (lf 1153040261258608652) (lf 118211393167559) (lf 118211393167559)) (lf 909355) (lf 3506557))) (node (node (node (lf 1351813) (lf 113258758275150) (lf 1351813) (lf 1351813)) (node (lf 16040583345) (lf 1022435872601735188) (lf 16040583345) (lf 16040583345)) (node (lf 131406606508239) (lf 1044956069761974292) (lf 131406606508239) (lf 131406606508239)) (lf 8523800679)) (node (node (lf 7600770206283894702214) (lf 13825720398) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 1044959919931719728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 8560081975002093977638) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 499739) (lf 14362001462) (lf 499739) (lf 499739)) (node (lf 140200551866527) (lf 6936642381429482881036) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 7674737350748855124028) (lf 1859779) (lf 1859779)) (lf 3178833)) (node (node (lf 7046766629) (lf 139652339056726) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1153012773601722382) (lf 7047028805) (lf 7047028805)) (lf 2056395) (lf 102265185689658))) (node (node (node (lf 1646727) (lf 138547391594586) (lf 1646727) (lf 1646727)) (node (lf 7583703085) (lf 124809334931478) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 6936723453919357091866) (lf 1712209) (lf 1712209)) (lf 1040507)) (node (node (lf 10403111059) (lf 1144040759793533030) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 1022431477239513148) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962176150) (lf 8191201142220318539824) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375389)) (node (node (lf 122608365592719) (lf 117660227125306) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161584323) (lf 8191048000041778364428) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 990906279982137406) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)) (node (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 6125012668180596998164) (lf 6107537483) (lf 6107537483)) (lf 15906676941) (lf 963864887183458348)))) (node (node (node (node (lf 155659) (lf 1144013270325116980) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 140754333827084) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 7674638249566820237332) (lf 121510062301381) (lf 121510062301381)) (lf 62129856716849)) (node (node (lf 10403045515) (lf 125351842578439) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 1022413883442593828) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1153043560733065242) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 139649520484396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107771) (lf 1022435875957178438) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844702937114) (lf 990895284463042616) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424567)) (node (node (lf 88255274414894044227608580) (lf 139651667968076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 8560136003903971360780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257893) (lf 1153049061915164752) (lf 15638257893) (lf 15638257893)) (lf 3391859))) (node (node (node (lf 1597579) (lf 12483338298) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 140752723230734) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1153024868632461332) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 1171471) (lf 1144013272002838580) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 1022435873809694758) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 7010609514903689986084) (lf 121510330671253) (lf 121510330671253)) (lf 17249059068)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 127558584336488) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699579551) (lf 140752253812792) (lf 140202699579551) (lf 140202699579551)) (lf 3227973)) (node (node (lf 88859811120682653817520134) (lf 14227996756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 1153043559793541132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 109412288176133264657432618) (lf 3408255))) (node (node (node (lf 188423) (lf 1135023663256404052) (lf 188423) (lf 188423)) (node (lf 12819161231) (lf 1044959918052671508) (lf 12819161231) (lf 12819161231)) (node (lf 113813078204559) (lf 6936669408524805292054) (lf 113813078204559) (lf 113813078204559)) (lf 7986798647)) (node (node (lf 11879456909) (lf 963886879093735508) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 1022421581366280248) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1153022670817132582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244303)) (node (node (lf 499733) (lf 15301640246) (lf 499733) (lf 499733)) (node (lf 516157) (lf 990873291277369356) (lf 516157) (lf 516157)) (node (lf 64328477483045) (lf 8560226102284798001212) (lf 64328477483045) (lf 64328477483045)) (lf 3375445)) (node (node (lf 11342766245) (lf 16912449626) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 7969840194643703595022) (lf 13490512069) (lf 13490512069)) (lf 1941613) (lf 1294469))) (node (node (node (lf 1646725) (lf 15436128358) (lf 1646725) (lf 1646725)) (node (lf 11879686289) (lf 1022408385213284378) (lf 11879686289) (lf 11879686289)) (node (lf 1513271052884099144) (lf 990888685379911706) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2089211)) (node (node (lf 14161240211) (lf 9297969755648862617644) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 124809335242812) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 990896383437815856) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 999903581552459918) (lf 126456320278586) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8338874188302428700867) (lf 6936723446222775697420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1153043563148984382) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 11611234443) (lf 1022395190134030348) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 7674539170375017906196) (lf 13893214411) (lf 13893214411)) (lf 15906480301) (lf 1035922481221517356)))) (node (node (node (node (lf 548883) (lf 116557158711350) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1022407284896333838) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 7010591491709087449108) (lf 121510062301325) (lf 121510062301325)) (lf 13577312605488510992432)) (node (node (lf 7453250302387237781643) (lf 1144040758115811430) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1022425978070679588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1153012775078117412) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 102266661453876) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 140752723689542) (lf 499757) (lf 499757)) (node (lf 138553297895628) (lf 7674701319752812838968) (lf 138553297895628) (lf 138553297895628)) (lf 3359035)) (node (node (lf 125906229436579) (lf 13825163342) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8560145011103226118156) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1153049062854688862) (lf 15638241449) (lf 15638241449)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1135009369605242938) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1022408384810631188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104501263) (lf 1153029266679037972) (lf 52232104501263) (lf 52232104501263)) (lf 1728691)) (node (node (lf 113809185431691) (lf 126454441230390) (lf 113809185431691) (lf 113809185431691)) (node (lf 846776247694688404) (lf 1022418282294476848) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 8560136017098110894116) (lf 990909030104334484) (lf 990909030104334484)) (lf 3547567)) (node (node (lf 837756402512576650) (lf 9372080995515052818484) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150149804) (lf 1044959923018727518) (lf 138551150149804) (lf 138551150149804)) (node (lf 139652943757470) (lf 7674701321951836094524) (lf 139652943757470) (lf 139652943757470)) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 9371981933915436531796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 990873291411587086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941707) (lf 3539327))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (node (lf 855780697633505422) (lf 1022408384944848918) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405532684431) (lf 1153018271696814102) (lf 131405532684431) (lf 131405532684431)) (lf 17248755897)) (node (node (lf 1204243) (lf 1294426) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 124809335210040) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881991) (lf 6936804530807277813808) (lf 122610110881991) (lf 122610110881991)) (lf 3277077)) (node (node (lf 105014032031895) (lf 17046683702) (lf 105014032031895) (lf 105014032031895)) (node (lf 499769) (lf 6936651388628737638412) (lf 499769) (lf 499769)) (node (lf 107598678076771388835266596) (lf 1153040264479834172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841)) (node (node (lf 11879653541) (lf 15301738596) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1153035863346249742) (lf 14027399365) (lf 14027399365)) (lf 7584194605) (lf 139648581017726))) (node (node (node (lf 1384601) (lf 1089648) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 1130506870898262042) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 990893083426488346) (lf 941365585509941392) (lf 941365585509941392)) (lf 14020088513050675347516)) (node (node (lf 10182981059645083369476) (lf 837764096207568940) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150619963546) (lf 140754334220348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1549287205854937160) (lf 1153029268558086192) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3260711)) (node (node (lf 11208532131) (lf 9298185936127558189114) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1153018271025725452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 1153035866970128452) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408231)) (node (node (lf 12550758563) (lf 1022408384273760268) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1153006176934510612) (lf 13893197963) (lf 13893197963)) (lf 8523751535) (lf 1144008872412823596)))) (node (node (node (node (lf 1204357) (lf 1105974) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1022420479036063758) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8560117993903508357140) (lf 130305886822541) (lf 130305886822541)) (lf 958515)) (node (node (lf 95117487743115) (lf 837764099294576684) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 1044959919126413348) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237843) (lf 990888686051000356) (lf 121510599237843) (lf 121510599237843)) (lf 141304358756543)) (node (node (lf 963857191877664902) (lf 116560312827956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810925) (lf 1044959922079203408) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297895628) (lf 8560145035292481929272) (lf 138553297895628) (lf 138553297895628)) (lf 3506491)) (node (node (lf 6641602578041397330052) (lf 139651802185806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1153030365653811212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 893003) (lf 3391869))) (node (node (node (lf 303109) (lf 112159112429644) (lf 303109) (lf 303109)) (node (lf 12819243175) (lf 1022420479438716948) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 1153035863748902932) (lf 114912858300559) (lf 114912858300559)) (lf 8389566517)) (node (node (lf 10671480971) (lf 1144016570537721914) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930775) (lf 1022425978875985968) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 990906278237306916) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 102264984453258) (lf 13690830902) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341879) (lf 990869992742436876) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 7674728343549600366652) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 3825541159) (lf 125358687682646) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1153003977508569102) (lf 5973286983) (lf 5973286983)) (lf 1958091) (lf 94568604295212))) (node (node (node (lf 1188989886728814596) (lf 1106010) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 1071961176731336846) (lf 1022424877619511318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781587041621250719886) (lf 1153024868766679062) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17181638840)) (node (node (lf 10134659219) (lf 1294448) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 140754334187576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 8560118009296671146032) (lf 122609976631447) (lf 122609976631447)) (lf 3227927)) (node (node (lf 122608365592731) (lf 112162668904506) (lf 122608365592731) (lf 122608365592731)) (node (lf 1597507) (lf 6936669403027247153164) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 1153043563014766652) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342681)) (node (node (lf 15637815465) (lf 138553901154406) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1153049057485979662) (lf 15638077641) (lf 15638077641)) (lf 8389501005) (lf 837764097616855084))) (node (node (node (lf 1138699) (lf 16912523388) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 1022435873004388378) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 7969840201240773361690) (lf 1728595) (lf 1728595)) (lf 141304224653533)) (node (node (lf 810731505810817156) (lf 113261241024556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 1022425980218163268) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764505) (lf 1153040263674527792) (lf 119311441764505) (lf 119311441764505)) (lf 3457325)) (node (node (lf 12013887651) (lf 113263388508236) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 990893082486964236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 1153035867104346182) (lf 57731273498697) (lf 57731273498697)) (lf 3342697)) (node (node (lf 33538393350181) (lf 1022424876948422668) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 8560027921910960783380) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119) (lf 927840488210939956))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285319) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651620) (lf 1022439170599796748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 6789194534027151147028) (lf 121509793849541) (lf 121509793849541)) (lf 2089199)) (node (node (lf 10403029131) (lf 17046757502) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 140752723329050) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 999920073890840602) (lf 14295916739) (lf 14295916739)) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 1044959921273897028) (lf 4094124085) (lf 4094124085)) (node (lf 977398781112287384) (lf 7010609525898806263864) (lf 977398781112287384) (lf 977398781112287384)) (lf 3473717)) (node (node (lf 88253503491431971867082756) (lf 126457528238156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 7969840193544191967244) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227497) (lf 1044956073788506192) (lf 62129454227497) (lf 62129454227497)) (lf 3457393))) (node (node (node (lf 1335431) (lf 918836587491065914) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 124809334865934) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 990895282047123476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987)) (node (node (lf 918813498284261508) (lf 12080889908) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 1022424878693253158) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 7674674287159932289060) (lf 121510599237829) (lf 121510599237829)) (lf 9445881521099197104318)) (node (node (lf 14563877013) (lf 126455917625396) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 1044959922616074328) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 990910677626060856) (lf 69825364418639) (lf 69825364418639)) (lf 3522881)) (node (node (lf 1368103) (lf 1144030862041104468) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 999920072951316492) (lf 118211393151171) (lf 118211393151171)) (lf 811083) (lf 3539325))) (node (node (node (lf 1613957) (lf 14228168788) (lf 1613957) (lf 1613957)) (node (lf 16040468623) (lf 120956211978260) (lf 16040468623) (lf 16040468623)) (node (lf 122609573945487) (lf 140752253517844) (lf 122609573945487) (lf 122609573945487)) (lf 8523800663)) (node (node (lf 9731956877) (lf 1026933975342153806) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 140752723509296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1153018272770555942) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 1812111373) (lf 1035945568885194806) (lf 1812111373) (lf 1812111373)) (node (lf 17114325151) (lf 7010429357724455305228) (lf 17114325151) (lf 17114325151)) (node (lf 1859747) (lf 1153030368875036732) (lf 1859747) (lf 1859747)) (lf 3244369)) (node (node (lf 3825606697) (lf 15301640282) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1153018271159943182) (lf 5973352521) (lf 5973352521)) (lf 2056363) (lf 113260301967438))) (node (node (node (lf 1187973) (lf 15301910628) (lf 1187973) (lf 1187973)) (node (lf 7583703081) (lf 1022439171270885398) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 1153012774407028762) (lf 62127843434573) (lf 62127843434573)) (lf 1007707)) (node (node (lf 12013723795) (lf 1144052854421438588) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 1130517868296405052) (lf 105016045559987) (lf 105016045559987)) (node (lf 972895731106496662) (lf 8560136023695180660784) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490077)) (node (node (lf 855771350710796430) (lf 12482986042) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 1153006176397639692) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1153040264614051902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139)) (node (node (lf 1417387) (lf 9371981942711529554020) (lf 1417387) (lf 1417387)) (node (lf 6107553867) (lf 6493947549655459119124) (lf 6107553867) (lf 6107553867)) (lf 15906676909) (lf 94566926204972)))) (node (node (node (node (lf 286731) (lf 102263507337270) (lf 286731) (lf 286731)) (node (lf 103915728511147) (lf 1022398488803180558) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 990888684977258516) (lf 130306155323589) (lf 130306155323589)) (lf 62129722695761)) (node (node (lf 13624270987) (lf 1135032459349426276) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 1022418281489170468) (lf 31339638464533) (lf 31339638464533)) (node (lf 963886882651390098) (lf 1153049058291286042) (lf 963886882651390098) (lf 963886882651390098)) (lf 14093884496544902529118)) (node (node (lf 1252047979033059334) (lf 9371972904725949218860) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4094074925) (lf 124809335324742) (lf 4094074925) (lf 4094074925)) (node (lf 12765696388194831515674) (lf 8191201146618365050936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178809)) (node (node (lf 95119098552483) (lf 7896161339924160348238) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670170696942895236) (lf 1153024868095590412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 140752254074968) (lf 15638257865) (lf 15638257865)) (lf 3424627))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 140754333843470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 990896381558767636) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 148435076464646) (lf 113260301500470) (lf 148435076464646) (lf 148435076464646)) (node (lf 846777897163571364) (lf 124809335062566) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573217476) (lf 7674692301558441803812) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260675)) (node (node (lf 6107389979) (lf 9371972909123995729972) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198964) (lf 17181671523) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699514015) (lf 1153043562746331192) (lf 140202699514015) (lf 140202699514015)) (lf 3260741)) (node (node (lf 10847144912192706764806) (lf 138552693194836) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8486430125394151096454) (lf 1153049057351761932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958125) (lf 3441023))) (node (node (node (lf 319495) (lf 14362001413) (lf 319495) (lf 319495)) (node (lf 16040583335) (lf 140752723279892) (lf 16040583335) (lf 16040583335)) (node (lf 122609439694991) (lf 1153006177068728342) (lf 122609439694991) (lf 122609439694991)) (lf 7986667575)) (node (node (lf 14026940557) (lf 14228373588) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 1022424879901212728) (lf 3825655849) (lf 3825655849)) (node (lf 122610110882003) (lf 7674692302657953431590) (lf 122610110882003) (lf 122610110882003)) (lf 3260687)) (node (node (lf 499725) (lf 15435874358) (lf 499725) (lf 499725)) (node (lf 4228325425) (lf 8191020978444014092300) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 1153035866433257532) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 11879653543) (lf 17046683738) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1153024868229808142) (lf 14027399367) (lf 14027399367)) (lf 7584194661) (lf 1294471))) (node (node (node (lf 1253521) (lf 15435874311) (lf 1253521) (lf 1253521)) (node (lf 97318323159184) (lf 1022413882771505178) (lf 97318323159184) (lf 97318323159184)) (node (lf 1513271052884082760) (lf 1153018271965249562) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2056379)) (node (node (lf 7748434236364146507923) (lf 9371756731943835041836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1022439173821022268) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603593) (lf 8191210149419573297200) (lf 48934106603593) (lf 48934106603593)) (lf 3309861)) (node (node (lf 999903581552427150) (lf 12483166266) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1613893) (lf 990883186882166796) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8560181070686570725444) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 1400995) (lf 1022398488668962828) (lf 1400995) (lf 1400995)) (node (lf 13758980291) (lf 990876590349172756) (lf 13758980291) (lf 13758980291)) (lf 1135037413527748780) (lf 94566926385196)))) (node (node (node (node (lf 548899) (lf 117656670355510) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 1022408384407977998) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 7231952420594004721684) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488510795824)) (node (node (lf 1155085) (lf 1144040758250029158) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1022435873675477028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 6789194542823244169252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 115457101795695841518534718)) (node (node (lf 711652314142883974) (lf 9371783757939645825076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107757) (lf 1022435876628267088) (lf 8389107757) (lf 8389107757)) (node (lf 14832795852) (lf 7969849224932702535736) (lf 14832795852) (lf 14832795852)) (lf 3391803)) (node (node (lf 99517413531813) (lf 125358150811726) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 1153025967607234572) (lf 56630687899719) (lf 56630687899719)) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 1089541) (lf 1144016568994218042) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1022413882368851988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 990900779605344276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 137454121795762)) (node (node (lf 10671497359) (lf 10604118070) (lf 10671497359) (lf 10671497359)) (node (lf 846777897163456660) (lf 1022420481317765168) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990910679573102740) (lf 1153024869706203172) (lf 990910679573102740) (lf 990910679573102740)) (lf 3383707)) (node (node (lf 86871821664394) (lf 954865381221548086) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 140752723886174) (lf 1564735) (lf 1564735)) (node (lf 139652943691934) (lf 7969849227131725791292) (lf 139652943691934) (lf 139652943691934)) (lf 3211591)) (node (node (lf 1384489) (lf 1144030862041284692) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1153002877996924942) (lf 1646665) (lf 1646665)) (lf 1941675) (lf 113258757996549))) (node (node (node (lf 1368199) (lf 1026938371710943318) (lf 1368199) (lf 1368199)) (node (lf 1071961176731369638) (lf 1022413882503069718) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131406606491791) (lf 6936804516513626652694) (lf 131406606491791) (lf 131406606491791)) (lf 15638143161)) (node (node (lf 1543675923) (lf 10604118106) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 1022439173552586808) (lf 12416622745) (lf 12416622745)) (node (lf 122610110881943) (lf 7674674293757002055728) (lf 122610110881943) (lf 122610110881943)) (lf 3326229)) (node (node (lf 122606218076311) (lf 1144039658134208566) (lf 122606218076311) (lf 122606218076311)) (node (lf 499761) (lf 990874390789013516) (lf 499761) (lf 499761)) (node (lf 130307766132933) (lf 999920076172542012) (lf 130307766132933) (lf 130307766132933)) (lf 3211609)) (node (node (lf 12416524453) (lf 138553766936676) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1153040261392826382) (lf 14564270277) (lf 14564270277)) (lf 8389501029) (lf 139648581034110))) (node (node (node (lf 1646745) (lf 917511) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 1022424877887946778) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199888) (lf 1153022670011826202) (lf 114912791199888) (lf 114912791199888)) (lf 1711436586065756220)) (node (node (lf 117108257235091) (lf 9297996777246626889772) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224218816401005428890) (lf 1022424880303865918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 189121973370952) (lf 1153030368069730352) (lf 189121973370952) (lf 189121973370952)) (lf 3309863)) (node (node (lf 11476967587) (lf 9371972912422530613306) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 6936804511016068513804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 999920076709412932) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424615)) (node (node (lf 12550758539) (lf 1022413881831981068) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 6789140490831622602772) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584211023) (lf 98964972421172)))) (node (node (node (node (lf 1335429) (lf 125353251864630) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1022424877082640398) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 1153022669609173012) (lf 130306960629901) (lf 130306960629901)) (lf 974947)) (node (node (lf 112709673787531) (lf 11544018988) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 140752723410980) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 8560081973902582349860) (lf 119311307530437) (lf 119311307530437)) (lf 140203773386943)) (node (node (lf 10268893333) (lf 9371900851529957670964) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 140752723771472) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1153025970560024632) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 8412490009117514285188) (lf 1035941171509903438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 990906276626694156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 892971) (lf 3416479))) (node (node (node (lf 565253) (lf 963883579015348302) (lf 565253) (lf 565253)) (node (lf 11879637135) (lf 1022424877485293588) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945543) (lf 990910675210141716) (lf 122609573945543) (lf 122609573945543)) (lf 7852564565)) (node (node (lf 113810124955787) (lf 13691502668) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772698647) (lf 1022431476434206768) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317923927) (lf 1044956070835716132) (lf 65427317923927) (lf 65427317923927)) (lf 3260681)) (node (node (lf 837756402512576650) (lf 13825065014) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 5682263784414951669772) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 990899682778054716) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 7046766631) (lf 126458199326806) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1153006176531857422) (lf 7047028807) (lf 7047028807)) (lf 1958059) (lf 98966650806324))) (node (node (node (lf 1187975) (lf 125353251864666) (lf 1187975) (lf 1187975)) (node (lf 1071961176328683662) (lf 1022425977131155478) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 1153035863883120662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15571026104)) (node (node (lf 10403094675) (lf 16912728188) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1022421581634715708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 1153022671488221232) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 105014031999119) (lf 113262180548666) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 7010456379322219577356) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 1153049060572987452) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359067)) (node (node (lf 15637881001) (lf 139653412798566) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 6936651393026784149524) (lf 15638143177) (lf 15638143177)) (lf 8389500973) (lf 918828890909671468))) (node (node (node (lf 1006739467) (lf 16912539772) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 124809334964250) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 990895282449776666) (lf 5839167571) (lf 5839167571)) (lf 141304224653501)) (node (node (lf 954846693886673028) (lf 116559775957036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124077) (lf 1022431477776384068) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 999920075367235632) (lf 14564384969) (lf 14564384969)) (lf 3522861)) (node (node (lf 8338730055520019054755) (lf 116561923440716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1153022669072302092) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 140752253927494) (lf 57731273498665) (lf 57731273498665)) (lf 3457387)) (node (node (lf 26941055082509) (lf 1022425976460066828) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 1153011674492731412) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114718439) (lf 954862085975212084))))) (node (node (node (node (node (lf 548869) (lf 98964972896308) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 1044959917515800588) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 6936768486617095995412) (lf 112713566560397) (lf 112713566560397)) (lf 1958095)) (node (node (lf 11476770955) (lf 1035953267681312868) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 140754333941786) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1044956070164627482) (lf 14295916691) (lf 14295916691)) (lf 1153060609606779068)) (node (node (lf 1252030384766599174) (lf 11543642156) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094124077) (lf 140752723673156) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002698) (lf 7674692312553558081592) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3506485)) (node (node (lf 88255274378863047984037892) (lf 13691125836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 990895281510252556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 140752254009424) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023))) (node (node (node (lf 1204363) (lf 954865384510095418) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1022439170734014478) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 8191201126827155750932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395718072385586)) (node (node (lf 918828891447050372) (lf 1026919681690992692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 1022425978204897318) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237781) (lf 990893084097576996) (lf 121510599237781) (lf 121510599237781)) (lf 1148555359906676926)) (node (node (lf 14564139161) (lf 12080513076) (lf 14564139161) (lf 14564139161)) (node (lf 139100905971885) (lf 140752723837016) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699579599) (lf 999920075904106552) (lf 140202699579599) (lf 140202699579599)) (lf 3547567)) (node (node (lf 10846928731713944436742) (lf 125358553464916) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 127008023044291) (lf 1044956069225103372) (lf 127008023044291) (lf 127008023044291)) (lf 811051) (lf 3359103))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 12819194023) (lf 124809334915092) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967695) (lf 1153043560330412052) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631)) (node (node (lf 11879456911) (lf 1035941174596911182) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407757334) (lf 140754334122032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 6936804525309719674918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 4093861909) (lf 737334) (lf 4093861909) (lf 4093861909)) (node (lf 139650796044446) (lf 7231790286609372577804) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 990906279847919676) (lf 1876069) (lf 1876069)) (lf 3260753)) (node (node (lf 7046832169) (lf 15435874394) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 990893082621181966) (lf 7047094345) (lf 7047094345)) (lf 1663147) (lf 117658348478550))) (node (node (node (lf 1253509) (lf 15301640199) (lf 1253509) (lf 1253509)) (node (lf 1369155862660481064) (lf 1044959918186889238) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 62127843418185) (lf 6789194537325686030362) (lf 62127843418185) (lf 62127843418185)) (lf 1007675)) (node (node (lf 14161207443) (lf 6862999537914772619308) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 1022435875286089788) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917878962077846) (lf 1153024870511509552) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178789)) (node (node (lf 999886538786652302) (lf 102262098313274) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14161600707) (lf 6936714439023520940044) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1044956072580546622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539291)) (node (node (lf 11611234467) (lf 1144040757645934694) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 6936669407425293664276) (lf 6107521091) (lf 6107521091)) (lf 16980484301) (lf 11543814188)))) (node (node (node (node (lf 548875) (lf 112159112134710) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1022399588314824718) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1153018271562596372) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665)) (node (node (lf 11476885643) (lf 1144039658604183652) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1022420480512458788) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 6936723459416915230756) (lf 1744981) (lf 1744981)) (lf 14093884496544902529086)) (node (node (lf 118207768879251) (lf 9371981911925203976236) (lf 118207768879251) (lf 118207768879251)) (node (lf 499765) (lf 1022439174492110918) (lf 499765) (lf 499765)) (node (lf 104576584825607806998102042) (lf 8560136028093227171896) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277113)) (node (node (lf 99517413499043) (lf 116562057658446) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 7231979437793722482700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257833) (lf 140752388325470) (lf 15638257833) (lf 15638257833)) (lf 3539315))) (node (node (node (lf 1597587) (lf 1026922978548154426) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1022401787740766228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 1153025968144105492) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 1216014781350232070) (lf 1294390) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 846777897163571348) (lf 1044959919260631078) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 990910679573217428) (lf 7969840206738331500580) (lf 990910679573217428) (lf 990910679573217428)) (lf 3416479)) (node (node (lf 102815008776339) (lf 9371981916323250487348) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 17181728988) (lf 138551150198956) (lf 138551150198956)) (node (lf 139652943757518) (lf 1153049060304551992) (lf 139652943757518) (lf 139652943757518)) (lf 3293509)) (node (node (lf 11342766243) (lf 139652204838996) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 5682263785514463297550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941731) (lf 3473791))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (node (lf 16040386703) (lf 140754333892628) (lf 16040386703) (lf 16040386703)) (node (lf 131406606491847) (lf 6936714444521079078934) (lf 131406606491847) (lf 131406606491847)) (lf 17248887001)) (node (node (lf 14027202705) (lf 117658348109910) (lf 14027202705) (lf 14027202705)) (node (lf 3825639465) (lf 1022425979412856888) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1153024869840420902) (lf 119311441748167) (lf 119311441748167)) (lf 3326223)) (node (node (lf 1279055281267048460) (lf 917558) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 516153) (lf 8559955859918876213260) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280644) (lf 990910677894496316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 12416524455) (lf 139646433362010) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1153029266276384782) (lf 14564270279) (lf 14564270279)) (lf 8389533805) (lf 10604306544))) (node (node (node (lf 1384593) (lf 15436144742) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1022418280818081818) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 6936804518712649908250) (lf 114912858316945) (lf 114912858316945)) (lf 2072701)) (node (node (lf 1220629) (lf 11543167020) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1044959920737026108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205854937160) (lf 1153025970023153712) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3162407)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 6936768482219049484300) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1153030369411907652) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 1532075) (lf 1022401787203895308) (lf 1532075) (lf 1532075)) (node (lf 13758980235) (lf 8191048004439824875540) (lf 13758980235) (lf 13758980235)) (lf 1957999) (lf 1135001673023848492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926216246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 1022413881966198798) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 7674674278363839266836) (lf 130306960629957) (lf 130306960629957)) (lf 974965)) (node (node (lf 5167751181) (lf 138547391594608) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593222676) (lf 124809335046180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 6936768495413189017636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 112162266251316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1024061) (lf 124809335406672) (lf 1024061) (lf 1024061)) (node (lf 16913244372) (lf 990896383974686776) (lf 16913244372) (lf 16913244372)) (lf 3440955)) (node (node (lf 125905692598437) (lf 13825343566) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 1153029266142167052) (lf 56630687948871) (lf 56630687948871)) (lf 909421) (lf 3219847))) (node (node (node (lf 106501) (lf 13691297868) (lf 106501) (lf 106501)) (node (lf 12819243179) (lf 1022418280415428628) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644899552838074382) (lf 1153030366190682132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566565)) (node (node (lf 113810124972175) (lf 12483543098) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796951) (lf 1130506872374657072) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 990896382632509476) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 102265185853586) (lf 12482723894) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341815) (lf 140753059471464) (lf 4228341815) (lf 4228341815)) (node (lf 1144036915261587614) (lf 8560145037491505184828) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227975)) (node (node (lf 2751782949) (lf 9372081013107238862932) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 6124994650483552600078) (lf 4899528773) (lf 4899528773)) (lf 1958115) (lf 126452897726469))) (node (node (node (lf 1630343) (lf 117656670568534) (lf 1630343) (lf 1630343)) (node (lf 1071953479747289230) (lf 1022420479572934678) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 990893083158052886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17181769944)) (node (node (lf 1812111379) (lf 15302115428) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 1044959920468590648) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441649815) (lf 990893084902883376) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 105014032031887) (lf 1144040757645852726) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 1153003977374351372) (lf 466993) (lf 466993)) (node (lf 130307766132901) (lf 1044956072446328892) (lf 130307766132901) (lf 130307766132901)) (lf 3227993)) (node (node (lf 15637749925) (lf 139653278580836) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 140752253468686) (lf 15638012101) (lf 15638012101)) (lf 7315693645) (lf 810742499852582956))) (node (node (node (lf 1646761) (lf 1106032) (lf 1646761) (lf 1646761)) (node (lf 3691405347) (lf 1022425977399590938) (lf 3691405347) (lf 3691405347)) (node (lf 114912791167120) (lf 7010609509406131847194) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065690684)) (node (node (lf 117110136283283) (lf 9371783753541599313964) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 1022425979815510078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 189121973354568) (lf 990906279042613296) (lf 189121973354568) (lf 189121973354568)) (lf 3375405)) (node (node (lf 12013838499) (lf 1144016568390123578) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 7010591487311040937996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 140752253911108) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 1417261) (lf 1022418279878557708) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 837768495663366196)))) (node (node (node (node (lf 1597573) (lf 126452763508790) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 1022425976594284558) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 7010609506107596963860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974931)) (node (node (lf 112711552835723) (lf 1135001674701570092) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996995749) (lf 1022413883576811558) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530389) (lf 1153018272636338212) (lf 119311307530389) (lf 119311307530389)) (lf 1153061709118554334)) (node (node (lf 12416393367) (lf 117659824472116) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 140754334384208) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 990899682509619256) (lf 52232909938767) (lf 52232909938767)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 117661971955796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1153035863212032012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 909411) (lf 3441021))) (node (node (node (lf 1155205) (lf 13825531982) (lf 1155205) (lf 1155205)) (node (lf 16040468647) (lf 1022425976996937748) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 1153040261795479572) (lf 131405666967751) (lf 131405666967751)) (lf 7852564533)) (node (node (lf 13892706443) (lf 954876381304094798) (lf 13892706443) (lf 13892706443)) (node (lf 34638307680295) (lf 1022435874480783408) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 1153049058962374692) (lf 52232775720983) (lf 52232775720983)) (lf 3293449)) (node (node (lf 221205) (lf 14227767350) (lf 221205) (lf 221205)) (node (lf 12819325087) (lf 6493920523659648335884) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 8191237177614407335996) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 3288670245) (lf 14362214486) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 7305658328797149446158) (lf 5436416069) (lf 5436416069)) (lf 1859787) (lf 10604290102))) (node (node (node (lf 1253511) (lf 125353386082394) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 1022431474689376278) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 140752253534230) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140753059381432)) (node (node (lf 12013707411) (lf 17046945918) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1022424880169648188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 7674692308155511570480) (lf 122609976533143) (lf 122609976533143)) (lf 3293463)) (node (node (lf 122606218043535) (lf 116560715481146) (lf 122606218043535) (lf 122606218043535)) (node (lf 13356277955) (lf 7674539165976971395084) (lf 13356277955) (lf 13356277955)) (node (lf 1044961022799544484) (lf 990899682912272446) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391835)) (node (node (lf 8560118009301034123428) (lf 16912449648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 990874391325884436) (lf 1663051) (lf 1663051)) (lf 7315497005) (lf 954857684640038917))) (node (node (node (lf 1812062219) (lf 17046683653) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 138003474497562) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1153024869035114522) (lf 6107603027) (lf 6107603027)) (lf 141304224522429)) (node (node (lf 7822230218758660702340) (lf 9371900847131911159852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499771) (lf 1022435875822960708) (lf 499771) (lf 499771)) (node (lf 14564384921) (lf 140752253747248) (lf 14564384921) (lf 14564384921)) (lf 3309873)) (node (node (lf 1351717) (lf 117661435084876) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 7010609501709550452748) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1153043563685855302) (lf 62129454243913) (lf 62129454243913)) (lf 3285391)) (node (node (lf 33538393350157) (lf 1022431474018287628) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 6936723450620822208532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16040911055) (lf 98964972716084))))) (node (node (node (node (node (lf 90119) (lf 1135006071070359604) (lf 90119) (lf 90119)) (node (lf 90673421238059478307602444) (lf 140752723214348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 7010555462912068419604) (lf 121509793849485) (lf 121509793849485)) (lf 62129856913489)) (node (node (lf 13624254603) (lf 125353251962980) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 1022408385884373028) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 140752253567002) (lf 14430134467) (lf 14430134467)) (lf 1139548160517701820)) (node (node (lf 1252047976952643590) (lf 138550008840236) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 68723570860077) (lf 1022431477910601798) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696389844703002650) (lf 7969840217733447778360) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522869)) (node (node (lf 88255274414891845003001860) (lf 138552156323916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 8191201122429109239820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960214593576) (lf 1153043564356943952) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359091))) (node (node (node (lf 1335435) (lf 102263507599418) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 1044959917650018318) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 8560136008302017871892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419)) (node (node (lf 918828891648401540) (lf 1135006072748081204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 1022431475763118118) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 8560118002699601379364) (lf 119311307415701) (lf 119311307415701)) (lf 17249067261)) (node (node (lf 972878684850667668) (lf 138550545711156) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916332548268) (lf 124809469722718) (lf 103916332548268) (lf 103916332548268)) (node (lf 122609976598687) (lf 1044956072177893432) (lf 122609976598687) (lf 122609976598687)) (lf 3195205)) (node (node (lf 10847144904496058220550) (lf 126458065109076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 140752253452300) (lf 127008023109831) (lf 127008023109831)) (lf 614443) (lf 3383707))) (node (node (node (lf 122887) (lf 116557158940756) (lf 122887) (lf 122887)) (node (lf 12819193999) (lf 1022439171136667668) (lf 12819193999) (lf 12819193999)) (node (lf 122609439695047) (lf 1153049057888632852) (lf 122609439695047) (lf 122609439695047)) (lf 7986798679)) (node (node (lf 14026940559) (lf 1135020366399242318) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 1022420481854636088) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 8560118003799113007142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 172045) (lf 7516930102) (lf 172045) (lf 172045)) (node (lf 4228358201) (lf 7674512144379207122956) (lf 4228358201) (lf 4228358201)) (node (lf 64328477483077) (lf 8191291220809935880252) (lf 64328477483077) (lf 64328477483077)) (lf 3342673)) (node (node (lf 7046897705) (lf 917594) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 7674692289463813898254) (lf 7047159881) (lf 7047159881)) (lf 9224444023323630321834) (lf 10604306522))) (node (node (node (lf 1384581) (lf 15435874309) (lf 1384581) (lf 1384581)) (node (lf 11879686313) (lf 1022407285701640218) (lf 11879686313) (lf 11879686313)) (node (lf 1513254010252525640) (lf 6936768489915630878746) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 2072827)) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1130522266342981692) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917328870719638) (lf 7674701315354766327856) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 999903581552459926) (lf 125356808634426) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 1153011673955860492) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 140752253861950) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3318163)) (node (node (lf 12550774955) (lf 9372081023002843512934) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 7305604288900155785236) (lf 6107521035) (lf 6107521035)) (lf 16980484269) (lf 1026915281966759980)))) (node (node (node (node (lf 286739) (lf 113258623778870) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 1022401787338113038) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 6936804515414115024916) (lf 130306960662733) (lf 130306960662733)) (lf 13577312605488510992464)) (node (node (lf 13624369291) (lf 126452763590758) (lf 13624369291) (lf 13624369291)) (node (lf 93089501971846011145191444) (lf 1022424878559035428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 8560036937906308562980) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902398014)) (node (node (lf 118208171548823) (lf 12080037940) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 1044959921408114758) (lf 8389107765) (lf 8389107765)) (node (lf 139103053717709) (lf 1153024871048380472) (lf 139103053717709) (lf 139103053717709)) (lf 3309881)) (node (node (lf 125905692565667) (lf 117661569302606) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 990896381021896716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638241481) (lf 140753059414120) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 1597603) (lf 102263507779642) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1022407285298987028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 990899680093700116) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 148439304364038) (lf 125354929586230) (lf 148439304364038) (lf 148439304364038)) (node (lf 828761849185206420) (lf 140752723427366) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972894631594852500) (lf 990895283120865316) (lf 972894631594852500) (lf 972894631594852500)) (lf 3514795)) (node (node (lf 102815008776331) (lf 1144013269855240244) (lf 102815008776331) (lf 102815008776331)) (node (lf 1135011022429913260) (lf 17181925596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122609909481630) (lf 7231979464182001549372) (lf 122609909481630) (lf 122609909481630)) (lf 3342661)) (node (node (lf 15503515811) (lf 9371972926716181774420) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 7305577264003856629774) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056429) (lf 3506559))) (node (node (node (lf 1171591) (lf 14362001415) (lf 1171591) (lf 1171591)) (node (lf 16040583311) (lf 1022407285433204758) (lf 16040583311) (lf 16040583311)) (node (lf 122609439662223) (lf 7305658333195195957270) (lf 122609439662223) (lf 122609439662223)) (lf 17248886969)) (node (node (lf 936845489248256140) (lf 14362591318) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1405154423445291048) (lf 1022431476971077688) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 119311441748119) (lf 990906278371524646) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 87421577519247) (lf 16912449590) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 1153002877862707212) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280612) (lf 8191327249606954909756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 15637749927) (lf 126459138850916) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1153030365788028942) (lf 15638012103) (lf 15638012103)) (lf 7584194637) (lf 138549069406332))) (node (node (node (lf 1646737) (lf 917509) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 1022420479841370138) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199944) (lf 7674674281662374150170) (lf 114912791199944) (lf 114912791199944)) (lf 1711436586065756268)) (node (node (lf 5704687637) (lf 102266124582956) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150620029082) (lf 140752723607612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 189121973370964) (lf 7969876242132420296752) (lf 189121973370964) (lf 189121973370964)) (lf 3227943)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 990888684440387596) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999238) (lf 8560226106682844512324) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359079)) (node (node (lf 1400971) (lf 1022407284762116108) (lf 1400971) (lf 1400971)) (node (lf 13893198019) (lf 8559982885914686996500) (lf 13893198019) (lf 13893198019)) (lf 7584211047) (lf 1144008872278605868)))) (node (node (node (node (lf 1138821) (lf 1089590) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1022418280012775438) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 990893083023835156) (lf 121509793800333) (lf 121509793800333)) (lf 958547)) (node (node (lf 9887797121270128132100) (lf 1144052852877934716) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447603) (lf 1022439172210409508) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308434414017740820) (lf 7674638258362913259556) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304358887615)) (node (node (lf 963853893275631750) (lf 113261777895476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 1022439175163199568) (lf 4094074925) (lf 4094074925)) (node (lf 16913244364) (lf 8191210153817619808312) (lf 16913244364) (lf 16913244364)) (lf 3473723)) (node (node (lf 125906229502117) (lf 138552290541646) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 990900779068473356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 893027) (lf 3375485))) (node (node (node (lf 172037) (lf 1026932874152804428) (lf 172037) (lf 172037)) (node (lf 11879669903) (lf 846758100450377748) (lf 11879669903) (lf 11879669903)) (node (lf 122609573945547) (lf 990906277163565076) (lf 122609573945547) (lf 122609573945547)) (lf 8389566549)) (node (node (lf 13892722831) (lf 1135009371282964538) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930791) (lf 1022424879364341808) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721043) (lf 1153030367264423972) (lf 52232775721043) (lf 52232775721043)) (lf 3211529)) (node (node (lf 102265185853578) (lf 1135009369000722486) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341883) (lf 6936615359831718608908) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1153025970828460092) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 3288670247) (lf 14362034262) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 7305586271203111387150) (lf 5436416071) (lf 5436416071)) (lf 2056431) (lf 9060614149))) (node (node (node (lf 598057) (lf 1089626) (lf 598057) (lf 598057)) (node (lf 1071961176731369614) (lf 1130506870629826582) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 7231970436092025864214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17181769912)) (node (node (lf 1812127763) (lf 15436333158) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 140752723574840) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 8191183127821809025072) (lf 122609976631495) (lf 122609976631495)) (lf 3211543)) (node (node (lf 122606218076303) (lf 139646433361974) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010416) (lf 6493947545257412608012) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108474179749) (lf 140752253845564) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 12416589993) (lf 15435956326) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1153043559927758862) (lf 14564335817) (lf 14564335817)) (lf 7315693613) (lf 94566925910060))) (node (node (node (lf 7379454317793767374980) (lf 16912449541) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1022431474957811738) (lf 12550840499) (lf 12550840499)) (node (lf 114912656949392) (lf 7674692296060883664922) (lf 114912656949392) (lf 114912656949392)) (lf 14020088513050675347516)) (node (node (lf 117110136316053) (lf 112161729380396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 140752723623998) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 1153035865627951152) (lf 14564384981) (lf 14564384981)) (lf 3391789)) (node (node (lf 12013854883) (lf 9372080998813587701818) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 7674674273965792755724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 1153049061109858372) (lf 62129454243941) (lf 62129454243941)) (lf 3309929)) (node (node (lf 24741897609229) (lf 1022420478901846028) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7674584206371291693076) (lf 44535388921869) (lf 44535388921869)) (lf 7449927759) (lf 918833288956182580)))) (node (node (node (node (lf 1138823) (lf 8926396470) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 1022431474152505358) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 7674692292762348781588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974899)) (node (node (lf 112711552868493) (lf 1144008873956327468) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995733) (lf 1022418281623388198) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330785989) (lf 6936804524210208047140) (lf 121510330785989) (lf 121510330785989)) (lf 1153061709118554302)) (node (node (lf 14563877015) (lf 12080332852) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 124809335472216) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 990900782021263416) (lf 69825364451415) (lf 69825364451415)) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 14227816532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 990910674673270796) (lf 118210990497987) (lf 118210990497987)) (lf 909387) (lf 3473789))) (node (node (node (lf 1220741) (lf 113258624057422) (lf 1220741) (lf 1220741)) (node (lf 12819243151) (lf 1022431474555158548) (lf 12819243151) (lf 12819243151)) (node (lf 114912858267791) (lf 999920073488187412) (lf 114912858267791) (lf 114912858267791)) (lf 7852433461)) (node (node (lf 13892837519) (lf 113260301598798) (lf 13892837519) (lf 13892837519)) (node (lf 34638307581975) (lf 124809335144496) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 6789194543922755797030) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 221197) (lf 1144030862041055286) (lf 221197) (lf 221197)) (node (lf 17114325179) (lf 6789068428839538032652) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1153029269363392572) (lf 1892579) (lf 1892579)) (lf 3457359)) (node (node (lf 3825541157) (lf 138552827412566) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 7969741115451901263886) (lf 5973286981) (lf 5973286981)) (lf 1859755) (lf 10604306486))) (node (node (node (lf 1384583) (lf 8926396506) (lf 1384583) (lf 1384583)) (node (lf 3288703017) (lf 1022435872735952918) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 1153049058022850582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1024123)) (node (node (lf 14161191059) (lf 1144039660281905252) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 1022425979681292348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962176198) (lf 990895283926171696) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326231)) (node (node (lf 122608365592727) (lf 9371900854828492554298) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624713411) (lf 990876589812301836) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 1153030369009254462) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440987)) (node (node (lf 1400875) (lf 17046683760) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 1153003977911222292) (lf 5302231115) (lf 5302231115)) (lf 16980484325) (lf 954857687928700972))) (node (node (node (lf 2885804043) (lf 17046741118) (lf 2885804043) (lf 2885804043)) (node (lf 12550824083) (lf 1022439171539320858) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 990906277566218266) (lf 6107619411) (lf 6107619411)) (lf 139104127525053)) (node (node (lf 954862087049461892) (lf 117659287601196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107771) (lf 124809335308356) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1153043562209460272) (lf 14564368585) (lf 14564368585)) (lf 3375413)) (node (node (lf 55528357437477) (lf 13690945612) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 7305757406889440149516) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 1153049061244076102) (lf 62129454243881) (lf 62129454243881)) (lf 3375473)) (node (node (lf 33538124849165) (lf 1022435872064864268) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 990883187419037716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1958119) (lf 12080685108))))))
set_option maxRecDepth 524288 in
private def p35128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bee24084ae971f2e3c0a38c2a9df30fc405d80909def04f40a38b5e9deb047c08e86589de713f42714ef18caa195c09282d4893f127c3194eef87d2116a776cc3f028e2e8a3d2c05f004606723b6c01f004204ca38dc71b0e4a1db233bc65f0ced1c4632f87a48d671acc3884c9f8c6a174c338c65f0ce1323619c83371015313664f8c4d0576323237cc7850df13bae19c87d69dd332cc614828b1a1d3b9e1f18d989dcb0e545864ee3807e01046d74ee18c963702339c65f0ce53b7e10585c69c3311fc28f85068f4b19c470c87a49a5f34bc69a473f8f0a1cfa697c54b1a5d3b7628f868a96b304f40a38b588cef19dc3884e5d8cbe39743384edb899a18ca76cc1a304a53b5e14086328edb1ec472d47038eda1e143814ed583c20bec73f4ed384de0b241604dbf9b7e1892768c1b515593b3e11b823f05e93b3627b84de9d971e143b64ec98bea158a35cc78f0d72016274dc4691d36016274fc0591d3e060a763c76b0f221e72762c11d00ed3b0e26884d502d53b063a886d58f261b5275fc7750ec11e263cd87890c491b3e3ca86ce9d7b034c0834ebb9d76266428e89c09d77147c290898e9d73272c75bc9910a4626da75ac11f02253ace4f08eb19392147c4df4eaf875a117a756c2c30f561c263c887089d570c3418888e89d5318f43c5c7910f161892753c4f51d4b1b243aac78f0ea91b163c986c4926f0cdc19c89368d831e543604ea387ae195242ec85d10b601da750c059030a3a7e37386b68d7713d402c86bb0ead3a6e74d86b89d3b1d5474dc78f0e853a66027825a9d2f1b24374c78f0dd13a5606380769b2f365c1ab4e93824a01da3b1c4f70a2904de321851f08fe141c3b187690e321ebc16e85a10d2504d609b802502693a466cc86370b3219ba747c36506ba12aa746c5db062619d2745c27f04fa393a72bc6690c06395a744c71b0e4a1d92743c6690bf61a7a3a7c7910e9d3a1606680769d071c9438d47758f0a1dd270fc6650676387a3d2c7a50e221a36330868d0c3e0b62740cdb50f2d39fe33283351c3d38b62e88e2c8acf14ec2b34e7d8c8217d43454e7b872a158a73cc3d500ed39de35d80588e1f1d9c3874e2188fe131a359c6b30de91e663ae868a8ef717c434545a98ef616a2356c6ad0f311d7633187a50f521acc35687970eba38842cc86749cd707b42e34e41817e116a3adc6631cd61d6c7204e758c6212b2739c66b067e180c352475b8eb61a2c35986150f2e19ba738c7a70eb5390633185090a0e167c72046918cc21a426d5c66b1b5539be3cc879b0e4139b6322868e9cd7197c3d287a90d661ab43cb875d0a12141c2cc86170cdd39a628b8d8c9ccf120c24280309ccb19ac1a086a49cc7176472f41ad835a096a730c3f107de00c272fc6610cde39767118e5b8cc219042fa868c9cb314fc2fe83a70ae5395e19f869e9cab14f46cd8dcd039e156a357c6af0ec5394e29083e30bf2198430a86170d1611cc2824e518f361d72727c3ed07d600c2726c68b08e711cc3ae4e4b805a04ca724c08f06ce03a40184e478646179c1154e4584c21842721c5770ac91dce3b987aa9c8318743454e3f8a82150c0184e3d8c86148c3454e3b8f3e1cf63c2873c9c73184471bc7990f361e0271acd950efd38ce2f48dfa9c6317c4717c6610d1938b613086129c5714f42ef855a972730b40a38b929c5302fc0f6833d04ad389e0f682569c4b14f42f18dfa9c4738643d247738f221dca2b3c3950acd388633185050c2e19ca70fc27305b11a2e330868a9c3b14141fe875b0f4e1cea70dc75b1c331e9c3cb4e178bfe06c270ac5ff1b991c3602c870d0d771df435d4e1386ba0eaa708c041039205c40ce40a1807a086c0504e0f81be03743194e0d84ee0bb2705c63109bd382626586329c0f15ac1e78dec8adb14fc2b685c69c0b05c40cd4e038a7a15041c44e01839607241154dff8bc2164a6fec44706c60ea26fdc66b03ce171a6fcc5fd1bef0fa42e34ded80a637b26fac053039a01da6f9c0db01f137c630183449bdf036c09080f89bdb06c401783ac9bd7135c3194de9879610ec23a4de780aa0f3c03b4de58b1206726f1c21b04d5378601e8dd49bbf14fc6eec6690c65376e1108dce9bb30ac416a4dd785460b526eac0db054e03e26e9cdcf014637462f4822a82630b940984dcf807a0282373c7950dcd372e0298dca9b9b072402981710361372e0d8801b00ed001e0068007000201641cb86b50e631e4c39846778d661e5c33b4dc98cbe1c4438c86b30d5e1e5c3b185070a12185c2cc86769b8f079c118822b05e6020c06480a29b8b199c2ef86829b870f6403b4dc19b8219dc3cb86b30e221e1c16c85a50c4937062cb859b0c4a0b646dfc78b0f221c526dec0d901fd36ee03585029b73181422f4db789f6137a6dac7a70e2111ce35687a888df11bc03784729b670e8c0184d9f8a7218f42eb8d9e9b6303bc24a4daf84ee0ac26d6c167047e05922acc53d0ab136ae17885b30d0d36a636c878f0d911c8e33085f907c61a2c30e85048d631ac43914da78cea166c16c4da5832e368e29e83850abd0c6631c85db063219c26d0c7a90e271e6c3894d9f830215426cec6610eb61d7435986ad0f2e1ea433785950d151d0636287930e81366e13e81b09b33198c23e85049b2f1c7c6cac7a70f49364e035807104d5) (ReplayFast.packedGroup 6 0x4ac7dd4f8d87d217f47c64fd78bc215627eac5a30a093f4e2ec89849fa302040184137825604da7b0c6391ec13f3e2ed831d04053f362ec8f369f97046c0894fc9832e156a7e3c31b0c7219ca7e2c6bd0f2d3f0e35c86c89f833a242844fbf8b8a08ba7dec27305b53eee6e482da9f73047c08c47078e0e18927dbc6030d3d3ed603783889f67386c2844fb1862a19d27d7c06b08ed3eb613b82ac9f570b9409a4fa98446171a7d3c1971f4b178c2af4fa38bc20e2a7d0c3210d0d3e7e17d81e105b93e7630285c69f37079c1764f9984ee18ca7cbc5d30c6a19ba7cac1e71c0d3e4e0f881f383e6399a7c8c0851b9d3e3e0c6822a8f4f11f43d34f8d874e11527c5c5891e4d3e261b083869f0717ec34e4d9d8bb60c4c33847a78c6e1e9c6ce85050f523e0a7c3c7250e853e166ca85051f07167c3454f81804e0a027bfc5751efb0e442b74f7b8d5e141a7bcce230ce13dde2ff856e9eeb05d40cc4f7381de0c6c24b86711ee31d343d04f6f86ba0ea27b6c6711ed73a0416d4f698bf60f341ed856e9ecf12042554f659c1e0a6c07c4f639ca214127b0c31b0ce13ca631b8f289ebf0dcc38e80589ebb177c3404f5b879a0f3c32a43838bc20e0c2ac4f598f121ea27abc1ed04b53d562ef85589ea7195c1ed86589ea313fc32c4f4f9e9219527a6c0e11e9704740894f4983b6164a7a3cd931e8b075c16a4f438d6e1bcc0d24f4184ae09640f581b09e7f13143a7875e9e7b048407c4f3b83da0bb279cce0f01f13c267848cfe9cdb17547364f379c3619c279ac5db0ce11e9e72886ad0f4d3cce36a86aa9e6317943404f2f81120302796c4e90cb93cae301869c9e5317643374f278bc20e142ac4f259c3619ba791c73f0ec13c862f286829e27179428786809e2311fc767c3e10a093b26287838a9d7b07440d04eaf83b2164a748c3e30a093a363a5875e9cf70f842844e6d86e2153272ac6010d39115e2dc84569c3b0d741d64e1987c236626f2c04d1e41378e3318e1c9baf074c6f24dc78cd6371a6e0c65f1b81369e32f8da69bab09a47894dd3803e3aba09bc665026d1e9e32f8e908f3700f46e947958c8e39ea391c5210e45159629d85648f2719ac767479182922d623c7c0491d791e3629d8ec88f0f198470c47858cbe3a323c1c0531ca91df608e82d4835b07ac0d647798cc239b23bbc1211ba91dbe0e98dd68263020c09847698192378a16ec66505b9153629c854c8ac714ec2b14185807206120c3c039030d060e01c818286eb00ec1ba437380760dca1bbc03b06ed025e01a80968213012408441078092041a085c04902150416024810481e300dc07840ab808e02aa056c047015902be02380ae834f012c0d341a9809606a20d2c04b03490de601d8378831300e40c441ab809606aa1ccc04d07310e6e026839a872f01341cb439d809a0e72347c6610d1d1bde3cd86f68d7b1e9c35e47458f4e1dba00ac77d00291cae3be872a8de31df437846cb8efa1b2a39bc77d0e891cd63be87368e531e3c39446ef8f1e1bba36cc78f0db11c963c787348e0f1c9438346fb8e4a1bea3a6c7690e991b8e3b486e28b531e142d4476b8f0a1e0a380c7910e011d2e3c8874a8e5f1e443b5471d8e3a1cba3b3c71d0ef11d6638e87588e8f1c743a347398e3a1ce2393c7670eed1bf63b386fc8de71d9c37946eb8ece1baa376c7950e4d1afe3c986ec8c4b1e3431246bd8f0e189202cc6bf00b11ade35e80588d6b1adc02c46ab8d6a016200ac6ab0029390e2f7853b1c850b6633282d885c3199417042db8cca0b6a16fc66505bd19be32f866e8ceb197c33a46938cc21a4a284c6630a111436331850c8a0b198c28245078cc6141a285c6630a15153e29c854e8aa314e42a84eb5809e3c42723c0511d69385e0298e16814303240504e1380aa384a71ec1e71c8d38a63028e289c1b17e471e4e078cd638326fec0551bf938160e48e049bdf00fc6f74e03839e381a6f9c03f1be537860908de09b7b020c6ed41b180a606c21d6c05507590ec602a83b0875701541d543a980aa0ea21d7c055075d1a8633486a08d3f19a434f46a38cd21a8a34ec6690d391a9633486a4833701040cd4d9b80a6366a17ac66b05e91a163338684814b00f405240a3807a028a0bdc54302f50da62a0836881ff00fc07f40fb807e03ea07cc03f01f115ce29f857296cf00fc6de411580a2045208bc051022d046602881188183013c06040a7807a029a07ec03f01f9044e0288112820300fc080455b8a7a156a2aec53d0ab915c629f85708adf14fc2b74199808206620d0c04103410676020819c833f01040cf438980860e221c3c043070d0e36021838c8717010c1c5438f80860e3a176c66b05d90bbe33582ee85e319ac17842f38cd60bca18cc65f0631157e29e855e8d0f199c34346838cce1a0a340c6670d011e9602087a483fb010c70141f983fa07e45b34f21876e3a6a78fc3ad0a820d943194f1d8c6603ac78b4f1b8b7e07cc0f886331e33121c24480309e2f16fc2de80911c7d3c56687835519c915962fa85649e27078c06380cb04aa37341164f1181160302787c04f00a60952786c5d70302080a77ecefd1e1701542724f0986aa34aa781cf0306aa3c1e6358f05827e2dc2781cc1b027a31ca780c4f70cb13abe01483f11d5d3bfe27b84e49dfb139427083650755)) (q (ReplayFast.packedGroup 6 0x2ca4327864d227e45146f9810114da12ac1aa83d51d5e29aa8a2c62d095a26b40778a44a287036c8a0c0831c7d44fe29e853f227b01cc0388592a27319f4541867d064a24a413882f72272400c1a7834d15862b5c10d8def140f281c0a38a4aa27314f44ea89290c7a1c54380913905260b1c32c8a4b2277129481051398e321abc38b873d0a7a275431680ed028e03bc4d68f13139626242ea83e107fe142c1b5847f095e13dc4e0513791ba0c8c3538135150544d63b28e8305b542f61f185089e5b04ac8014ee58a463b925e9c3d91783033423a4bb98a3e2582514c04914522ee2515c5ab0b66095a514ca2b145201340258bcf17822f4c2b586550cae135485e4ded8bc615625e9c04b178201345e78a2b14522f4c0d8802b02ee44b46f6811697a701345e7807500e23cb45e984d5075a00b408b4f2d80962f040e681cf1e5944ce06c80f8a26344b414d8f00a25f0d741c5472b8e561d5a896c4db0c6537b603980711bd944ae0e681b0a253036408d8116a24f05c40cc51258192373a891c27d03e20bb2890c55f03aa156288fc5e9046144760918df2a23703240668420a2331914717511783a6068288ac30f193d444e0ac8532a22312bc20b84aca21f0c84341510d890218ca885c50d0d5e1ebc7064fcd9f9a3c42884cf790d15441e23f91048f2b14ec3ca51058cde386c74851038c0214ac73251019b3a38dc72250ff84de192c35e50fd84c22b0a2bec1c10af9046608e81188e8b1d143cb4edd8c863b7287dc50f0d0d43e604182f09bf314fc6fc50f79d061ec471750f5867238ba879c5770bde3912878c27b1c1e0ac2877ce2f0b420b62101c261040539162e88e448e0f413c1378706a1db3b2c3b050eb83aa0682874c4830caa439e1ea8388a1cb162432d50e3872a383429187ad0e7e10ca870ce1b0a0d437e16384e90cb143761308356a1b70cdc86cc1e105b1435e2ba825d0c2142be2ba8f2683e718c485781f305e536962f48da4a18b097486250c78aea38bc13090c70f5912ce15484b2a1ab09dc6d782ab024203ea869c5cd1f6143460cb85e30455433e1ec8474a19b365471750cb8bc210742128559019616442c78076a19308cc117818d03d200c2863c76b0c2143160be822aa1870bfc33a4fc98bc63f22860c0e31c8d42fe2378477018e117a086c02b004a043481950bd823a039608b80e381ca038c31950bb8102030c6e780a320b642e61f4860521211b3639c86cca16f124485ac0d301e142ce2d585b90841109e2b98592883f109c2d8841ea163106c20385c6a15f09f40f882f2849b093484850ad8ac2069a855c5e30ab537de1c583870bc237da854c6bf0349154e01a86aa8817154c2058388a14f15a422883aaa14b16cc2e28422a14700ac0138138a1430f6423b4dff879e15ac6ff8df70755117639c86de88af115c22e46fd8bf61a92132c6b70dfa09922bec04b007205bc2be81a70d7e1b94355858103091b1e03d86c70155427e0668476a13b032c23a509ba10211da84cc105001e069284bc1d90cad42561e783ae9ddf180477750938b5616e421150918bd23f8a6c8c60d1b2115f601c857d0aee3a82847c07500da11d2751c3d91d4542362bb8374a1171294844ce0f01f538e62e68e38a10f17347b050858b62171411550838bce1a1a840c4010826171a83fc1bf0072012473b507d893618ca83dc0e701060b9c09c50798aae0e2a83bc0e70c6541d60ba819ca0e70a8407c5071894e03ea837c5e10ab541b625a8502a0d7036c07d5069818e11c2363c6c7012d419e04180a2a0cb0234099506386ba38742c4838a8d8f1b0436350618bc6171c108855aa0bf01ec056505d894a03ea82dc08101860302346cd951b6a1a3282cc6650c3616a438b87ad0d19186e30d862120af38bc82acda105b136ce78c903309be04446d9505383a2067271cce390cdd40567309014a0a3074c0cd504f84de0a461648290a09b40e406b86c90db2041a73cc0431cf1412e73b80590db61ce40848011072d23a617d88e8a09302fc1a25047891618ca4d0c47f08f62682822c8ef062625b2821ce67095d410628f89c2a07f1654717503d8c3e0b6281dc0d7020940e603e80ac99df0f0c1de8ceea06f1b640824bf5806e00ec01c8bf48e4f0f0c58c46eb8dd61ada2c3c6b70e4e161a81aca5d097a2c5a4d1c47f08f6268a819cf1909c13dce31c8f72a063190472d87730f1940be31884e0a05b03ac0184e1d879238720c1c16f030540ae10b819aa05329241468a98a04f15641c18e1ca04b0c4c17f830f11c9408e335827705e616fc31950218246040280fc1e705e140767118674a03709fc179501984ba095280bc6cf0dad40562fe85c6a027020c0995011811204ca807c7010525403619082770d0616cc179500b8c7e0b24137900981de0a4a803c1c11ced401618e8f358c6e3cd27eec5d51fb9400e13882f905b523c617e831111e140060f682f49fff0d942454ffd87c20ffa7fdc0ef092d3fde73b8ff68dc339c43704ff9924a27440c089049fef1d5c2784f1b9e360bb27fac5e706461a0a7f9c0e102293fc6164826f05853fbe2f386829fdb01ac07d4feb8bfa0e9c2b74fe98b4e0b827f3c1e3045d3f960f182569fc7078c2e34fe183020a427efc47d0a0d3f761b885509fb70b9c3194fd98462105c2af4fbb8612) (q (ReplayFast.packedGroup 6 0x14fc327864d0e3644fc2578e3f236a37340ea8593079e0f648d08217235e022422c825b2226468c31684df0a7e3adc4e089db13320d441ca8adea35f16fc31782f31e2e46cc11f91af15920d4456d4eb79d6e46c28dac62f0556196c89f80f8a34b01448d251b38c5a14f429f865b1d5e1c6c1e78f171c7e02e405e81130a66138c75b8ad323630d4457551af92a20cd44b751a58b6a16f43168061009e015402d847708b2138c29691a4a32f465c5458ac7051a28d26f2caad15622b545678acd15a618346f251ad8462467c11751ab894a46628c9c0d302093b461eb909e9533464c58183bd16311bae3758ed1153146a614681829d4346245768a8d15ba2a8437591930a96012c0b78ea0a2bf179c2df8579100643ec07b80f5230a457a8d3ca6f027e27da8d2cee5110506268338411150605240c48a49078a28fa8d1cac7029627d2401c041007a08c20c4c62f0a7a07d410b906715060aac51784172312292451a8a3b037e0a1c2a588030311466e2df862f0a7a150c117822b1506466a8d0d1a1158e0d4c55851a186a20d54559519f8a7a150c829519d87a63b267648388a3370ab40ce51998236036407d5197a32e28e41438a2ea32f0a241458a8c931705245708add15ca2b7c575849113152a1e20880a28dd707040dd8a8683131bac0c45195807600e45475193878a0f0457d5191951a2b84550803903820f140258e9f82de3a7a8c7c53d02820bf45338a730a96259a8c6d18d02920504516518d947204f4537518b8952105c1c65189806e00ec51d5187897e41328bed17d13ee051c51c517d829245f28c2c01f00b6028a4cdc5b50b7a11544cd8a46a3070a9c89b51818096011c509517f9c0206c28bec14b13d52ab68be8ac1036e2ab28bec1c503762a72432c04b10ca2ab27adc3cd1eb545ee1a98a32a2f31b6c0834de5885600dc6f2499b8a7e292451f8a331462183451e842b0ac2266a8bbc13d14fd45d609e8a72a2e704f453b5171962a183455f498b885612e44c5516f820e3b04276516d81b603fa8b5c75709e945a66f9805d150544ce08d9132a26f14f42a19136a2cf01340248a5aa2cb0d5455b5163804a03e28b0c62d0a7e150427184e108760eaa8aec03d0c5a457427380510222457e03b80991c7d45762da85bd0a7e150402a83ab00ee456e05a845aa2b314fc2a181b0a2af0b7c8a5c5a70a15451e29e854303aa06720fec53d0a820e2c78981fca28714f42a084a3071544e629e853f1e92452a7adc53f0a8213441d64dd5895e144a592c40907a20e22541c03f22851c76090810086f3016438e837893670f44065840d08ed26c629e853f135e26cc2bb89b090d71ea438982da8e3714f429f806100be164a2bcc323064a2a0c38d867d0af221ac2c0862d0a7a14fc2bd865b227e3abc1ea84ab02022bde5008147148921ae2bc886a939f44fc32d4923866e44e2435c21b0b01219e545854b159516065688355157d15ee5008147027e291488e8a7a8af3193c3288b290af60cdc2bc457b8a7a14fc4b489670aee25aa2bcc86710ca14dc29f858110de25ac49289d704e218f42fa85790af621aa433c53d0a7e259c49089cf1cb61ea438990030256270a2c0c5f10a6e14fc2bb85810b0625a4433892304e218f4435ce770eae2c7c33084f309ea190c23d8f591c5d219629e853f10ca21ac2bb88728e372c9438d833715ed1c6e19285bf0a7a14fc2a185e71eb61c6c8a3819d045a3abc778471b9baa3d6c38d85e70d021a2419185b50b7a455c8ac80bf22a611628acc68906460d128abc53f0a820eb429383449bab3d6c38d85e70d021a2419285b50c5a16fc317853f0a820eac299852d02be056427184f72042144c0758dd5007a086c04e8f0f1c7d37562f386810a7e3d6c2a083ab0e361a24299815f0c5a14b427184f70a2614f41c585b50b7a10846ea8474a28f16fc2f3914704ce074c1164f5b864a01cc03a82d51ea51c6e19285b50b7a1c6c03a8f530efa45647ad8ea308aa455a8acc62d09f613828abceb71665455635f86aaa29b148c4604ee58b6a16f4316853f00a2013c02a886d09ce117c4288ee5107944de0e9819c8e37453419985e70d020c9429e853f1e921954092871b226e292a8a9c41122a3032c23b514f8922246238dcb25064a0bdc29f871b124604f472d87a91ca21c4c16d82dd0c46169c285891e8e372c9417b82710e3609c4076862d0a7a14fc2a080ef027a269c16d8f130e3227141c486af0f0e12bc27b89ba8e3704f438d82da9d6f1a2475d8eb6a29b14f429f86572297164c8a3d14b0cad44de2528100964b0c8c89b9147164a195c7a99031229707648a4cad706aa2b0a818c53d0a7e164a592c333164936de5868b21097e298a592c53d12ce14fc4b4862d12d615dc59a8b332062194c7a48391164a36dc25c8960a28f0c8c8a35137864644dc8a3caf722730ce449a51378a360c8c19288b50a7e25a42fa86411222199c199815f02c2056434987ab0e021c24199853d12ce18f4415882905ee16d431685bf0c5e24d413782c905820a4c0d180ed04aa086c78e4a83864616d4541896f0d4e1a7c1a188b495072a0c09591370d4e272a89bc5b513961a7c1a188d0950716d489b91390d4e1a7c34e8159150545160ed82d4a2730c94316853d0a7e179c49489db13aa44e434089df0aee) (ReplayFast.packedGroup 6 0x48fe06492088e831d04233523d8b76171422f523b80d611d291cc0cb0822419a91bc2470b8d47e609191f901f548d62d585bb0455293e0ec8a4ea467023c04685c6a463023c1f9522f8ad210f41d5522d84f200c23c8c35d0f2141a6221906886e71cac1b94f998cd63e62915c60306861a7a914c27904f63982913c3df07f548961308d9d244738dc30952219ec209bc7e2521f8a8214fc31684df243b0f2c1d5521b8d9202ba8f8d03901ae47c212cc6c50daa02b4004810484a309642dd8250a4332304294898ea42f177c34352159c0e484e2d98686a4231ea43898fbca40f481c20e4fa39f46108a907ce3f06ba18cc13e8030a41b1e7c7658550a417150429e838aa413020c6e752078bd2373c20f51cf83023252854c3bd06b610ac8e746dd859e1b74082470b85160b3c854870aa40b0ea48da83ac9b4717846d152038422171a009c013030948061ad91d8a3ff0f0473b51fda102028a8fdc03b077a39da8fcc0210032048c1eb8076a3ef0f3403b51ed80fa45fa119c23301ba47b28facc67027a30128f7ce770eae13ca55ac6c5015d2a1e0658a868da71b4c3ac91ee8467301409e8c6701d2039c55a4229845216cc1194ab595662ad4319507781d241da8f9c43f08e9410e0128021003200ac82151f19b5204128f7c4bf09e147b65598ab501be18ca8f5c0251b9d1cae39584eca3d315ac0d851e787aa0e2a8f2c3cf0759478e0cc8ded0339478620b80a2a3bf0d741e48386a3bb0f4c28151db8a4a453a8ecc3b7072d475e0ed80768e1f152c46a46dd8e1e1b728eac0e30229474e0708116a3a3020406180a2a39f130c1cb47d381b2045a3e8c7d30fa201da351c6010d454736041879aa397036c5ba51c984ee38228e3c019004201da8e2c1750501470e00b801f00ed470614c8632a37f0edc2158466a323054c8c851bd80d601b414b82d4a3770d7c1c44f5f809a0d6c7af51b9853206728dbc0fd053618ca8dac5fd0ae146c61528f3ca35f03a409c51a7854a37ba8d2c085010e171a8c8c4d31fe5463e2ab8388a30f10bc056507987aa41e2893c1c9224d45fe21680aca0e3036c8384ff3823e3fca8bdc0c31b9d457e21c84450b8d45761eb84768e670ed41ad839706e61bb4399514f8c021a92346c33703c21a3285bc5251ca9417632283390592365c7175029864a420a75bc3610719114622484510b8d3ad611b82430b8d3a860a98ff29d2f12fc083420783f6025a100c2010b36081a6eac11f09a604526e1c03900920f1c8034dbb88963ad25bac12320b92aa60378dba830f06d40b781869527076c0e9855a94cb120427b84ae800b1cd473b8005072d293e0668dc2947300ec1df8e768f230f4420484a9070d1b9603e80aa8da31e4459d8141168115e62bc8351069a2df22bccb7306922dd20c4c5e70af21a1c37280250312248436880f50a2528be8d3814b028227b2508cac9069a2b6a4c5c22b0462032405146d18bce15e4372802503122484341862f0da2194415649218b7e14f42a191ad014601b4064819d04551b4637285790da203848c646d183121b942f385790d0e18b4317853d0a8203ac368906700de3b246ea46d18af245f20c4c5e70af21a1c5278189082245f20c4c5e70af21a1c34186e50a1e293c8c681890c9e194449091370506074c070898b0da1219625f8a648da3150c29f81b10b7a108454c8217155a21948c48e770da228440a4917a942328e456e8ae5216e2952490c5bf0462105c29e892114222a4c517814901de2a342a589a4945f0c3451c49218c5e0ac429e8aa9149228bc51d854b12412aa60a48e96831300842df862f0a7e150c15691ad082e027c208871b0456465c8bf81890c9a2aa451c8e9795ba453c5724aa982920d4451a418983ea06247504a4f8bce15e4343850f0dca008434185bf100616f4317853d0a82036c5548e970ca2467489d81230556064c527841107ae08bc88d8076949f18bc89d82ab0b7a293a564c35106922b2274bc5bf0a7e150c0fa865b0e3a0b4414182a7046206c420b8411231d2aa62de862f0a7a14fc327913f02020aac0c9859307b20f54527c4210e37085c8d046e58bce15e434386e50a1e2aa438d80fb227e293a38dc5e70af21a1c34186e50a1e1c6c4c5c41722f91c6e8c68aa90b7e200c2da85bd0c5e14f474b822f0822027471f81390266018402f804f00a6015402e871b0f4a0bb40ac8459055a266c8ae865113153a5e554821722f92aa62df88030b6a08c404e8e3f00a6017474c80fb231a04e419e81328dcb179c2bc86870a7a1504372838d095216fc401918d228245f2549cadd151e0a3451d4a4f81fe03ec15381230cb5284e0448e3e942340a457646e58bce15e434186a70b7e200c34385b50b7a18b4317853f0a8607d42898eb7235e0bcc8d88651234a12bc71f8f3d00f20a0c16882a7036208c4375915f0102096c1a2918f08de0f2c214845f02be3a5c3728a6914a2284c8c38aa88dcb1b945338a4f1422461c54946e5830605bc37286c50d7e02ac8568a269d2f28745528a9101563a5c0c1518f8c5e16fc17991b3231e46428d9caed02822a028d8d1af0a26196c252918ca35f144c2df88030c5e46bc32884a5055a46b48a0d185228146b62df91aca35f18b42df91a5095e196c6f78a83054e08c275bc5bf100616d42de862d0a7a)))) (q (q (ReplayFast.packedGroup 6 0xbfc32f833504e63b826e0c2730c6e3702995c3c723dd4ca60f38330a5bf4b7c16f46218b4a188416c4dc188f63702944c1af25110bc617a82f104ee0cc266ac2c519a94c9e2a58374a64b181422d532383da0cf4178532184ee4a2a485c90b0aee2432740c51d1dcd1c367408d9c859f1c341674dc18c96370298fc12b25dd4c760f082611f3e4c6e09f9296a2ab014c02a8572a1bb171411646f1834a1bc436d4e6f8252141a162c34d19d10b0e6ce8e6f21b909d616182c504ea012c8aa81a6a63300dc01d8496a62f098466f50dd8626437297ac53b25e94c5670780fea61b4c348274ed7805a00bc76b52278e9a1c12303c463244d0fee1b8863b0a720f842e78ecb0e7a16a4736860707f54c4e17e81e125ba0d3c7cf5311866a3ef200ac0150db54c3e0f583f30b8d4c363818550a6173a2416e5309805e0df494753079ca21c4c982c50b2607169c16e5301810604e297fc38b083d4bf609592caa2af39c46da9156a5f7009407d47438e8646fa370d07702710536370814ca5f3337c95e8b8498e304f463852f7a3a2058a93dc2f924f54bd6323878aa5e717ec2b852f187a60e1a977c47d07c6142a976c45b25d716c42e28230a5d307ac0d7817aa5cf010401e822887ef0fdc30952e58abe156c1ea8386a5c70fa421152e1a0ee04ea44ec8b705f6227296fc6210b511b8e38286e302994b7604a85dd04094b6e611814717094b66090906aa5af079c13b831f05e53e5618f8f94a5ab0f8c28652d3867e07b417852d1880a10642e352cf81264a5a800c33f20014b36230876b0c254b0631d837125824b2e23e92c698df31bc09f8b76a59331c409f8b78969b05240a58b4ca58f0f8428552c5a34a028a59fc14902962cfa961c98b010608c2960d0ed0aa14afe163865aa57b032405352bb8b5616e420e52b987a60e2a909d21305e54ade188830d11d54ad62c485709c9700a472552b386be0e1a958c33d250d4abe5b6813f18cd4ab602c874708cd4aae605813d18d14aa609180fc874b01541d28030a39f0c2c8e752a781964822952ce0504a64a8e12d81d125214a860ec826aa1d717fc0d7817b21d615c294fd0770265348e6918c170922347294ec22f23a23f9294dc051009e05aa94cc0cd04d50d9e1b3848a9c8f382c72384e6a52f17441025295883e108c0218e4ea527198c23e8788a5230314135528f8abe44840cc4e418c0a3902946c33922314a2e0f6833d05e93d8e76e847f0a3e3d8c3d450d5810602926d7c27721aa036c6d790510559435613b90d5033601c40e980fb05593e3e0f28f8e822b047408a493392660cdc19a893e9267257c19c8932a51317fc12990d70ae14a1e0f68e06816b02d422b528581b20452941c6451b2a36d471785a11cfd4a062f484249f670f847d98f96a4ff079c115527d8be20c2c130905ca4f70b2419a8d02a4f30bfc33887971b6a0cdc3228e7f0b423de293bc3cf0751414e2f4911f20a608ba93ac027005604ca939c02703ca262a938c095062e2d9287cc0a5010a43e27bccf791c5d4366138830121b1426e065909a9bff073c6ff50158a7e40526d9c5271b653c6e3358f1aa4c717349314fd98bc23f62084c3b902110dce1df83729ebf0ed47af51b7824246da937c53f0c65466e2d6919a800b013400250e9893643a2830c53d20c13c7e02a8f1e9bc70f846f14dd78082375a87bc64521ed1cae1dc872aa44b1734912468d85f61a328e4c66b23912ee65dc8962924316b4490410d80ca04327e5c0d91f95438e2fc90e2a04f1784813461b8b3a186a933c27324cd44662f89118a0970ee482551a9836a46a28a0c03d228128461638a10a15b06ec856506387aa418a92fc0c924bd49361e7924ca4870754921440b87b2102a917c3cf245d48561909214a08703d482151b983a646e2838c12320e1463e1ea918ea3d3073c8f44183836a060a8d6c5ad2359429e1e790a68f2b17dc3ca502b83a240aa2b2c6410ac91e36320878c8eef00fc3bb476983ae1da28bdc08122f528a60238a28a25f0f24897514387a6450a87dc5e521f53dbe1e48f6e9c270f247094e0580823812936c605017e096a87bc33b21ee387a933c1e106760b62916c27b2459498e7bc911892f726a42e885cd11f626ac931895d1fea1a9c4bd5261828e303a712c1971f4e105c88f497b935a49844d485d111f6498c4ae85cf12f6267c2e589a50a4226341f486051c4949862ca89ad1352174447d926312ba079c2e689ab0646499c9308e2f0f5239444cf85990a1204a4178833d1195498693089aca4c7267c2cc85950b360bf4095926d135a0cdc93182dd0c3a1c64357850aa4db26a42e689ab133e04ac17e85990b3649bc16e87190d5e49b4353851b1e5549be19a893ca4db267c935c12b0a1149a61928682a4cf0ce449e52658a421422931c337025643dc16e52618c8a24f282bc5950b36415a749c1d71d25497e0e8821704d51cae1ad84bf0e560dda92ec121211141be1c3906f0715496e06580a6a4b30f2c21d83ae9e5f053c797504b897210ac1cb4109809a12fc825800500061b6c084525780921ae292ac5590335494e03a806f04d506160dd854b02de0612928c52709c9493e00680aca49b15ac1d5524b818e110c924c1571e5d491e2d8845aa48b181422c52438aae0672920c0fb020200948e381931b9d) (ReplayFast.packedGroup 6 0xd4c1a78d36a3ef01548fb4d4d9a76308c2488d4ca49f016435c87390d92493c1cc53cb8c864f2a9cdc66308fa18fc9cd4fe98c7e4fa2791c1a30eea159a21ac3e327c23c8c21a4693828e2df2170c51f08fe4f2c7f482e10f521684349543d88fe4b52992c3e9264950ee1e583aca873097412845678c8e159aa1bc47b0c861892a1ac3f10176117a981c3370a3e190c23f82fd025614349e593028cef1e5c33a42df8cee0b7a9b2c0cb21413f7631b93649d8f3ca47638fdca0ab18d493c47118e2250d430c9054a86b38bc30a8710a8670cec88c54318b9a19c2a17c3070bb6078438c87a1025619c430c82de8d1f1abc3d787651d060cdc34752778ae615c41b19276a85b07540cd542b84fa07c417a5429a34a02829e4c37f096117de6ca8e7108fe147c9e48edc8acf17dc2b3526587c6499280dc0ff22da406aa13c083006150960b3808902d5508e17e831512ed5086020803f055d456e236915aa83f0aac92e82b09ba3079c18f8dd0a83b188c283541b8c461432a0cc3cf075540f62e98f249cdb40f473654178b8a1072a0accf10a96327281ecec71e513e167388f849e6f17a420e4e1f86721de20fbc5a703ed1a3e348868f0b4240f2224c5c50892096a697cf371dcd32a66978ca89b7f19841398dbf1c3d3e1e9008f87237d181e2e583710c0e3ca23d3c6430f4d504e2f886909c7715dc3ca46079c76181aa08c64526cd07de0fb83fea1db38648768fdca81f1a9c85b540d8c021152a05c45528130f341d6540789ee14ba09dc0890275475e31a8d9c9bc70f648eb45dd8bba02546f14e558a5639523bdc6430ef536c631f8db0a80b171c0bc8280a80709bc31f8788a803145420e50f58c8a43d29ffc48109ee13829fec6a71e554fee22a8459017e14c274fc1b51d3d426636c86ef21314fe610d923ea7ef038c08953f587a6010c02780c51d254fce2678632a7e333e4606849119e14fbe19190829ffb0f842ee809507fa0ef47fe4d1b869e346a9f6c0a5014e435495e802500d603e495553eb819209aa3a6c1cb04b51c163a68704a7d30c3480453e784ee19ac0f692b105e64f969198132a7c7009403580f89f3b07b47ce53e188fe147474844b39b460e1425953dfa2de000c7fb470d8e1a3b529eec47f1dc14e0e3179382a64f0f0499353098bc24c22086c05d02193f7631d8fdca67b199c99e4e6d8c7639b28dcc17523714f6e6f38077009e115a910c6392441483e02a920e8b2f11f47ea86710b2e16643c5875f1b314f6634e8df10d41177e2ef9336a7af02fc6dc4f6b85fe3dac33953c785fa4f1a86bc35d07113fa63898e511fd143462f8860e87033f2486b90d081ef12ac256838101ed3fa67f4850ca7ab068c12853d38b7210929dbc667276d4d8e9df852126c54f461f8845a81ef03dc03b529d83c64a729e7c36b096149a62f39268a78b18149e250198c0a02fc0d19018a79b18147f253cb9d061ec438c86af08fe147c34993c98b3e14329e3c12b1f794f1605f8254a787181412a53c19cb6275a9dfc5f90a421a4a9b3c27306764d9a9dec1e304a94eee2ff8570a773082410c85c6a07f11f481f53b78c0a4cf29dac12b11a10c0e07783030525433629d89daa07f40fc2cb859d219a19ba931c5f124c54ece1d28572a75b16ac9d653b182ae40429d7c5cd0cdd4eb6849842507a211d27e2c5391f8a3e5a9d5c0ef187d4ea61d18368a74f17c42fc8994a74b01440278162a747403c3ce5267860a499a87bc1e121ed4e8623e847b136d4e6e07786bd27353dfe1ef860f1efe10ca7eac79d0f2e1e2c7388fd4a51307ac944539f823a045a8a5c12b22960b829cec2731289443e1908e070b66443a9cdc6ff052540fe32f87890f161ea43ce903e8e9b1d3424a53998f0e4e5e2398edca72b18149a15393a46604e29b4c6630d161eac9b487a8a5bf0c140f085d125bd4e463c5875f0a093a3624a8e8d0a094e3e05f86051c82171412b538d8f2a27629c5c69f0d4218042975389817e05aa9c3c5bb045d40fe81f866ea70b147c4674f259e4a3b9a9c1c53d1c0a0aaa9bfd37f12294e060ba8632a6ff24942318916a6fb1a3437a4ba1973e19f45d0537b808600fc6915379853a18ca9bbc041007e0ac2942c11b25094dd61888315120d39367268e18a6c34d84488830f12d94dce18a82fd12d94d5e6218d8b092235d2822d35720894dc617e8910a6df0c541868926a6db1484773536b9b424c429b4c78b1ca23f52312c6610c494d9e82b92788c43199438986208f4f147c3d3514da29a233a866d0cd0f2d4d9618a8672a6c711cc74850ef8e2a43ba312c61b0c4a1e2c74190ef8f5643ba30dc5a50c354d8617f82f9124d3aae755830f0626239a9afc8dd11a21484460535d9aa234fc2488c28a6b70f3c27253599a520d5467e535785fe0bec48353558cd2180c73552e1a4664b829a9cc43028e2e9a9a8c5290d414ca699482f4a69f3b844a246218c421e229a6c91f1d02245a90cc52b24314d2e1f48420a693058c34c81649e673ccc083534786864d16295914ea68748cc37046fba5ba1bec3b25341867e3cea99fc5fb0add4cf62f381891fc54cee1e9838ea663180c99853398bbe157a998c52926614cde02180410abd4cd62ba8feaa667180c998c3430d4916a629d85f707c616a2997c35518d94cb68d280a49dc3)) (q (ReplayFast.packedGroup 6 0xccc17a895303fa223454587f1113e1fbca3a488d8a7a223449888de953b254c0fe853d12e62a2c47a49e592a6224419981fd0b7e18bc29e854305da25cc47a89e5033e2a2c48949e58b6a16fc3179383055651a4129495591220cd44a9c95512a61aa23c9c90d0f260cb24aaca551539254e54e8189112e254c44881fd15aa0d1ca4f8b3492a714fc4aa853d13ca254a54ec1fd11222a741a68ab0953b0d3c448c89112a127962bb89569123224452a89e4951b16f42d6911b0842470c0504a5583fa294e29e853f28ca195a525c53f0a86072c0d849319262014c2da85bf067a3a64498489191221aa2386c6350e19285e8bd948691d723ac54e49e583fa22443549148936b07f428a8580926318bc525492fa8422022496c5bf0b6a3c3c316862f0a7e150c2a08dcd0552095412983450172056c0aa902c92570bd4195490d807e150c2a0808901b600c2485c2e5065523ae15d8a5291c704f49d148919122238c190818912de242429e853f1daa1c5c4ed876b13aa43cc4ef48e3912224b40fe8ad703fa19f45684897a8ee4a82449c53f0a86073c0d848919122224c56d890d112e242c0c481fd0c5e14f447588e3055523ae48988eb12563b5438b892f0ed643ca44bc89303fa2b1c44b892d859224a2486c1fd158e243416481fd112e0cf445448978c5e16fc1798ac7112e14fca1082ab055a51d46e689e4921b242c4868a5503fa2b1c44b853d068a05440ad8a6f2342285c03e8239154202ac36486e9125a24ac4988913233e18d4546870d030524b6317853d0a86508415582ad205651b2486c90b03fa2b1c2df862f0a7a16b429f854305762a840d88dcd039e38041558a8d15da23ac495893112261524386490b83fa0b24563489780a2014c48548939126225c0c492b6912f0c541868930912707f431782ab0a7a150c449805f0336062444b48938c5e16fc44982f3121a19b4a11490d8c5e16fc44982f303fa0aac17e89770312238ea3491a091270c5417e81fd0c5e508415680db1c7e022429f82ab1b9a16d42df825504b651a40c48977067a238a448c53f121a26d429f8891112607f4317853d0a862b1c56d82c9125a0aac1568dcd15420aec52a8fcb01b205440ad91a120563c5a4f2cfcb1215243629f8189121a07f43178311158e0b2449682ab13ca51a41308ab295170b240c08a8a958313dc8104a35958e05248d18a831469278e541805b2411242e52a82bb15411dbe2338e9d09e9175e039807505a907f6a4c81890ede14f429f81fd00de01d413589db13aa24244ef857704c22b020fed49912161dbc29e85411d9207f429e8b2913aa15dc4ef41fd9216482c29e8541071243ec17b818906d614fc4aa89e3121a175c0fe892d0c7a060498641fd9216482c29e8541071243ec76481fd0c5a0a9432884ac954f2a9c5835499921652648a1949d8d522cb2a4cc76f29271aa432a47278e4e0f1c1e28b128e4f1c9c5914b258a7a15045924aa796321584553547982b2096a557caaf166948362e98635241a3e5aa29c3c1078e2bf28d9c12128a52c4629f854322552af61d58af8955f2abc2b08b10949751d494549e78c5a12bc25582a50cfa0cc244bc315112d242e2a1853d1216074c0cd8189226e0a9c15186a915de052452549b5862a279a4d8c1d72531242ea4986a9292626c4a4c89df136a14f40c4890b062246ca4d8d49313be26d4328853d13621aa40c4890b0622098455e91b3951a51e456e4abda92a19f455e876915ed26d6a49876f160646cca4e86a90ede26d4a4fcaed0cfa2ca24dac311062a26d447e549d8ede524ca4c8aed293a0c440c48908a93b1aa4a495499a932526e33e86a8a93318b4a4bc65109555256152871ca3671dbc24686a91652194433e8b230922292496c91b295372cd4582854b1535524e3b7853d166a2c1454d94798a962752a3ac12d025e38fa4dac18913692af6a3c8abca1fb0564179476fa8ee076c4ef864f0ede242413590fc8edf076c89f82d5050614fc4ed89df0bde14f47a483b313aa220443e864f0a8606c42ba81f503122784557947506a63a7c577876f15355246064948fa386373aa46c147027e28b2a34c53d0a8651a23a2c7450f29522e0cd82a3045d29b6535835514d952265338a6b03f627b2a43cab1151607ec4fa4a1986d612ba50bca1706a2286254fca9f0ac22b32a42c22d0659520e2068388a90314fc2a084d5075951fe2539472a8fb0f6c2134dd582ba3752a3dc0bb08b551e65198491156d51de29e853f28bf01bca2f54198a7e1504a0c54758c6a38e2485c53d0a7e242aa39c3d3241551c63068ac2a8df1aa432b546d81b23c5aa35c53d0a860854a34c1d1033545c68b88b28a8cf2a542a58afea8cb19641ed8eae9427038450954638a7a14fc0e7865928c30f6c2c9545f80da164aa2ec289051632baa2dc3d708e93a561eb8e94a8b333f41a78d66a6534ca417752478b56491aa2bc5e30b12156a9d1d3a30ce1515627b8654a8a70a9416a4d7d828e04fc621906b190d2f465e884311af12f5e6c38d7d085a2f5aa28c60107d2117aa27c05b00c211daa26c5fb22a9512e1e683d708a95126720943b27ad511e4de851f138d511632283391da5510e2f1818f24e55106028805509cd398e42386371cc52106420883f0061398e41c8e63111d50fe19c8e5aa7d3) (q (ReplayFast.packedGroup 6 0x2c1444b811301aa16f42d6869915e622a457f85150a2e10841a4834d069e2b745658ab70436279a454c6a70225225e08988970d4e2c1244bc183147622e457f486781b238fa167d2fb1b9d044e06a8b050d5206244338b03022629640c48897156e22a41678aca915351a454781c1232a19440eb945304d6495c36488a8912f060c51d862d06a60d5456e8acb0cfa525ca4a4867912e193c43348b9894a145208dc4a52929044e0c18a3b0236036489988b90cb60a940898add02a6050453948b9830628ec8d58afe913f03646ea46ef8822496a06ac0d515fd15460658411014e062428b417f809e243206ac6ef0c5a2c0406a817f0aa2137c90f843f143651040c18a3b007e138406c8e3f00f210a425a848d15fa227c36480ac913f1d54277455195fa14f44258af9097226e444f89bf0a2e10442a888ff117205f490648b98a7a26e42e986350a7e26ec2df85ad04620bdc338879f1d9615342bb89bc8aa314f44dc85d30c6a060c51d831d1b3a2b743cf8ecb0aa215340c08575123a0a9432d489f8312143c92d877713f1212e29f854128751dde47f809512f905fe3778afd01aa2c040c18a3b0c5a14f42a191990a2a29643bb84e10312012444f84f3109626e447f87571cee06cc0bf819b151d1bbe06a8183147612948e58a73027e144c20889f881ab2c040c18a3b01aa29cc3778a5911ea1b7c09f81410eb227e456e88df15fa12945ba8515292a00940c4867d224a4522377c0d514e6060c51d803f00a2036471f88b901021bba45cc1831476036401f80511c7e01e457d8b011436461c36491ab0eaa237c57e40d595f62c040c18a3b007e036c8e58afd1172237c3a886c50daa03540288a131c7e286c03c918681ab060c51d80db0c5a2964270810710a2233c0d4890d01aa27e247ac0d7113e041a46fcafb1602060c51d83c309e6227c45c80d914b122e65808183147600fc2da85bd0a7e150425a889f0972296457c8051250a0ec4a3d8e3e8353150c2a0803d284d060e0c18acb069a0d545798ab7047206a2446c3d90b25060e8ba8183028e27e491c8afe8ddf04fc4fc46e980962c445514183806e2c44551804b03062adc0db834f15e62bec377888d0d721b242de85ad04ca0d4c0fa86e9160a2b744fc917b14361b9453990d505ca1074385c67d06591bbe3778b048dd314f42a181f503f6414454741838e16060c50d8b111546012c44680370a7a150c8158a8f036a1ba49fc8a7300fa1ae436480aa8dd3150c29e902b151e2c4455186e90dce2b748d481f5224a020c0a28a7283071c2c0c1814915b91c2e0a389f88dd32c4455186e90e1600dc02586d70d6a296429f8541076622343bb865316060eec57c83ad096a1e3a3bbc3b30c5e189c29f8afd077245843bb488d911a2bea454c53f0a8201bc06280cd0192286c57d89f920be10a42168abc911b0f0c54c865315f91bbe306864f16051ba65828aa30dde2adc0db804b006e193c58186e90d691bbe5828aa3009600dc32786ef111a2c0a385c1bb0e162c0a44fc4b50a7e150425e84c315fa502457c488d83761ad2385c64f16090b3e52581a9954606a438581b9009614f42a1888d2056467c4fc8283006a0b3a446c04b151e46540b78f4283531c2c0d4803f0372012c2de85bf0a7a150c15d82b714b22bcc02880d91f9638fc0ad81510122286c539902b0dca46547e1470b837214f429f83b30dde296415d8eaf0dde29641d98b0315320eec0668af908ea10a421f8a1b015e426436441a9858e0e4c0d482bb14b228ec547828b02de46240dc804b0dde1aac74f86bf03ea069c44b8b030ac22be438583cd0cb51c2e29f8541075a520425a91ef15f91bbe29e853f07661ba47578b028dd30ecca2983bb29022be21c9c62f28d60ab48cf41a9947606e4547816f0e15060e04080a081ab286c0498047001e20cc06a815102b2296458080d3147606a436486ef0306223455141a980f614fc2a09187015a2bec2148431243a2be20c1c0350dd206a40c18aca83531b6431786270a7e06e415d81a90d72042c1d984b507261dde78f8af881ab034453980d501ae28ec52c803f00a23c5a0c1d1a715ba1ddc6f78a8f050607fc0c1489183720aec0d2488d9622292c433d165159520ce2da88098b7e096c52582568fe32b245088ac68fdf518c32b41fd83fa23723c9c04f00a6096a0fec89112a61fc43c987ef03fa0cd44898977061e0b241958ac68fe3224419987930fde254c0fe85bf0c5e14f42d6853f05da24c444680690086010401e880906620b2411688671d5e2b523c9c7ef11220ccc2da85bf0a7e1e4c6e682530d5229523c9c1fd0c5e50843f7895311220ccc2da85bf0a86150415582af05ee1e4c7ca83350fe220cc44f8257017200c407a89b4913f14f44b987ef12ee18d42e9853f12d209744ba85770bde184471b94308f2707f431782af05561fbc44883330b6a16fc3c980531496095c48682f506591e4e0fe862f055e0aac3f78891066616d42df825304b6013c3c947f1866a22e23f7c18911220ccc0fe862f0a7a14fc4aa89e50fde5084190896912e623d445c87f1113e51ac496489f8b7e14fc44f8a4b112e49b456a8a9f1c26219a44fc5b50b7e285c12b47f1869a22423f7c95503fa18bc3f7892f122624c445447ef8a86062429e819f12aa2a742df862f1122) (ReplayFast.packedGroup 6 0xa2c61348978a4240f2432c4110a2d20ee0c485148f6f0bb409c47b5807a150c2a088968f6718b427183cb22c11dbe21f87468ecf191413982e08e8f14fc2a0921c8de31bcc856410587b225ca07bc35b072d03563788104808b03dc06a8045228616043288b2c8e4f06cc0e281c703821d1c55846e9876e39da2c2c3bb1ced0f1e567835115c103de06a8045228651fc57b80f727f2291406a80452286052457440f781aa01148a1947f0305011606a80f707aa14fc29e8eaf01aa03dc1ea853d0a7e3d2406a804501ee0f5429e85410712105c8f384a91d9216fc31785ad22fa40c40ea82af0dd103de07b865b0b0a0f1a235c53d0a862ab481586ea878f03dc1e381bb08d6255439347478b7e14f42d685431512522c89b47279462051c4f843c788d603dc32d8a49078e44dc151814915d916161e3853d0a8640ac27acb11155911ae07b865b23060f1e58886ea81ef196c06a80450a7a150407b83c70952462c09089ff20d604fc53c43c781ee290406a8045027a29e41e389b513fd0f1e07b8147148103de32d80d5008a2c9439387b50a7a15041e383f5071a03dc3db848d058e1ecc35d40f7808a035459287270cb61ed42a0853d078e0fd41c6848d095203dc1c4806f0f6e26d48e880a300f211ac01b813d0d7229d450786c922fd11ae51e8a2d14163a9c8f640f78f6e035459280f7147e00dc7fb43c7808a035459287270cb613d43da876f0f6e0b1c41d88650f66161402c8747027e0f1c51e8a7509524b621e3cb250ece12a48c1812124160f1c835806f00ea11ac2168a67141e1834535826b047607d42be8a688ecf10a451f8a2d08d610b4215860d1416291c51980c5249116163db82c70f6601643a387590ece1612432c0d5164a14f42a0918b082e28fc51e842d23a2282a41dc04501aa2c94393865b09ea1ed43b787b70a7a150401b80590e8e1d643b381470b0a105c1c6848d0d75161606a8b250a7e27f44fd846b085a18344f489f3018a075c135823b09e607d40c489f1072a15f42c2920d13b11dbe3db82c701aa2c9429e85410ede1234905838d00e6105c3d980590e8e119c4fe813f028e0f1a3d9c037007200d43d989ea8f6f2c4454e476f81aa2c943db876f01ef12d406a8b25008616f42df853d0a822c1c25c84bf162e297408e8ea114ee04f451f918b10ce03dc04847b789da1d5c5508005160d1ed606a8045164a14f429f85411c260f2470e912f08520e2425a848d09520fd420b8aa113fa051c51f44f581aa0114592853d0a7e150458c84f51c260f2470e912f08520e2425a848d07ea2a8227ac0450f6a13d450247b5961e013406a8045164a1c9c29e85412316105c524838d006e12347fb886512ee04f454044f581aa051c09f8a49150212a406d892c878f28fc8358a76808b18b406a84f507a2482c256848d008a00d409f814b163e29ec574817f234e288c56880470f6a2ca41e381c70d751ed631680d509ea0f4490584ad027e29ec0a58ae9234e25cc2c04045808a280227acb1f01aa14f42a085ad008a16f4211838907920ecc1c6848d142e13d427687570f6a280401a8b0b009a39dc0e381c115a2460c54a47b581aa14f42a085ad0b7a108c1c483d5165113d606a853d0a8216b402285bd08460e241e483d5076601d4039838d091a285c27a865b0a7e150c8c181b10dd51ece4f7918313e913d625a84f50a7a150c35d8035151e460c0ce82a913ea0d444fb44f58fa6459a07bc4b5097e12e452e8b1702ba4a12022c0d50c5a0114256920b00de14f48978a9f13ce2ca407b818394f604f452240f792ee48248b38a3b163e1c9c522803702922ba41108a95038247ba022c0f7153e03544f385b50b7a2a8c0bf906b12ee2a0c24680551152461422c83f5008a289c4328a591075011602a8727008a1d1c3ac84f516262884584842d08cd01162de85b500aa116402980450e4e14fc0c18aad00b21ecc3db87b5142a2a9a0c1c9770a7a150c8158182954703dc06a89e7153e2acc8c18abd020244cc246872715452af655982a5156f29ec0a08ae890cf01444334ab3953e196a07bc0d5153e010c316853d0a8201cc038805d00d6482c1c480f7095a03cc79e865a95472ca40c1cb1f152a060c5304aa18786119c74e84ec953f03541ea903103b607642c04a158c1a28542168ab8953b01340258aa4947728ec5854a8f807200d44f74865964621945874a8b81ae45ba539c2a9228d297e749865694b32c642168b0e94ab0ee435c4a3b963e12fc5304a1b88f6125a50bc62d0a7a15041c6838907a612b2509c6990a6528462e986351cb927e659a94711635279e29e854107a2520a4f2cb271616130c530491392262c5c2168b0c937736dc4dd84b9097a296a4ddcb090986297a4dac53d0a82020c20b8fb523c125de02880e1035125ce29e853f1d5d2556588865a92a719f428a492f8cfa145a496d20b00e603ea489c42f08622c1a486c10711eb1b7c3ac84f291bf0f0c27948a98c5a014402a84e2912f013c7e846e9845a0cc20c1cdc322d5044e208851881ab2bfc44b88a90a2e10444fc8035030628ec45c8515091a03540898b030cb61ba48c181c1151d044e0898b0501aa1a64579864f069a2b2a374cafd030628ec29f8b030cb60f1c37481211cee1d5c27884b524b22be425f87d314b122a64548b04912f))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec00b806500c6019c03485d31f2e1e7c3cb87750ed636543f481e30ff217c494687f3050a20746e5864113fa39f42bb83330f7a43442b1926d0856203a142c0170be2078c7cb879f0ed6174c148863b007a01040218285101a17a4116881504ba225c309880f08c24d2a142cf970f3a1d2c148863b0a72005c33083711d8e39b43038575101e3fac409864308f6286c142878a8ff30a4400b8805103e191419c826f207e217a3f4c7db0e0e3e5c3cb8d95002e1fe43f5472f8e0e1cbc00b87e90faa1fac84387971b2a1fe694687d68fd31f6c39785d30e0e0a4431d8017007a010402181e30ff61fa43fc830f0bd2107c338822d084a11843cf825d07d21dac3ff85f10c251ffe148863b002e217c44b883e8ff71f6c148803f00860dc461787fb01de20123fdc2910e5e3ca43cb8d95007e010c3ed8371185e3b1c00b806500ce4a3416a87f3051634723fcc0170fd220e484387971b2a4a3440647f78be218423f4c2910c76005c01e80430faa1fdc2f4842507d21ff4502903d0ff11cbe3ff87db0e5e225441082910c7614e400b8645067209bc71887e58f524a4c430472f852200fc021872f0fca179c340864d0c9e348c16488168fcb1cbc383829100ca019c16a87d705924dec3268d288e5f199c39785ff0a7e1c1c148848d00ca006400d806700d215bc16a865b0a0613343198281144e1f92397c7db0a8a019c034859310d21ffc18687e9002e190414887db0c7600fc3fd88951062172c2bb833704e21894877872f0a9a123c62047fb802e17d438387db007a01043fd85770fd6207c0f185e7154608b23fdc03f188203bc14847e98e0e1f6c032806705ae0b543fd8a2714921fa43eb47fb912a20843f4c5770592349a383c7ff06161f6c0c087e9052218ec29c80170cc2019401f80410086019c16a881f0c8a0b243838bf3091e32823f4c1f5002e1a24031804100ce09841358c9d192a526c64c47db8522005c02080430fd220042ef855d0fb6201c40285750faa18dc2f891008fd3005c01e804110221fa43f3888703c617c43fd888b1006179c17b822d04ba417440d47fb802e2a7484347e9852218fc00b80410086177c2ae85890fb61fec3f487ed1dd627f2408c0171022218c2ef889524fa208241ac0170082010c2ef855d112a15d43f048118082010c18c879f0eea1dac408866d8abe17843364811802e221c93e881a8cdb16cc2d5866d03ea0a44246801700c60104021806704d617ac2ae85890aea1f84731888f06663b642b247e18be239123edc04100863e92148c01700ca018c01f804300ce01a4148884314ca1f843ed85df10a6217442d8841106e11fc00b87df8fbe3b3a3f0c043007e299400b80411036204c6d188108fb7210c14887db0fc2221a412c25d1c511f8600b8043007e2994020855d1b46162442a8839111e17d4520885e8fb7010402187e10fb6222c7d287ec8fb7005c2e687db0fce4a343d486ad210e200450b90c310591f8600b87e1251a1ea435687848fc317442f886450082010c445855d0672431a3edc0170be2010c01f8a650082368c2af85e30fc21f6c52087e28ff7010402188870abe178c3f5429190e20a443fd8017008600fc53288131f2e20844208811901a20541f08f630be2207a3fdc043007e299400b884d1f2e21e44208835155a215c1f0847f0a0a1f7e35787af1c3d0a4600b8811153e204443887ab0f521c0438982910fbe1fec423882485230a448eb884885233b5452e818104de18f418582908ff7289c50b8849222a1fea423c017007a010476a87df03c6211c2f885cb20aa212440185e7064a0bdc11687fb1547097482e48719546005c5538645008600fc53287971b2a21c42f8868b155b213428f8856954f010c01f8a650f2e365400b8813103e17c476e881495471e5c6ca801710222a7e3228847067238c252ec7fb104a29747714a9d8f2e3654946881a951f19146df4a5d8ff60c844124a49905e289c3f54a4187c23d8a43fcb8d0a962e42420c063007a010c034850f0bca29223e4ca410849005e52e801710fd176629c8ea8802f180c3e4834324564d1c99986a710f2215c00e851b008600fc53285d9105207b418a8a9d002d00762e485d30b9a4cdc44340178032005c00d801d0ffe18e45478841220e215254ec1ed00c6019c13b8a17251609ac0ab8256951f17644148639210e1e5c738884d00c601a423a803d008611fc7e688350a0a141c1ee8129084217a417845d98082176441a8da3151e1abc3d08f97218617344434a8f909a2a2623f812b0a0d17662ec90c30f2e39c4788884c94ef173433a4a758c6212c2535c631095d297652e887e94d344d42834a5d90861f2442b8063007e00f4021806926620d0c915934726661a9c23a851b0a2a107c5c7884d10f220d41a486371f9929662f4822c9493109420f8a4187d211d251dc3211dc528ce5a0813f17c928c641685df106128b640d85df1041289e1918802942f0c7c771485b90a6147c42d4a158756139a502c7f90a421ff24fec5cd1cbd200e0f185e7100527ee029804f0b8a16e412d49f786b601647af8739091a41b41cb40138a96004c9934471818e11c24fac3c921ad27ce06389ee93e304b413f928a93df0f2c8f94471879610fc23849e99c2e3f924f3c6670cd60caa4dac49d0c6525561068f90925b) (ReplayFast.packedGroup 6 0x1dcc7064a9f9c1e4aa254ec47d2631219e33a8e1b27c1005e00b886694bf005c74a4931802e24c252ec01728e9295600b91f6949f005c9ed4a49802e4eca1d2c017074928ee00b92289463005c9164a2d802e3a4a513c017241d286e00b8a4e942f005c8644a05802e3e4a0f9c01703e527f600b90ca936b005c80a49af802e36ca49fc017206524b600b8f1a919b005c78c489d802e3c7244cc0171e2d225e00b8e48912b005c745488f802e3982445c0171c9d221e00b8e6690f3005c71f4871802e37d2434c0171bcd218e00b8dc68063005c0184077802e01da430c66b026907ee5c581fb19651e2631693cf008918f629c863d04de1e2242fc01707ae3a122cbc65f0b2d1ba602686e885270f0c14940138382004a42ec1232111216e0268a54886b147421a42e18c860b822cdc6311c8d07de2cd81f690af18dc79248558c6e34ba41ac63510691fae29387ea8fcb18a43f247d988c61f62429c66b1f39213602391fa90930f6481845d38ba64152423c5b924ed210e1f4915a8893181422443038c7e0c0a2eac5d5258121068748eb681ef0ed407b45df87e2177a41fc48727510c16182931c9073199496f48378cbe488241ac65f1f8920c631b903e905f16e49d6482d8cc63f52414c1eb21d5209e9058df6860709c418148238c7e4022101c5d104050fee33183fa858b0d54162482186724a0a40fc03b1ebd207619a93c6903715ac78f4817842e48fa40ac0d3098600348bc4313913a0bfc189889890270d34687481187d24912405c4811015203e24084f7095920362d585b108b1202e02a805109ee138a403d0bb08b12016091908a9007083c111880188a6112c2e347ff865a0cc417382ae8ffb005c6f146c784d607d43634735824626d4844400d8d961cd4056800d072d1fee0e6877c8ff30d6c1da83768feb0ef401d86b4826303840a881308fe7120476647ed817e181419e8f568fd7005c30283a70ae64f5ca1a81af1cc23c6408884e68fd3148c46647e7877a0f146b547e58246127484447e388fe147488247db8be61dac39f84631efd1f661ef85f308651f5e0448dd28fab1214099430186020b5c4d781810faa1bfc6da893321b11f564d7863d209e24fa3dec0170c563a2c735472f9852051c5c54711805200b409c470786aa346a358c5e903d20274116466d811204e230fc8dd115a0cec45a461d82a23d3230dc039200d181e13d82b08bbf07bc05e80908ac7118c4ad454d99fa4af45d344978e323a0c35787a30a16166433a448f802e01dc749909686df005c0668a4f14bd0c1e9e38e89258d0a4e25e84f31d821e3a148c01700a23b12142c5ab0b7608c213ac5c5084107fe23f850a80d333945b881ff193901960a3813d16ad018e34085e7064d010e31e8fe0807b00f4686828d183101060a18c6a807f0a341458b72807b0a1c4964033860e1c4200ec6370a4234ba00cc47d26c5005e1488017008600640198fa7142e00fc00e8821112a222c4188645251a14e431d82730fc9007600c8033142e0a4400b8637003a00f44179279103d00f60198019002e285c64681e3052200f43cb8e711b2a36d49468e311016187430f914b102900f631b803d008250c479482f705fe447c411403f806600641928802806700fc00c8291002e00cc31d8637145a018c0328a31147609dc44a9421058e019a032c01900c6005c516833921ee4a0c2f8877f106a221a031c2f705f63b8c5184033807e006400b806504ee3234188806500c600fc032826d003209dc03488170066177c14880170c8a43dc946882d0f5214e4949882680d3006400b806921ee207a031c019002e17c40348063103d01a613b882e80c7005c32285f104da0a440318624806700cc00b882110620bec87b85f11129019600b803f00325084163937705ee00cc40b806700ca2252033c33904c2365c946406580324ddc17b88171476005c19c88290c36005c322829103c243dc6df85f100c711f442f403380660c4c00b88150672498c42f40339b3a1e7c3ba876b00c60c4c00b803310360ce4931888680c70104021866c80670a446ce87971ce2005c9b687a70f3e1dac0198813101e207c87987e1266a2072019c291002e1e9c23e8d9d0f461ac43cb8e710f3a1c243a583130bb60064019864506723de481f8e5d0b3e09b42859421058e0d5c12f813d092e12541b78275009247ba01fc0190522005c3eb8339007e1fb431b80630fb23b8c17b92630fd5018e32282ff26cd00fe00c8a3b0fb21f5c3f182730522177c3f3863b002e0ce4322847d05fa189200cc291002e1f6c29c863b0e0e00643ea87d70c8a09bc3f192930f524a343f5401b9b2e1a4200cc0630e5e1c1c14887db0c76005c032803f007a019c16a801b00321eb43d587a91d961dac38087090e2601a441087f3144e200c405867d01de0cdc801813f169d01a63898017067201a44038a270fea4f1c3fe4069802e19142e582910c7614e43308041008609bc1649445280601a42478ca10afa1532034c5cb007e01040218bf318260a4c2a582f70fee0974973401b852200fc4028895103e0b24401867d01de306a00cc1e30522005c01f803d0032006c020928d10421fcc33381890bce289c401822d0502202c17b867d01de0cdc1388c2d1cb650dc1208239103a204c2b98633099a1962031c2910fb6)) (q (ReplayFast.packedGroup 6 0xfbc1d64c4f8092313a84bd20508ae0fca608c355069e3042601cc0306a23012845c36b008a088411382130ab646ec2e3506d8cd2417617186329c9301b43e4419f9c92067c82cc5430c65326e0df81c7193533761a8835519b9338e1aa835119c52dde60a814716ed0d8e1b183a886f300e42a583c106f1154e2a986c520bd4156334863326aa5012627c04d0096313a5dac04b008e2ed24c1c9831301329665281c11a4d32ee0df81c7197541468cf81d12702478a60cc053039601da5f9d051183207045f95051837e071c5fc504f994e0a246584a339466138a303d2550c0d2b0e5628ac30c650dde1de83769d2b013c74a4dfd9bfa4cfa386c89b11b622d446a870d1159412e9a286a897df1a7c2984be79be248da5f0cbe11b120eec6bc4be1878a0edc6bf4bad83a2075c1594b5985a2196a59dcb3b17d22eb45f78be717c200d42b08b58a093223c6dc4ce799a60d34673504383f63a4a81fc04f018601da81ec1d103ae0aba603cc03069a301a819c3d506ba27d42c483aa9eff09e413d8a31074a0da23e4c7c908ed36ee2d785c10845113e0278dbb089e3dfa818c477087610dc02d8f7ea05b02dc067501584ba0d4c78a50098bfe4552803c055079201da616d043185a038a09dc15702752ede0238bb6a00705ec4434ffb9ede0ea41b284b09fdb150c2d6862f24aa0aba7f4c66901c9161602685849fc3017c0cd4fd5a2a626cc1eb84ae9fa3196c28084f7022d3f361ae80309bc7378c4944fc58cd2199c3544fc38b5a16f42104cc9853e1cd2663c2a10c65330625480fa997f330465f81c5036e331a65fccc1197e06ec66c4cc18372071c0e18cc096fb33240db8cda96b72d6c09f814b1f8631d25adcb7d02822d6c7e1c0db27253ed695e8dcf0bc246925acc047085a0edc9274a3382a6137a368ca3302961b42519cb5914653ebe09f813d169d205621888149f3b0edc21588149f27179c1354f819b0a2e9c1fc8d749eff0da45184f71978610b46794ed597ae10bc2158bce976705ec46641fb976610b461a41f9837e070c64e406980d207e40fd4e9398362ecc5f88bdf1d263002020c04116e11ace0f082fb1daa1acc1014f5f86f600c27a7c6a724553d3632b858f0b2201da7a1c11702c520b623f882c9e7f0a6c6f74f2988fe3cfc9f04f259262214a78ec63f1ff53c6e4458e328f7b18bc3de4e1b9fbe386c79a403383c200ca52fc5ff26791ca606d90128e4b013c52f439986b61c94394908d07313c660e8821504d505e60bc86329e2f05cc0cc4eeb81ae0f0c4864ee38c6212aa76cc5b70b821162766c5bd0b6a1162763c089011a095a000c04904b202b400086aa9d8b10b4003917e9d8312fc825845d020d155e2ab91b90c661204582411581c2045230ac3151f0a1e5c30a4ebb8d1e4c0a75cd0e30c1a1dca615ccb51a2a0a2c6154eb78c0a4fea170c12b05c139763028e5c9073009c41c4ea982ee06c2753cf1f1a460eb2750c5ad0d0137de6fb890092871914320864312853a7e0b18167017e14b2733c2711ccd3a6676789c49d2b031403b4e93857647c271fd0771c7d3a2e9da88b49bab375446e4e8589ee12048998f3927fe138c29394189cdb0dac87380451dad269e72d89a69cd70fa42fe8458907300941404609812a17440f083e125fa04ac3b087650e7a1be474183fd25ba182441c49838aee260a733c26f1269398e137864526d1398602981cf00ed397e09e8c449cbb02fc7a047fb84a21fec0b1430384e211f4095915706051d2687f87489c9f3af49384e4982ea067a723d0770c6638fe7c081389c6f1a14706cf210a250e861d383a11e9d37de28f88fe9beb16c42d5804f00aa117a6f3ca6513ea1fca6f1c91f0a3e24726ead38511a12d0e23993be8d271a4c0a48b428a9f18ec2a74dc788c623e26cfcb87028e309269ecd3d184a12446a7470380861c0c6cf4dc392d6158e2b1895892bf31ac640860d1915252e49d833b1331246e4a5833b13b523f62f88a408603246c47e830112bd36fea258d969b6f4d6c32a4db38b6616ac3c94da982564e62160c6450581367627b85129b2f3aec75c4d6b89464cea697c631050204442714d23805a00bc1404d1da386471c09c4d1b80ea01c42814cb784ee0c849094ca1861a4172349c693183932662d38504992309e40cd4c8da6d64a3216cc27105f20b62617c633095630b61b5804498274844a194b9180d60b52177c27f025a0bba5a1c14b16850fde2f881e104c20cdc17d868d15ae41643bf83f6971b0ce432282ff04e6208482b879721852cd61888b84964b01cc7d74b2383aa076c1574b199f4e2752587c3371c5e36848014b0985460662583c2a522652c161ea836107152c0e0658211160346948fe459d8b3e16749c84aff8a7a18ca57ec34d1fd1185633a86730b2a18543cc4afb8d1e3f7a06ac0370d55002e0db90990d9202ac004800b01a92be609184a723b92bce06b84bd020d2bb621780ae95c3059c824816495bb162432b4adb8c460b6a181c7490dfe18fc077830321be125256bc1e10be209849be929695ab4c2c9774acf9b52417a565c8cd09cd2b261bf80f500612b1e0668bd3070611d255ec3eb06d12ace05280a7004a3fb2558ccbd196e15846484aad806a00e41308200953b18dc54e8f71275d2a9e0e982d495470ce49b147738f2a) (q (ReplayFast.packedGroup 6 0x4d246718cdd1326235e2bb88d6844b08a45c38b7e83171404045813b0ca219a42c08bf2811704ec27f86690f12022c0c5908f08ea11bc84e805b0bd208a47df822f084a05cc83e837b033a09ec50b418b8ca204ec27f85010f1241cc04591150d2e19a4112818b055a0acc53a821125a1062e04f85e9013a1a5c3c48669196208443d285c725a201dc1f584b1031612140184cb18d2e1e243349085212108963268651027613fc280878920e63fa4045911521861a5c3348225056632c2112c789044a08442e391a52376332a658cce709620e246588e4b11460a1c955860d19c532c633483411961339e67388a3050e38ce45d84631181358604187d49a83228c46d8287063618345fc4ce7868235249a4408b8f1241cc34b864d09fe1a9c3288669011608842b68a7516ef0abc604408ba0e61a5c3c4813b0d4e140427f866916ee083c11185c718124de40c9818d0906121424d808b08ea11bc02d888a981339cc1954b77a0e61a5c27f8ffb027619443268d0516ee0c7c157827b04f229d46048475217e016c3588f5e981334148128cc925560d546374b779a0a1e2434b86a70ca21934195890b1cca38cc2378cc911462ddc1aa8c0899934aac3068d408b070a346738379869e358209dc6510c9a19a41bc86990b06332409d87f116fd04ee1bc86990d2a140427f813b019208343c9900384ce01da09dc64d0b0633247f1813a915f22c42bb88ae82770de4297864d0d321a542c18cc925d6129c27f85010cd23ce439a8e0f1fd23e5413c8d4525e604ec2d9823721fe058a6a2c269183104ee34a86990f2614bc1d78c111a7204ec05c9348827704ec12d4d3983963aa2664c4a709fe2f042808669042a086c5f9841f1991227e8c8889f11312cee6f983c68b070de434a869909fe2f0435385010ca219a43c48583167607449dc925f04121e4c69c907d23760d7c83a83ed146134e653a84b1083e0ab424183f3004e067259dc6950d3219a488a86c38f120324106821f234a30643c985c71316101453a90030961160e3c484ff1782085410e820b0436171c3c9858320fa46ec1af889507da34e22c1ca750962107c157848324620f1e994832a86f3140432884ff0c9a07d459d8379093a129c6a2849d0fa6129c5e0866903a22dfc92f90511d2a45642a0853f008a2a6420f80f5176a0ea401d83c713262cdc8d185830aee21b435c887900f20d443614d45a0e61a5c5e086510c9a3514064820d043e456c31785bd0556458c8a1515b8d2e19a479c87351c1e46942e382790146222c1a187ca9a8b35147f1c5ad0b7e08c26a2d2eb1782107c3348f390e6a3e6411c92f3075e0da47f185b3189a35144c98b370aee21b4518823f012135165e08d4506a23482626c34302690de632885010f1241cc7f4869709fe3fec59d864d091a19a488a80c9042e083410f91a51832171c0518c4f080a29d4258817b110e0cfc415881905fa34ec62680a307ea44dc0e08378a2af1e242808fe8967714043268669042a087410d8b3b094e2fcc2de8425199311bc5948b1528ce264a5f9ccc91e712cee3c490730d2e087432882150cd2082c1a1823f0c9a0d8c1d7821b22aa08e419f826928b63bdc5f98e8b1675455683b82e5272541ce30186a49d8b14f42538b7f0abd3436106821f0b8d264e4c984631301338e6718d0d06a633625c3c5ad0b7e08ba5bfc1231c1e41cc39a4b518106036c09c4b37974a052c6aa46c38d921b0c8aa8b7f166e2d445c384c31d89455604b83f91a75450e90380a2978f307c09e8c76846732fc119860d178d44de6aa814918813efe2d88fbea26b01dc8e3876d1cca04e288fc5ab270d25c64438970a22b4b6c0a581491691441e1a0816aa20b321409e8c4086c73da41b150ff8cd24d0a1d7c3cd075d3ea61078fa8a1bb41f420f504f82463ce2812cd470e220e226a4c083235d15b610992d121150d8e33492f3267e0d8c2b64d478bd2108a6a0cef718812ce60a38b389a7328c4195408b883e0fcc0458d35819e470a698c60d2555346651882ae96f3305c0a38b7899d70d3c66a4cd186aa0d346754cc582ee18ca4b8d3c9006123ce81282f912e2473c4794c958c0609525fccc9519a20a2c602403d807a413c5fc48e9998a244419a88e90466183469a4cc59d56328a474d02511d1314e6298d03057e3312688c225240534162d890dc99a719a4753909928a24572665c3f3090612c2655c2ff195635242a58d389963126c76b8388994708cc3068c96978f2ef46a48ccb1a8e350460f8bc7077615842188037249d3046018888706d1301e6988d1106923412146ccd50c1a3462143c287051a307c1458caa97ef047c8e942899822301a143c28d05120a1c5fb4c97807a32c2604cc0919a60a2c64b4c158c7250c2146cca3182a0a346824bbd809a012c0238bbc968b00dc01d8035168941668f1907520b143ae1b580450cd208540e88f7520f934c61a683511a612ede0268bb69a330d3c1aa8d18a1d3423c94c50e384ce3a5286fc3ad281943661eb87c899d3115c1e69098997733a46b2860d1ac11f9e1db87e6994b32ec6524dcb8366372c65f50d79dae0eaa868c5b3282d432e07588789daf150476b50c98cd24bcc75350c784c2226a861d33320b542b68938ded1c212ed60248bb499bb3374682835319a54266300845b08ae) (ReplayFast.packedGroup 6 0x1264252866912e219444f582b3055a0e4c9dc8209031a09ec3c9888a93d719a48d6905125d642424b8c08b10071a9c28b45bb8cd2022c1058b871f7e1a5435390910a2d082e04584a3094a19a417b867d100616ec10a821d0416194427f8501125e1f54199869718120c7c157826d0c5e09ec13c8fe922aa171c445804f2692236c2e68e8b12e11f56352914f178242ca2ddc8030116126425286690faa27ac2dd86a513da1b0c1a18faa93db19a42dd93791a0a42424f5c7d51006022c2f4867d0946126425286690c9a0cac6f681e7045a41644f5906d12161b0a4f5c6a5229e423c859497190560b6c74187a30cea21ea2ddc5ab0b7616d49bc822c900713fc34a8699011619f425184a5091a19a4401852b0a2e0fd41f485e9084210ec2368971042a082c3c98a2d0c9a171c280862f008a306415786eb103e28f45488acd136b0a2c45149719006022c33e851707d2128c2f4842108861a5434c8fe490071a5434c880308ea2f040638fe49257207c57a834d1599235e3198fa911ab1ac451848038d2a1a64045867d0946126433487d50bd210842e285bd07da0fac31987931462225419547d5925e022a361d48d13d604f44f643ad875a1cd224dc5410b7a437a1d6c29f209d0846601835506a6303a0c7cc6d027a303a09dd3d10145022e0c7813b0116180433484ff0ca2140435386a50422129c1d683e91a6242e442594510f6a03d4604823f23410eb6300866922a24744146845b17e62dfc2d885c507e2262a108c08b0cd21e2485c813b011618043c4865109fe19340c7866922a246148e8845b213216c42e283f1236a028c0648211131605c4447907719ce3372108c18f011613fc8a886010276474422d83f10c9a42648da91850f1219a42b684b1035e221a0c7c08b031e129c108813b09fe048c334849b051a2dfc5f98d4504510a362a0853f0b7a0eb4146449b8c02048c326866909362dfc5f9822925d63b44871845a8bc7156c0a0814b16bd156e5c2813f18f5126e2a085bd240a0a32111cb53028e2f720c7c789011619a485c85010ca213fc32687890276022c3008669031e088c24d8ed10ab627d453a82ad1e3e46d40e58e111d2a4bb22add40d08ae4bac0e88e94893719a41148fbf051a27d453a82ad1e3e38448da428d8c02156a111c6010d4a140427f864d0cd237b4855819506fe088c76893b91d2a0fc411c90968447178c7f3418f811604ec30086a509fe19340c78ed1047e426411c91b4831f04ec27f87890c9a1a9c04586010d4a0a343288669031e01544fa8a7509623c7c24291b516ee088c10781711369063e09d84ff0c9a1a9c04586010d4a063c24d8d050ab742fca06449b809e1e2414686010cd23ea41f891bb0962221c0c68c08851b3f246f6832b093641b20c7c64d267e022c09d86010d4e13fc334845708be48f46e9915d1a0a016c0c791bb0962221c0b88c94831f1e247e48ded031e25c4195827f20f904ee04586990c0219a427f865102760a341f4855b094e34c422186c31fca08343f8909a8d87086c7f2455b8f1242e2146c13b0d4e140432884ff0c9a022c34c86010cd245448c291d1051a0f1c5f98f390e6a28ec6868224878f3d6c766428d8a561a643008669051a0f1c92f86c2878f474434c86011fc90a368458221042629d425882af1ac224aa108c3e9250104ee146808b0a5604ec108850109fe19346a291b5166e0de646b88d4851b022c295828d094e04ec10886a70a021a6428d8669043a2fcc31785bd1676109418f88db11a223547458fb311750a3604586690c021a6429584ff0ca21a9c108813b222a1e2410a821d0416171c1f883e9237629d425882af0faa0f1a09dc6510c9a022c34c860102760a34112413b8d4e140404586990cd20de43c490b902750de65f985ad0c5e16fc50b8b3a8277022c34c860102760a362218fe48277194435386990c9a022c3c4821109fe18041468a75096212141bc8d05055e04ec19593b1145637ea1bcc6010cd2200c7f2428d8a560e247259105255618341bc42118c9a022c34c86010bc63c9c2ad82110442085c94e42118c9a178c2ad853d0cd237b483e8ec50a02022c7e486a70ca21a6410890eb222908462f1855b032a063c7e4853d0c0239941088225851a301a108c52b0c0219a4107832b0b8e09fc3e5888e8117084434a8ccb011614f4334864d1bda41f41bf84a71f923c9c35384ff044a31bc88a8ce724624182637d08b06560b9c664422584221a5434c8ccb0c9a022c6f68f2708de14f4334907d094e3f24353865109fe301c845832b05ce0892108cccb0c9a022c6f68f6f267e42ac0ca853d0cd241f424d84a71f9231bc86182111d523252637d1150c9a3c9c237853d0d4e1944195906d05ce32ec6648cf5069631ba665c64d011637b42538fc9215643ac92f91148277062c114408b81161a5434c813b199614048478e658e4a3f925cbc147172d33ae6758b8e9a63027404f920699cf34c489b4ccb81161a6409d86510c9a160a112cef70511062e15783c6811704ec28084ff0cd2022c25382250315285e154822c844b11bc84e85e9044a10942de8bf2831704ec328818b234219a409d808b0316089486185010fa6129c32884ff0c9a3ce439a8e0f16fe09dc13c90851e6e461450b83a90e224d24658ce3319b9285e99f8c110106)))) (q (q (ReplayFast.packedGroup 6 0x228c4538c2a84670fa46989473225e201a009caab011604ec04f86a70ca21934104945b07de004c119869706c60de492f82b31ce60d0c1b3857da32e228a1bccc031a3617a404e8669233641dc1bc82b3210a08ac6fd879303ca18cc691803086f317a4688857d1f1e222a1b1c2330d2e2aac1f7813b0c9a17a410486690f8608341b18343231a42c41bc91368f872aac045813b013e516c35386510c9a082466e851519cd08ce83980139556022c09d86a70ca2193410486690d321a543f8801304664242009c09f1a361fc4a2d83f503ea19a41d788a524be083485892d117ea14bc6038ca50fce1f0c12d815d189e1ad437386ed114e357465a80131ac9229e1a4834d1a11229628a85829143456412d47c3949634e40d8909112e218ca2bec19d20ea00bc015904687df2aac09d864d0cd237b4202860320c104ee5558209011607d4334864d0ca21a9c5548d1b22ba300c09d85190f8641cc34b83ef266632c492f82391c66360c667857d19710fbe0918a5508aa115c2d885bd010e0fbc11f8a9f1c1e3e3c01847c381162aac353813b1552346c0918a5518064574328864d041219a434c869511421f0c92f820d043e22943f88800914b19441e38459153e28ec15548a18412022c34c8aa922ba19444508e33180d22860458aab0276048c835869923324bda09dc08b04122aac554915d184e41cc34b88a1114a04ec11f8aa90d2e04ec3348651234242ea452cc27266522860458209155619443538aa922ba309c32690730cd21a5c6078ded266632c492f82b31ce638cc14388a5114e32ac4504c2781162aa48ae86a70ca2193455582090d321a545549067155219a461385110b06087c8e880a3078e4692613d01f0cd2303c6f685110b06301c92f82b31326370c9bf82f91a7635542a58cae981f4cec59b90609807018402e850297bb0ab4159862f1a212aae0458aab024641ac555808b041219a4517885c80170aec0054bb78a2a44525bbc51922292aae04586a70a2a4454104c08b04121934555818928e616f45548d1b16ee048c07d91f916bd2dde10481890b6a2ddc3528651011614fc3268aab04421504a0485bd0c5a18bc1578bb707ae4274281845f023e1ed448580ea976f086c0c4851522e12dde04582090c9a2aac10d818928e616f434c8aa90ca22e245bb812301f62d7e0128b5e97134574208858096ef08840c485bd0c5e062c0418b5f8a2a450a555c209011651cc2de85ad1a362d7c091850307ae10840c481f520421464154915915562a542be8b2896bf0824045818928e616f42d68b5f0a322bda5afc51508492d4e091906a969b01245db4b3787a64aca548d275026a0c7c0ce479386c21454698436187a60d8483743678c0619a42f492e084130d9c99982091ce604d21b3c6690116082483b864d15521a6434a81e3166e4924548825b21221e4c445836719892cde33490770a564ec47f2821d27c92a4633481e31552346c9248fe504b6087491985c706c60fcc01781b08413180c0458aa90412084c3348227234a086c353865115221a647878e730146084c11385c7234a08841f5885d1a320caa56fd2ab220a1834566cc37027a31fa548c08b0412084c33482270b8e1934110821b1a361a9c32886a50466094c42e8ea9031528f61a78d148f8714442c142098c06022c10486a715521f0c2f48515115d27b631c93dc92e300ac1b348afa1b2107a3e1c08b0d4e14643e147c7843a3b7a3e1c66901161e9642e849a84673da46fe420981161a9c326866907a60824281805d046641bc1f5909089373bdc5f5813f169108ce3348fa906be0e2c7e4832b112a4002104c3d326760e1c855835f1f51022e04584a5093208247ea848d09fe14043e187c70466020c4b883f50bd2101c04f87a50a8214fc2da804509360ea489a81b3103e28f40a48ade8f4b19a4301880284671f0c04584a5231a022c10486690d4e145c20382330d2e4242187c287061a328a119c669011612643198209094619343538ded0f861f1c28b8407013a19442528fd50dfa1a948a7901f075e17b4861836902d227b45188233246a097445188db0c7238e4457927b116908ce10b817502d21e948568c111146236c671830f046522de0369058900737ec9a147c78d321f0c32887f1011608244b884070d2a19a484847c58566228c2dd8d41192d1f0e35385010ca213fc326808b094a1264104848d0cd2088445b87c320f618cc15785b512161a923e1c48d01161294104864d09fe194428086a7116e084c110866910061f0c34b90b10c5e2dda3e1c08b0412126424684a50946193427f86510a021a9c45b8803080e027411082f70dfa453c0c583af21860da40b487c3146230223e1c7cf0f861f143e389eb8b9a219a45bc213043619a434c8695116e14fc7ad892f07ea027c6e5892b9256011245bd0b1125d15e62bc8349069a49823eac06517c516ee17e8315116d08665a68b89028e309a105c14902962d1a104c2090116193410584a3094a19a427f86510a021a9c4f585bb1f5a2eb415982ad031a09ec74a839304323f444b887d50d2e4ee49a183e911164d244f6c82b0f9e1f0c3e287c70b9a0bfc43345bb93d6022c251864d0416126433491ad20a20a1497585ba93d7082c3348b871f7e447c2ddd09112e1082632685bb0d2a1a64105808b0946) (ReplayFast.packedGroup 6 0x4ee09d813484671a9c060803d010a04d434c80130cd2194422783c7046648fc47484990c660b9c2bc48f3986e051c5cd48e98cd2004c042803d089e08cc34c923f0ca21e4e5c7834d16f1113e9d8844b22f641dc2d680450f120dac13ac4210a2d08ce042803d018204d434c813b8c02389a01ec699010a18040098669007a1a9c554851502760f5c23b849b0826373c7c88792827700f405bc0131552346c13586a70ca2193428a86990b0500f6009803d07ae02dc8a986990cd208ca05bc03d07ae021422180c10d32180400986690c9a140432886a7027602dc112d0c7255500f60428699002619a432684ff0a021944353813b044a126425185171e4e00f413a917b0da109d630080b78ab61b4201ed2d3010a030434c8601002619a447480bd22f602dc7e182750c664a94227803c91d34b4c06086990026094470282b30079089633480130d321944353864d02760214060850109fe18043c482250da242ec2ad42258d4e1934328866900261a6409d8224807b301c01e88a2914b229459e814b1809229e8bd860108b63bbc1f880a48fff0f5c28145118a06512c1f485108fe345c442e4607883e42941f483d3104e0d7422a432987d2179421140c1a68e0216042832923320214194812320d6021455483290246004c167808515520ca409186070fe203ec012933301811fc60428d1b15520ca40918af90ca2516c009826b0c0e1a9c334908902ca3f0c71985150fe22aea194c0851552004c3ff9209010a1ffc19486a700260d1c5db48a5828e05245b648a1883e51cc1e990770f8604e2194c013010a2aa43ff9209010a181c35285ab1552516c19485b908461a9c28a47ff810a1a9c28a87fe84eb16cc13a489f84c20192403d47305d51ffe00980850c9a2aa468d826b28b62b7a3f8c3551a411f0e20f802907da3e8a194c013010a2aa43538607014e08245bb403d86521f0c306803c8fab00bc24547c587da02423e1c8f317f1181e04286a70ca2193434c80130a2a181a3c9d1a505e20cb48c646079552346c135945b0b0517ae6e68ea9055d1066620814717490de6253853d16fe1572187c30f06f101963ea8065027e2cf21bcc379168e04fc5f44379827a051c5ae419f96722ec2045cb6f028e302a042c0130cd2193427f85010d4e022c7938085094e12940cf909d22f60bac39a904f1c1e09dc7f4841900da48241bc441984ee45eca47809b02720de69a4870c85d716b42de841c833f021425284a7011614040098669083e516c847872500b6083439a904f1c1e09e444584250b56067c13b82eb189a1a92175c0130116021425384a5083e423c280872528b6016c1068669209e383c39a82791116109487486991455067e25384a50cd20834827850117e612743268f270d4e067c3e9902302ca1c32106c5ad0b7a10920cfc6990a5e058c06c889f1fd1062e0c582ac810b0bac0428379266604d2042c64d01163c9c3288013041a10648bd819f05660ab413d82791c0a497c0c592f300be0ebc38d80851929067e20c820d05d619340458f270d4e140432884ff0cd217ac24c840708360de40cf9333231a47520cfc01322f642740cf9125004a180c8c69054833f0594334819f0f8917ae20c801322f60bac326808b1e4e1a9c8ab81651ce61c3220cc20d0da10de61758e72841b0bac106430fa556183488242eb8c9a022c79386a70ca213fc00986690d321a541bc85eb0f26482484e8083247e01b402d82eb0832128c20d81390056181c0d08c0711d20c3c48744199a921e24258841921fd0bae0419123110e1f0c2978a5d21620bac31947c38f123fec83b871a8f271934009808b0ca21a9c34c869506f217ac2bc471b91163d7c60845798af21a4a2f5cf27065a1ffc17492a487df1e2486e43798a5e1a6435386510c9a004c1bc917b07de4d222add125292202143a643ef8cd204ec280918d1fd10de634c8669002608ce32686510d4e04ec368418b99220aca045c0130116029401292bd22f6435423786a70a0219440c5811702ca38cc1048cdc8317004c04580a5004a45ec86a86990a023d0ca03408b8466062c045907286cf337c0a58b6e868f0b94196418b831612942f180130d4e0824119c18b094e1a9c280864d00261a6434a8233068e37cc34c80130d2a036c33493b1250e202487f8b7f0aba17aa1a3c18b093a129c25280130c9a194435386990d2a08cc3348a2f16fe413c2ae90230bd628bc33492c90ab60d1c5ad42338cd20cb41d685bf05e205fc404418b831608cc0458366846708cc3684367831641ca119c18b041b1a9c00982099ce60cb20c5c6a70ca2193400986990d2a062c28b9115065a0ba43ff84ff1ff64cfc6e692a319d5062e3538517031504ee196813b0b7e0bc20c5c6690026193432886a70d321e2488a813b865a0cc413b942b05e23e6483e818b0b6628142ac8fe0811739cc62640139556022c10486690ca2004c810885d0c5e1c6c15540139556022c09d8c031a361a9c328864d041219a4009860107d2083434c944b0a06047c119836706f2466c425823f28a10de61f485e910050d9e300866907d24184777823f06f108ce3008669013a08cc1b1c62f0c5a432a119c3e921210836300864d0cd20fa4830809f0d4e1a9482585150466110c1b18669041a228484043638cd219445ee8b891a22)) (q (ReplayFast.packedGroup 6 0x408a5fcc069035a14bc1f486010cd22edc7dc8c0308b2140427f80131cae2fe4753865305aa07349794c03809e42ec040836297f3004c32b866900d23c4c0d6852f010a3ee472b83e90c0210a41e384592172380c1898e9317cf04f463e4bb7810a1b42472c5e91a8e128c210408587de01a40d6852f07d218040098f13028a2ec4334808500262394329876905a2091c2bc907d093234c48638cfc91cb19a40428f1311ca25c25d8ce57065505161f486010cd218bc17190910659050e0a1814517150fbe0d683ee974b051c5b14b9b988e04f46454b8998be31443068c5a8ac3330c2b08cf294eb17a40f2822c949716ac9e948e58442084c157862f21624b4453a489d85fa0c3418888e4827706e409d456b80be123a034c0690a262e22112d0151e2a0d4466d4069844a004c27f850100d2292c44e8b8880d306b403484ff1712129411280130a5e145c6e286830bce16cc30086d122a64744053880d28be15ac12a4b89802608945adcd570282321a034c501044a004c334865700d214fc74392f3267e2db41a182390a5e10ec5ad489d894a1b42034c50109fe01a4009865703ae3a5484f82250cd206b444e8b6d16ef0f1ca034b6d9e720a6c39a489d8a0213fc52586d0851b032424740698026195c27f82250cd20a342528499094648ac034915120d24574237806d00b610dc28b8683023216cc44e809120623bc2034c013044a0a3424c922b0946195c33489f90c662db48dc85170d0614bc2f3806923a202944068029281101a6034889a96db37b42ae829903a63dd25adc95f028204f4614428d802613fc112828d1575037607c80dd16752d1e5b88bab0c1a2e7259ccc0d188e183461c438f8146089c8d24225844a004c59c8123094a046c7a9850281fb048c978838f1f1200b457f829f01f92cf6152865696730894009866915552aee6c28cfd0c1a363a555c123165a2fca525c0c9230a123a51fc21b25791ffe33487fe8d37505468045798c66195c14b8ef08a230d5463942478a7e14f4a3089f8844b089400985130ab5089628084ff002608940278247084f03142474247844a144422184ff0026091c89c89f8848f144411281ad00264e2c34d8669084e145c33f82471001109e8bd849a844b06b400985112716180434d84ff0cd215e411292bd12e2395c11c8235064e126c24c84a30cfe18cc9bc855f0b8e0a5c2238427147508960d68669002613fc28882250af318bc31683c708ee4544a3b805b0cae046444e4225835a004c288938b0c021a6c3348579044a126433f863305c60c9c14b932d00263c0a112c1ad0d3608924b8ce57065923a6606860d188d229e1aa8c1a8e9b45cc51f469b8a2206b41f780130cd21d347fa81890bce1a6c3ffc44b17cd1a6e00984ff0a0206b41f7869b0a221d342f386810932128c3ff933d086e202661c813d1901109e32b805f084d1ffe33481890c66179c1928ff50d364cf41f884470ffe08547a2826704723e9421386568fff078c2308f0f04aa1ffc05191bd01820d547458c728fff078c816822d10e23d34708474d802615e2386c3551a5115e628b855b988604f46434511835a14ba1f7c01327150c3e4af813d1871008e03b91c70b26008c1408afe853b04f4606423385e20cb20d6c013245504ee1aa8cc28183303405bc13d18d502161f7849909463f0c319403d853a3dd2009c03d0246004c3ff8085016e1804009803d024619a407d802d01be03746ef940908aa16f442e40b7816e004e060803d0246129c252849d04660f5c328801301b637cc09a81331f32020c106909f0b01004e334803d04661a9c1eb8085094a1804009813b04120a3423681ad082645ec7c88dcf1bf2374a0d6c4a50bc504ee353865107ae129424e81230c0219a434c843b088604ec196828d08da0c3c135855b00be06b42ef88091c1e1c6a187c669093a04ec19683d7061e3e448d0909a861f12942538a2b115d0a368a885e2846700f41198085093a048c060860101b637cc09a876d24ea392c0998277111e02246ef940908b108ce01e84a7094a004c0428233114e107c33484ff051a0eb42f1423380261a9c334803d093a1a6409d864d06f20304386413b85e216fc05ecf99209d00f6060803d046604d201ec13b0a220f5c281811f00262aa40428601007a1a9c3528c0308ee19a41878e73017a091c1b190810af10c3e042803d0c0204ec28883d700262aa423b866928a2212c739830f0d4e15e2288c13b0d4e00f40428601002619343288d1b0d4a1d3428880731ce614641f48eef08aa092497990c9204e0cb40c5474d82761a9c0098aa91a3609ac0608233089f0c4c1969317113504ee353803d010a1804009813b1ce60cb422783d72532033432681cb175a4bcc352823f19a5113e8a78239047e33a432692f28277004c119832d027613fc22791530da1113e0098233065a021401e88a70da104ee04287890c0213fc009866904660cb409d844f08da0c3c2bcc32d0da1113e8a886d0861f3e4484d4233807a39ca09dc64d010a00f400988a7061d00f6042813b00262aa468d826b01821a9c326803d0d32180433481350a2a08cc2218e26846745c483b8ec7026504ee35380c1007a0214119844307ae04d434c86010026140409d851708da389c60c8f5682771804334878920ee419409d874d2531) (q (ReplayFast.packedGroup 6 0x33a695c912f090e139a66ed3330d51334e06a849a98ab4cc43544bb382c6134c0b44b9785ca30da5a4c9e917aa36342178d84959f19ac09782e905ce29745d9863293d32e9c6218bd513d2317206ac0d526b127a6567878e857333b462882b919b522be0a883138e0e0c4c67645838b124c241d540d589ee03520b9c0c728b5035606a815726660354354864d0cf613ec0a7815702e6160a0d6c667064606b22c1c1550b0505ce3338089009e031ca2d847719ba10fc45784e724160d84466817322bd228622b83bb1db5035606a84f716a5035627b80d4877716f42da845a81ab0eec7e282e51142035483d808321aa30dc0d6c1ad0271035632680d51899228606a83bb1f8a0b944039077260203541dd8fc505ca228246bc52708ad0eee06a864d0776014407084cf149604e40418c4c8777193406a816b09960eec8b883a28777035427d864d02d60eec2948c4d19a6020c86a806d027200ac4f482508777132c40383a3077641ec7e28e0887771f0c6dd86e081ab13dc06a43a38cd63f6a06ac3bb01aa149c1eb8b9700be01b423b83e916920e8c266843d18aa19a4353890b068e064c46b862f055d315617286a90cce19ec66e87c924164d0a5cbc0d50c9a0eec2938b9718aa10f48ef834305ca1aa4333867b268606247f6832698ab035429383bb05ca054427386290c5a122462a8601286a04e262ac6a90cf60b949ca4b9789fa11b41f48a551b710eee06a852707ae3b0c3268feb077611dc0368e5c949719ac5254b4987ae01b41dd847694970b9c52e863287770fa46dc40d581aa13440ac846f07ae4274847864d07ae09447bb8f411c2e3854525802f20dd035632683d7213a31547618eed011610640cf8b97038a011c1dd8431015e1b1406a85531691315632683d7213a054462a881519cf0d540454c5588de0f5c3a3834305ca1c441d586a90cce17945e2c5ff22a9165e6bb859719e1205662a8bc5182e349c68f88151a49181e97190930b5e181a40ac3bb1029338e833935299bb4a9c0c48cd099a7419c40386a919a3199c83b808324120c8c09c4ccf99ee10ac67945c385520eb47cc85af0b865212665c2471b9d33261f49206998b361c6c88cfe997717140bd888e997318ac31783ac810b3d741e98085267532d66b48d2b069633fa5d7c42b085e2eba658cdf7121130ce6c08ba307f235ca5cbcb97186532ae6688cd7069e345a651c9b92082275264bd05b23a245ec1f493b6992338c471a87f69917150429f85bd0b6a502a641c98912fe147c4be4c81a252059263fc269200531ee302923d209205dc12a4c6f8cce06241d64c6d9aa605046414c23984631b40a08bea98db0524611cc23027a31ea61fcc83027a30fa630c2eb075a16bc2e0841c98bf2e8c09f8c8298b7036c88e8277027106860e881a0989f48fc88a491b971e10644798dc3132615dc48d4c4d8116106430688f2832b06548554c498b96174448141a18316068261ccba7027e321a213c04f084d2f5e208846e97a33b545e88bd6986f0cb41958221055d30ae04186e0974b3ebc5d28bf080c7018c1954c278ca60b4415183610af12d565aa814717bd30461e98f891dae4bc2607c14b02922d3a605c3c1077635b2034c0e502c9004e03480131e5530162af859297f3157c7574bdd94620ac25dbcb47028e2ce25cecd29069a359a5b6c807253d2c0e7d58dc492e3513401148e9828e2dc23ffc12f04fa00c20d6c18920ed01a60d680690026395c09a473580da4732324cb9d028e30e22cbc60d1ae1116610d8970828b51cc9684085883e17947ae842307d60e2a034c06900260214554814507ae516c2818e550c020fa409281230b2e11621b1c09d06c6091a2cbc413082219a4596909b1f2234a46218b0304262f74a2e88a288b302140a283d70a0604940098aa928b6395468d806908b202140a283d70a06048c00981251e05158609e814918ea312415f8c60889f04f40a48c7c848f17a410985c6828b021400986030d3e06b45548d1b00d2091c0928a55089e0514408852e889f021412381250a060f4c0d68069083e14542f2934b0a5d091e04280130c0606b45548d1b00d219a422c824710ba113c25385e50a5e469485c8dce894f14542ad444f8026021468d8069155206b422c82470c061a7c72b844f0bca195c29787ff07d24914831842088b319a4529826b217214ba227c0850cd2004c68d82471cae06b4034852f0a2a42e422744438ac2340221dc51515750c3e4af830f027a23a21f7c6490c6e165a189c34d19b5051633490bb047e091a042c069035a14bc1f48601002619a404284a5028a10ec221846d0626104c1f780f5165a3b14253850109fe2db422c865700be014ca3e4459a13646947c881e518210fbe33484a50a023ce40098b2c86271294253850109fe22bc10685b30bc23ce45b68e0f0e6a1f1432b82791822398402f947c828b1294253850109fe0fa43008669083e0bac69890d122f62db422c865700aa380c1468254810b0fbc03481ad0a5e004c0428bb708da0fa43008f130cd20c4c0a286d086270c4c36185c7081e126a5dbc46d07d21804334841108261e248d290911b9d0c4e2d985bf20fa18cc24c88ae810b01a40d6852f07d218040098f130cd202145db8bf91f72300c1e3845900aa301485c831317cf2f9c6144c0583e6) (ReplayFast.packedGroup 6 0x1f2c03b40b1800e19342c8865309ee035405885150cce217478140b189fa0f6c6378861149e41dc06780b1026502b628980d480f719f428c400f9dfe1452006c78f001a1b6a004c1c1038e32fc7088c92800f13ec06a81a722a6002426a8a9f167a12d4007915d08de031c21481dd015a001c5b88cf319e201ec5e140ad975635fc6bb807b17b1001e5a28c0b038a001c103407b81ee01ec36680ac800f28a435c80070d561b2439880ad01ee2f32103ca291732154c5e741dd89aa134c2db84cf09ee35ac59b8aff0cae0a5c1b08aab07463042007c4fb01aa069c8a98a9f167a002404b8b3d001e102459e8b4507ea135425a8c0b038a077402686ab0d6a1cc43768207172a051c618420786b642341cd41dd986a051c5cc41a7953e002426984d501aa2cf427e84f709f612d42898be1167200dc66283f5176e105c2038597034e33dc6678d0119e60e643a141a787ea33140d38d891afe10ac7c341a787ea2f840e2860d163a35e402689f706b61aac35a8bd10e621bb40ee903f07364c9c0e981cd156100262c280d5153e367427d9153167a186c004809791d23032004c40f0812156427d8b3d096a454c004800f9756051c62340098092454c2048b4507ea07144af8b4f18620f0435b86b50d561bcc36086ed0daa041c004800f0022025c103837503ea2fec2bb8e05034e30024afc0490f1e051c36d91ff1729186e59e8b548b0b035454f8b3d167200dc5c48049096a1e3c36d86d50b0a257c67b8d01078a1aac30d81bb038e32746618cdb054608848934585953e2e2425a80d5167a2ce43c786db006e13dc5db8b89009216146c48513082e106c2ac8d7723f6070c0de8d2d197a0a8c11091168b0b071430685851cee35e41e08597082e477a59ecb3d2275257e54f80d5168e257c8e58bb698df132c40a495f827e257a5b6c0d7020d2c267618456953f0354548c67d0ec503860709012810b3c4c042841e94b3183458a47ff825a1ffa2d4c6630b51289e0ec8f929447023c09c43f78b9e0fda3f4c5210fd126d6186900a878f0f1c1dd48e38386326a447c1d3161106562c8819486df0f5c1b747f18c72238a21dc639274505ce3358a2681fb2664231898881ab03f4329865101aa05cc27b843a81ab03f43288b2f165a03f432887f10ca626cc06a84b5075a0d846218cfd1b1e31746ba8037038a0f043c786d500921aaa3f8c0fd0ca22cb407e865109ee2cbc3f882a5153d1fc663780fc82e703f43288653157603f43288f310d0216c42d58ea10cce194c27d847700da15e426584cd217d03f607e8b2d02e603f459783ac81fb13dc0b980fd1f8a1fc21b1c533142903f61b1846f09ee035427d817309fa19348a8847700da031c07e86a90cd212d45a98429233242245308a7b209a288a07ecb530cce217433d80fd0a86062492a889b2912111609f8a0086c705cc27e84f706c6032c44c80fb19721aa406f85811bb90d8e0b984f70c9a13ec68a4173a6b211140b980d50c9a3f141b18083111e461483d927522e223343194897810606b2447c4f716d90d8e0b98362888b11149ac4815874604d22e1c4571142116c02a8a3a888b1934626817382e64d62209cad1148a26d454a41738b0213ec0b991510826427420080cb088a1aa433486010331111627d8173213a454420984010196199c3028199a34a332a0b9c4f70c9a13ec06a8173093606642d6853d0c5e51cc15787c900da2a447f64199893605cc06a85c309360354430907702e619343548445102a04d40998f9905ca02240cc4815a39204d22e1c3210269111633483608873199c1b0c4fd27ed05ce06a84fb13ce126c0b9847708de016c063813505ca0d842da8e2686c3035409a82e523b61aa433d927520ee223c42941738936279c27b80d51a1241dc80884f71a12126c32681730656242c1d184cf0996066626682c5102905ce27b8d090936035433d817307d2214c09a41738cf613dc684849b0c9a13ec06a8475211e016c09a927507460c8c44b819906c2109206ac0d502e60a9427b871c82e7035466e8c7b19a6035409281730872031c222915d0e4a3cc416881d306620cac2e181e714b1337632880d498f731ec06a8cd38ca2194c55d4c7b81aa04941eb8c7b01964544200909d10e22aac953821327892aae2938bb302ca133c26a81110b6e2aaa63dc0d518df19449a9483f9e26474206ac0d526b1170e8bd8b2f165a091a06ac5c301aa33722e1c0d502f314a435440d589ee170c0bc80d51a2e31bc4038ab281ab05e406a83638c9a2b7a0eec081018640fc8bd8ddb049a07720bcc4f70b8626cc1eb91510802427441f85270cf6199c06a836300a2133c26a811115562ecc04087b5006205e48af4aab80a2056c63d845f0b6a18ca1b1c5c3019622641eb909d0a4e03541b181649133048c8108325059d0d8e1eb909d088a013c8a884010cce0d8c8bd45c389ee334c2e18b2f1555170e669864d1a1a22648b885c29a1b199c6698d0d1d42217268bc66710b93436333889919a61fc632687f09133334c06a8d0d22ba11bc02d80c70a4e059406c84d511320eb42dbc5b70b82117a686c4f719a6343468485c38246408407d80df0b853456091902101f60aa4016906f041a2174688c5af0b821092686c4f70cce2174684d473041933d6293845709aa0592675c5910cad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e5e28164868b165c211423f8cae075c2bc42099dae08d441c83f2840f13dc1038007047e476c3548345079a132c229844b041214541b143cd868a081c11f91db0d52001c1e680ad08b24fe44308b530c0a144422a87c7099a0822288c3e90a324d4a22cc515165e42ec61c4345840e08fc8ed86a9000e02b425a83450996134c26882091db2145410d885d0a210d16103823f23b61aa400380ad08ae1334104821b0b221454303423f840e02b40038345047e1aa434c859b08ae13341cd4345800e08fc1038007079a10a405684b5068a132c26984d104123b6428a821b10ba27a21a2c429096a0d1422b851509aa2f5462e904d190d0f3610380ad000e149c1e68b092096116227cc3e911c90f36003823f07991166062804f0b090f360038459040e149c05688d719ea01541e6890b068e166c2db84f918fd16de10380ad11ae135467a8527096a14545a98b488b371aa434b86690b85116610d833d06590fbe2528c44868b0b946f8869d0689081e27b82068737279c82e832a86df15c450a420986623e641964207800e081c1cd86a90c9a19a427e8bf30412146c26584d10d2a382440a933f04da145417b836f09361724a14420987361aa433484fd17e6145400382070c061a947d5849b043608221cdc007040e0e6c29984590cd221747db85151f56126a1cdc515000e081c1cd866908b221749a9439b8d520e6a1b7c3ef06de236a1f7c8bf118e22f445583ef1189081e99886a9000e081c28c8a3f26a62cbc42e4207815a001c103823f01724cc40508515083e4fd43548b9c840f31540568007096a14542cd85b71b763b0c42e820709a614422dbd3f91765081e103816a8b37001c28a83f5067a0cb410d826704d22e9c3638bd48b2f0fac97f4573848208e42b945918a322e9c9a981231af9161627d84fd091d154e2938b088a232f546bd8d85085a27a221ccc45028e2ea21cdd35f1b190e662dc85ab084642cc251851486df234442a88ca840f466406ac51526a502b600383d7213e2f041f480ad0cce179475a800707ae2f0484f83e901aa02b42f2836f0cce03341cc82070996110440a83ad0f8e066494c805f04fa19f424d4207800e0f5c5e0909f07d2035405685e5034e199c1cd8a1b10be0744715827d0cfa13dc6748425285210f4103439b80aa36e21ccc52702d50dbe3338235846a09042e341a7a76e364a058c66709fa41dc247801f027102b600383d71782118417b80ad23b6069c12e80b111b509f627e836e834f001c1eb8bc1015a03542939388815b001c1eb909f17820fa405686a90a4a069c10440ad800e0f5c5e082391cb2118412e827d216e0bdc056427d89ee001c1eb8bc10a4e035413e8dac86c72cbc3e3427d800e0f5c84f8bc107d20d1c4858b53042a09f409282af0c5642e213ec52706de01549eb40ad815a236c0eec5cd244629da06ac00707ae427c5e084cf09a6135406a86670c66038c0ee859a840f3ad46dc41dd87d2134c26a93d681ab001c08f8051143603341eb8a2d178203548ed946e81ab1354269800707ae427c5e083e901a9069e33490b70d2e1f1a06ac23f1b7102c62e686750f3e1dac30985f111b902b62f885ef11c1001e06a8a91000d026e5888656800f0354003809b13f20f5c59e9153140d026e00383db2271010613e8279064d003e0208c0c801716bc2e08420800f035427b800b099e003c05880070016194c32680d52356030410388a6801f001c329864d001e002c0d381510e0e035400580070c9a46ac04b400b89ee0354005809b015a132c058c3a3016102b606a809b0016003c27b80ad02d60b94058c0830a2a199c37040ad81aa026c00580070ca6472c007864d09fa0f6c027903f02aa030c0d981d5039e2b3c668832b05061c1c6288c0d19b60ae406986dc8137001c32980d50016472c3268097114e0d54016c14716f5002e27b80d50a26001c1ed80d5034e454c27b8363001e194c326841b080e1454016866709a2382440480c10136058c00581cf048a05dc70b90b081370584383402d8cce059c0b280c3049e0662007c00f09ee02b2007c00707b60354016800f081e02c42c9809b10c2033c2ff923281630354007840f211e026c43080cf0c0a48ca04dc0d5001e001c32684f706c60f6c8a980b0801f001c27e83db001e026c016800707b6003c2c980d50ca6193427e81a7207e0774333839909a239ac2998e870bf642c4122947c87333e0c7c6935f1e1107763b180d48017002c82141a7800e035427b8363034d003e00781dd01a9003e00783990106033a1ccc0d509ee001c1b186530c9a0e62005c13d189631cc5dd800b18c50e6628a80c1218e49a445188a701de232a103c13d0a21003e06a84f7000e0d8c329858d005a19341ed82071e0631bc0678ce90052023c859842108b619fc1d5800e840f035427b8363040e022406743639a2e1452103c007034f1934058c6531e05026e0678083034d00b606a81dd000e02c42c883db09fa178406a84170abe0884a47809b019e104481f84070b121934103802d218e0302103d24509a24c92058c0d50162077627b84390a2902c600380d507b61624058802d0ca619347818c6f019e00a41d5800f16061a849af8cb4805b20145ba87e50cd200b41b141a7819e022469a40cf90c24a7a058c0070b2213f41ed80b108da) (ReplayFast.packedGroup 6 0x9bc4184363809e015422b423f800e277411f809b13bd0d8623e8e8c85c704ac56a4085810a09f6003823fa662236211bc5151b19082631c8918840f191455141a782d60b940b241918cc219047ac8e7c81630b4403b40ad9ca619cc3cb8e711b2a1c8a042c4f7000e13a405686a9032202b432684f7000e0bdc4b589a913be271c19b847d02564c1c3d48e5b13ae3fac0428afa815b02b400388d8815b02b405884f7000e13a40d38191864226a44e38925129a11f431f80ef0321069e27b80071352001c27b8667034e49a427e84fb05ee25ac43a89c7120a253419b812b08fa4c1c93381e104e60c1c56a8a690ee21c644c289950a361abc28585a3151e18ec4e882070cae2b74675857513ae01dc3c6846d072202d2103c653184e3f5a0d3c4f7000e0bdc4b589a9138e0c0c49241918e0a26d2058c00701622362067c75d1c3d02c600384f7015a02c428a894d067202e619e8d668163026c4ee40ad800e277a04dc96b171a2532042c9df0a422652016d4111299008e293846e800f008c016800709f613f404d80ad28d6021433e84f7147e111457b906b14f502b6022836b0b7a16b420e911b151a19f42b5409b804614f4003853f09f63abc27b802d008a0daca35809b147e14645948b151402519c1fc8980813701141b585bd0b5a5002042cb1b008a0dac29e853f09f613f42138eaf078e2a6c4c9402d800e0f5c5e0802d281e001c06683d7004618b45e0802d0a4a5104516804506d651ac31785ad09ee13f428a87c904360b3c1578330805b001c1eb8bc1004604140668461008a0daca3585b50b7a16fc317853d0b5a14fc12e81fd0be200b40c481a71362312432b8c190cfa184c27b87c90efe22648bd8d95055e096c1938333126238c472d8645116100b6082804506d61aa454d81050a7a14fc04d827d00aa2abc442402389ee008c0168007040e199c27e8bf3010a28fc05684cb0a4e02c2056c20709fa13ec0118667015a001c05c804f018a08dc11d8427017e3c6433d8eb506c211442738631091232ea05cc6051142115c2e1845b00aa0e9c63f8d39064e0b8c2244085832200b6103867d000e008c05684fb09fa109c01684d11022144a016c007040e199c33f8023015a144c1f48eb52649008e27b8007010a28fc10380b90046199c42e802d0a52132c058c815093502160038207004600b433380ad0bca180ca1486a7010900b627b8007040e02e401185130cce3824265867d09a213ec27e802d064a0c8c22581d904d225c463f402d8cfa19fc33380b11cae180c193869f052e08d42b9865708062fe2011c4f7004602e41038667015a001c016821d04360c941918215019e382442e84cb04121442067c0850846107c326835f07a641ba016c2070cce02e442e8023015a001c27d8e09005a19ec32680b11c560d8c51f8207000e02b405c80230cce217427d802d0c9a38240588e2b0cf60d8c26583f30f4a0e8c28840b183a200f2016cf31147e4d4a011c4f7000e00b41038323017214cc33e84fb09fa109c0118bb304d202c2011c007005a02e4103867d06460c9433384d1099608fc27e84fb03b209a42b98022805b02e429982070cce382433e800709a6132c6c984fb084e033c19382970cae07649f582070cce02e470484cb09a6001c2998d9309f619f421380cf064e09ec0208513075a19fc0ec865304d6016c445823517260d340168c1a819f0e8c1718162817313dc10393fd040e199c27e8bf3019e001c0568191147e4d4c33d80b906461334288cb8f11e603f419b8562899b126c1209342817313f41038007019e199c5f98191147e4d4c326867b09f602e419084cd03a24de42448f8924aa009c09c849a899b081c05c8321000e02b4067866709fa2fcc0c88a3f26a6193433d8e2b07e6126c48d84598bfe4d0a1f9ca3f0cce090426640b9840e001c067866709fa2fcc0c88a3f01724d7c77640b9840e001c067866709fa2fcc0c88a3f26a60c9c33d833d08b23ad405c83f3090e0e8c24d419189f6081c05680070bca3cc432681910436085485583448323081c798864d0bca13ec33380ad000e0d8c71581d124be3c6401e87c300b614440c888cd15fd14460568007040e13f4798864d0cce13ec2f283631c56497c8498bf3064e07b489392a3099b455424d4363868a4494a14802925724aea067c2070cfa3cac289800709fa13ec103867d084e02b406786570ed2075c3338bf306c61334190813526be3ebc64444cd840e19f400384fd019e112e7a2865686c719f432b867f0cce0d8c19082970af2309c9f984890842288c0b2436389fa0b52067c51309fa081c33e866717e6033c1908f2b06c604d42254363840e19f400380cf24d23cac27e84fb0642109c333867f015a0bdc1b18bb31d864d0c2f68bd112b623e449d90f71331114e4a5895a86c7090411a836322aa100c75781650abe133c9bc40cf840e19f479582070cfa001c27e84fb084e199c33f80ad08a611640678eaf099a3fd42c18bd1118113361038667000e13f427d867d084e116419387cb18fd033e2ff900918fe0c9c0f687bd0b8e0bd404780ce88b305ac5d9929b099e292c7234453840e19f400384fd09f6109c33f866708a60d8c757833d046a0c9c20182151f49114e27e82070cfa199c5f98fab08974d7c1e6ce5f19110d8e1b184d50ae5)) (q (ReplayFast.packedGroup 6 0xb9494d8a4a83e7062c0f9876703ee036c09c8083047308e46ab41f783ee355a3b3c1f30316472c2d78d9709a2145c17e8af115de42e22d7cd59029231120f9c18b09fe0cac0f980db093a0aa414f8139011a020c358822d1cd216ac2d78d9724de1f5a0f9c32b031613fc4049353010607cc83d8139186e008432980b1013e1d9a404c32b031613fc280880908721c4428b8d9709f211b468e805f05a2064c46a82ae8af3195c168857890130cac27f80830a2e41ec09c809f186e0084058418b8316194419e8e291b2e32aa382c08b08ae3bb21bcd17b23a6069a1b3c6671c7a06242f3832303ce4fbc5bf8fad21f608bc24c84a3014637b445b418b8d521944404837921f643540c591cb06ce0d4c22bccb104c216120c5c6a921f6435438886670c9a194427f91150cf2126425185590e0a0ab4159818b01ce38140368139240a11dc04484571b2e0d4a382d17d1c8d0de627f864d10121aa4333867b0cfa0c9c40680db093a0aa414f83ad06f249bc2da804503fa3b9443c87d70e0a2ca2406c6670f1241dc980880c8e0b365c382854b152d202635486670312179c83b88090cfa0eb444b880d9dda4e4c3028d969013179c0c4866702724e4c041911e9007052c0a48b4a8f8f113c61487c5894a355a3e1ce312232190c4a041f383e610444d98d4909610b6e33a87971b2a36d416d896f12d6446449a47a58a761e2c97a864113811e366cb8cc5137a277c4b58995138e190c5a193028ee318c431047679cd2145c55d85848e870bf44b5445f8b6a212c22f46c792da25bc36389628e3725ac09589c68e0f01545e8883c8e0b27544dc89c312ce4e9c6d445238e0a2584291895a8e0b252ca088523128108361068af91a220eb2379c85910f6214443a88830eba1dea004c8e30012329c0de8cd88dbb173480e46cd939604ac4b746c792861e621c7c6c7071e029a363c41b03311b064de89dd12d625346e089a88d6f2cec50b82328d433d44730865686a70d4c685835519c11a5e3168a19008900260e280088ce701141b58fc28c43281417a4229970e331c114461b806e00d45a046078c5e18b461745ef80e648ea2eac2c918a500fe5a0803f16c9172694c89b10b83076432d420d808a0dac10641ef83de1f121a9c35306a2335a2dcc6870d5116de2e68fd286934fa4672834919d9166e2cd8c6706a231922cdc353265d161e2c38d33069a341a2c3c34906a2344a2c2d44713bd0c6618c8eb08ae72424476833b11dd15c6520898687f723dc6e3890484b327244df896d129e04ac3b3400184b2000435586c9000640da1b8d11f10050da623f83e322150c2e8938f1724d908e60a58ba683ef052462141f38196419a0d7c1af04b506061e883cb06d100ae01585ad0d0e527205cc921010646b2015c0b90b0a07cc84186870bca00ac90b89cb13be26b44ea8989121209841b88181196e04a496585d50ec21cf40fb83fa830324244ea8929061615ca015c5850d0e17942d99083242e166c0c08cb71b5e00bc015848b1f31060611c901b0be20984611812921aa060213fc6430c8a250211cc9c7130a27444d494471ff243b20f9c0b921f6420c0f989df12120984225831125f107ce05c858521f6420c3338239196e07cc2568f3900d6029c2f14239817243ec84186870b0a485c2e485910b5604a486a827f0be209840c092150b0e16dc19985f10c8611fc76e851f19221ea42ba8e510a1a0f844c18367047215c22c3c33d11a106060c085870b6f1ddc59a45878a3e161a0c0c9c3123e25fc0c08e4f06cd09fe87d908321aa16444c2944711b2025413f8ba28b23241448088ff11fa23da2c3c47f0bee3b7437a87a91ca214342d383e1130224541858f0c8b0b164484186870bca16144b789cb13be26b44c4890905f618222c2c59b0b2e161c09485848b2f258c4b0895909a225ac2cb895c8b37241448088ff11f632c447b85978be2190c7264591a1f6420c2cb858512de277c484844b05fa16e22c2c5850b220c442cd85b712d616e613092f88b6f0c440958ad7138d166e04985e28b2f04a486a859112de112c17e8b848b2316142c3896312c2256447e896a8b0f0cdc7cf8e830f62161c1fb8c832825161e4de93cb138d1616477890111fe0cdc17e81368b0743dc4a6427f8d0e16cc87d92170a5a160c65b8dab03e60bcc0b084ab095a09fc4fa80f9164a20322c1c12f025a1a1c87d852d02b2055c90a91230062221c74784ad101a2c946f94581996e056490a42f984e20be431045738302337c75e8cae85a7517c85040fd81fa277a058c2d3016114460c6941e817314443548d570ae602e429845739aae36346ea80b9869202e22b5d0b91b2d149696b81591f2914469b986a91aad134e40e895089a32ee44b744cd801642cc9a144cb813a1c6a22dcb6b028e2ffa225c989012a2422224c1c5037a06dc647441d883a2fb409f8b4a883b051c09e8b6087e7178494742c592d60cdc4ef423f858a28f466a4085883a08fc0428ea10ca2193427d84f72416001c2c0946b07e5107604284fb09ee482c11f867d031214f42a1800713a244e432b888f15350fce022803b0a7a2ca465283c128ce22242c3427d808a00ec530804901ae3cca11fc0850b7e18bc29e853f000e0bdc11f887513ba275c4e8827d03fa284446c833314ba0bd21d3c6450672) (q (ReplayFast.packedGroup 6 0x42e46cb86a121620904121816a83e70d4c01f8aa9001e346c0f9826a86c726f44ef820d938e25ac162813683e70c8c2f381890cce06b49a18241284901a65238147140500fe1a98667001e0da401f80690bca0fa405f8e4102d2117c11a41a18cce062410d81a080d313fc280806883430eb424d40698ece199c05f8068807f0da427f8353001e0f3401f81a11dda447406d80bf0c0a07cc10690fa83e7199c84f8767248e3e849c941a1807e003c1a983cd06e100fe0078353079a0da427f8501007e068478985e508720fa432680cd0f9230641bd91b52891068601f836909fe0d4c007909f03420d8c34341a186d213fc007909f0ece0d4c3338e41017e18142d881a0807f0da427f8353001e143c84f803f03e61a0c1b1c5b11c8107ce1b484ff06a6143c3b386670cfe02fc30281a183e64d0a01fc50f1906128c8e583cd09fe1404328864d0cfa3d541b18cb103420c4404a82b3007e378a1b1d09f06c631fa1b4c4ff0a020d4c333800f1b2e0da41bc80c90736199c28780a723a2062403443699b2e2f0409483cd07de3bb4838841f186625f44bf898906d225e21f7cd9706e3472c3838370879b4fe406490fb20cd0e6609182ce86f3317c252841c80171084339800b074641dc5114353801e1aa41a983790a2a156c8cc8dac86f3003c3548353071e140427f83ef0b0a365c1bc8eb307320c5412e81dd08c210e21ccc5f11106123a1c7c517187228fc5ad4379819a032461c84390a2d0d4e354800f06a60de46cb8aa91a3614541c7826b165e2cb485c4379801e0d4c354850109fe0de41cc83cd03fa3b9424743538d520dc49fc83530b5d0f3600784ff06f21aa41cc838f07d214041e6840f26a641c42128df5091d103e00784ff06f21aa41cc838f079a10e41f485012396103c22b872f10a64dca22bc00f08ae19ac174915f03e5115e68e8267065910e61f48e40879b13fc1bc85010d524fe404183cd03ee447406d849d1f3204e21e6d25f27f21aa48e5923906c601dc5168bad26de3ba46f1438f8d5239a48ae9067071d0e6606680c906e20e3c1cc8842871f145c641935320e23e021bcc6a91782365c1bc837127f2497c04180c90b5e316c51682ab22390dc621c8353a396363211bc77d02c9059e4098d36801f08dc00783530e0a0dc47988f2102ce0f6c3298503227e1c14790816707b6140c08f81650cce346c554885d1e1217943338d9707d202ec22b8065082e0e3c6ed85fd1809059e38285e51a362aa41e6919915f240848fc889902ce40349a583330f190f361e685851b2e0c3c1f4841108ae01921b8caa90a260dc43408685024616ac2d888990a0636fc62f47059a362aa428a87051b1a156c6cb8af9024603ec8fc802519910d4e32886a906a616f48d0867d164e115c55f47d58a26029c2228a6c86a71aa43338651046e003c554885d06e20d4c9558c3f1b2e0fa422b43538d5219f4368840708220d4c7208d9686e3144c955849b187e028c0438456846f08dc1b8800f16a62aa468d87d510063c8440484389007144c8338eec8fab199c5a986510c9a1c1c83392091012062484190770fa90dc611b800f16a62aa46cb837110063c841f48809012e115e22b8d9690072d4c2898ce286e3365c2c28b531a362aa4328864d100617941f483710d0e20240458457a76e115a404c083035a48221b8cd9707d21794333867d234241dc3ea88a506e2115a3eac6670106482420b81391eaa38f47d6819d0faa4162401cb530a26419c8ae8c4c8e0f3bb433e86a19006367a11bc6a9001e08dc0078aa916a61aa40c585151b2e07dc5979459165a42e41a3418b8a32338a007c6a1001e062c3838809187e317c41f8c809013003c789818b0cce1404252841d23a20594784939f00d200940c480a48e0f062c00786a11e26199c38384ff0a02365c3b380688e0f02fc6cb46a18ca2003c333818b0a021a841cd850f0e0d0e6e636839b187d1a860c5800f0cce365c35090fb0a1e0fa44048af9041a0eb4630818922f6117a404cd970f124aac85c84568d43062c0078d970ca2199c27f85010e0e1a8424e87671e720eb4811912915c11d9e2de85b51916212c85f46a18f121a8424d47078cce129433e86d123421a868e8806887372c9c1d6400f8d52062c1f7800f0f8e0c54759400f83160fbc38286a909fe1404007855b18722cb457c849d0736194c65c83ad15b20d54561439b8d523c9c651839b0662115c154869a8737365c109809f0d424f12007c18b0e0a0fbc6cb83e90d52129400780c1017e18149eb8e03277a115a007c4a50932365c2c286a909fe1404793830f1946454c2368b9b001e3c0c36188710aee0d3c5c991b510da02c41cd43ef8d5232246c6813d07dd1c163548e690a2e365c2ad80bf19010de6027870683e72fdc0d3418b831607cc78983790d0a3fbc8e5880886f3062c0f98f1306f243544068321223a1d9c24c8704901b3c4c33383271012472c24e829f1d4218ca404d0d50872115c04b4379831607cc2f3868109323fd493481890cce391a0f9c18b03e64dd41bc8ce508ae35621bcc1f3031614041968767093212741bc935283e7062c0f98809101a07dc958911c901b079c27f85012396145c2d785e91b2e49fc11782252472027c0e982d506c602c2404c1f303160b943b3849928b11a8643886a08ecf) (ReplayFast.packedGroup 6 0x24121ffc123204203ec19080df20450fbe1919322871f126c33e86d08423084409e859a86f31aa428c8c390ab6028c09192fa82eb062c1bc817505ee003c28d90fb26461d0c2f882fd12c2258c9cb844086a70fa42f28f2482eb05d41bc850103160cf433382639262039474f41a18646407a0bac379001e14b40c5851b09d205d41f48f130c9a3c9c0d083330c0a4edc13194130f5a1eac3d486f90ed61d3c7288713065225844b1896711de190c23f90f3098a3df44b44329860a23fc9818900834313a474f93b702060684131c9bd044625aa0d0c5f1034225841c788ee83430cdca0987ad0f561ea437c874f0e260c1447f89010c8638820bac20d001e146c0ba859103420ccca0987ad0f521be47288713060a11020d0c4e9001e146c10681750b220fbc081818b1d3d05d61068379001e14b427f85010a360ca4199816128261eb43d587a90df21c247288713088205d49348605276e078c1ee926b123e0d4c4a28255034651120bac00f0a360ccca0987a91ca21eb43ba816102be06242f386670a5a10a427f818b0c9a18149db81e3086e0fc4223856f0342420c4c58499094612946e686331eaa1b449e28175205506865a681e30312199c33e83ad03420ffc24d8acd04aa098c110856d0fce18340d18bf509624ab42b284791d3111064b089591e22258a1ffc67d03424aaa106c20d13790fbe2f8838f12fa0fdc4b0438f8c861a2c3d587a90e9e1c4c71084c712c6188c86d432983164e94007852d09fe14041944379801e0de4354800f0a5a14040c5851b0de61f1c1c7866b07fe0fba21cc103067a3a7a1ffc33d07fe08cc19885bf140a3e621ffc66b0a4a079c2f493290c5e0394400816287df145c59683ad0ab50e3e0c586a90f8e003c28d86f30a5a13fc280832d06560e3c6d283ef137e272475d896c87df0ca4199837128261de44a643718f521d743568370865302fc194438f8f8e0cac28b838f0ab633f4152870c879b18e49314367982a1e6448f41f38b6e19d20e8c1292731062e0e88b531a362aa400781290a3613a40c589c113be26b44e589a31fbe1d7c3b286af0e961c0474187a109a625bc0f989e106ce2424904826b04c222941908db112510d9e292892905cf26d44a841f3a00a17347b083668317003c29681d116a6346c554815903e6062c173837b84d638a2173d3ef0d524d4c0fb825fa7f251620c5c1f3001e14b40e88b53155205640c5920912462e3a0c5c71116a62aa40c58667031240a483b848b1c8d062e3548b2f165a42e40c541f3801e14b40e885150a2617941f48f250252146c0f9825f05fa0c44477425f86c617c412f89632732258212fc1df0d1e188c1398507128907ce296851307d24edc28a41df866e21ac34841d1801e14b40f981df137a277c0e882fd061a0c441bd41d190ea10a40ac81290a36088c4b5812f14ba074412f866721f6143c173425f938e17dc39d86f5120a11fc4378873130a17747fe93991d36168412f92dc84473aec4e341df83e6003c29681df1382272c23f822305fa0c34188896f06cf24a429289088447272c0ab81590252146c1f7896f025e074448485d104c20d9c2d085a70a1a1d8471487ed0e7a1be43b583cd03964a641118611040315d44848989089608041ff817d0a960dac2ae89d486cf272c0fe86670252146c207843921f60b9e2f283e905ce0ba42e3907d08824aea0e8c5250bce079c7fa93ef06461944326850f0946262c891836703a2478a1f7c2d703fa199c09483ef121207841308605081e17949a1440f881e272a21cc50f081f141c37d898887df220c27f8501065331fc9e642238a1e0ca20efc1f30252003c28d81df05fa088c4b089b7061a24741f78580844704a42f882fd04460bdc87d830d06221644292839ba732247a111c5f12732258a0efc1f3001e14b427f85012322055c0ac851b073626dc42881df12c238a41e687ed18fe072c94c88ff109e10a409483ef242a0ca488e891d224e25f44f4822311e6067c93e86510c9a3294232800087df143c4be83e112821424239928c83bf21442f883370d221eb43d486050df21c4c0ef830518fe23fa1cdc00f0a3605640ab850109fe14b40f9839b0c8617c4094868b0f5a1be43b583ef27320f3412e84ff0a02056442c896318fe24043f08575081e485448f841da4fa2512207c50f094625fc7aa8095128a270c100833910fd0fbe2f88129273238a44b1439b8c8617c434587ad0f521be472887130c0a077c981835390b231fc19b83051201077e094825703be0cdc16e41f3801e04a40f989bd13be27744e387870d5e0d4c184831b063a0dee4b589250a4a24121a9c7af0f4227744ef89bd0c86003c28d868b0b2a19d20f9c00f0252146c0f98353138225bc4f089cb0b9a11fc28386af0f423d84494852512120c7453b4353801e0d4c1bcd36f26ea14949b94353801e146c094803f06a50dc664f89c286d30e144fe41f383e627044f089cb061211fc28386af0f4229da1a9c5f106a507ce2f881f306a726dc4df85cd0eb507ce2f89399007e0c244e4403f8c8617c49cc868b0dba2722007d333001e0d4c01f8aa91a3607cc333826b031236b40f1919906d242e46cb841d187e42c4120824302d10da6289849b147e308a0f9cbf7007e2aa40078d1b04d6078c1a9818916a6199c0f990830a26)))) (q (q (ReplayFast.packedGroup 6 0x247412cc91f1bc63aea0f4c90112fe36944e14033806607a44f089df0b9a25bc184833312a209cc36682da841309cc2e683090c720b243f88f6c83d300cc199820912d62584415896d0be217343218e2f0f5a1ea43b586ad210e244453b93af1f2e0bdc822863712ce0e047d3819712ba07940f4837f15922f72104c0330666096410489bd05f2275c2fa8da9138d0be6104800f06d10826184803306661b743e140338066146c104896f13c20c244a886cd1396372440e4209861e0be44b585f126e6082217cc30f128600cc28d82f913ba275c18485f50f32271a17cc30f00660be44a1851b0be21a2c3d486ad06c30c2453b430f8066146c007830f12d625844b6877b0f521ab41b08f9712cd0c3e007830f13ba0da64a68309282218d41b089d0861f003c1b082f904fe146c2f8830f0d150d862c49492861f0c241b842f9929e0cec12c40338066003c9b986a905f227044b789e112a20cd469b8d691ac60cb419584b9096e357c7708e1d0c6a2c6217cc6a926e6248c6b4825904fe16142f885cd0f863de43d486190e261ab46d3820989a21b1a0f9c94521ee240208ec7a90d5a434a059c637041100ce00793730d520be480485ff023a19542ba858b0b1202c405981f30066277c4b5894d0ba627420f9c9e1126e0962019c033138225bc4a889d5066a18d46b48d63096e3b82019c5cd04fe17c40f9863512ce0cdc0198c91120609747f2411da6e6003c1958d590caa451408e93891b2d0be6354800f0cb107ce2f8827f0b9a3de4a1891090a461e7c3b587f70c1e0974230938e831727844f58998829b14ac82586a2828b272428e8996807b0e3c5d2400f807a3d3c00740bf9f822072007c00f007a14ac009851b09d226f44ca89c713ba11fc9f083e3062a1d7c357874b0f42327c4e880bf135218dc802836109262414077836b1f4e249205fc31527c21abc3d08c9f13a21d843ba81f31e4e3e2c2ba879513ad02f631f82f8807b062c05f81fd007a199c05e8aa91a360514484814d13be09ac130885d255505360c5803d017a05341ff80bf028a242468d8aa90cce003c4ef826b04c201940538dcf1f22105c208852d0bca117c0138df9061e40341f99460829b02fc0a280bd007a062c007890912de078418889ad1a362aa428d89df04d60984296851313961b342f28fdf091e1d8403286f9259d051605f80bd135a00f40c5846507de0514814892901de1b345f54145817a00f405f8667001e07f429690b90a2502f605f803d0316003c28d8501017a24240a2852d029a16041a9836886f30fa479243699212277c13093ed093627c407c414d9382272c23f890913be0984188866703fa25bc0f086cd081e43ec2f283ad09364aac3029428828b199c4e0850f1396262423f8ecf0ec21d9437c8e83028a0cf4131414592de1b3498940bd817e00f44e0818b001e146c0a293ef13961b3405e847f1ef61c620a2c9c10a36129428789cb131211fc76787651d0602f42928ff5064624a44a88651061a0b240c740bd9396134c4b7403d817e27040c5800f09d2278401e89ad0c6e11ec28a80bd12120c7479a879d0e9612540768c23028a0cb205ec4e90a2a26b423d89e10c6e197c05e896f0a4a24a481080ef12a2290c3a48494817b0c244a883351b8100f601e8501017e27840fe89c10316003c28d89df029a242418e852d13960de41b4849b093a02f21b4c82508fe24242e6888301260dec1f4836913aa327c3cf87970df239c464c820486f74af4714437993c2272c23f8398829b02fc4ef803d13c2062c007814d0a4a1aa4494936f0ab6305431c895101da1e74164826f201d05360c5803d001e02fc4e0814d093607f42f186cd14fa0eb20a6c4ff0a02278428d8379012627844b7830913be13fc28d898922a20dec07689cb0d9a0534788437b98462b3410d92ab0c1a1b342ad864d190900f60c584a508361b4405f837b1212128c24c89e103fa2704007851b0a2e272c23f83990cd611146d185e1224200f43194445938207f44a8864b08fe24242ed89d50a7220dc7cc892888370dec05f89e112122704007851b0a2e106c203852d139611fc7928399939625bc3668f7b285d0dee05f89e1001e0dec29289290c72254413789c10c96146c4ef9087105a272a1bdc0bf13c2003c1bd851712de0c2427f85011382220c28d852d0d9a272c27c847f08da141c03b86af032a1e8464f89d486f702fc4f084ff0a022704007851b0a2e0de64b783091106027c36689cb00ee11fc0ca850713aa1abc3d08c9e817b19ac05e4175888a29ea05fc175017e062c00783791a362aa429683ef06f50de628a814595520514354855b073230e20a2c5250d5240842ad40bf86f2199c007852d02ea346c554818b08ae11cc1f485e5091e02fc79886870936194432683271f2218140cc81451fd9123e68d8aa915f2048c8fc82cf269502fe1bc818b02ea003c22b84730bca346c554826b0cce14b430280bf091e1b4403282f706c609841a788ef120204dc47f448f8822373c1e391a488e7346c554826b0cce144c053849b187219443ea885c88af199c29681892172115a232c1891a2d117e328867d0421115e0c485e70cce2aa4289885d093618149624379801e14b40ba8d1b1552062c28a83790d520fa42ad8c3915f2048c8fc82cf013a450a21bc96b0b06) (ReplayFast.packedGroup 6 0x7cc48e86610646079c13f894104de072c4ce901b27420c3404a928c83970c8c0f3894104de179c2f890fb251a0ce41648ca10f560974384822f0582474419e93d4819f00cc0679447007e190c49289c708fe072c4828317041a17940e88379274d07464e394470c861a2c3d5870903a2253419c84391fe108364e3847f0c8626147c283e10dea3d8c2d093a7104a4b720e5c661129a09bc0e589a90c7e167473141cb8646253487d87df1309033e32185f1019e072c1068de311ce247c345831104c21eb49cc8f630df2169c98d420d8be20834111847f1dba1eb43d586f90ed61d2c38082e1062e49f41308e45127a15d478e8f6306d6169c7eb8f0d12910b8647d89b511d9072e06785f10c86003c0e58de311ce1a2c18887ad0ed61f842ba82e1121d072e0e58033007e033c007820d0a1e0cf49458e7522663a7a106c5f10b2249f449c8a410445072e2f88129073604a4019803f019e17c4321820d0bca072c34587a91ca2088c23f850d07ba0f8c79288f924fa24ea111c41d1201083609480cf0be2164493e93991289033e2f8803f00660c8c0f380cf203608349cc8129264508364cf891f128a03bc1868339067a3072067c033007e0c8c2f390fb0d064c8c0f385f102524b0c9cc8859123e2514186833905920cf479d8d0322461ffc32791b903a60dfc8f140958f5618fc0778a370f1500fe04a803f137a26fc4ce8637019e4eba01fc095044600cc01f820c84e304a4945420d841a26fc48e8095133a26dc1d38940844727744d487a7138d08361118eab012a145435483311aad02561388095137a26fc47f831d14ee033e3cb8d95251a250204ac64304e202544ee9447120a176c18e89c708fe3e1433b40958066033c01fc27704e24dd49458129025e025401f81cb867a07b428d8d971c520fa49368e4103964a62067c271019e26f448e81f391fe49f44a040cf8d5209c475580330c86033c19e81f30be2083217cc7610ebe1dd42ec89d31e4e3e2c2ba938c83e717c419e827f0cc207cc4a789271d662724345847f0f5218f472889d3070a368c793855507e64484a15830b02524b544cb41f38be217340f9868b1c460d9a0f9c5f10a36365c6f18df706320fa4714879f1c82097496640958be2190c28b8591014a07cc4bf80950d522e9a138c03304e20b6e19e8f9485b3354462c84bd1ab109c69b780cf044626fc4a0891d06720f32111d36f019e1aa4019866b12620cf411140cf93ba511c4e380cf1299088e13f936f0be2083485c8d970a5a1a2c6b487a906721ab41b3894e841b145c0f98d67067225120f9c51f0f3215c209bc6590caa076c8d991451dea058c8e88ba4817b0b249cd4033817a00cc4b781f312c225ac2f889630b2e4e640a0896312de25842f88f6307c6256c1ee85990b4e190c268868b0f5a1dac37c85e5276e23bc13087e104064a5c309857502fa024c2308e2b084244bc75b40bd83e602f44d689df05fa272c0198137121218242e8826103c21b344e089a3110221f44a88335103a4c1c56a82f90e321c8435783570a160b2c2cf8e450c260f14956413793960bf436689c1134607f433385e7026e40a4289895104e60cd42b58a68826f26b44e582fd0d9a27044d181fd0cce24a40778303262a04dc4ed85ff26862fac33e8be4826f18fc13886650a76191c3d286bd0e2a1bfc57e8f2c817b02f417e833706c61f0c19b87ad0f521be47288713065102f605e833705b102f6019820d03e6190c05e9029064a0bf419b8137133e4e840f18e25138618ec9ce8624817b0bf41b180bd05b5083601981f30a260bf410683070b220cdc1118ad6860f0bf4814833705b60b6405ec3370be2190c7188b0f0f5204ac05e899e85f31e0438986f7060909662e787da817b11ec05e41f383e6003c019896f09a225844b1847f0c8625ac2f8868b0f5a1ea43ba876b1ca2110487d82f704b223bc3f08575126a0b8695f806684b343ec4b789610c8619843338189064a42e4488895b04b225a47c589670c7a24d212cce3b0ee642bc4b342238eee025409b897e83e70bf40f9420f80c61a120f9c0330cca003c0f989c113be2544139864b066a083c36689cb262211fc38b87150e320c1c3b586af131243ec28784b3064a275448485390d661e2c0ff85490b3e3912107c03303e6254419a89c10c9609cc332892905921b344e5931108fe1c546da85d9060e1c2438f89d513123b4c1ab90fb1b463c9c7c581a304ba276c193820f0aea4f1417c41f38066248c0f982d904b2088c13f85f11c621eb43d486f90eea1dac728871326060ca44a289c503c60c9413990570702270c2bb8e3b1c86324480c899084b3096416cc27f137a25044db8e311b42207212cc2590447161411142598bfe402429f827f0cce38c43d687a90df239443899303065225142f381e320520c9452f82730a1e415c4bf825914760fc43198887031a262a12cc9911b2e1f6a0f9c033124609fc1b48259061e09c40f982e1138d07ce13890ef0e1217c47188b0f0f5204ac3898945138a07cc16c8ca1288a078c2d3825d03463ae49e2899086d326f448e89b70be204ac587430f84fe096413890ef0e120c3c2d085f105b2271c09593ca861f09fc587812b128a07cc650944503c6297c12e81a3278a211a17cc9c1139611fc4cc8d9707c61e5475f850c85b7)) (q (ReplayFast.packedGroup 6 0x7cc13b8f951f32241c2e882611c8a184c2ba8461267e3dbc1b290d1091604b417a40cf80660d0437e851b0a7e145488185cd019e09dc7ca8f9926ea29dc0e8879f0f2e18dc37c8e7101d63f7c70c8ee71b3204a44bc88f90b4e0f742cf82f504c2489410285b308c2024c21140eb80660d042fd937514ee1e7c3b586370dfa146c29f8515220619a40078991120217cc12c8e45244a25fc2ba84610cb64cfc92e8f6f06ca3534868848b025a08ca067c0b326de19bc09b81d10f3a1e5c3808e71136a2514773893a808700fc01991030682010c4de89dd138e26549f080bd8d5e1e847e38785124a3e544824043807e00cc8818341008626fc4a78997017a2764067892704ee180c0f68e73200204a40ab818b04b63c8c3b040cf8066440c4cb89bf072a192c4e4866308fe02541378e910ec20be439f87d9130d02f60199103132e17cc43d83410a7e02f413b8f951f32241c242862109061744094812f0062062c3b0876b251102f601985fb137e253c32589c90cc611fc8818997012a249c1378e910ec20be412c8986808700fc019834100864dbc7ca9374808700fc01991030682010c13b80bd0c0624c40f68e7320023e6428d812902ae11e412d81a314ee1e7c3cb87751ce2141c4db89910ace271205ec0330682010c13b85fb289a1bf46ef8621140a04bc0ab81af110d010e01991030682003c0218603126207b44f88e730a36173453b879f0f2e1cfc73880bd01d6214448e8941131e0b2413783e31d2210ec284847901da04a4256942b05e23c6c28b40bd8b9a26dc4c889c5017a0e542bb80ce808700cc88183410bf6513437e851b13e207b42e6853f14ee1e7c3cb876b1ce2010c075898f0be60f8c12c92890a1225f478d812905e1010e3ce87010f3e1dac29f891f1322251416485f304b209bc944897f1e363e2c4808043138503ae23f850527c2168c48b8201127502f64db891f132227143a28f60807f00fc0199373028a02f44b5894d066a1b0205ec5cd017a25844b1895d0c6e4d1c07540bd8b9a4d1c999851b03a218dc9d080bd269e26da01fc03f028b25b44e4812b0066253c40e87190d5e4d1c0c540eb8fc6256a05ec6710f2e39c409585090a0e169c31182de807f00cc9b9803f12c225ac4b185cd10ce4d1c4ad403f806600fc9b993330a3602f44a689c704e60cd47dd40bd80664d1c2e680bd066a051205ec033268e003c999851b068603ac2e6851b0cea1e7c3cb86f90e7e1dd47388db5017a0c1430b86190c6a452c0f489b7138a26441ca87d881d7180c334944d0b9a19d43cf87970df239c46da830501d604aca0e8fba81d7173433a87971b6a1e7c3b5853f136e25144c8890104e6192c7de85f304b204a4944897f03d2424441a83ed07d6222c23c8a31185a03d407541d1933a267c433898c831b24749a68918831702541064137923a247c3f18916807f00cc9b09333268e146c01f89bd12d62774492894d13da271a01fc137007e25844b6895b12c6173431c87e2807f00fc4e4894f02562074744820c807f173401f8145928a2504433893a826f2474493891f13d6245a05ec51b017a48644db812b217902f62e680bd0fc627141ca87951c76033e3ec857513863c9c4bf40bd9512264204ac145137d00fe19a8208806700cc09b81d1007e00cc06781370316270405e8929061a1794007809506f224a44d689cb138226649f0875f0e020b9a04ac9290bca143c4a8826f05922424494833d251650ac771809506d61c0c4ea40bd92520c3419181e721f60bcc4e589ad2036254413680ef146e192c05e418b807e00cc0678137125217940c589ad22da0de4077830d1b2e14b49d58c250cfa31120c5c03f006627040678137031624244ef82610bca3c4c28783791b2e14b467d8d93247e37cc383418b939624a4186832321f626b48b6895101de28dc325826f017904de019818d264200fc4e08033019e04dc09489cb08fe2784484831d0bb6277c53b818b0f3e1e5c1f488250ed639c40ff85070b3e146c30984611c81063601f89e1026e24242ed80cf138200cc49489cb08fe3d843cb8e7127c22664111818d13bd088e2d289510403192c41b418d87d2278448485db1ec21e7c37c831d104a4a5c7868fcf012627540be85e11b4614544d6842506d63dca09bc03f006604dc16d8928826f033c2f4803303ce00fc4e0866b13962544325847f13c20c6c4ef85cd031620dc6fc90cc819f00fc4e08033001e272c23f8223019e0744100818d26460cf409b418d93be04a40c64201844600cc01f89df001e2704067890904c2112c4e5847f0cd6063409493230cfa4fb45b7833d1b26098a0c6c90904c20c444c489cb07c2173c96387610e7a1be43b592dd0b42080472240cf939611fc0fe88830646179c34389510a26192c117892904ee4b5c431812f031a033a117c95113960c34164932303ce254413786631312220c094812d025e4b0c963817d0ebe1c042ec828f13aa03b4a21888700620dfc2574223807e003c01989cb13be26244e085170446242422586a904c21532111c9e108fe277c2e786a91656362c18a8fb11aae1e5c18f8e7112523c4425d883712a108364df89c9287a265a0f9c927129e26d44d54095870a4a3a01fc033007e02540e8c3212561072e3a09038819f221c7cc4095819e2474019803f137a) (q (ReplayFast.packedGroup 6 0x24f44a8893b128a148469e420b84b61aa20e6c64f0ab207341738dac839b08242eb810d07ea073410485d7013a078c102879b021e38449dd8efc839b12d48bd8dcf222e08dc0148bf5036607349dd83ab0fce2ef48f792ad1a9e10bc5e442059e8a2a9c3cd41a1825a0962049c20b051d006e007852704b61aa433e801b012605640d0916d1bde37cc87d8b25051506860498153001e056400d825b0d5219f43338527040a144c9bf846f090213dc4058a650342138c34b835d214641dc018808326e20a3e1478c1e8127006c007825b0d5219e433e86670a4e024c0af82050a264dfc237848109ee03cc27182bd03a206247078f391e7a01cc035865b01464b14014856907550af61618bc6840b006c12d86a90cfa43ec12d800f0a4e077e494890f122e246448f847d040d05de4948917123e24449d3807e8127006c007825b0d5219f43338527012644cc0b990fb26fe11bc0b191d101e703cc0a0814b16b903ce5c0813f18ed024e12d800f0d5219f4049851303420af2049c01b04b61aa433e809326464dc2049c25b00361aa433e867901261044203825b0d52199c079918d1d6a003c0b1810f1e8a063c1a68c75027a3072079d18d04b6003c3548667096a084432887fb02ba45ec12682df0ac2243a049c25b071e1aa200dc25b0d52199c079817301260cf418680f30a26096c354866702e6024c0ac838f080e104420b86790cfa096c354866702e605648c682350422058412d800f0d52199c0b98159231a0e3c0af851b096a1944327820905be3d54077801b212217b409e8e6712ba077c4d6401b806e0b1c199851b096a373c88b8301234a20e42f6824b1bd6006c5da8449178e04f43f391ef18f105ce38e81012042273c98a4093861a096c00786a90cfa05dc07985130cf2199c102812902ae054c0978173082e24c479d81ed0c6242c42ff809304da032492f923f047a3f6413382cd0cb613f427d85d5103201da166c64d227a21a4271426d83da3cec1288d9b0f06384439a409384da024c163864f0ab246e4166829519522692166c0ef0dc6208a14ac93d067226b20b9c2ef2246003c29386931e760a0431886510bae138c02a817311161ef4210822f17820942111c1890445081612d86a90cfa4c8a0bbc0f30a26096c35486790cfa05dc186815704b61aa43338205010604e44199076840b1a4c1028281869a0512102c00f0d26428c0ab825b0d52199c29382c70bae20cc1028e4708f208bc1288f451b262f0414284cd02fa0dac49982718c7e03bc78e9227052908be0e68e1682ef03cc289825b0d5219e433e838f082e1044203830d04b61aa4333918d05c205dc75a821082ef063c8c6800f096a2ecc0b1811109ba13641388633050247140bb8bf5045e2ef41e182cd23dd0b8612d800f096a194417081630ff60b9e0878f4485c3057417082df85be307a170c0ef126604f463a42df97ca2f6c7758c2085b71c441d583cb1c2613343a38672846730840a38b8281e7096c35486790cfa08cc16d833d001e096c27b848102be138c35490fb0cce149c76b80f285b7096c11986a9067a0af2161c14102922fa2119c00f0a4e096c354867d21f6202c27b8481091a12d4119892d22460bbc0d0913309523cf407c84e30cb647a4991812f0ffe0e941ac913d0a8a0c3423785d50b0e301c1e184f10ea21d4c36a86ed02160ddc62b41a185de43ec53281a1058313dc2408a3304b304bc0b941a1834243e41c74233801e096c27b86a90cfa43ec24086790cce149c76b82bd2266138c079c2330cb63a14a0c863304b2493407988390ad24c3c52442338c9e3cf4119853f1c1d0af600784810cce3b5c27b867d21f619e42938a650d2e127c7238839057a196c819918f1a5e49cc052838e857b19e42eb838f1d92028c5498b90851f051c5c0428ba6fe301a143c0830f6d09fe899913b09c109c614391c5231a18ca086c10101fe4084086426386962de212dd331001d09661e790d684673b5c32d85d7075508be610828b1959088e0f385e7223e3efc2e3420d819225548584143828631f2104c06d172108169a181570bd23d1c5154143828630a2100c1250a0507fe61d8147173d07ce2eb865a83d3163c1c141d1814a4f8c05341af98d204fc5b7418d98e2305a0c5c14102962d5a0a2d26116e504de24d82e5171d03ae3cf86f92635033e2ff8256817b17e403fc12b07c6148403f40b3971604fc63e40ad81621962055c6430a3e11fc30a40959646518203fc2fd0d1e506c0ef4043862a02b2019c19728ad003e0198f4f001d00fe56d9304801f00cc01f83412206010c00789bd13ba271c4d48995017a3a02007c033007e010c88180cf001e26fc43b89c91356268404a899713b217cc77383e30c8e0e543b0875f1e5210d439f87750e9e13ac21985670f2a132430581bb24ae16a4364807f0155003e01f8043019e00cc8818341001e173405982771f2a4dd4075813703a2215c47c82711c3504de28d8e7281d7197c4db899f132227144a2890108f618dc7ee85f30a76191c880879f0f2e1af42ba87750cb6159c16382bd058502ce2e68033220602cc9b786710f3a1e5c3808e71031a03ac2e681d1136a25043f1893a81d7267c4da8944819f00cc28a9103068214fc2fd86fd0a36033c4e489ab132e17cc77387610ebe1dac12c8701130e) (ReplayFast.packedGroup 6 0x5045f84263949a04f45424259950a04fc504423f87720efc6b6423583a23c4c07f40cd809e13942708efd0c5218b40664211819208420f2c1e504fd089e5388a5715ce3bac5714211841a4b1207fc10101fe01ac8f541f381962c02086d13327fe04320f4c3f91541051659f814483cb12040864199a7fe14520bbcb69028e2ff209bc213044e171a093c4e500aa24fa066c0bb08a207944d7408f883e222c698404180924f7a00dc01b001e010404780cd024e178c56080cb226604dc27289ef02c904de06591330a4e37a409b4127810a44cc3d98127018e27bc92881378bde03e424484e2824f44cc0b285270bde279c79c40cd811e006c0078c23010a010400d808f0936032c611825b13ce1aa433d80cd0c0a049c2de84012589049e9db8f25064d0336065909d219e07ca047c0410036096c3548667011e16e411f85ad0bca44545928f38811f003c12d86a90cce0104042808f226645b43d984810746391a047c00f04b60214354867b0cce010400d8137064e05dc0c4808d011e020c919812703d2428c237882f084a033411692430412196a093c32702a22e3c9db846f024e20bc066808a826f003c40780850cce0ba419192a70b9204dc04581990f660e8c24382630bae08243e48475104e07a621e925083334a9c0458e29024f003c847818d04c5010600d825b024e01040cc85e28083049c020801b04b61aa42dc823f0cce16b42f391151b263ce20b9c63109120a1a093c0410036096c00786a90cce021404c8127071e44cc0b993ff0c0e149c79c81211b264fbc12c92c8824f003c12d80850d52199c00d812702e61204405860704da30ba093c04104b61aa400780850cf6199c09381d7031a07a40ac82e509c205dc316808f046907a60078041024e075c0c6825b0036203c3548085013223cc5c781950a4e075c32786a90cf6175c1048f1904d638ac19183451b860cdc07e4195a84a05ac0d69290831b043c16a4127801e096c02080850d5219ec333865b031a05640a882e5024e138427283270c5a0f3c0ca418d8036010400780850f26026610d87690b824faa020c01b04b6003c0c68041222a44cc2f1911d1bde45b46f9848127fe3bcc29384ab0cb640cc87d86a88083003c04281e90036003c108848109560dac02280411e7a279c70740418422006c007848109560dac02281e92266138c9ff85271c26202c0c6825b0cb64394819858d1b76383c319907501321aa4020867b252909b65258e3e842307a44f3817283d3003c042818d0036003c407808b11e612d4108864f083218340f4421199ce2de20c6c25b00360634108819998461aa40cc80ff0202009403590831b9d066687d908303a1063600780850036096c00789e70d5219ec0c6913302e612049ff86070956138c2938f3907920d74709806b0242439432d83890ad210140cc418d8422006c007880f031a193c955800f096a2b7c0f4c86f135221cc49280ef187607a4620418d8422006c0c683552555084600d825b042208fe35485b90bce179486a42118106006c12d86a902ee0b944048209047d06561208c7f00424e4a0bbc1ad064d04463aa86b909da012c0238bbe813334142f486b114ea3f34210401b801e006c0bb826d0a2612049ff87f304fe04440878a65032a19f404c90d5014e4af41048210832b05dc28b409986ba27d48c281952886401c04c803084db003c0bb801b04b61aa4289866709024ffc27b827f0222299434b838f0582391a134c5d710e108ee8f7932b077e35ba10ac215047605ea126c3c308ce3a7446f4243810604e4010818083d307149954181a14624fc088813882ef05dc00d818107d207a491c8e4083d30604007801b04b61aa433e90fb021a19e4333817706a618148be93428303096c35486790cce05dc0c081e90a7e17fc10581ed216107a6007801b04b61aa433386790302101c20b8177010619f487d810d03d206240f1809f267a41dc09c833d1e76448c94d86310ffe2af41cf826904da05ac126824303be0c342ea828901de24f2136c33d021e053c63f826c84d31944102810f127d07a6041920900de016c0f4833d02a21c4485183ab159507a68bd8083224a20cc13686e0839b13f427d80768303096c354867d0cf205dc00d81cd067a07b479d929b22461ffc3de81811fce414c563837d2165060612d86a90cf2003c00d81770cfa43ec0e6833d25363cec3de85ff0ffe22543189123021a1a4c0f485ef211e43a40c081b100ee031c12841e98c62003c00d867d21f6043412d90b303be06841868e0b0ca20a020e6c00f04b6006c0bb86a90cce19f433c90a3041607340c481e31fce41dc9a1905304d2099c120813903d250940878d1c841714fc22c41cd913a096c0bb801b001e1aa433e90fb021a19e416d81cd0bde423c87482d5041622920e6c00f003619f487d810d0cf2199c12d86730126133483b81df080604e404481cd02a208d427288a50ca2082e1aa8144839b1a84349893301de2ebc22941778036003c0bb83e9041619f487d810d0da21044720417784b6526c0bb418f8672191475690f482ef003c00d825b041643ec08681cd0ca24c8c0bb830d031e0966145893512a201fe4a6893b128a17c403f41cda646003c105801b21f604343688411057a105c33c825b02ee0c3412c81cd031e0a2e164817684b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2964132400b8d2e14f429f800b022645f428a867d0caa19640cdcea31e91044e08981890ddd002e34b862f0a7a150c005820b0a2a144c0c4867d0ce64824036806b28ee066c6ec865a8417002c34b8953231906c6507813d1415057e110819a814316fc317869905ea30da005c697008a0dac31685ad0caa028428a81890d06002ca3b92088143195431686c3041606248bd82150142149ca0c84e302be20ca050c6550cb2076c10582150d8606248bd918d0c5a16fc29f8543043a506429984e303623d2c01280a11929087632a865904160854361818922f614f41d08ecc842b1b0c0c4917b0a7e150400791e51d9a14ba105c6970a29082653f813f1405081648987e9144907ee0f881fa822301141b58a992302011401d81111fee1b245908b13230e28820fdc04506d62a6401d92ad162640d411d41f18096012452841e793fe052c57241e58b7e51dc3cd41df96a64b6432c41d78042017407d41b5826a419470341ad802e027428b41a1808a0dac2de85ad04e906662da85bf02c209520cad017216906360ac8faa831712a42048518830301141b590d5254e0baa07fc1d121f603fa09dc13b16f905ce0c592ae82d715ec303916d15ed050e5f3844f04d904b68fa814102922f8a087ce3311b103be28b84cb0a2902ce16680b281ab29e409f89fe811f009479e84ae80c74ffca2a87f3079e0a4200dc00f0036018c04780c5810a13dc71b408f80c6023c00d800f021a02140fb800f0ec6018e047800f051e03bc0eb818d0036018c06280d50caa289c3418dad02aa065206ac063011e003c14780ef03ae06342728055019a006c086810f09c20a1c31880890332049c0c0911503e208541984063811e003c14780ef03ae063427280cd003612d411b816b1bde0354333810f1b6e1954270862d090e0684173821d034e018c9a18513245e15a41fa8efd08521924126827f174103be007801b051e023c087810d019a03bc02781430caa076c0c684e509c236dc318862d090e06840b981550112049c0d6818103e204b47ae88290b2504b68538667025a144a0b9c08f019a07920a1c287029e06649a9410fa7fe06d4a2a40ef801e023c08680cd051e006c0a180d50cce19540ed818d09ca4ffc270816b0c5a121c24481a105ca0b9c03181390bce144c35893430aae48bc85940d58036003c14780ef021e4514a2a808f021a033406a40ef8286003c047810d019a06640b5890b22290336047828f0036003c066820920ce03bc041814f02aa139427081270caa18a43168487214607c489190a727f204b66ff825281df003c00d80cd051e023c104812d048603bc48593f9034e043c134825081df0334147800f003603bc0fb8209025a419c0b98514825b48244048fee819b023c147801b019a45ec09640cd851e003c04780ef0036050c2ad91d102e617a42eb84070a2a297c32a80cd036b043c8a24143851e023c00d812d846e076c32a40ef851e006c16a800e811f0a3c00d800f011e03bc6f7812d0412039c904814303420214047828f0412006c32a81b503b609aa0dac0ef011e0a3c1049209003637bc0ac81e68343383488a414381de023c1478209241237bc00d8331050104b6047832701de0a3c6f7801b05020824904400b8cfe002c2894109a1460944105912a81df03bc007801b051e04243358ba50e3a04847429454821303bc047801b02120c9c0a14109801e023c147801b0e3a0484a2a8e850cce0cbc44e8af081df03bc007801b0212021427b8e370511042600781090036195414781db031a023c8bd833d02c5042600780ef011e006c0848667064e38dc79086551b8a120473684ae821303bc047800f065e308c14481730a2d03be047800f051e006c25a91331e7a1c740908235004a373c06584f728aa3a14335832f113a089a047c01b011e0bb40ac828f1bde2e4c007812d1fea083c29485270312179c34180850342144c32a866726860bdc851815702a60b1c723822f08f2135c0f38bd30c9213341b5893303be03bc1388bdf180230d461e81fb057e06d408441e797260d3c04b41a18cce1204723412d811e003c176828f1bde006c140832b01aa039e09682c114c9023e176801b011e199c7fa81891855023e1768159051e37bc007801b01ce0824833808f010a4fe40b9851528b105ce2409110811f082483381e7025a020c0a981591bde149c8918173040a01740928ef32222068428a85ef011d039e176800f00364c04195936101ce12245778af10c650bb60078527051e006c17686671fea179c0c482d50bae1a0c10780850caa076c8a2818d05de144c5d28213082e08848588fa50bfe3d22177c4811e2629948198ef285db003c147801b05aa129c5d2855b090213dc888851685ab1c74090914528a9079600d800f187207945d24143913a050a147c28f00360b5400742e785ca0c9a170c68305bf021432c42d59e0219640428e36859b05040a58b62851f0b3414783310436003c00d82df05aa4d4a16fc2cd051e0cc410d800f00360b7c1738c38859b003c00d82e105990ba687e82ec85c3003c00d82df05c24c8c173cf0122d90b8600d93611aad0b7e007801b05ab3c0428a42cd9e020b0e28a81f6851f006c0078f010a2a4d62145d2390501006632280188513145461142878a2a126a140cc0f0e5d09fe0a38c3c84db) (ReplayFast.packedGroup 6 0x5fc1e385350016193432985bf14a61fbc64a40bb821e2c5204ad13b0af5023e005812307b6194c317853d0a7e023c0488503010a0aac0ea94608123023c00580f50f6a2dda047c00b008a0dac89d9021280e0bac8e883c6802f002c317853d0a7e005c040c0950035005e005864d0b6a005c8be86c3010a01e60c68bee802f002c329862f0a7a150c0af800b0c9a194c2d6801705c23c0403c8515100d005e8a3800b0c9a0f6c2df80170a0201e4789852f0a620f1c21380c301022ec43cd4079801647441e3947720ce043c3a64017801614f429f8d1b28c1002e005804506d616d42df862f0b5a14fc2a18541019a01e400b80db02fe024432c865b011e21241ec810500be01b4038908f03aa1f2411680311be61f5c15587b31f962974385408f8c5a0eeca0c84df001e4a1404740918016005c0bf8079019a14fc2a1918325b2469c24681e72256460404880bb0dd6035430e883281ab01141df862d09c2066c42589ba8177024429f800b002e37bc168853d11190246005801702fe14fc2a1912b2302011403c91a703ce0efc8c18fe325b21234066803b0776024437586ba812316d431685ad0c9e506434e868309be07f49ba800f229a2baa00bc079019a002c2de862d0b7e082406a8175145e02ec33e85170a2a19cc24680ff0cb621240d9908f039e043400b80910ede3be426f9284821b01141df862d0a7e150427081f123ca26ec0cd40ff8b7e16b40909183054a089a05dc00b0b6a1a7432c82a5003604346ea4079819a002c3168079150625dc02a94411376214203cc0cd0016189c03c865b017621240fd81d50c0e466407f40bb8c5a044400784df09c2506400b80bb077504463168111002e4a1404084df07765062088c62d0a7e150427091e5011f26ec4674079843a15440b5808f0016460c066862d0a7e150c0bc800f096a13848959199002e11ac2468079010204420bcc5bf0c5e0bcc022853d1d16299c3878a8082d7087400581210c5a033429e853f0a82193c10a816b001e137c1e783a1075505ae0058fcb02d5023e10e862d019a002c022836b160e5254152808f00362a1c0b586550cfa3024354416b8c5a13842da85bd0a7e150432791e50d3a11544dd81fd20b608144c740cd801618bc06681790332196c0d0816b035a145c3398849227e07540d441ad8c5e14f42a18189285a44fc0d4c2ab1be505ae06d862f0c4e14f42a1860702d6075c07d82ab00e601c4a168973233506860cc865b00160334022853d0a7e0684082884928ee44fc6f482d3036641ac1fa818d091a207c55c834f15e906860cc865b00161964066817901b601141b585bd0c4e16b4210892f0c0e44fc07d4199801603340bc817f0b6a16fc313853f0a8604848c192d91bde469c246860705a244ac8c081990caa1bac0f39479008a0efc06d81b50d3214c425a819b808a00ec7fb41998b7e18bc2d6864f0d06145c33994771d461ff468e82e90ed905e606d916913c6404c2928b50819b05e432c80cd02ea28bc33e865b001616fc31785ad0332041489f86a90d321ada0ccc179019a05d432c8a2f0cfa0682066c1790cb6002c31380cd0c0e466407f8a73156d03fe022853f0a822c7c53d8a9515a229841df81bf20fe035c36d827d1d2e12d48f28b0a819b05e432d8659001618bc29e8543019a062433e942d055603fa066c1790cb6002c317853d0a86066c0d480cd055640aca16851501ea1ed40d68163112606620d4c5bf0c5e06a20fdc41126c9066e0bc8659001616d42df819b0a2a03d43da81fb0d32026412b41fb82f21aa432c419b82f219642df862f065607ec17a4179801616fc2d681212306066c10e8179145e0a9433e822786623d14116421d8016189c10e41798336002c2da85bf0a7e150c0bc81890cfa45ec07f82d122564fac12a417990ca002c0cd8227019a145407a87b5045e05e4894422fa6921aa2113c19b0c9e01141b58a990b7e18bc005822705e600ec29f85430a2a12347e5912b08d607c42dd86bb15c9089e090862f054a2cec0fdc6992935066e00581fb033628ba0fdc00b0c4e07ec10ec607292a2ada0fdc00b041619542df862f0a8607ec00780cd1152145429382a501ea145ca0c82f30996411457741fb8016082c0fd42158822032c8c287fc841716b40c48235054a1a0a0fdc00b0b7e18bc0cd81a985e63a2c2df862f05e616ec537419b8caa076c8d9415f96460abc0af82ac80171a5c022862d0016082c0cd8af7163e25dc2708a45164e298424884bd1339066e34b81a922fa254c29e86550a7e19640cd81a90d2e01141b585bd0b5a108428941a98416002c34b862d0a7e1504089897709c2003c0d491e50762195421483bb192e47441fa86a9229e092423581fa835318b44bb84e10d2e01142da85bd0a7a11544dd905b137221444ce898f06da06a448980d1143e289450e8a0d1d822882105c00b0d2e18b4361918d0306044c28a81890cfa45ec32a83bb0362506448984df001e2302005c697008a14fc0058af7163e060c4bb820b0f6649645228a611616124425f800f119103c624880f08417002c57b8183030225dc0228b1f077e0dac2de8d312282034410584b5121a2982105c00b15ee060c0c0804506d6020c2de914301922afc03781f512ee2c7c1df803b0c5e189c29f8f1f22ce51dc32d8b2909ea)) (q (ReplayFast.packedGroup 6 0x5e6000934282eb00047da416b80021f920afc0011009046e000885c823300049f3411780021b82089c001246504460009354821f000485c410d80024972084c0011f31041600091c8820300048d240ff80023ad207ac00120ed03be00091c081c700048db40dd8002422206dc001225903560009130819b000488640cb800243c205dc001217502e600090908163000407140a18002430204ac001216102460008e0e811f00042e34081800218ca03dc0010cd642e203cd03d252101a600081211eca18ca031c21f257901160318f00802f18c47bf400d879e206a005cc4f1845002668d826a8003002c022836b0b7a18b431786270b5a150c00083d70012003400b8095145e472c21280690ca2193476882ab0452392492a4069801600240068017145e472c11c4017801a0024000800b002e2adc541806910162d4a034c00b001200040068017156e2a0c00787ca802f1294089400d80160024091800107ae02142818017012a03d408b80450a7e1504005808528120024091800107ae140c252801716160ed404a82a906d616f42d68425091a00ec8b3800d0c9a3b44594872700d21ad437687f880d301141b59466802f0024005812300020f5c0428503094a123429f8541281201142da85bd002e1f4c84e90bf08520fd458589e50e65005e0058085001a005c353800f0a61005e005800d0012048c00083d7010a140c00b80f50f6a01a4354852b213901a603d8530802f006c298869901b90036004800b024600041eb808501990026000800922fa463491c8ae902922912004c00b00020f5c04280090f12080457b80cb0c5e060c6de82af0036104a004c009001a01a4361800b010a16d40078fab0d4a3752006c0090d8600040c6924b1065002629f854100160214a0480010a862a1c377801f004a062407740018016000400484f7010a2d4c55b800b0012021400084f716a628bc091810109f6005c022836b0c5e16b42a1800d0ca20aac920806d24aa062404f8518801b002c0048085000213dc5a98a2f002e195c10588b8801300040058009001a28bc8e58ae902962802006c00f011d002600080170016003403c80090ca22adc022836b0c5e16b42a184a5227622e468d82ab03124952004c0790012002c000800d1916005c2da86570d3a082c6cb88b918d901e6004800b00020034091804506d601e404082eb011e47443e98164811f0024005800100f20204022836b05d6322c05d4081894a254a03cc0090016322c00080170b6a195c34e811b1b2e2c9a004c00f00110036022836b01b6472c006400980160024000808100f228bc0bf83c70a6a01ee34c883280f3002c0008081008a0dac2de85ad0842002403d817502fe01e203dc4a500f502060058001024601141b585bd012203ec5548025059e20ec8a14009801e002c00b8657000216b4022836b0b7a00242108095054a28bc0bf91cb00f30f1c05d40098002005c32b800b024601141b585bd0416024407d8aa916bd000600b800b0b6a18b431786270a7e150c2a08001003601e40048085288213ec8be918d055a02c44bb912b0186170c1b740798002006c00585bf0c5e189c2d68009010a149c294917d231a0ba415682b12226055c40b8108801b0bac8a04009801e0006005862d0b7e14fc2a080090002021427d84fd22fa46344bb84e707560f1c061917b207e099c8e681d3234100060048017001616d4317853f0a825024645800122fa2bdc36180691fe645340fe869d00261a94328867d12160d1c1578393032645644cd88b31bca0d54475400180160024645853f0a82502400b80450b6a16fc31785ad20b601e4328808112ee00040fe86a700261a945cb800d00be01b40d98d1b146a419c904848d07ea380440f88b3154a0aec52d400d8c5e0ab429e8543033a15f2000d167008a0dac54c85370a7a14fc8a68a47162e2b4c5868b31144a298c21681c70002003426088c3118a0ad42a381908103002c0048c8b20b614fc2a094090362244c0408dd500262652040d177148d01e6004800b0b6a1a7404781fc8013002c022836b0c5e01e43288081001213dc042918d055a028417580b90301028631781350a2a1db44968c97078e284a040c04506d616f42d6917d15ee10844974009801601141b585bd0102020c07f800b00f219440408f5b002e18bc29e81350a5e14c41e386a70d32030c8bd91d10a2a3e6c6de821b1f2a0fd424680091255020603c80810d4e14c2040d18d001601e432880a10d5101e600b800b0b5a01e4a2a80850d060b0a03cc5b5010245f403c86c28103005c32b800b01aa020207fd1430f122aa206ac1351cae14c2040c081078e14ba040c6270232300a00bc00b0ca60f6c326801702460204066c503094a2cb2040c0d50015005e005862f0a7a14fc040800b0c9a16d400b869d03fa03348be8069010a322c8a640cd801619342da80170d3a07f41ed86530c5a18bc0478085288213f48c682ad051a020c8a381e4811f322c8a68b32802f002c32683db0b6a005c091808f01fe140c06684a502ea05fc0ac83c70d3e14b207fc00b0c9a194c06ac5ad05c23c0404281df0a2a2ada066c00b002e048c32683db0ca601141b58503094a0bac8c2828d2291023e00b800b0c9a194c04780cd1e0202140ef8a2e819b002c00b808f02460f6c28184a502ea) (q (ReplayFast.packedGroup 6 0x52491c8ce519ee10bc00784cf26a2154c5258452810733f40258c6b01522b1408180d719b6089c041813f19f2472c606814919ca052c0d381168297006c0ac86530342045c24c910f0a2904fe0258c6b19fa035c66d8227247233dc56283c3001e12d427987510daa1e3c60692d91e7e033206bc01b19fa012c6358047012a035c8e58cf9027633dc91c8b71029633941548c9d03f204fc36d80b9021504fe83f8a39077233c43c88cf282770f0c00784b511ea042a06bc04b18d60254163801b050633f46068097006e464c91c86d70db633dc36786cb216a123409f80d7027504fe02386e900ea213467991df19e1035e0258c6b19fa025c91c8cf7003602a401a8ac50bd617fc5768cff02b228ac7138178812b0b1c081801b19fa2b1415d82b91986056406b8097048a092c04a81fb21a9035e67e8ac52396060c007404b8dca1b2436c804b18a22db405cc4b5001d028e00d8141054a3392025c6e5053a44a425a804b043633e2025c6c90eaa04a467e84f31e0e0ecc1e1915319ed01068e58cfc806b06140208c0d009633e401a8c6b02a205646288cff19fa01c61498cf72472025a020c04b19f200d463581b300e206140a8815918a233fc67e84bd20d612a42468cf1077e010203ec2830329012e02582c7030e003a01acf05006a01f42088cfc80fb01f45148f05006a04a40d9806d19ee003c05c84b51b9e33f40608025082e01d45ba80a2817301f45148f05006a04a40d9800f096a33f400d80c1082e01d493488b901471d5c67c8cef09e501f6782803522f601f42038cfc80fb012c1638ac50172093c18940758822105c67b91fb19e100d60948035009601d409f8a29178601f48a88f0680fb04a40d9807100da01d467b816f1e0e028c03e8025085240e436486b9006e00ec67e8c0d198233c203eccf700fa029c0518029075212d406b8c5109ba135467f8cf9230e3a9427940d781ae041c36d835120fe33941108c9c82df0ef41e18cf119f2477c2518cfc827f47447824035806a3c1c67e813f0a2e04fc03680a724d2006a01accfd02de04fc679806d20ce2dc401a8cff02b2061201ac03518a206cc261818502aa2f0c218905f0d921b6442d878f19f2472c606418580960b1c189416f80960b1c457413f99fa05bc5b883f519e6012c16381b300e2061467b840919e2207c09f848d18d641ac9f88d1b030f02141124185806a33cc02683b7027e31ac9568cf31ee210ac10e416f87ea33cc026804b058e06cc208841719ee33c41de803b02de061c3558c9d1ee210ac35f81d5039233fc661844302c2057415c81aa82df33cc1ad803b077a01340d9807100da01d43fa86ab0dda1afc9938d011cc2330c0b78187030a3dc20c3c04d077a00ec0d992ac830b012c0d98891034a314415b815b19d9012e038806d00ea336c43881d303b6330c64e8d0102de08a41168205030a33cc02583f519fa105c678869b06b60dd4378872c809733dc0ed822d03a63274036807500e221c466181b300da419c635803900961aac36291ed0415061666d81db045208b40e98c9d007201b403a807110e2330c02581b30d6a1b9c67e818720ce31ac0c291df09520a720c2cd01193a33c40c281f5014d061e66d81d303b608a467e8d01030e105ca0a418799b6076c114822d03a6327401c806d00ea01c44388cc3009606cc35a86e7030e0a0c00d4205845201d4102422d9a020f141e08cf7136633c2114ccdb044f2dc404b8f070296469c672421f897a31ac10ec15719fd086e8d58cfc808b01148cc421594aa33ca108cf9d237e2f0c1fa91d0841b03d4980420ba3a22f0a104cac51f9602ec04b4205a2a633f20d6c1db10d106a6042865a80c706a40d68062832b06543c74183a7fe02fe08686588157014478540438086006c4654043817e257402183210409010e4cf8183135a26ac4bd88450156010c7d8899d131a1e5c6ca88cb0fd60a544d34183817e25744d5827712f60cfc9a0860320021a9409481830a3611e44cf90e11f61081695888ca817f02fc4d6893d13524a343d48713103a267a05fc25b119500fe4ae847d12c500ce29380bf0a3600fc0194201817a2652019c51b0a4e02fc01989c713860cdca0987a90d5a08044e482ff0c6a50c2100c0bf138e0cdc28d94130f5a149c01989c30a721ea438986f91d961eac42c86650cce006c1828901064a40a40f185e70402143c4cf863b040a271452f894507da0fac322827314621e2c23c8080840b172c3208577192243142a74201817e146c29380331386271c19b94130f5a1ea4389899105fa1cf42e5897f07be118c4a283fd027e4c42019d3a7007e271c19b94130f5a1ea438986ad00361dac37c89c7066e0bf4182890100660c941b089c8806700cc4e28641128a09cc0f19057070100fe9d383370d221ea4728871302560bf401f40bf8a52146c29389511332272c1f189cb05ae1b3405f41198c0a03d408c41fd8d4e3fd20fdd2690a2d07ce14d81f1894202020f3c63109420ab20f2c29b0101077e4668108838f37141519338836b0cd417141b18516050a022d4551e02076c0224001800207ca0d6c001041906a60008210826f000409b41a1800215e20cdc001198d0666000851083230004266418d80020eb20c4c0011029060e00083a283030004123417f80024cb2072c00101c9) (ReplayFast.packedGroup 6 0x11d400085270025000602e944f0bca025c0008021003e4a6c05587cd000e1a1c099803c80bb017402d805f00c2019403a87cd1a3a025203ac06500ea008400f8139012b00049d2407580b6018423a806500ea0004230805d00a6013c02f87cf0fa21f042f883092872077203ac0750025019604a805b0002014c027805f00ca3e54135825080cb016c030847500ca19aca27810f06610196000805d00421aa405c928701f1000602d805500c2000423a944f07d201940ac93d6817306c40fb40b783ae0b0a032c76d0003007c05c8a870002019402d806108ea513c05b82590166043c19640b980ba000402d805f00c211d4a2780b718722cbc087948e816f015402786a90d325142000c05b009e01440308001016e059423a8527001d00f600f8a870a1e00f205bc05d00b6008403080b7017203ec2878476816f1f3402d801f00be40a46e7826b0f7209840d740018cce019402e802101f2006c05b83270bce02e424d82131be2000205cc0b7003e2a1c33e8ba480cb0ccc05c8064816f1b44611841123090196027805102ca017402d802100be018403280f90f76030405d80b704d502ee335806101760c8c9f791530445030618687cd00ba016c02f80610f9e18e404a87d124c61efa05dc7cd00b6007c6e7889f0f710196027805102ca1f3402d80550042007c02f92d71b9e1ee4135826100ca06bc5ba84e5012d02e619e80950666017402d805f00c21f443e685f10a36118402e802100c2504c3d687a90ed61ab471687b925ae03e43dd90870f9e02de7fa93ef22a60e3a054c4070301028e405944103ae18c41564097801e004a01ec1d70079025619f89fb1b660442041c68d0efe1f82031c1e3045608c4120806280e30cd413982ff103a04ac038407b9462020203ac343029901c67b58617092d019e08085de80971d843d687228027234445680450a36004c03388b504e60cd40258fbb11b5019e0098e5700cd004e03388d1115a011428d88d90d4e1a6446d831521a61e5c7388db5103a22d400988a302123e5423c889b218e141428385a701d5004e46888ad11b2019c35388db21a61e5c6da881d116a39c43ce8701062a173402286950d3219a428d87cb04de0b244da843b008603b4009807108f239bc3b8407180e20202009c4f7002501c625784ad0a2e10543de4067915a236446e85f121ea0ce43d4871300ce22d417e8e8b1f79019e45688d911ba17c487a87ad0ed60114038889b0622391493e80670aea228c1638531020a196a038c1ed0cd622b446c88dd0be243d43d486ad0f561c2402280711146421c650944511b609740d18323044602ec9e1853280e34b5c09488ad11b223742f890f50f523944022851b11a214cc73d807b1175012e16b80450a362344745881d0e321abc73d88bb1e263f7c0214045808a226c02580710646179c46888ad11b207f446e85f10672191494687ab0f521c043848e5100ea228c4da8ff10086040c87d93ff11762904467407591ba19ac96b812924ca04644604071915a012c46c88db0b9a3ec43cb8d95251a39cc46e404b91b222d417e804b11ba187c7458c131159012e45a88ad27b21a9c02587971b6a2074468404b91b6434c46c404591b20c4402288b503c222b473f8e830f461ec494688dd27b21a9c86988da808b236473988dd0622174413088ad0c8a019c93e8339008a0b1c4518c91064204242ba8fad02d6196a022c8db11b2047494640418d4e00d60208c6b006a33e467e91cb008a025a020c03519f22b140948cfd02be030201ac4e9006a089c32c403599fa13a401a804518d603040a08fcb19ca31440258cf71dd612d425f8cf30082037c2508ffe80af15a4226909480972a1c8a9802507b246c432e4041958a00d47e58c5101762f0c02083c31dd63a2c25a84bf0a6214bc67984290c02111c08481cb026e0fd40e84045806a404c39480e9181a05240c48ce4808300d467f8041096a12f46289285181a030404b8149022a33940988312808333fc01a88cf09d22b140208c51030633f460680710181010667e803504123f2c5e180c1012e48e406b8cf6806b012c5e1805719ee27cc01a804500962f0c0208c6b02ae1394007404180823c1202bc0411e0e00d467c8041008a3144113813b012a336a020c0b900962f0c8e880410dbe1d6436d803519f20114628804919fa01d402b84f28083012c5e180c3008a31440208083020e1e3c5b682b901a2303463590671bde37843368dd122f5020e01a8cf9008a31440258bc32076087c0854041806a33e40228c5100962f0c0aa816118d62bcc67f403580962f0c01a804119ee1c940918125181a336c0258bc3069a04f4676815518d501060228c5100962f0c01a8041181a020c67f80a302aa33b41a68cdb024a02e43c786db0e6e025c06182110429028e02080c0810701040258bc302ae0302020c04b1786010467f815702c231ac676834d0146336a020c083008231aa041c1231e0a0114628804b178600d4061903f14aa0f4c6798cf1098642a422e8b6c808b012c5e1814f1e0e012c5e18083181a030c0ae8045001d020e0258bc3029e02da025c04b18d633f40418c5102a2054c67f80a919f2003c25a80d719ee48e4113831281af10bc1e184f30eaa486a054c04b18d6020c628815319fe0544676805119fa02a48d58c0d012e)))) (q (q (ReplayFast.packedGroup 6 0x1a9c8148325276e005c16386510c9e3f2499e85ed005e00cc04190290a1e010c93486a7007e272c4a88999103a3a2498f403f80fe0cdc17e8667064a009c2f382731042063c38f810306ae049c12e809d1fcd00be333896f126a258c4ad820708f200fc04090fb053611bc0174017a67a4edc3338063002e0244050401780c6065c9db832520520ab400b846f0a26379c27b8033005f370c04a4017864a0ab43188063032e199c814802f00a2027420b809f0002005c02d8abd0cb644f44344051a052143c19282ad0c62018c0cb8667005e4edc93485e7223e02b421085ef00a22f4c32d40ada25e02b48ce87110da102b6519838e8143065c3338325004e40a42f38b750336196c0f38b050042001428985ef013a1082031c66720520c949db85e7050a48d4159820d17ae018c07f816902c600cc8cc896b21f6158c603402f8326032c91a82b303b22dd432d4027805e009c00040838cce144c6f384f70106033204ac48114d627d451982bc80fb4e9c87b894d07ee24e2004caa9001101a614b865880cf370c17d83fa808b1a9c0224059854638aa026c29701990116008820e807b0a6c0f892d880774ac400d402b9ece00aa006c605001900e62508068804b0e2c87d83888047033414f880e8023025c79886851eba199c04282df052e0a94040806110824d5c021400d8226019a000c03d000203340cc8020800b120406e4003801a000c614800518b2004c04b801b096a01f2006c48d0071000e01280030f8a3542001c025000634fc2548d568007000c012848d000a31641b583bf001a339406480110046343c090803b035a350c25f835b15160dcc63e83f520cd00ee6ad81c1037632cc66682a72159008e00180c915e206fc0dc8cb3199a085c11e81751c09003600881c3001a343a008c025091a001462c804914721d5c1df80ac801b07140de81b719663334153800d1e79000e0128d57095234fc5c5800300220fd41fc8d4b0026008c04b40119aae00942528d51095234fc1df848d000a316404b84b506e600448b74025804a2bc405f40399aae00de70685148007000c3e28003004b2bc408d4003800a0b646a88c590092011400784e51aae000c6a583cb0f22030c69f803b077e13cc3a887570daa39dc012810a8007001462c80451aa20b6400780491dd604ec1e18c7d09e61d443ab86d5020e000c73b8025859602dc6874005812e2bc401b80051a86136c0128039091a4d7406c80e30cb100e601b8d51096a009469f83bf09e61d4436280c1007201346a58aa107ea47440578bca809b00e40028d430796454401c8037008600942088f66807300dc6a884b5004a34fc1df84f30ea21b140028d4301822e2c0f48d4b007210fc0638f2f016500e6060905f1795009601b8d51096a030401283f5049a00e46a54025800a350c1ae83c9006e354425a8387009a352c1e184f30ea200948e88d5709520a02026c0051a8627d46e2803708e200943a880b90162062c11c40259796030455a4005806e354401284b501820e441dc84f30ea21cc407b83971a7e0d640028d4b07a200e43f98386807310342048238800b12d406080371aa20ee40128d5909e61d44398839d072e0d6407b8d3f0eae1cdc1c88e0b15e2001423484670afe0fd46ad83d5019a0e1a01bc4f701a200dc6a58d57239648e4397403795e2028406084b509aa350c2678037009a06cc02d8461004a02d449d80d1003602540a88109133234dc19d895a806f2bc401b8039185232cc0cd8b66809b0edc02692ad00b20fd439c920123b234fc1ac92f08183004c06080251ab2035c6a5842f01a9035e06080b881ab2f2c0a78142818344cc89480251f96356457880c11a9610ac2178d431796036c0ad829b02cd0306894919915e2030406a8d4281833f2c0128d5915e210c45e5815b029e02cc0608348804b2bc406b8fcb233244cc0a9815d0f8e02cc5148d511aae12a401284a11a7e00ec06f80b10eae066c0408e7719660a6c0df8d0e81bf44a406bc1430502054c07040d18f8e46640a140c3a2a602ca060d1d122f617a420080fe8163355c25a8d5109e600961d983c322a6352a006cd5b02e2073c57880c1001a02046eb8ea8801b05c46ad81cf018206742a28af101623164048802506d618c40108653001a35449ae872b1a8503065788091185202c462c80d1004a05c41b58283053203bc0108653001a35449ae8d43047e1b4c078401987b211b400c40bb896a13ba05bd3ff25b102b627684b5012d02ae08f80e4814740f41354095a662004a041c29b0cb50016215800480f7006c009407792b625bc4b1803f040e24d203ac5f1010501960be820280c312047808069101d0006000807a80bf00040ef405d800202b202dc0010399015600084ca80570004015405380024a5200bc001002d0146000885e809f00043f5403d800228c2018c0011cf1008600088cc803f0004018401980ee000604b800100aa013c028880b03ae00643e5801b11ae008400f80ab034e028c3288e37016d007e00d805b00a6007c027805f0a4a373c135803d2226094201ec6d10936526c5d240218f960064027805100790066009805d1016000402a8021003e013c02888d70272058c41e833310b2010c441801910310176010801f009e014409c80130a52059201ec529220d000604b805b00c2) (ReplayFast.packedGroup 6 0xc00280970002003417b801b139629dc3cb8db50252002c4b7931112a1002e17b8a770f2e39c43cf86f9000e12d409480e7021204bc18f802508f2008401680291886142c0b6804901a61e3c1f383e50029001600191a7000a007c0008658800b005c001c01f00060014000802f05fa002a013c06901010066035806d06ba00cc205801921ce477c2c4848d0176009a019c35d20663dbc709922f249a102495a880f225d00b618a8aad153a1f72013d1e51c3a1562001c0010005007e12d8012803b025c0099331003a010c04b848100f60424013809b003d009e2408109004e007c4ba807112ad009e469800f11a6009c00e80430902042400d4027804e4cc4469402792ca251c00f8b8d1399007600f8637003a004c04b825b0036277c013896b061200b200ec01f120a40143cb8d95063a176c009809704b6277c4e3801d132a013c4a6943f13ad00be18a8002804f009c017402b80e601ac27e805c804f19ac18f80268053317432c8b2f00c204340fb855b26a6187412f402582121204008400180021aa2011c0010659007e00089dc8023000428a400d80022782005c00112d9002628b8001800201ec19080058076004a000c005026a3d3c0028711214604d403d80010cce003c07a820d02720224004800b0bca05e4014801f0cfa0044452803f175a090411e800d0bfe4a6434983ab012615cc5de831102ee008c328834d0289008e30d800f096a01ec51982330c620f0c15691ef0c9e06ec10c40118a1e19f4002807b0cce17940bc820d01ea1c4409a8b75007a41ac8cc865b00e600440c8802520f243941558631205e28cc29382da803f179403d866701ea000402980330d0e1724011801f011500a6333800d0106019413089df040225aa00fd1a720d646640d480118bde48bc928400b8012001403d8667026a003c07a81390112023410690a30002007c28980330056193c005906b2332364c0089217285a44f415580cf02b240ba008c005003e002c8358009026a003c333807b041a144c019802b0e2219ec154817925ca17fc89e400b8012007c0028135001e199c1068513006600ac32780f502721c448518001222a0bdc33d81790bda0044005846f11e603f41fd8dc300a200a2008c00f00f60004333942d055e18c45198569079e0042019c08500be4452015c0050e2204d4007802b0a2601ec33380f50272022410684b52146196c5ac810d222a067c20c8b450cf6011c0bc8e1703fe116c0dd932a8057144c03d92f1071a196c02c9216803f001409a800f00f6199c27b80cd090228cc00f865b05360a6477d8e2b13e9007e0028135001e13dc388807b0cce007c0118f67242e439a00fc005026a003c27b848114660f3c004866701ea04e4388867902f215a4008c00d075500260028135001e1c4403d86670022031432a865900123c4c066803900d229ac6e290e6801301ec0028135001e031432a85750022199c07a81390252144c2f281790bda007c03d8011006e0bdc02180010012266448489cb12de25440f081b4803f1794005c6670019002603d8011006e0bdc014807b002200dc17b801f0012012c0054029800210da005c07b002200dc17b85130bca002c00fc00100c623ba005c66700ea00344ad40098002258c4808075138d001601580090016001403d86670d4e011401b84a1094a079432c40058056002400580011b2601ec04b803300be001414d8658801701ec00086d1175a4faa002c00b0cf20024000802b1b2601ec33380050066037402f819b0536196c87d84a90b92004c2af92a1257a517c079804f01fa370c1fd806700f9002e004802b0002178c014800a801300040158d9300f6199c0048011012e008c06e838f010a0262004c02b006a002400bc085012d002633e80090cfe000403d866700d2028c03c8013001e0b7c02680170caa0a8c2898489090e07bc00f92e903d6517c0bd81c7047a100c0474035805600046c9807b053e025c019c667000a005a015c07f006a00ac020867d2556021c03d82a5000206bc8bd809100b64664009809702ca149c32d80330aea23bc4b7896312b6012e3f0876b0095016e03d86670046025a015c07f0082199c0b9812d0052057c03f800102e600d4020812d005245ec015850f2332004c04b81650a4e00cc03b402b8cf201ec0008667014e2acc0bf84a103e612a403d86670cb6066c2af85ff28bd00a60008687242e16ac2f2805b014a2acc0378029004a00ac27b8096808301fc020409181220004478409180fe024438d8c66812301fc01a867d12d6271c0958c6880ff02444b58091138e004c12d807e8123004c130806580022404477825b00c9021e333818c810700044808261138d01fe17e812b001e019413081e113be0b1416e80bd1d0626543d8804f2781019609582fd000224144848063991a23b202fc66709ee046a02dc0010cce029c6e785e50201002600092bd01924a842f28f131e421da432e82e100110136333804d05c101460f085f105f61a3403a86f50aea0194715403f8002494a004c0090003004c000800e802f199c040400180f6004c19290290bce199c013802f002e171401f800100420d7c1f580810a26262c1508a64807f171419290290bce199c014808707da08c4289848109ee0334077819b0cb6463c535402fa5ae04bc02f4017a4d2)) (q (ReplayFast.packedGroup 2 0x9c055865704ee008c13c827b053e00145d28011001202a402a80570ad22b841d740058026003c00d800b0d1200040028003000e00ac16f865500d20b440068009002212040669111149a051c504400d896a203c62180291b16010c069890d0f1e4d5c1dc83c30dbe00c46bd8d850eb20062005c01f0026) (q (ReplayFast.packedGroup 1 0xb4400640058012004c00d80970102007c002800300020b7c15282628013004c00d8003053e007c00280010ab6004c00d8003052e007c00082df0c56) (ReplayFast.packedGroup 0 0x74009800f000a007c009801b0006001c240801100020b7c0158655054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35128 : (runProg 6 (evenMask 217) (s35128,get4 s35128 0) p35128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4290,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1097,(R Z6014 u46 46),Z1097,Z1097⟩,⟨Z1954,(R Z7106 u64 64),Z1954,Z1954⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z202 65),(R (R Z4671 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),Z6286,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2112 121),(R Z7387 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3205 u122 122)⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5165 u48 48) u109 109) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1505,Z6618,Z1505,Z1505⟩,⟨(R u124 Z2284 124),(R Z7687 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3566⟩,⟨⟨Z882,(R (R Z5687 u48 48) u112 112),Z882,Z882⟩,⟨Z1749,Z6842,Z1749,Z1749⟩,⟨Z2678,(R Z7837 u46 46),Z2678,Z2678⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4362 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨Z1973,Z7132,Z1973,Z1973⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z275 u78 78),(R Z4938 u15 15),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1322,Z6410,Z1322,Z1322⟩,⟨Z2169,Z7514,Z2169,Z2169⟩,(R Z3260 u123 123)⟩,⟨⟨(R u68 Z586 68),(R (R Z5397 u48 48) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z6678,Z1533,Z1533⟩,⟨Z2415,(R Z7719 u46 46),Z2415,Z2415⟩,Z3615⟩,⟨⟨Z916,(R Z5766 u109 109),Z916,Z916⟩,⟨Z1796,(R Z6877 u64 64),Z1796,Z1796⟩,(R u53 Z2729 53),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1164 87),Z6150,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2011,(R Z7168 u46 46),Z2011,Z2011⟩,(R u57 Z3010 57)⟩,⟨⟨Z329,(R (R (R Z5005 u15 15) u48 48) u112 112),Z329,Z329⟩,⟨Z1363,Z6486,Z1363,Z1363⟩,⟨Z2204,Z7576,Z2204,Z2204⟩,Z3373⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1595,Z6738,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7748,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689⟩,⟨⟨(R u4 Z986 4),(R (R Z5801 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z6970 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2749 117),(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4642 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1197 32),(R Z6218 u46 46),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z7322,Z2030,Z2030⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z424 65),(R Z5050 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,Z6546,Z1473,Z1473⟩,⟨(R Z2238 u123 123),Z7649,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3451⟩,⟨⟨Z751,(R (R Z5552 u48 48) u112 112),Z751,Z751⟩,⟨(R u65 Z1694 65),Z6776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7783 u46 46),Z2623,Z2623⟩,Z3738⟩,⟨⟨(R u53 Z1032 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z7055,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2785 117),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4310,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z6028 u64 64),Z1103,Z1103⟩,⟨Z1961,Z7112,Z1961,Z1961⟩,Z2869⟩,⟨⟨(R u65 Z212 65),(R Z4679 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,Z6354,Z1300,Z1300⟩,⟨(R u121 Z2125 121),(R Z7396 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3211⟩,⟨⟨(R Z517 u12 12),(R (R Z5177 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u14 Z1510 14),Z6634,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2319 u46 46),(R Z7693 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3575⟩,⟨⟨Z890,(R (R Z5692 u48 48) u112 112),Z890,Z890⟩,⟨Z1761,Z6846,Z1761,Z1761⟩,⟨(R u124 Z2694 124),(R Z7842 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4394 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R Z6098 u64 64),Z1123,Z1123⟩,⟨Z1977,(R Z7136 u64 64),Z1977,Z1977⟩,(R u121 Z2940 121)⟩,⟨⟨Z281,(R Z4951 u15 15),Z281,Z281⟩,⟨Z1331,Z6430,Z1331,Z1331⟩,⟨Z2180,Z7522,Z2180,Z2180⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z599,(R (R Z5402 u48 48) u112 112),Z599,Z599⟩,⟨(R Z1548 u96 96),(R Z6694 u46 46),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2446,(R (R Z7729 u46 46) u64 64),Z2446,Z2446⟩,Z3635⟩,⟨⟨Z941,(R (R (R Z5770 u48 48) u112 112) u120 120),Z941,Z941⟩,⟨Z1813,(R Z6882 u64 64),Z1813,Z1813⟩,(R u53 Z2736 53),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4582,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1172 87),Z6162,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2016,Z7178,Z2016,Z2016⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z372 68),(R Z5012 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1395 32),Z6498,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2215,(R Z7587 u64 64),Z2215,Z2215⟩,Z3385⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z6744 u46 46),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2575,Z7757,Z2575,Z2575⟩,Z3707⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5821 u48 48) u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6996,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2753,(R (R (R Z4094 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4654 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1211 87),Z6242,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z7339 u46 46),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z431 65),Z5086,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z6554 u46 46),Z1481,Z1481⟩,⟨Z2242,(R Z7656 u46 46),Z2242,Z2242⟩,Z3491⟩,⟨⟨(R Z755 u80 80),(R (R Z5567 u48 48) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1706,Z6808,Z1706,Z1706⟩,⟨Z2645,(R Z7795 u64 64),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u117 Z1059 117),Z5954,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z7062,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2789 117),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4330 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z6046,Z1108,Z1108⟩,⟨Z1965,Z7119,Z1965,Z1965⟩,(R Z2881 u64 64)⟩,⟨⟨Z225,Z4706,Z225,Z225⟩,⟨Z1310,Z6374,Z1310,Z1310⟩,⟨Z2151,(R Z7500 u64 64),Z2151,Z2151⟩,(R Z3235 u64 64)⟩,⟨⟨Z532,(R (R Z5333 u48 48) u112 112),Z532,Z532⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z6650 u64 64),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R (R Z2395 u109 109) u112 112),Z7699,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3589⟩,⟨⟨Z899,(R (R (R Z5725 u48 48) u109 109) u112 112),Z899,Z899⟩,⟨Z1765,Z6854,Z1765,Z1765⟩,⟨(R u124 Z2707 124),(R Z7852 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4414,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨Z1995,(R Z7151 u64 64),Z1995,Z1995⟩,(R u121 Z2944 121)⟩,⟨⟨Z311,(R (R Z4961 u15 15) u91 91),Z311,Z311⟩,⟨(R Z1339 u122 122),Z6450,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2187 u122 122),Z7529,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3339⟩,⟨⟨(R Z646 u78 78),Z5417,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6702,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z7735,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3642⟩,⟨⟨(R Z967 u91 91),Z5782,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,(R Z6897 u46 46),Z1817,Z1817⟩,(R u117 Z2740 117),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4596 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1176 87),Z6182,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2022,(R Z7237 u64 64),Z2022,Z2022⟩,(R u124 Z3097 124)⟩,⟨⟨Z387,(R (R (R (R Z5029 u15 15) u48 48) u109 109) u112 112),Z387,Z387⟩,⟨(R u124 Z1435 124),(R Z6518 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2220,Z7633,Z2220,Z2220⟩,Z3417⟩,⟨⟨Z743,(R (R (R Z5493 u48 48) u91 91) u112 112),Z743,Z743⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6754,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2585,(R Z7762 u64 64),Z2585,Z2585⟩,Z3725⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z7026 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2757 53),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z6256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z7349 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z464 u12 12),(R Z5111 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1497,(R Z6568 u64 64),Z1497,Z1497⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7666 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3503⟩,⟨⟨(R u65 Z840 65),Z5575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z6828 u64 64),Z1729,Z1729⟩,⟨(R Z2661 u123 123),(R Z7807 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3786⟩,⟨⟨(R u117 Z1067 117),Z5978,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z7067 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2808 53),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z6062,Z1115,Z1115⟩,⟨Z1969,Z7126,Z1969,Z1969⟩,(R u57 Z2918 57)⟩,⟨⟨Z257,(R Z4907 u15 15),Z257,Z257⟩,⟨Z1316,Z6394,Z1316,Z1316⟩,⟨Z2163,(R Z7508 u46 46),Z2163,Z2163⟩,Z3247⟩,⟨⟨(R Z544 u91 91),(R (R Z5375 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1518,Z6666,Z1518,Z1518⟩,⟨(R (R Z2400 u78 78) u112 112),Z7703,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3595⟩,⟨⟨Z911,(R (R Z5737 u48 48) u112 112),Z911,Z911⟩,⟨Z1788,(R Z6868 u64 64),Z1788,Z1788⟩,(R u53 Z2724 53),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1160 87),Z6130,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2007,(R Z7162 u64 64),Z2007,Z2007⟩,(R u57 Z2953 57)⟩,⟨⟨(R u87 Z321 87),(R Z4978 u15 15),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1347,Z6466,Z1347,Z1347⟩,⟨Z2194,(R Z7553 u46 46),Z2194,Z2194⟩,Z3353⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5447 u48 48) u91 91) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),(R Z6727 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7742,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨(R u4 Z978 4),(R (R Z5796 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z6916 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2744 117),(R Z4052 u15 15)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R Z4624 u48 48) u109 109) u112 112),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u87 Z1180 87),Z6202,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2026,(R Z7256 u64 64),Z2026,Z2026⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1469,(R Z6532 u64 64),Z1469,Z1469⟩,⟨Z2228,Z7641,Z2228,Z2228⟩,Z3425⟩,⟨⟨Z747,(R (R Z5525 u48 48) u112 112),Z747,Z747⟩,⟨Z1659,Z6769,Z1659,Z1659⟩,⟨(R Z2607 u122 122),(R Z7767 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3732⟩,⟨⟨(R u68 Z1015 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z7036 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2761 53),Z4134⟩⟩,⟨⟨⟨Z175,(R (R Z4666 u48 48) u112 112),Z175,Z175⟩,⟨(R u121 Z1270 121),Z6274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z7357,Z2083,Z2083⟩,Z3198⟩,⟨⟨(R Z487 u78 78),(R (R Z5141 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1501 32),Z6602,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2272,(R Z7681 u64 64),Z2272,Z2272⟩,Z3531⟩,⟨⟨(R u65 Z854 65),(R (R Z5656 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,(R Z6835 u46 46),Z1738,Z1738⟩,⟨Z2669,(R Z7822 u64 64),Z2669,Z2669⟩,Z3800⟩,⟨⟨Z1087,Z5998,Z1087,Z1087⟩,⟨Z1937,Z7093,Z1937,Z1937⟩,(R u53 Z2820 53),Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1098,Z6018,Z1098,Z1098⟩,⟨Z1955,Z7107,Z1955,Z1955⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u65 Z206 65),(R (R Z4672 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z6290 u64 64),Z1288,Z1288⟩,⟨(R u121 Z2117 121),(R Z7392 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3206 u122 122)⟩,⟨⟨Z493,(R (R Z5172 u48 48) u112 112),Z493,Z493⟩,⟨(R u14 Z1506 14),Z6622,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2290 u112 112),Z7688,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3568⟩,⟨⟨Z885,(R (R Z5688 u48 48) u112 112),Z885,Z885⟩,⟨Z1750,Z6843,Z1750,Z1750⟩,⟨Z2679,(R Z7838 u46 46),Z2679,Z2679⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,(R Z6086 u46 46),Z1120,Z1120⟩,⟨Z1974,(R Z7133 u46 46),Z1974,Z1974⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4945 u15 15) u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1325,Z6418,Z1325,Z1325⟩,⟨Z2173,Z7516,Z2173,Z2173⟩,Z3261⟩,⟨⟨(R u68 Z587 68),(R (R Z5398 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,Z6682,Z1535,Z1535⟩,⟨Z2418,(R Z7723 u46 46),Z2418,Z2418⟩,Z3619⟩,⟨⟨Z917,(R Z5767 u109 109),Z917,Z917⟩,⟨Z1802,(R Z6878 u46 46),Z1802,Z1802⟩,(R u53 Z2731 53),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4562 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1165 87),(R Z6153 u46 46),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2012,(R (R Z7169 u46 46) u64 64),Z2012,Z2012⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z361 68),(R Z5006 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,(R Z6490 u64 64),Z1364,Z1364⟩,⟨Z2207,(R Z7577 u64 64),Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u14 Z657 14),(R Z5476 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u87 Z1599 87),Z6739,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5817 u48 48) u109 109) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6981 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2750 117),(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4650 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1200 32),Z6222,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2033,(R Z7331 u64 64),Z2033,Z2033⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z427 65),(R Z5056 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1474,Z6548,Z1474,Z1474⟩,⟨(R Z2239 u123 123),Z7650,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3456⟩,⟨⟨(R Z752 u80 80),(R (R (R Z5559 u48 48) u109 109) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1698 65),(R Z6778 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z7790 u64 64),Z2634,Z2634⟩,Z3739⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5856,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1885 53),Z7056,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2786 117),(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4314 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1104,Z6030,Z1104,Z1104⟩,⟨Z1962,(R Z7114 u46 46),Z1962,Z1962⟩,Z2871⟩,⟨⟨(R u65 Z214 65),Z4686,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z6358,Z1302,Z1302⟩,⟨(R Z2131 u109 109),(R Z7397 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5182,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u32 Z1511 32),(R Z6638 u46 46),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2320 u46 46),Z7694,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3581⟩,⟨⟨Z891,Z5708,Z891,Z891⟩,⟨Z1762,(R Z6847 u64 64),Z1762,Z1762⟩,⟨(R u124 Z2700 124),(R (R Z7845 u46 46) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4396 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z6100 u64 64),Z1124,Z1124⟩,⟨Z1982,(R Z7141 u46 46),Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z302 u8 8) u15 15) u23 23),(R (R Z4955 u15 15) u91 91),(R (R (R Z302 u8 8) u15 15) u23 23),(R (R (R Z302 u8 8) u15 15) u23 23)⟩,⟨(R Z1336 u122 122),(R Z6434 u46 46),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2183 u122 122),Z7525,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3323⟩,⟨⟨(R u14 Z609 14),Z5407,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6697 u46 46) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2447,(R Z7731 u64 64),Z2447,Z2447⟩,Z3637⟩,⟨⟨(R Z942 u23 23),(R (R Z5772 u48 48) u112 112),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1814,(R Z6883 u64 64),Z1814,Z1814⟩,(R u117 Z2737 117),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4593 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1173 87),(R Z6166 u64 64),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2018,(R Z7187 u64 64),Z2018,Z2018⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),Z6502,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2216,Z7591,Z2216,Z2216⟩,Z3386⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨(R u32 Z1611 32),Z6745,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,(R Z7758 u64 64),Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z7000 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2754 53),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4655 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6246,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z7342 u64 64),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z436,Z5087,Z436,Z436⟩,⟨Z1490,Z6558,Z1490,Z1490⟩,⟨Z2244,Z7657,Z2244,Z2244⟩,Z3495⟩,⟨⟨(R Z756 u80 80),(R (R (R Z5568 u48 48) u112 112) u120 120),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1712,(R Z6814 u46 46),Z1712,Z1712⟩,⟨Z2649,Z7801,Z2649,Z2649⟩,Z3778⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5958,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1903 117),(R Z7064 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2805 u120 120),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z6050,Z1110,Z1110⟩,⟨Z1966,Z7120,Z1966,Z1966⟩,(R Z2883 u64 64)⟩,⟨⟨Z228,Z4708,Z228,Z228⟩,⟨Z1311,Z6382,Z1311,Z1311⟩,⟨(R Z2157 u46 46),Z7501,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3237⟩,⟨⟨(R Z540 u91 91),Z5339,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1515 32),Z6654,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z7700,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3591⟩,⟨⟨Z901,(R (R Z5732 u48 48) u112 112),Z901,Z901⟩,⟨Z1773,(R Z6855 u64 64),Z1773,Z1773⟩,(R Z2715 u120 120),Z3866⟩⟩,⟨⟨⟨Z35,Z4420,Z35,Z35⟩,⟨Z1128,Z6122,Z1128,Z1128⟩,⟨Z1998,(R Z7154 u46 46),Z1998,Z1998⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u87 Z315 87),(R (R (R Z4962 u15 15) u91 91) u120 120),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R Z1340 u122 122),Z6454,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2188 u122 122),(R Z7530 u64 64),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3341⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5421 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1553,(R Z6706 u64 64),Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u112 112),Z7736,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3644⟩,⟨⟨Z970,(R Z5785 u120 120),Z970,Z970⟩,⟨Z1818,(R Z6900 u64 64),Z1818,Z1818⟩,(R u117 Z2741 117),Z3930⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4598,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1177 87),Z6186,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2023,Z7238,Z2023,Z2023⟩,(R u124 Z3098 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1436 124),Z6522,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2222,Z7637,Z2222,Z2222⟩,Z3420⟩,⟨⟨Z744,(R Z5498 u91 91),Z744,Z744⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6760 u46 46),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2598,(R Z7763 u46 46),Z2598,Z2598⟩,Z3726⟩,⟨⟨(R u68 Z1010 68),(R (R Z5841 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z7030 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2758 53),(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),Z6262,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7352 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z470,Z5113,Z470,Z470⟩,⟨Z1498,Z6570,Z1498,Z1498⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z7672 u64 64),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3505⟩,⟨⟨(R u65 Z843 65),Z5576,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6829,Z1734,Z1734⟩,⟨(R Z2665 u123 123),(R Z7812 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3787⟩,⟨⟨(R u117 Z1069 117),Z5982,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),Z7084,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2809 53),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4346 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z6070,Z1116,Z1116⟩,⟨Z1970,(R Z7127 u64 64),Z1970,Z1970⟩,(R u57 Z2920 57)⟩,⟨⟨Z258,(R (R (R Z4914 u15 15) u48 48) u112 112),Z258,Z258⟩,⟨Z1317,(R Z6398 u64 64),Z1317,Z1317⟩,⟨Z2164,Z7510,Z2164,Z2164⟩,Z3257⟩,⟨⟨(R u68 Z574 68),Z5381,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1519 14),(R Z6670 u64 64),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2401,(R Z7704 u64 64),Z2401,Z2401⟩,Z3596⟩,⟨⟨Z913,(R Z5743 u120 120),Z913,Z913⟩,⟨Z1789,(R Z6870 u46 46),Z1789,Z1789⟩,(R u53 Z2725 53),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4520,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1161 87),Z6138,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2008,(R Z7163 u46 46),Z2008,Z2008⟩,(R u57 Z2954 57)⟩,⟨⟨Z322,(R (R (R Z4995 u15 15) u48 48) u112 112),Z322,Z322⟩,⟨Z1349,Z6470,Z1349,Z1349⟩,⟨Z2195,(R Z7562 u46 46),Z2195,Z2195⟩,Z3355⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5457 u48 48) u91 91) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1566,Z6732,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7744 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨(R u4 Z980 4),(R (R Z5797 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z6931 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2745 117),(R Z4060 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4626 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1181 87),Z6206,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2027,(R Z7282 u64 64),Z2027,Z2027⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1470,Z6534,Z1470,Z1470⟩,⟨Z2230,(R Z7642 u64 64),Z2230,Z2230⟩,Z3427⟩,⟨⟨Z748,(R (R Z5535 u48 48) u112 112),Z748,Z748⟩,⟨(R u1 Z1663 1),Z6770,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R Z7768 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3733⟩,⟨⟨(R u68 Z1016 68),(R (R Z5846 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z7043,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2762 53),Z4142⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4668 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),(R Z6278 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z7358 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3199⟩,⟨⟨(R Z488 u78 78),(R (R Z5150 u48 48) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1502 32),Z6606,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2276 124),(R Z7682 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3534⟩,⟨⟨Z859,(R (R Z5665 u48 48) u112 112),Z859,Z859⟩,⟨Z1743,(R Z6838 u64 64),Z1743,Z1743⟩,⟨Z2670,(R (R Z7829 u46 46) u64 64),Z2670,Z2670⟩,Z3806⟩,⟨⟨Z1088,Z6002,Z1088,Z1088⟩,⟨(R Z1945 u46 46),(R Z7094 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2843 117),Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1100,Z6022,Z1100,Z1100⟩,⟨Z1957,Z7108,Z1957,Z1957⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u65 Z207 65),Z4676,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1296,(R Z6292 u64 64),Z1296,Z1296⟩,⟨(R u121 Z2119 121),(R Z7393 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3207 u122 122)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u14 Z1508 14),(R Z6626 u64 64),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2316 u46 46),Z7691,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3569⟩,⟨⟨Z887,(R (R (R Z5689 u48 48) u112 112) u120 120),Z887,Z887⟩,⟨Z1755,(R Z6844 u46 46),Z1755,Z1755⟩,⟨(R Z2690 u60 60),(R (R Z7839 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z6090,Z1121,Z1121⟩,⟨Z1975,Z7134,Z1975,Z1975⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z279 u78 78),(R Z4946 u15 15),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1326,Z6422,Z1326,Z1326⟩,⟨Z2175,(R Z7518 u46 46),Z2175,Z2175⟩,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1544,(R Z6686 u64 64),Z1544,Z1544⟩,⟨Z2444,(R Z7727 u46 46),Z2444,Z2444⟩,Z3620⟩,⟨⟨(R Z938 u23 23),(R (R Z5768 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1805,(R Z6879 u46 46),Z1805,Z1805⟩,(R u53 Z2732 53),Z3880⟩⟩,⟨⟨⟨Z88,(R (R Z4564 u48 48) u112 112),Z88,Z88⟩,⟨(R u87 Z1166 87),(R Z6154 u46 46),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2013,(R Z7171 u64 64),Z2013,Z2013⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z366 68),(R Z5007 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1366,(R Z6492 u64 64),Z1366,Z1366⟩,⟨Z2210,Z7578,Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u14 Z658 14),(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6740,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,(R Z7755 u46 46),Z2560,Z2560⟩,Z3692⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5818 u48 48) u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6988 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2751 117),(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4651 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1205 u8 8) u23 23),Z6226,(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2042,Z7332,Z2042,Z2042⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z428 65),Z5074,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z6550,Z1476,Z1476⟩,⟨(R Z2240 u123 123),(R Z7651 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3488⟩,⟨⟨(R Z753 u80 80),(R (R Z5562 u109 109) u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1700 65),Z6796,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7792 u46 46),Z2635,Z2635⟩,Z3741⟩,⟨⟨(R u117 Z1056 117),(R Z5865 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),Z7058,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2787 117),(R (R Z4162 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6034,Z1105,Z1105⟩,⟨Z1963,(R Z7117 u64 64),Z1963,Z1963⟩,Z2878⟩,⟨⟨(R u65 Z218 65),Z4690,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z6362,Z1305,Z1305⟩,⟨Z2136,Z7491,Z2136,Z2136⟩,(R Z3233 u64 64)⟩,⟨⟨Z523,Z5186,Z523,Z523⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6642,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2321,Z7695,Z2321,Z2321⟩,Z3585⟩,⟨⟨Z895,(R (R Z5710 u48 48) u112 112),Z895,Z895⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,⟨(R u124 Z2701 124),(R (R Z7850 u46 46) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4398,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z6106,Z1125,Z1125⟩,⟨Z1984,(R Z7144 u64 64),Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨(R Z1337 u122 122),Z6442,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2185 u122 122),Z7526,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3331⟩,⟨⟨Z637,Z5411,Z637,Z637⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6698 u46 46) u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7732 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3639⟩,⟨⟨(R u87 Z944 87),(R (R Z5773 u48 48) u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1815,Z6885,Z1815,Z1815⟩,(R u117 Z2738 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4594 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1174 87),(R Z6168 u64 64),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2020,Z7205,Z2020,Z2020⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z379 68),(R (R Z5021 u15 15) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1405 32),Z6506,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2217,(R Z7596 u64 64),Z2217,Z2217⟩,Z3390⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6746,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2581,(R Z7759 u46 46),Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u68 Z1004 68),(R (R Z5834 u109 109) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z7015 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2755 53),(R (R Z4108 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4656 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,Z6250,Z1235,Z1235⟩,⟨Z2060,Z7343,Z2060,Z2060⟩,Z3158⟩,⟨⟨Z440,(R (R (R Z5095 u48 48) u91 91) u112 112),Z440,Z440⟩,⟨Z1495,Z6562,Z1495,Z1495⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7659 u64 64),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3498⟩,⟨⟨Z811,(R (R Z5570 u48 48) u112 112),Z811,Z811⟩,⟨Z1720,Z6819,Z1720,Z1720⟩,⟨Z2658,(R Z7802 u64 64),Z2658,Z2658⟩,Z3780⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5966,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1907 117),Z7065,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2806,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4338 u91 91) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z6054,Z1113,Z1113⟩,⟨Z1967,Z7122,Z1967,Z1967⟩,(R u57 Z2914 57)⟩,⟨⟨(R u14 Z248 14),(R Z4714 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1314,(R Z6386 u46 46),Z1314,Z1314⟩,⟨(R Z2159 u46 46),Z7502,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3245⟩,⟨⟨Z541,(R (R Z5356 u48 48) u112 112),Z541,Z541⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z6658 u46 46),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7701 u46 46),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3593⟩,⟨⟨Z903,(R (R (R Z5734 u48 48) u112 112) u120 120),Z903,Z903⟩,⟨Z1782,(R Z6862 u64 64),Z1782,Z1782⟩,(R u53 Z2721 53),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4486 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1157 87),Z6126,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2003,(R Z7157 u64 64),Z2003,Z2003⟩,(R u57 Z2951 57)⟩,⟨⟨Z316,(R (R (R Z4972 u15 15) u48 48) u112 112),Z316,Z316⟩,⟨Z1344,Z6456,Z1344,Z1344⟩,⟨Z2189,(R Z7535 u46 46),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),(R Z6710 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2452 u112 112),Z7739,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3645⟩,⟨⟨(R u4 Z973 4),Z5788,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6904,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2742 117),Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1178 87),Z6194,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2024,(R Z7244 u46 46),Z2024,Z2024⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6526,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2224,(R Z7639 u46 46),Z2224,Z2224⟩,Z3422⟩,⟨⟨Z745,(R Z5502 u91 91),Z745,Z745⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6763 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2599,(R Z7764 u46 46),Z2599,Z2599⟩,Z3727⟩,⟨⟨(R u68 Z1012 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R Z7033 u46 46) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2759 53),Z4126⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1250 57),Z6266,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7353,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z476,Z5114,Z476,Z476⟩,⟨Z1499,Z6574,Z1499,Z1499⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7674 u46 46),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3527⟩,⟨⟨(R u65 Z845 65),(R Z5583 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,⟨Z2666,(R (R Z7814 u46 46) u64 64),Z2666,Z2666⟩,Z3789⟩,⟨⟨Z1076,Z5986,Z1076,Z1076⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,(R u53 Z2817 53),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4350 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1117,Z6074,Z1117,Z1117⟩,⟨Z1971,Z7128,Z1971,Z1971⟩,(R u57 Z2921 57)⟩,⟨⟨Z264,(R Z4919 u15 15),Z264,Z264⟩,⟨Z1319,Z6402,Z1319,Z1319⟩,⟨Z2166,(R Z7511 u64 64),Z2166,Z2166⟩,(R Z3258 u123 123)⟩,⟨⟨(R u68 Z580 68),(R (R Z5383 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1520 14),(R Z6672 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2412,(R Z7708 u46 46),Z2412,Z2412⟩,Z3613⟩,⟨⟨Z914,(R (R Z5754 u48 48) u112 112),Z914,Z914⟩,⟨Z1790,(R Z6873 u64 64),Z1790,Z1790⟩,(R u53 Z2726 53),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4528 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1162 87),Z6142,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2009,(R Z7166 u64 64),Z2009,Z2009⟩,(R u57 Z2955 57)⟩,⟨⟨(R u87 Z323 87),(R Z5002 u15 15),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1352,Z6474,Z1352,Z1352⟩,⟨Z2196,(R Z7566 u64 64),Z2196,Z2196⟩,Z3357⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u87 Z1593 87),Z6736,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6964,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2747 117),(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4628 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,Z6210,Z1182,Z1182⟩,⟨Z2028,(R (R Z7289 u46 46) u64 64),Z2028,Z2028⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1471,Z6538,Z1471,Z1471⟩,⟨Z2233,Z7646,Z2233,Z2233⟩,Z3428⟩,⟨⟨Z749,(R (R Z5544 u48 48) u112 112),Z749,Z749⟩,⟨(R u65 Z1689 65),Z6773,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u122 122),(R Z7772 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3735⟩,⟨⟨Z1018,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1018,Z1018⟩,⟨Z1871,(R Z7049 u46 46),Z1871,Z1871⟩,(R u53 Z2763 53),Z4149⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4669 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z6280 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z7361 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3200⟩,⟨⟨Z490,Z5156,Z490,Z490⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6610,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u124 Z2278 124),(R (R Z7684 u46 46) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3550⟩,⟨⟨Z864,(R (R Z5673 u48 48) u112 112),Z864,Z864⟩,⟨Z1744,Z6839,Z1744,Z1744⟩,⟨Z2672,(R Z7831 u64 64),Z2672,Z2672⟩,Z3823⟩,⟨⟨Z1090,Z6006,Z1090,Z1090⟩,⟨(R Z1948 u46 46),Z7097,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2844 117),(R Z4282 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4306,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,(R Z6026 u64 64),Z1102,Z1102⟩,⟨Z1959,Z7109,Z1959,Z1959⟩,Z2865⟩,⟨⟨(R u65 Z208 65),(R Z4678 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,Z6350,Z1299,Z1299⟩,⟨(R u121 Z2123 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3209 u122 122)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5176 u48 48) u112 112),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1509,Z6630,Z1509,Z1509⟩,⟨(R Z2318 u46 46),Z7692,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3570⟩,⟨⟨Z888,(R (R Z5691 u48 48) u112 112),Z888,Z888⟩,⟨Z1760,Z6845,Z1760,Z1760⟩,⟨(R Z2692 u60 60),(R Z7841 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4390 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,Z6094,Z1122,Z1122⟩,⟨Z1976,Z7135,Z1976,Z1976⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z280 u78 78),(R Z4950 u15 15),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1328,Z6426,Z1328,Z1328⟩,⟨Z2177,Z7520,Z2177,Z2177⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z595 u80 80),(R (R Z5401 u48 48) u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6690 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2445,(R Z7728 u46 46),Z2445,Z2445⟩,Z3633⟩,⟨⟨(R Z940 u23 23),(R (R Z5769 u48 48) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1808,(R (R Z6880 u46 46) u64 64),Z1808,Z1808⟩,(R u53 Z2735 53),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4574 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1169 87),Z6158,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2014,(R Z7172 u64 64),Z2014,Z2014⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z367 68),(R Z5010 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,Z6494,Z1394,Z1394⟩,⟨Z2212,Z7586,Z2212,Z2212⟩,Z3384⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u32 Z1607 32),Z6742,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2574,Z7756,Z2574,Z2574⟩,Z3696⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6995,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2752 117),(R (R Z4092 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4653 u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1209 87),Z6238,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R Z2052 u8 8) u48 48),Z7333,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5081 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,Z6552,Z1479,Z1479⟩,⟨(R Z2241 u123 123),Z7654,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3489⟩,⟨⟨(R Z754 u80 80),(R (R Z5566 u48 48) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R Z6805 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R (R Z7793 u46 46) u64 64),Z2639,Z2639⟩,Z3756⟩,⟨⟨(R u117 Z1058 117),Z5868,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z7061,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2788 117),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4326 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,Z6038,Z1107,Z1107⟩,⟨Z1964,Z7118,Z1964,Z1964⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4694 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1309,Z6370,Z1309,Z1309⟩,⟨Z2145,Z7499,Z2145,Z2145⟩,(R Z3234 u64 64)⟩,⟨⟨Z526,(R (R (R Z5320 u48 48) u91 91) u112 112),Z526,Z526⟩,⟨(R u32 Z1513 32),Z6646,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2391,(R Z7696 u64 64),Z2391,Z2391⟩,Z3586⟩,⟨⟨Z897,(R (R Z5718 u48 48) u112 112),Z897,Z897⟩,⟨Z1764,(R Z6852 u46 46),Z1764,Z1764⟩,⟨(R u124 Z2706 124),(R (R Z7851 u46 46) u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4406 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z6114,Z1126,Z1126⟩,⟨Z1986,(R Z7148 u46 46),Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z306 u8 8) u15 15) u23 23),(R (R Z4960 u15 15) u91 91),(R (R (R Z306 u8 8) u15 15) u23 23),(R (R (R Z306 u8 8) u15 15) u23 23)⟩,⟨(R Z1338 u122 122),(R Z6446 u64 64),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2186 u122 122),(R Z7527 u46 46),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3337⟩,⟨⟨Z639,(R Z5414 u120 120),Z639,Z639⟩,⟨(R Z1551 u78 78),(R (R Z6700 u46 46) u64 64),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2449 u109 109) u112 112),Z7733,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3641⟩,⟨⟨(R u87 Z956 87),Z5778,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1816,Z6894,Z1816,Z1816⟩,(R u117 Z2739 117),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4595 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1175 87),Z6178,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2021,Z7220,Z2021,Z2021⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z384 u80 80),(R (R (R Z5022 u15 15) u48 48) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6510,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2219,(R Z7619 u46 46),Z2219,Z2219⟩,Z3413⟩,⟨⟨Z742,(R (R (R Z5492 u48 48) u91 91) u112 112),Z742,Z742⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6747 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2582,Z7760,Z2582,Z2582⟩,Z3719⟩,⟨⟨(R u68 Z1006 68),(R (R Z5838 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z7021 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2756 53),(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),Z6254,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7347,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u14 Z459 14),(R (R Z5108 u48 48) u112 112),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1496,(R Z6566 u64 64),Z1496,Z1496⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z7662,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,Z3501⟩,⟨⟨(R u1 Z814 1),(R (R Z5571 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z6825 u46 46),Z1726,Z1726⟩,⟨(R Z2660 u123 123),Z7806,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3784⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5974,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1909 117),Z7066,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2807 53),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6058,Z1114,Z1114⟩,⟨Z1968,(R Z7124 u46 46),Z1968,Z1968⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z251 u8 8),Z4732,(R Z251 u8 8),(R Z251 u8 8)⟩,⟨Z1315,Z6390,Z1315,Z1315⟩,⟨(R Z2161 u46 46),Z7506,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3246⟩,⟨⟨(R Z543 u91 91),(R (R Z5366 u48 48) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1517 14),Z6662,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z7702,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3594⟩,⟨⟨Z908,(R (R Z5736 u48 48) u112 112),Z908,Z908⟩,⟨Z1787,(R Z6865 u46 46),Z1787,Z1787⟩,(R u53 Z2722 53),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4490,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1158 87),Z6129,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2005,(R Z7159 u46 46),Z2005,Z2005⟩,(R u57 Z2952 57)⟩,⟨⟨(R u87 Z317 87),(R Z4977 u15 15),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1346,Z6462,Z1346,Z1346⟩,⟨Z2190,(R Z7551 u64 64),Z2190,Z2190⟩,Z3352⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5429 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),Z6721,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2507,(R Z7740 u64 64),Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6910,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2743 117),(R Z3958 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4622 u48 48) u109 109) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1179 87),Z6196,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2025,Z7249,Z2025,Z2025⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6530 u64 64),Z1447,Z1447⟩,⟨Z2226,Z7640,Z2226,Z2226⟩,Z3424⟩,⟨⟨Z746,(R (R Z5505 u91 91) u120 120),Z746,Z746⟩,⟨(R (R u32 Z1628 32) u64 64),Z6767,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2602,(R (R Z7765 u46 46) u64 64),Z2602,Z2602⟩,Z3729⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z7035 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2760 53),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4665 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z6270,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7356,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z3183 u46 46)⟩,⟨⟨Z482,(R (R Z5131 u48 48) u112 112),Z482,Z482⟩,⟨Z1500,(R Z6598 u64 64),Z1500,Z1500⟩,⟨(R u124 Z2271 124),(R Z7677 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3528⟩,⟨⟨(R u65 Z851 65),Z5586,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,Z6833,Z1736,Z1736⟩,⟨Z2667,(R Z7817 u64 64),Z2667,Z2667⟩,Z3799⟩,⟨⟨Z1082,Z5990,Z1082,Z1082⟩,⟨Z1928,Z7089,Z1928,Z1928⟩,(R u53 Z2818 53),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4354 u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,Z6078,Z1118,Z1118⟩,⟨Z1972,Z7131,Z1972,Z1972⟩,(R u57 Z2922 57)⟩,⟨⟨Z270,(R Z4920 u15 15),Z270,Z270⟩,⟨Z1320,Z6406,Z1320,Z1320⟩,⟨Z2167,Z7512,Z2167,Z2167⟩,(R Z3259 u123 123)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5390 u48 48) u109 109) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R Z6674 u46 46),Z1531,Z1531⟩,⟨Z2413,(R Z7714 u46 46),Z2413,Z2413⟩,Z3614⟩,⟨⟨Z915,(R (R (R Z5761 u48 48) u109 109) u112 112),Z915,Z915⟩,⟨Z1793,(R Z6874 u46 46),Z1793,Z1793⟩,(R u53 Z2728 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1163 87),Z6146,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2010,(R Z7167 u46 46),Z2010,Z2010⟩,(R u57 Z2956 57)⟩,⟨⟨(R u87 Z327 87),(R (R Z5004 u15 15) u109 109),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1358,(R Z6478 u46 46),Z1358,Z1358⟩,⟨Z2198,Z7567,Z2198,Z2198⟩,Z3359⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5472 u91 91),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u87 Z1594 87),Z6737,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7747 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3684⟩,⟨⟨(R u4 Z984 4),(R (R Z5800 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6966,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2748 117),(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4634 u109 109) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1193 32),Z6214,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2029,(R Z7292 u64 64),Z2029,Z2029⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z422 65),(R Z5046 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,Z6542,Z1472,Z1472⟩,⟨(R Z2236 u123 123),(R Z7648 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3430⟩,⟨⟨Z750,Z5550,Z750,Z750⟩,⟨(R u65 Z1692 65),(R Z6775 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),(R Z7781 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3737⟩,⟨⟨Z1023,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R Z7052 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2784 117),Z4150⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4670 u48 48) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1280 121),Z6282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z7384 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3204⟩,⟨⟨(R Z491 u78 78),(R (R Z5158 u48 48) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1504 32),(R Z6614 u46 46),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2282 124),(R Z7686 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3563⟩,⟨⟨Z877,(R (R (R Z5680 u48 48) u109 109) u112 112),Z877,Z877⟩,⟨Z1746,Z6841,Z1746,Z1746⟩,⟨Z2673,(R Z7832 u64 64),Z2673,Z2673⟩,Z3826⟩,⟨⟨Z1093,Z6010,Z1093,Z1093⟩,⟨(R Z1949 u46 46),(R Z7103 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 (R u87 Z2845 87) 117),(R (R Z4286 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35128 ok35128)
