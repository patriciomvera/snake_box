import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38594 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 990896381961420826) (lf 155653)) (node (lf 3288670247) (lf 139646903238756) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 1135024762163740726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13208400238163494748198) (lf 1022435875420307518) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1646725) (lf 3441009) (lf 7969840206738331500580) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 138550948364346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1144030862041153620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 7674584201973245181964) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 16107217008) (lf 1044942878306500668) (lf 5570256915)) (node (lf 101716973625493) (lf 1144008871808253996) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237843) (lf 1022424877082640398) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389566549) (lf 1044926382544830478) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983751221386) (lf 8926265398) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1080959575597514798) (lf 139100906021037) (lf 139100906021037)) (node (lf 119311374549144) (lf 1022421579755667488) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072817) (lf 7969849205141493235732) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1597573) (lf 3342663) (lf 7674593220167616217120) (lf 1597573)) (node (lf 3154485291) (lf 126455380754476) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 918836585008037946) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 124809335324742) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3187075) (lf 7674674288259443916838) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 131955623329876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845455) (lf 9298239994716249522262) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510795824) (lf 1044942875085275148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 954857684640038919) (lf 990906280384790596) (lf 99516071190675)) (node (lf 34638307680279) (lf 8855401020266358947884) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834291348) (lf 1022431474555158548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 8191210130727875624974) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858203) (lf 102263507681338) (lf 6375858203) (lf 6375858203)) (node (lf 8523341871) (lf 8855274923874838855732) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 1022425978070679588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3490135) (lf 8191201133424225517600) (lf 565253)) (node (lf 33538124898317) (lf 139649654702126) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 1135009369001033786) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 127558584303704) (lf 1941675) (lf 1941675))) (node (node (lf 918828891648401540) (lf 8925921287) (lf 1044936280431329328) (lf 918828891648401540)) (node (lf 132503030833297) (lf 819296) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473473078722576) (lf 1144046255204073572) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 958563) (lf 5903633721598635327502) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 95666572099630) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 9371756733043346669614) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 8191029990041315360788) (lf 2072827) (lf 2072827))) (node (node (lf 11476983971) (lf 981901275925528660) (lf 11476983971) (lf 11476983971)) (node (lf 1548449) (lf 9371909858729212428340) (lf 1548449) (lf 1548449)) (node (lf 69825498701911) (lf 1022421580829409328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 7674674279463350894614) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598023) (lf 3391845) (lf 127558114082848) (lf 598023)) (node (lf 130304007577741) (lf 14362001462) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 112156897706060) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 990874390789013516) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 13691314252) (lf 7231970454783723536440) (lf 5436219409)) (node (lf 1482805) (lf 6862972516317008347180) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1022425976460066828) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8191048001141289992206) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 98964972765236) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 918829987938271278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 1022424877887946778) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 6494001592850987663380) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810742502202318980) (lf 119855693725786) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55530505150531) (lf 981886979388424246) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315920) (lf 120958627897400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260721) (lf 127558114000918) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 990910675612794906) (lf 155655)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 6711672886) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 127558584090686) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384601) (lf 3391859) (lf 7969849213937586257956) (lf 1384601)) (node (lf 97318524477583) (lf 119860458373196) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989003) (lf 9372081013107238862932) (lf 14966989003) (lf 14966989003)) (node (lf 16175194343) (lf 7674638245168773726220) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 16912449543) (lf 8191327249606954909756) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8043699245025388494892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237829) (lf 124809334865934) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 990888684574605326) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375612443) (lf 131950321729590) (lf 6375612443) (lf 6375612443)) (node (lf 139100905971885) (lf 1080959575597547566) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696389844703002698) (lf 1022431475360464928) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3416479) (lf 999920073488187412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3244369) (lf 7969786161343779700768) (lf 1597575)) (node (lf 11611234467) (lf 98967723868206) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 7896161328929044070458) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1130522267685158992) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 990895283255083046) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 14362083414) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978771065159822) (lf 1135026961187078234) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194321) (lf 127558113918988) (lf 16175194321) (lf 16175194321))) (node (node (lf 954846693886673028) (lf 1035922481221517356) (lf 999920077514719312) (lf 954846693886673028)) (node (lf 93696104730988573316399126) (lf 9371927868729675431980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 1130525562193559572) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 990906276760911886) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858191) (lf 1135009369739460666) (lf 6375858191) (lf 6375858191)) (node (lf 140200551866543) (lf 8486421107193269551156) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053766869) (lf 1022413883576811558) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195157) (lf 8191075027137100775446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3359067) (lf 7969849211738563002400) (lf 1613957)) (node (lf 33538124849165) (lf 116560312827956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 9298194943326812946490) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 127558584352862) (lf 1958059) (lf 1958059))) (node (node (lf 11745222795) (lf 11543830572) (lf 8191201142220318539824) (lf 11745222795)) (node (lf 1466419) (lf 17046683744) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1022395190134030348) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 7010438366023221690382) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 981880382318624814) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631447) (lf 124809334931478) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 6789122476433113088020) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 116557158842452) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 9371927873127721943092) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 1022435874480783408) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 7674701301061115166742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3359079) (lf 7969786163542802956324) (lf 598033)) (node (lf 130304812884109) (lf 15435874358) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 9298239989218691383372) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 8191048000041778364428) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 14362402902) (lf 7674701319752812838968) (lf 14026940559)) (node (lf 33538930286629) (lf 9371729710346070769708) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 1022439170599796748) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 6936696425724523053070) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 1135006071070359604) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 7896161322331974303790) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288981) (lf 972862188551864346) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 6936768486617095995412) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 8926298208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 954875276826345526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 127558584041528) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 7010483408616565243930) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 6789140497428692369440) (lf 286731)) (node (lf 15637749927) (lf 11543167020) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 139646433263670) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022435875822960708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3539315) (lf 999920074561929252) (lf 1138699)) (node (lf 96218744414351) (lf 131955086458956) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027382927) (lf 9371927891819419615318) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 8191183108030599725068) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 17046757502) (lf 990906279982137406) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8043735273822407524396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 1022407285298987028) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908508340) (lf 8191183109130111352846) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 4228128783) (lf 139646903238710) (lf 4228128783) (lf 4228128783)) (node (lf 4228341815) (lf 9371981913024715604014) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 1130525562998865952) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3162451) (lf 6936804522011184791584) (lf 1335443)) (node (lf 12550791339) (lf 116559910174766) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 8043744288718243676218) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 1130525566220091472) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 8191210143922015158310) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 138552827412566) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 138546787418208) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177905) (lf 5903624714399380570126) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 810743599364210734) (lf 127558248792158) (lf 1237015)) (node (lf 3825655833) (lf 1144008871808598060) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 1022407285433204758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716105818168) (lf 127558113935374) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6509830169) (lf 112159112298572) (lf 6509830169) (lf 6509830169)) (node (lf 12819308721) (lf 954862083492184116) (lf 12819308721) (lf 12819308721)) (node (lf 121510666338508) (lf 1022424878693253158) (lf 121510666338508) (lf 121510666338508)) (node (lf 3326229) (lf 7305658333195195957270) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3490139) (lf 990899680899006496) (lf 581639)) (node (lf 97318390292621) (lf 12080414772) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 7896161338824648720460) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 7010402336126691033100) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 12080021511) (lf 8191210149419573297200) (lf 2214731791)) (node (lf 3959840803) (lf 17046683748) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579089) (lf 1022405085738827788) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 990874390923231246) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 1144009971319816199) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 7822257252446690033710) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116066455) (lf 1130491477735243802) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065690684) (lf 990879888884105236) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274414891845003001860) (lf 1135023663390621780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 1135006070466150452) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612375) (lf 127558583975984) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 1044939577221431318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 7010591500505180471332) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 112162668904506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 9298122900026426048596) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 7231844329804901122060) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 786439) (lf 127558114279480) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 8855247897879028072492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 1022399588314824718) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 990879888481452046) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426299748362) (lf 1144013270459334708) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1423171021246464044) (lf 9298113871936450363438) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510288921) (lf 1130525562596212762) (lf 6510288921) (lf 6510288921)) (node (lf 17114783967) (lf 7231952420594004721684) (lf 17114783967) (lf 17114783967))) (node (node (lf 127005338427555) (lf 131950321729632) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747322053) (lf 1135019264605519926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859747) (lf 1022435875286089788) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 8191075029336124031002) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 990882088712699936) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1144046255204073526) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 127558584139844) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403029131) (lf 3424633) (lf 990888686185218086) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 119860995244116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966939847) (lf 1144031961552781398) (lf 14966939847) (lf 14966939847)) (node (lf 1958063) (lf 8191201122429109239820) (lf 1958063) (lf 1958063))) (node (node (lf 10182836929063844724740) (lf 94566925910060) (lf 8191327250706466537534) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 8043744281021662281772) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 1022420479438716948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974935) (lf 1044938477172916238) (lf 974935) (lf 974935))) (node (node (lf 4228079639) (lf 954865384510095418) (lf 4228079639) (lf 4228079639)) (node (lf 8523341883) (lf 954862082686631988) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 1022418281489170468) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 1044919786011836438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3490133) (lf 8191183119025716002848) (lf 1089541)) (node (lf 6862972516324592599178) (lf 11677761582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 981886979791339578) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 138003475005528) (lf 1958125) (lf 1958125))) (node (node (lf 774698310208405636) (lf 3441023) (lf 1044957170481479718) (lf 774698310208405636)) (node (lf 16174686383) (lf 126458467762266) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078755400) (lf 1135039055815114848) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132506789224625) (lf 990873291411587086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83573018345606) (lf 837765192095219719) (lf 83573018345606) (lf 83573018345606)) (node (lf 12416622745) (lf 9371981911925203976236) (lf 12416622745) (lf 12416622745)) (node (lf 122610110882003) (lf 1022420479572934678) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 2617548835) (lf 1135019264605519877) (lf 2617548835) (lf 2617548835)) (node (lf 1564833) (lf 8043744285419708792884) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 124809335062566) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7010555464011580047382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1044949473497317408) (lf 1630343)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 9298113888429124780108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 5682272791614206427148) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 12483338298) (lf 990910677089189936) (lf 3288473613)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1022418279878557708) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 6493947546356924235790) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 9297996778346138517550) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1022418280818081818) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549821) (lf 7010501419716539875348) (lf 16980549821) (lf 16980549821))) (node (node (lf 6641602578041397330052) (lf 117656670470230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 9372026952319524274228) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1022424879901212728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457327) (lf 1044949472826228758) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3457387) (lf 990893084097576996) (lf 1646727)) (node (lf 34637904994343) (lf 12483035194) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 116554944217172) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 8191075021639542636556) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1812111379) (lf 819207) (lf 7969849227131725791292) (lf 1812111379)) (node (lf 101716973740197) (lf 963864884029079596) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1022413881966198798) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1044925283033186318) (lf 958565) (lf 958565))) (node (node (lf 119857170497674) (lf 116557158711350) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685107373) (lf 981880382721572910) (lf 12685107373) (lf 12685107373)) (node (lf 119311374647496) (lf 1022413883174158368) (lf 119311374647496) (lf 119311374647496)) (node (lf 17114587327) (lf 7010609506107596963860) (lf 17114587327) (lf 17114587327))) (node (node (lf 1035923583082487942) (lf 126452897726564) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 954875284410613892) (lf 1080980466318344246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076771388835266596) (lf 1022424880303865918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 7010609509406131847194) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 8191210137324945391642) (lf 286725)) (node (lf 3825541159) (lf 139647037456484) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 119853479051318) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 120959030550590) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1253521) (lf 3457393) (lf 990895283120865316) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 139650460008506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1080980466318475348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 7969732107153134878732) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 16107233392) (lf 990900782289698876) (lf 10134659219)) (node (lf 134702591025301) (lf 7822257251347178405932) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1022425976594284558) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 6789194530728616263694) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813719) (lf 9060483126) (lf 2214813719) (lf 2214813719)) (node (lf 12685058221) (lf 1135002771931267118) (lf 12685058221) (lf 12685058221)) (node (lf 119311240331416) (lf 1130507970812559392) (lf 119311240331416) (lf 119311240331416)) (node (lf 17047716080) (lf 990896381558767636) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1138823) (lf 3375437) (lf 1044926383752790048) (lf 1138823)) (node (lf 3959791659) (lf 131952938975276) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8855355991966666555450) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 1130525565549002822) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 3219847) (lf 990893084231794726) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 138552693194836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159878) (lf 119853479100506) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1657386792661942320) (lf 990906276626694156) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117110136283283) (lf 981879285692973100) (lf 999920076709412932) (lf 117110136283283)) (node (lf 34638307581975) (lf 9298122878036193493036) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1044939576684560398) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228046863) (lf 1080966174076698682) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 9297996781644673400884) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1022431475628900388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 7674566193072293806102) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3178841) (lf 7231979448788838760480) (lf 1155205)) (node (lf 33538393350181) (lf 12080037940) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 1144016568389992506) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 124809469722718) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 11543085061) (lf 7010609521500759752752) (lf 1171471)) (node (lf 16174686377) (lf 15435874400) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461164236816) (lf 9372026979807314968678) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 6493929531958414721038) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 95666437914670) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 837765192095285294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 1130517865746268182) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 1044917586854330388) (lf 2089211) (lf 2089211))) (node (node (lf 12013854883) (lf 116554675683333) (lf 12013854883) (lf 12013854883)) (node (lf 12416589985) (lf 981883681256456244) (lf 12416589985) (lf 12416589985)) (node (lf 6510338135) (lf 1022424879364341808) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 8191183113528157863958) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598021) (lf 3424613) (lf 1044957170078826528) (lf 598021)) (node (lf 103915460010125) (lf 14630469686) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1135019264605683788) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 8191029985643268849676) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 14228168788) (lf 7674692312553558081592) (lf 9731956877)) (node (lf 31339638579237) (lf 7822203208151649861676) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698586323) (lf 1022431474018287628) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 6125039686479826386958) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 98964972798004) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 918829988206706734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973401685) (lf 1022425977399590938) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 7010510426915794632724) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 119855827943514) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 102261024309302) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315872) (lf 124809335210040) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 1044957169407737878) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 8191327230915257237530) (lf 286727)) (node (lf 11342766245) (lf 1135039056419192944) (lf 11342766245) (lf 11342766245)) (node (lf 15503909063) (lf 139646433230902) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646745) (lf 3424627) (lf 990896382632509476) (lf 1646745)) (node (lf 105015240155279) (lf 13690994764) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 981902372954128470) (lf 14027415695) (lf 14027415695)) (node (lf 1974511) (lf 7969786150348663422988) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 16912539772) (lf 999920076172542012) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 9298077842039919706156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 127558583697422) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549845) (lf 8191147080333092323342) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214780943) (lf 138546787041285) (lf 2214780943) (lf 2214780943)) (node (lf 1135011022429913260) (lf 1144009971320258606) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12765696389844703002650) (lf 1022435873407041568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 5903651740395191353366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3260753) (lf 990888685782564896) (lf 1204363)) (node (lf 12550774955) (lf 11677384750) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 954865382027067450) (lf 14564335817) (lf 14564335817)) (node (lf 1007727) (lf 124809335406672) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 3441021) (lf 7674701309857208188966) (lf 1155085)) (node (lf 11215841098488869093392) (lf 14362116182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065127054) (lf 1144034160576036954) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194289) (lf 1044957168736649228) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230218758660702340) (lf 1035922479140667399) (lf 127558114476112) (lf 7822230218758660702340)) (node (lf 1515577) (lf 1035922479141093420) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 127558583746580) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 8191291195521168441358) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844508694) (lf 1144016568860000314) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 139650796044462) (lf 8855355988668131672116) (lf 139650796044462) (lf 139650796044462)) (node (lf 139103053766861) (lf 1022418281623388198) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227925) (lf 1044923084546768918) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3391835) (lf 990896382364074016) (lf 122887)) (node (lf 90673421238059478307651620) (lf 117659824472116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 5534662810227242549260) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 11678031918) (lf 1044938479454617648) (lf 783705509597364358)) (node (lf 3691421747) (lf 15435874404) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 1022398488668962828) (lf 16174948553) (lf 16174948553)) (node (lf 974899) (lf 7305586271203111387150) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 1080959577141149742) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1080959575597170734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 118211661586583) (lf 1130525562327777302) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 6936696429023057936404) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528894341157) (lf 1035944469373550599) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295642878112) (lf 98962758172724) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8523604059) (lf 124809335144496) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 7969849206241004863510) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3408231) (lf 8191147092427720228900) (lf 335897)) (node (lf 6936768500368374268044) (lf 16107044918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 6051252709085342334988) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 14630838362) (lf 8191210153817619808312) (lf 10805715085)) (node (lf 33538930286613) (lf 7822230229749414133804) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 7010483402019495477262) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 1144013269854748677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860085) (lf 8043735274921919152174) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385289) (lf 1022435873004388378) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 7010555462912068419604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 9060515936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 963882476215304246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 1022421581634715708) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 6936714450018637217824) (lf 548875)) (node (lf 11879653541) (lf 102266124582956) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 1135033558256894006) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 124809335308356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3252619) (lf 127558114115620) (lf 1006739467)) (node (lf 105015105904783) (lf 138552156323916) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845521) (lf 1035945568885276758) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 7010609501709550452748) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 783720902088310828) (lf 8191291221909447508030) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 954857685445673004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 1022408384810631188) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 7010609502809062080526) (lf 2023543) (lf 2023543))) (node (node (lf 6375612431) (lf 139646432886791) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705591) (lf 9298239972726016966702) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350227) (lf 127558583844896) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 7674539171474529533974) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7010591498306157215776) (lf 1597587)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 963872581281824826) (lf 5167996995) (lf 5167996995)) (node (lf 811051) (lf 127558584238160) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 990910676418101286) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 139646433263712) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 6124985643284297842702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 95666437537838) (lf 5838921751) (lf 5838921751)) (node (lf 3825639449) (lf 1080958476085919788) (lf 3825639449) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 1022408384944848918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338862694456) (lf 1044957168870866958) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6509830161) (lf 112159112331340) (lf 6509830161) (lf 6509830161)) (node (lf 12819308705) (lf 8855392017465150701620) (lf 12819308705) (lf 12819308705)) (node (lf 138553297944788) (lf 1022425978204897318) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1171591) (lf 3539291) (lf 1044942876427452448) (lf 1171591)) (node (lf 103915460059301) (lf 126455917625396) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 8043735291414593568844) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 7674485122781442850828) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 12080701492) (lf 1044942877501194288) (lf 3288473615)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823225868432) (lf 1022407284762116108) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395718072385586) (lf 8191029986742780477454) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 8043618181331607306286) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571270) (lf 1022407285701640218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347516) (lf 8191075026037589147668) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517145063587) (lf 981902375437156438) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 1144013269855109172) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 1022420481854636088) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 990899680227917846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3359083) (lf 7231952429390097743908) (lf 1187975)) (node (lf 8707709974640019669132) (lf 116560715481146) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9371909876321398472788) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 7305631306099873546252) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 1106016) (lf 1044957171689439288) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1022401787338113038) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 8191075022739054264334) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868947) (lf 102263507337270) (lf 120409073868947) (lf 120409073868947)) (node (lf 11658900734477227950124) (lf 963865984212058158) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 103971162662587912732344344) (lf 127558583795738) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783935) (lf 7674674278363839266836) (lf 17114783935) (lf 17114783935))) (node (node (lf 783718705347707014) (lf 138547391594592) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7822338331541218279556) (lf 1144026463994478646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 64328208785445) (lf 120958896332860) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227961) (lf 1044923084815204378) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1044925284241145888) (lf 1138821)) (node (lf 15637815465) (lf 119858310889516) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1144052852273938486) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 1022431477910601798) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476770955) (lf 3449251) (lf 8191147093527231856678) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 14227865684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966939791) (lf 1135024762163855446) (lf 14966939791) (lf 14966939791)) (node (lf 1974385) (lf 1044938477038698508) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 837764097616855084) (lf 999920076306759742) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 963864884700430380) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 1022421578950361108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974903) (lf 7674701296663068655630) (lf 974903) (lf 974903))) (node (node (lf 6375563287) (lf 963872583764852794) (lf 6375563287) (lf 6375563287)) (node (lf 4228309039) (lf 981883680853508148) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 1022420480512458788) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3359063) (lf 1044936279357587488) (lf 106501)) (node (lf 1417261) (lf 126455514972206) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9298140900131284402234) (lf 1679563) (lf 1679563)) (node (lf 1941731) (lf 999917871176597592) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 3473791) (lf 6936804530807277813808) (lf 918813498284261508)) (node (lf 11879686313) (lf 131956025983066) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 1144046255204073568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16174948529) (lf 8191020979543525720078) (lf 16174948529) (lf 16174948529))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 9372026947921477763116) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748167) (lf 1022421579084578838) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 7010438369321756573716) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 1135019265209892940) (lf 11208532131) (lf 11208532131)) (node (lf 12685090993) (lf 963869282746941492) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034775) (lf 127558583894054) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 8191147084731138834454) (lf 3162395) (lf 3162395)))) (node (node (node (lf 57349) (lf 3490145) (lf 990910676015448096) (lf 57349)) (node (lf 97318390243469) (lf 12482723894) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 9371900864724097204300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 12482723847) (lf 999920075367235632) (lf 5435957261)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1022420478901846028) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 954862085975212084) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 9371783754641110941742) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061472918) (lf 1022420479841370138) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980484317) (lf 7231862348601457147924) (lf 16980484317) (lf 16980484317))) (node (node (lf 774711505958748292) (lf 1035945571099918422) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1022425979412856888) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 990910675344359446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1044936279626022948) (lf 1187973)) (node (lf 26941189316623) (lf 12483067962) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1035944469373648980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1044923083875680268) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1106020) (lf 990896384243122236) (lf 3422724115)) (node (lf 103915996995749) (lf 981879282806997036) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623812) (lf 1022418280012775438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 6936723447322287325198) (lf 958549) (lf 958549))) (node (node (lf 119859250946194) (lf 117656670355510) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091067) (lf 8855419035764380090414) (lf 16980091067) (lf 16980091067)) (node (lf 977398781112287384) (lf 1130500274231050272) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9408965512754617893054) (lf 990895282047123476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035923583015338118) (lf 131950321729636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954875284611965060) (lf 1135023662652096566) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 1022425979815510078) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8191201130125690634266) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 1044939577489866778) (lf 548869)) (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 14430036163) (lf 1035947767908483126) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777095) (lf 1022439173955239998) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384593) (lf 3482023) (lf 8191201135623248773156) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 116561923440716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1144030862041186388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 8191093036038052151308) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 16912449541) (lf 990906279847919676) (lf 10403094675)) (node (lf 103915996881045) (lf 7896044227642150830124) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 1022431474152505358) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564565) (lf 6936768483318561112078) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214813711) (lf 8926298166) (lf 2214813711) (lf 2214813711)) (node (lf 16980091061) (lf 1144009971320225838) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8191210134026410508308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3457357) (lf 7010555469509138186272) (lf 1204359)) (node (lf 3959808043) (lf 138550008840236) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9298077849736501100602) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 127558584156230) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 3375485) (lf 1044936279760240678) (lf 11476885643)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 1035947767908532314) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792527724592) (lf 990910674673270796) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 117110136316053) (lf 94566926254124) (lf 127558114394182) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 9371909854331165917228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587207) (lf 1022435872601735188) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 990899679691046926) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375530511) (lf 1080966174210916410) (lf 6375530511) (lf 6375530511)) (node (lf 17114325179) (lf 9371783757939645825076) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 124809335046180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 7969714098252183502870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3227993) (lf 7305766425083811184672) (lf 1220741)) (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 1080966172667314234) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 138003609256030) (lf 2056431) (lf 2056431))) (node (node (lf 9961448974183116652550) (lf 11543814188) (lf 7969840213335401267248) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 16107044960) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9372081023002843512934) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 6789077437138304417806) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 95666572132398) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 918829986595913774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 5903651739295679725588) (lf 2056411) (lf 2056411))) (node (node (lf 12013887651) (lf 116557158809684) (lf 12013887651) (lf 12013887651)) (node (lf 1515697) (lf 981883681524891700) (lf 1515697) (lf 1515697)) (node (lf 8523620447) (lf 1022425978875985968) (lf 8523620447) (lf 8523620447)) (node (lf 3178789) (lf 990895282181341206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3457381) (lf 6789194542823244169252) (lf 204817)) (node (lf 130304812884133) (lf 786486) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 1035940071327170636) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 5903651734897633214476) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 14228185172) (lf 990895284463042616) (lf 10805715087)) (node (lf 31339638579221) (lf 7895990184446622285868) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916739) (lf 1022435872064864268) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 6493974567954688507918) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1035926879268028468) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 9298077843139431333934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348809) (lf 1022431474957811738) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902529118) (lf 990883187419037716) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003282983) (lf 1035947769988956250) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042054213) (lf 1135009369000722486) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 1022439173552586808) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 6493974574551758274586) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 999920073890840602) (lf 548871)) (node (lf 11879653543) (lf 95669054717996) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 126450683117622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 1022431477776384068) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646761) (lf 3473779) (lf 8191210142822503530532) (lf 1646761)) (node (lf 131404458762415) (lf 13691027532) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988999) (lf 981902373222563926) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 8191147079233580695564) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 17046741118) (lf 1044957171957874748) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371864818334892130348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 1022399588717477908) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 7010591488410552565774) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128791) (lf 138547391594550) (lf 4228128791) (lf 4228128791)) (node (lf 1564735) (lf 8855473078959908634670) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 124809335013408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 6493947550754970746902) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3293521) (lf 8191147090228696973344) (lf 1335435)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 8855392020763685584954) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 138003474939984) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 7969849215037097885734) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 126458199326806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978770662473870) (lf 1035947767908565082) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177961) (lf 5534689832924518449166) (lf 16175177961) (lf 16175177961))) (node (node (lf 954862087049461892) (lf 1080958477495304236) (lf 999920078051590232) (lf 954862087049461892)) (node (lf 3825655861) (lf 1080958476085887020) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1022401787874983958) (lf 52232641372183) (lf 52232641372183)) (node (lf 139654554501334) (lf 8191327224318187470862) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10551960982613441822734) (lf 954875280114745420) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12819341473) (lf 9298077846437966217268) (lf 12819341473) (lf 12819341473)) (node (lf 139103053717709) (lf 1022420480646676518) (lf 139103053717709) (lf 139103053717709)) (node (lf 3277077) (lf 6789140491931134230550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 188423) (lf 3440987) (lf 8191210140623480274976) (lf 188423)) (node (lf 90673421238057828838834188) (lf 119858847760436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 5682236762817187397644) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 11678048302) (lf 7969849220534656024624) (lf 1187857)) (node (lf 3959857203) (lf 16107044964) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 1022399588180606988) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 7674521152677973508110) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 1135002771930923054) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 127558583762966) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347516) (lf 7010483405318030360596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1080980467727859796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 1035926877187604532) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 1022439173015715888) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 990896381692985366) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3424615) (lf 1044931881579446308) (lf 598041)) (node (lf 8707709976289488486564) (lf 16912449590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 8043744303011894837332) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980517101) (lf 6493974566855176880140) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 786437) (lf 1044939579503132728) (lf 11879456909)) (node (lf 31339638464533) (lf 7896017206044386557996) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 127558583681036) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1144013270325116980) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 954858784957300782) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385241) (lf 124809334964250) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 990888684977258516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952419553286) (lf 126452763508832) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111478853827) (lf 112156897542198) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892579) (lf 1022424880169648188) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 7969714100451206758426) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 7010501426313609642016) (lf 286739)) (node (lf 12416524453) (lf 112161729380396) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1144040757645852726) (lf 5973286983) (lf 5973286983)) (node (lf 131957033582792) (lf 1022439174357893188) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1812045835) (lf 3375481) (lf 1044957170347261988) (lf 1812045835)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988943) (lf 1080981565830070358) (lf 14966988943) (lf 14966988943)) (node (lf 2089199) (lf 7674692288364302270476) (lf 2089199) (lf 2089199))) (node (node (lf 7748434236364146507923) (lf 810742499852582956) (lf 1044949475510583358) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 954857685714108460) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510330671253) (lf 1022413882368851988) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040503) (lf 990895281644470286) (lf 1040503) (lf 1040503))) (node (node (lf 6375858209) (lf 918836587491065914) (lf 6375858209) (lf 6375858209)) (node (lf 4228341807) (lf 9372026949020989390894) (lf 4228341807) (lf 4228341807)) (node (lf 122610379350171) (lf 1022408385884373028) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 990876590483390486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3391829) (lf 7674674284960909033504) (lf 1597603)) (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 8855401027962940342330) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 120960775381080) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3383707) (lf 999920074696146982) (lf 112711552835723)) (node (lf 11879702697) (lf 14630518874) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 1080990361923141728) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 6493920524759159963662) (lf 16175145169) (lf 16175145169))) (node (node (lf 84023517546404981246148614) (lf 95661135872007) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 1144008871808630828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215052822) (lf 1022413882503069718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862694456) (lf 5682272796012252938260) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1297089471455625232) (lf 1035940073541779532) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564857) (lf 9298113875234985246772) (lf 1564857) (lf 1564857)) (node (lf 138553297944780) (lf 1022431475763118118) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1044943975939096608) (lf 1237127)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 954875277631717452) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 8190993956846249820172) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 1089590) (lf 1044943977012838448) (lf 5435957263)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022408384273760268) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1044917586451677198) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 98964972421172) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276715) (lf 837765194645454894) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 1022408385213284378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549869) (lf 1044923084412551188) (lf 16980549869) (lf 16980549869))) (node (node (lf 99517413499043) (lf 117656670437462) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1144013269855141940) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1022421581366280248) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 990906277297782806) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3391851) (lf 7674674287159932289060) (lf 1253511)) (node (lf 8707709976289488437388) (lf 117660227125306) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 981901273442500692) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 7674566187574735667212) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 819205) (lf 7231979464182001549372) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 918828887084285996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369477) (lf 1022405085873045518) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1044923084009897998) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868939) (lf 102263641554998) (lf 120409073868939) (lf 120409073868939)) (node (lf 1423205656064065580) (lf 8855401021365870575662) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 119311441764553) (lf 1022407286104293408) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114718431) (lf 990893083023835156) (lf 17114718431) (lf 17114718431))) (node (node (lf 8486285992611741450374) (lf 138547525812320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 963886874261880886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134604257418382426180) (lf 1130525564877914172) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277113) (lf 7010555466210603302938) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6789149504627947126816) (lf 1204357)) (node (lf 15637881001) (lf 11543511084) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 7822338323837052616762) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 1130517868967493702) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624254603) (lf 3473785) (lf 1044931881713664038) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 14227898452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 8855473100950141190230) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662171728) (lf 990896381021896716) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 83418980840614172431630340) (lf 918828890909671468) (lf 127558114328638) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 963864884968865836) (lf 34638441930775) (lf 34638441930775)) (node (lf 9002984002601856041108) (lf 1022424877485293588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 7969849201842958352398) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228079631) (lf 981886982274367546) (lf 4228079631) (lf 4228079631)) (node (lf 69823216672815) (lf 1144013269854765108) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029675210) (lf 1022421580024102948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 6789122477532624715798) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3408215) (lf 7010609512704666730528) (lf 172037)) (node (lf 26941055131685) (lf 131953073193006) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 1035930175722487866) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 1022439175700070488) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7010591507102250238000) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 138553095848026) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226405969936) (lf 1144052852273938528) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 1044916486940033038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657945956486) (lf 963865986695086126) (lf 117657945956486) (lf 117657945956486)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 7674521155976508391444) (lf 1007707) (lf 1007707))) (node (node (lf 11476967587) (lf 1135019265344110668) (lf 11476967587) (lf 11476967587)) (node (lf 1548473) (lf 8855401024664405458996) (lf 1548473) (lf 1548473)) (node (lf 69825498701915) (lf 1022418282294476848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490079) (lf 6936804516513626652694) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139271) (lf 3514795) (lf 8191327234213792120864) (lf 139271)) (node (lf 130304007577765) (lf 13690830902) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 8043744298613848326220) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 6789077436038792790028) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 12483354682) (lf 127558114213936) (lf 3288604689)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1022421578413490188) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 7969687072256372719630) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 963869285229969460) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 7822338317239982850094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 1022421579353014298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980484285) (lf 7969732111551181389844) (lf 16980484285) (lf 16980484285))) (node (node (lf 810740302977712260) (lf 1080981567239487574) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 954865381221548086) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8191327228716233981974) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253509) (lf 3375473) (lf 7010609514903689986084) (lf 1253509)) (node (lf 34637904994319) (lf 126456320278586) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1080980466318442580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 6789140486433576091660) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 15435874311) (lf 8191210156016643063868) (lf 5570207763)) (node (lf 103915996995733) (lf 94564442882092) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623764) (lf 1022420479036063758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 990883187016384526) (lf 958517) (lf 958517))) (node (node (lf 119859250946186) (lf 117653515976711) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399665325) (lf 95664223289390) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311374647448) (lf 1022418281220735008) (lf 119311374647448) (lf 119311374647448)) (node (lf 2089213) (lf 1044938477575569428) (lf 2089213) (lf 2089213))) (node (node (lf 1384489) (lf 131950455947364) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1035945568885194806) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1022431477373730878) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440955) (lf 7674701303260138422298) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 990906277566218266) (lf 90119)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 15503777987) (lf 1135026961187029046) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288199) (lf 1130525565012131902) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646737) (lf 3359091) (lf 1044938478649311268) (lf 1646737)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415751) (lf 9298239993616737894484) (lf 14027415751) (lf 14027415751)) (node (lf 8523735087) (lf 6789194529629104635916) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 16912523388) (lf 990910677894496316) (lf 12013707411)) (node (lf 134702322458773) (lf 9371783753541599313964) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 1022435872199081998) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 7010555459613533536270) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128795) (lf 9060515894) (lf 4228128795) (lf 4228128795)) (node (lf 16980091053) (lf 1035923578652753966) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 1022425977802244128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 1044939577087213588) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3490125) (lf 7674638256163890004000) (lf 1335431)) (node (lf 11745468587) (lf 139649520484396) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 9371864826031473524794) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022435876628267088) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 3391869) (lf 7010609516003201613862) (lf 13624369291)) (node (lf 62125695688749) (lf 119861129461846) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074081079438) (lf 1080983764853325914) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194345) (lf 999920072951316492) (lf 16175194345) (lf 16175194345))) (node (node (lf 810731505810817156) (lf 94566926286892) (lf 990910679236673616) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 981879283209945132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 124809334915092) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 7969930266636251168782) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858199) (lf 1135009369605242938) (lf 6375858199) (lf 6375858199)) (node (lf 17114325167) (lf 918833286741590068) (lf 17114325167) (lf 17114325167)) (node (lf 121510733455565) (lf 127558583877668) (lf 121510733455565) (lf 121510733455565)) (node (lf 3178773) (lf 990879889018322966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3277145) (lf 7674701306558673305632) (lf 1351813)) (node (lf 33538393350157) (lf 112162266251316) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663115) (lf 1144016568390025274) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 15571116252) (lf 1958091) (lf 1958091))) (node (node (lf 11745239183) (lf 11543085063) (lf 990895283926171696) (lf 11745239183)) (node (lf 8855234388183685070992) (lf 16912449632) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 124807724097604) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 6936651389728249266190) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 1035923580733145134) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 954858784151748654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 120956346195990) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056379) (lf 6051252713483388846100) (lf 2056379) (lf 2056379))) (node (node (lf 8338730055520019054755) (lf 116554675683335) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1515681) (lf 8855419039062914973748) (lf 1515681) (lf 1515681)) (node (lf 69825364451415) (lf 1022431476434206768) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 8191201127926667378710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3506533) (lf 6936768495413189017636) (lf 335889)) (node (lf 130303739076749) (lf 819254) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 9371981929517390020684) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 990876589812301836) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 14362386518) (lf 1044938479991488568) (lf 11879456911)) (node (lf 33538661834773) (lf 783720899605282860) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295916691) (lf 124809334849548) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 6789122473134578204686) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1080962875541815348) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 1130517866014703642) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529086) (lf 6789194534027151147028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 56628540203047) (lf 1080983766262743130) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 1144016568389681206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1130525564609478712) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 6936696432321592819738) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 1044957169676173338) (lf 155659)) (node (lf 12416524455) (lf 98967589650476) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 131948912345142) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 1130517868833275972) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 1044939578160955428) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 126457528238156) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730823) (lf 8855419057754612645974) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 1044931879968833548) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 17046683655) (lf 7969930293024530235454) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 7896161321232462676012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 1022405086275698708) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 990893082621181966) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375612439) (lf 139646432886789) (lf 6375612439) (lf 6375612439)) (node (lf 34638576148527) (lf 9298194936729743179822) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388194831515674) (lf 1022439171941974048) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 6936669408524805292054) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1044931881311010848) (lf 1597579)) (node (lf 11745452195) (lf 112161863598126) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 9298113878533520130106) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1022439175163199568) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 990896382766727206) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 131955757547606) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 126450683117664) (lf 1712209) (lf 1712209)) (node (lf 16175177937) (lf 5682263785514463297550) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087250813060) (lf 1135001673023848492) (lf 127558114541656) (lf 954862087250813060)) (node (lf 3825655849) (lf 1135001672419639340) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1022405086409916438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716105818200) (lf 999920073085534222) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1318945) (lf 981896877879017548) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9371864822732938641460) (lf 1564861) (lf 1564861)) (node (lf 1135028616763703500) (lf 1022421580158320678) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3293461) (lf 6936714444521079078934) (lf 3293461) (lf 3293461)))) (node (node (node (lf 319495) (lf 3473755) (lf 1044939577892519968) (lf 319495)) (node (lf 97318390292645) (lf 12080382004) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 9372080998813587701818) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056395) (lf 5903597691702104670220) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 12080685108) (lf 990896383437815856) (lf 1140973581)) (node (lf 3959873587) (lf 16912449636) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1022401787203895308) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 7969669057857863204878) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 1144009971319881774) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653068439) (lf 1022405086678351898) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065756220) (lf 7674566191972782178324) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274378863047984037892) (lf 1135023663256404052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1080962874132398132) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1130525564072607792) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3457383) (lf 6936804524210208047140) (lf 598057)) (node (lf 8707655931444491223180) (lf 17046683702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 963886874932985940) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 7010483400919983849484) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 1089632) (lf 999920075904106552) (lf 14026940557)) (node (lf 33538661720085) (lf 810742497369554988) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1022398488803180558) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7969714093854136991758) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 1144013269854748679) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 8855392014166615818286) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288969) (lf 1022439171539320858) (lf 6510288969) (lf 6510288969)) (node (lf 17114783983) (lf 7010591491709087449108) (lf 17114783983) (lf 17114783983))) (node (node (lf 127005338443943) (lf 126452897726560) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289283) (lf 1035940071326974006) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 1022431477239513148) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 990879889286758426) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 7674584212968361459744) (lf 548883)) (node (lf 15637749925) (lf 116559775957036) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1135039055815114806) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582760) (lf 1130525565414785092) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 3408249) (lf 6936768496512700645414) (lf 9597722763)) (node (lf 131404458745999) (lf 117661971955796) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730767) (lf 1135024762163822678) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 7969840193544191967244) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 810742494416699399) (lf 990910678028714046) (lf 1220629)) (node (lf 31339772796967) (lf 9371900847131911159852) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1022418280415428628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974951) (lf 8191201123528620867598) (lf 974951) (lf 974951))) (node (node (lf 1812127759) (lf 918836587625283642) (lf 1812127759) (lf 1812127759)) (node (lf 69823216705583) (lf 9372080992216517935150) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1022413883442593828) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 8191048005539336503318) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 990893083829141536) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 11677728814) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 9298122885732774887482) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 124809335472216) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 3408255) (lf 127558114132006) (lf 112711552868493)) (node (lf 11879702673) (lf 14630551642) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 1135033558256894048) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 7010429358823966933006) (lf 16175145137) (lf 16175145137))) (node (node (lf 118207768879251) (lf 837765197128482862) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 8855473077860397006892) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038389123694614) (lf 1022418280549646358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206715971371064) (lf 5903633724897170210836) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10805772432) (lf 1080976069681348684) (lf 10805772432) (lf 10805772432)) (node (lf 1564849) (lf 9371900851529957670964) (lf 1564849) (lf 1564849)) (node (lf 138553297895628) (lf 1022435873809694758) (lf 138553297895628) (lf 138553297895628)) (node (lf 3277079) (lf 6936768487716607623190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3375457) (lf 990906277968871456) (lf 1368199)) (node (lf 103915460059277) (lf 138550545711156) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386436) (lf 8486457149184428113996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 8191020978444014092300) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 1105974) (lf 990906279042613296) (lf 2214731789)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1022413881831981068) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 5903651735997144842254) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 8855274920576303972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 1022413882771505178) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549853) (lf 6493992585651732906004) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413531813) (lf 117656804655190) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 9371981916323250487348) (lf 14161584323) (lf 14161584323)) (node (lf 139652943790294) (lf 882806688678707256) (lf 139652943790294) (lf 139652943790294)) (node (lf 3522861) (lf 8191291199919214952470) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384583) (lf 3441003) (lf 7969822192339821985828) (lf 1384583)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8855419056655101018196) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 990879888347234316) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1089636) (lf 7674701321951836094524) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 954857684640120876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 1022408384407977998) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024117) (lf 8191093037137563779086) (lf 1024117) (lf 1024117))) (node (node (lf 102264984453258) (lf 112159112134710) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107381) (lf 9298122879135705120814) (lf 12685107381) (lf 12685107381)) (node (lf 119311441764505) (lf 1022408385615937568) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114718399) (lf 1044936278552281108) (lf 17114718399) (lf 17114718399))) (node (node (lf 1035920284480454790) (lf 126452763508836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 954873085387358340) (lf 116554675683382) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134604257418382426148) (lf 127558584074300) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309881) (lf 8191147086930162090010) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7010510433512864399392) (lf 1335429)) (node (lf 1400875) (lf 11543543852) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 7896125300132025040954) (lf 14027399367) (lf 14027399367)) (node (lf 131957033337000) (lf 1022435875957178438) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 10403045515) (lf 3506553) (lf 7010591501604692099110) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 126458065109076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 9298194958719975735382) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662171696) (lf 8191210129628363997196) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10182981059645284720644) (lf 954857687928700972) (lf 1044957172092092478) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 8486466138791496826924) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1022425976996937748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 990896381156114446) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375563279) (lf 102263507648570) (lf 6375563279) (lf 6375563279)) (node (lf 8523341879) (lf 837768493448773684) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 1022424878559035428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 6936696430122569564182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3424599) (lf 990895282852429856) (lf 303109)) (node (lf 33538124898341) (lf 138550143057966) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698520779) (lf 1080966172667281466) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 1130525566756962392) (lf 1941707) (lf 1941707))) (node (node (lf 918828891447050372) (lf 3539327) (lf 990893084902883376) (lf 918828891447050372)) (node (lf 16174686381) (lf 139652607492186) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078755344) (lf 1144040757645852772) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974965) (lf 5682272792713718054926) (lf 974965) (lf 974965))) (node (node (lf 117657878806662) (lf 981880385204600878) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638710399003) (lf 810743596881182766) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653084887) (lf 1022425977131155478) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 990874391325884436) (lf 1007675) (lf 1007675))) (node (node (lf 12013838499) (lf 963886874261880839) (lf 12013838499) (lf 12013838499)) (node (lf 1548465) (lf 9298122882434240004148) (lf 1548465) (lf 1548465)) (node (lf 6510338139) (lf 1022420481317765168) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 7010591492808599076886) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204807) (lf 3375461) (lf 999920074293493792) (lf 204807)) (node (lf 103915728511117) (lf 14227767350) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9298140910026889052236) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 7674521151578461880332) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 13691297868) (lf 7010609525898806263864) (lf 5436088337)) (node (lf 837768498751226002) (lf 783720896786710572) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102157552558725185994768402) (lf 1022424876948422668) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 990876589946519566) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 981883683739484212) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 8043699246124900122670) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1130507970409906202) (lf 1777753) (lf 1777753)) (node (lf 16980353213) (lf 990882087907393556) (lf 16980353213) (lf 16980353213))) (node (node (lf 810742502000967812) (lf 1135024762768031830) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530236715075) (lf 963872580610506806) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 1022435875017654328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 999920073622405142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384581) (lf 3408241) (lf 7674692301558441803812) (lf 1384581)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1135023662652194900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7231862344203410636812) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 15436144742) (lf 1044939579771568188) (lf 1812127763)) (node (lf 99517816152213) (lf 94564711317548) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486509076) (lf 1022421578547707918) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 8191102044336818536462) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983751221386) (lf 119855693643830) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 1035923578652721198) (lf 139100906021045) (lf 139100906021045)) (node (lf 977398781112287384) (lf 1022420480244023328) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089201) (lf 7674701299961603538964) (lf 2089201) (lf 2089201))) (node (node (lf 2751782949) (lf 138547391594596) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 1080981565829988406) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 972881979761164350) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473723) (lf 7969849208440028119066) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p38594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22843d948899152222436947a991461ea23cec79d232e0aba941caf306d62c1a940d2750f2149fe3e081b4a4fb1034256527b917249e644d87ea9117226c44586d2908b224c42247a591421e9293bc86f0ffd49d6451879ca4e70db41b5891493c703c404749e193c6278404752718f8e1e423cac0710f2a211a501ca030f2549be4228a03912620a23e4c8930f9128065008a03011d05f60b4808e82f705f4015817aa4db0b14161808ea4d7088c1b68346a4d31a3414f474ba27e1c04312874aa4cf0d1c40185908a4308140e645198a321b6c29052558e8a16842cf864724a9499692385a30caa13c4277822d045200da931c2dd05b610f2930c73d059e05bc8af858b1007200c4078852a48b1cfc1c9885aa3cb1c94922483f913620fa30bc4e30c2d21ce31b869d23ca21ca92fc0f3011d49764078802a3a70ac414d48b385620a7a437c88510dd208e39f839323a517e639f82cf07220d0a22dc5e910be208c2fc824908b51d9e45987f90e761d9c3658342a4b71c7c2e68764a4b321642f15257a2e6229292ac6e30ef5494e1c6913ca4a310d4926524f89b616ec2c4524d8e7e05bc2df858ca49747b432a52498e3a1a0c3b252478c961bb42d1524582660ca28f7c78d23dd490e34c8654a483131c253523f887611ea91ec429011d48ee21f84e30b4e168a89bc747226a0d8c89b82db05ba47f23ddc8a10f7548e63ca8070a26b1d1c3298235046e44d23f9c8930fe51fde42a87f6a46f136c29852358c12186a919c67f0ec921e643c8636a46319c4917c445242547e63a386f105b60b748fc85a4914f13bc01b47898f12229a8efc73d086a199c8ef522d8e8e08c41d18360a45708c432a52298e8e08c41d486970ef61b941b252278dba1bc428d52258e8e08c41d4869706ba1b943bd52238abe146a424c8b5109147be39e858d0b1618b48f7476b8e761daa910c087011606da8b2c74722c9487e34591a690b71c843b4478d8e7222cc45b878d0f122294425921e8f171e2c42d521f8b1a162c31286c30e9548760858178a437042c09f52198ec61e0a90bc70b0a3548162b085308afb19a490287648af315e4045857c89cb139427380368ab71d1c1d2877a8aab156c3718554a42b1a1c39d8721073a1d9a909c68b0ca948462238443006d483e39d874b23ae483639d871d0d061d9a905c21b0c35180e2f58602a41317b4348840b0e561842903c43b23c548168eb8750a40717b42f881f4a40318dc45288b510e521463c58850a3ff22a442551fd889647e28fdc0a702e647e62248036887b110421e8036a3ef1d94899d133109547d60198178a3e70e0433a826ca3e321b445c51ef8d921d928f6c5ef0be200da412c885104947ae34f91e9914e22a443f51e7a27621f28f2c8b510f9478e33b91a6a3c310d439d91df916e1e2442588b30f1a22943a586c30b11477633f91db8e761d9a8ecc231053d475e8e188b290db226c43651d584420a9c140487590ea18da8e9c2cf0685474611282cf0695473e0ae8138a39b22948e5c65b23931ce43a547658e761d928e3c849116a208a8e2c849238722d445247d9910a1f628e0c05703e61a4c8c0479590f61e52189c047041606ec0ee430986121b7418940b98086097c05c51bf89d2167a084c109020e1bca8dec2d506b946ee37286f10aa514e629c853f0de546e68178209207546de0228161011d46d60dd81daa29f0db48a751b38bde0fd28d8c20d041609b28d7c66f0c3146b66c384131b1146ae82a841120a546a60e08238a34f1d1c1158654a34b1a4421d8654a32b015c8ca51a3820a049a8d0c2090669467e0bb817906b2166c32a519d820a0584093519b844e19dc8ccc43f0ca9465e45187dca32b07dc01a840ca3271ad4269519180b2108c047518f89c605e28c6c5ed0e861c9c379518b820a0c040935189a30602ec33b826ca30f0d3c0bb5185885a1ad430e5183808602e23e3c8a30f8d46061058057037607da40dc8a110351d4e3c688a50ea545fe39c87f910021e343c588a510a2162c2c686c30c4a1d4a8bec22b04e609b41b1809901da02ea8bdc73b0e420e7c3b65179a2f21d4c452878d0ff2221c1a186330da545e631186270da60d0c8bbc88b11361ff28bac4d70ac214ba8b9c8b50ff145c639d82cf0e420d2c8a98766a2df45742f051338f1222da87ad1330b493a4e87a8e9308aa43da8b6c74704560de41b047fb8e761fec40087890f1622dc42887650c5a16328b5c675070e09c28a5c5e90e0e19948a5516985aa0c428b3c5610bc145961af83610dba19043b051638e8a10fc2d151618e8219cc21f87610db6168a8afc16f0695457689d8856835704cc0d5515b8e8a13a42e784450b3945663a284e90b9e11142d251578e0619a41b7874ca2ab1cec8aa514f8e76453a8aac7690ed61afc310874ca29f453c3c688a50e9e1afc3628769068a454e45b915191521fea8a7c73b0ff222cc1a286cb0ed145361668342a297072c2fc51498e762124425878d0f12229445b874b0c421d928a3c16f044a162c368834aa28b1cec3b488b70f12212c21a866b22861b342c451438e761a1c1108767228318dc45b8875915221d289fc73d09b2162289ec73d02de0d1a89dc8b5116544e63858760a26f168c3788362a26b168c899c4ef09e200da30bc5a90b39185630a808d0c2d) (ReplayFast.packedGroup 6 0x215442653058dee15a497a88970e654c0e3f18790a603058409352ff84620d7297ec109024d4bee3c887e30559499e3319266a5f322dc8ff91c2a5ef19a43a652f5a3fe1e243a552f3826a1ecc3c352f18876128a15bc2b7056a023a977c43511054bb62d384e30b394bae166834aa5d317d441cc4fb1072219a973c66723914b9637b92db8cce4b6c8e291c8a5c715a42f052e181e206da96fc53d0b014b763c585e0a5b7136c96cc4350b114b5e2d683f6a5ab084c0f052d1857a0aec04752c5821604e2960c669241d4aee37d929f8ad21cba94cc4350b194a1e3c887e3055d49f6333920ea4d715542a984ed0271499e1f385f4a4cb159c3975261844a0d2a927c21b0c39129632384a4a3c30f4c20651d590ea21aa8e8c5630e5d470e21a913ea3171d1c96051898e724a1a8c3c74524c945f639f926688b7199422d457d8e7215f28bcc74722f9451e1ca9146a2e31ce48bc513d844644f28afc05325a14536011927ca1eb0e44930474b8e721d2a501c74521e922d602191889153196c8f048a38e7e457a450c39322e1226e39d92ba913317ac96248938e7e4532448c5eb1405223e338929e911b19c494c48878e76470a442c73f24d5220e39e924e8a4300fc290487b8d02475243cc38f23a1216e39d885a90d305848c548618132461a300c5eb0c010d1e39f83468beb17a42fa4119807a04622fec5eb0bf9073e01f81ce83a300fc0e841cd807e07321f5c04107d50fa602083e8816300ec05840ad807602b2057c03b015d02ce01d80b2826b013409a411d807a0472062c04b018907ae02781ea83d3013c0f4411f807a047a0f6c04f03d9046e01e811a8803014420047698e761da241ac8a91069217645488608f2f22d43cb483b916a21a2415c8b51075205643d88148f9721ec3e547a190f61e823f0c87b0fc1207e43d882a902721ec40f401991260062407c89310251ed644987b48f57224c3d547ef901e1fba3ebc80f0fad210642e88409073217441c482790ba209a3dec85d0f7921de442887890c722144414855913622623f2c89b0fc920de44d88369033226c431480d901a2062417c80d105d208640688209017215440547e390aa1f8a3e9c8550fa51f3642a87cc9023228c40844df9142137a3c2c8a10f091f3e45087ce8da722443694831911e1b4a3ccc88d0da51e5e44386d28c6f21dc31b44df9062137a038c79900e11e463cb80708f1f1e4403847878f1e01c200cc78700314b4e33e85ff8bd617fa425c5cb073205bc1a286d10e760d1c31a86cb0c5e1db445b88a9109616421a1c73f06850d2e39f834a868b1cfc1a243498e7e0d223a8c7390ea11db639d876c8b1b1cf42c645918e7a16422c4c73d0b11162e39e858a8b1f1cf42c745f78bd217da95ac5ef2569473e02a91cea567131c95951c18416470205cc0ed017144e63a09138a3e708ac8f9521b80aa486a8dfc745237d46f63a391bca36b082c8da519d808a46728d1c0452345461610e918483e7015c0f941f580ae07d20fbc05703ed07ee02b81fa881b0164206477b8e861dea0fcc05703f1076e02381da8b431d142d0459f8e8a167a1b2c74706c916963a285a48b3b1d142ce45a38e8a168a30bc7450c2d45862d59160817f010c05f40bb808602ea0e3c5f1038d0f6e2f783da825b01140964129808a04a2093c045024d18462f686108277015409d413f80aa04fa09ec0550279032e02980ca817b010c05e40c180860302095c045025504e602a8138825f0114097460f8bda183a306c5ed0c19182e2f6860a83b3011c0ec41e1808e07820eec04703b9077e02381de87eb01241fa43f380920fca1fcc04907f10fde02483f687f701241fd435d8e8e0d721afc74706bd0d863a3836086c71d1c1b151578e72455a3b0c7410ec130ee39c8c3aa4771d1491d4027808e009a948c6712521491e3a29246a407015c90151b3809246ca89ec36d02de45fc89e52bb8742173495d47858f0a0062968c0cb0142028c32a52cf8b2a05ea1ecc40d0bde0f6437952cd8de6045496352cb8c9a08dc11a86f3259313ac2768036a58f193432580a923d93ede84b90bb063e3eda962c6830bfd4b0e0298057053930ee39e873f18754b0621f85a506b2195295fc6650396092a95ec5c50b9632a295dc6850e3a1db295cc5f10c9a07741374b8f8d0e1a0c5c7527d805e111c93e52b789c2147295ac421084e0f6a959c68b256310ec254402780ee009c0ee52af9fde3e9c0cb8ef0a55b008c01281788ea71ce43a952aba276217a954c397071e2642953c91912260e3c48d52a38bd61a1439192a2a54b1bfc112929d872e4a72951c1e70bfd4a86021804706ce4a7c939895706de246a94fc2bf04e94a7634387678e721d9a94dc6ff0cc21d3639c874ca5330afc115826e8fd704cc44d87eb064d1f5644287d48e9f1ce43a7514d844a45328e1c4db0b8e162a3b3c74d23861d9a3fcc5c70ec91d4e3a987f8a52f14ec379529585be1bca949c73f044a0e3c1a1486585e21f9e43288850fcd4a4602180470566089c137528f8fb21ffa8bbd1770da54a360e58d9aa51707fc6dd5281a50201c28e3d1c708ad4a26442886494071a0c2fe479391261e4c03844c18982280c038527180e249c40e652878dfe19842f4830f061a07241b385f70e9a4a16431889b1155465e0ad808e8f67)) (q (ReplayFast.packedGroup 6 0x214445e885324ba508c53f531786f650c43ad8a6b0e364c5c2d68adb287a0e7ca1586d1117249e4a1d816d245a24044818a91147a45149e78a2307720ed411583630dde0b5416e82db28722952a1dd43b0b194c5ea18837b0eae4c5c56d5439a4220cb48d383270942065c0c18ee6a62f50e438a8765117220dc42a8a6b262e136455053178e2a1cf45628aa1262e15a437d8a5509fa1ccc16a811706560c32a1ec589287710d454854398c5a1a1c2c6858902da13649168b6ea863214445e943114d550de0e485f6a86b1a44a19c72b0816182aa18d42b15b550be217861ea85b072c38385f6a8570e7c42d54298596222aa13c8b722a2228aa12c3a10ed12cb62c28b2ca8470e643b587690c5e1b2c1a5541f8742507aa10c36b1125507e343876aa83b0de49bb541b8e021d3aa0cc5850efa4e82a0bc717111550561ca82251145504e1138270a823089c14f540f835e0f2aa06c2270ca9502e0b78348a813072c1784b338cc219a4599540789b2162aa02c69707521deaa01c2d5259646f2a00c3510de52cb65968ad8a3cb079c8f253fda42219529fccffb075e400a596cb2d15754f568e491d70ed12cb690c8b2ca7a34b2c1b14b2d965a2b6a9d1c72b0de54d863489360a62718c42c44b2da74229ac9898b2d27fa0e9c9d14c9d8b1a18d421a834b18452cb63a193a1074a4fe4596869724524894118937f077e1b5437186e10e4e16cc2da829f0536027c0bc8031020a07dc04680890b02147421d93d0965b29ac9d083a527f21c6c98985b50d2a10ec3bd86e10e4e478c37b8b2d27aa47244559279107e327409992370ace2b1264ecbbd16ea3274165832d0736079c19253f9a7420e9439493d38d2a1dea989d3a114d64fe49e99313074e4ff69fe8a7ea6271c6c39c9312a7a74fe49d093d314d54ff61c8816f02f6400a9e9c72926fe29fc0b78739158a28f49e988790dee4ff29ffc097006d4dfe34b937ea7f34e8453583a506ee0b548de835f0c9208ac0b6877b0e261ca437b8b2d0b16136c5574b2d909a214441f88af165a4eee33491c8965b2c849dd8b2ca7df159c3995313a7fe4fe439c93fb10a649749f794010dee4c4aa00c567187d4fe639c93f927f64ffe36184db192a30d49f793d327fb497445891c8a7f74f8c2c553f9909a214c41f925d275e4fba9fbc68717194f361d193cca7eb1bdc8e453f382664fc62b18530a7630b3c9d853ef986a2dd40b78878a7db158c91b51498e0645248f753eb82ae04e298bc4d90e420b2c38493eb262e16229d0d3a10f054c5e3168631262e45ea9f5c721109a214444588bd0c5245ea9f4d1f125454f9e395860ca7cb0b541af53e382de29fa9f0c78d0ed14f7e31a858ca7434e8453553d9846e0d829d0cad927422aea9e8c4730ca94e863bc86f727424f4456293d9114a45cc4248a7f27bb0e4416793db82de0d2c31a924ca7b3472453f93d38c4a189c1c882cf02de0d2c401924ca7a31bdc9e888ab10aa2b1437b8a3d279a4f5c2b385d5155d4e8613b93a1158a1de49e953d78e361ccc1968a54a7a717549e98567155d4f4e37b871b27a64f548e488ab107e4ebc55753d58c4a19a49e7858ca7a71bdc42888af27a347243308acca79f05b48b68a22a79b08c49ad53cb82663f2a9e4c8550e654c4e0b782cf26254f1e31191c8a78b201c3d58118a78704fc90d810d06bd4f063cb88a4a77f0b3c8f253bd811a02242c153bb8266159c91b53b987a61472982c71b26094ede4188530a76b04cc392920589ae48129d9c6f725cd4ec61658ba0a75f04cc91b5313a1ea162c3199312a75b194c13853ab82661c9491b53a9859e0d129d3c15d02794e862ea93a0a74b03ac23f53a38e7a295456c8a3d14fe05bc1b5917f10f14e865578a3d14fe136c11290f4a73f021404481b6a49705d40b9835924954e762228616a7370fd428c539989c2146a9cbd1c50b194e561db835ca727138c9c253918f16227a9c7c08309a54e3616a830ca7170d3c0bd53898d324e1e1df829aa70b11142ce5383876e1dea9c0c15902714dfe1d3877aa6fb1ea43c7537b874a4daa9bcc70125ce47148e1537784560d729bac2d50de50b9641b8855111613f41728732a6e7214445e8768a6e31c5437b934aa6df198437f91c8a6db1d243c1536b84564d6a9b4c23526cf08dc27253658136460a9b1c1d504d94d3e26c934ea6c3102c251535f8e021c7c2b0935da6aa178a9adc37723790f5e1eb83f2a6b30e8c97f534ba2921624312862d26954d3e38092f52292162445b934e868f0e64111834722a61da29abc1870bc54d5642c88570f1244ec9a9d1c90c421d929a8d13b0b124d3e3168764a69b4a242fa534b8eca4d2645b93478f1247229a2c66123914d0e2af872ea683138c28b533fa3ae1d3299ec6930c154b7696e88aea677060c29853398e9a495c1a24831908220c299bc6f70e32158c89f931b10994cd63478727084210bc30553338d1e1c9c308860b0422187a998c4e10a2d4cbe09c8558a65b08440f9532b915e4722994d1ff0b114c9e38092e6a64b0fa44068070a6471be42fa5321a2be129a98fc72f263b20ec44a531b90aa1cba98cc5610e02135c29791c90f1220f298bc889116d4c56195830aa62721444185311813e032a987c789112d4c36085930b82b604e2984c6f90e61496697a9258a60f) (q (ReplayFast.packedGroup 6 0x3d32036d04f043a40cc10b901501de01b403482ed292e047c11d87a7017a1e9404880c480c70f4c1fa4061a94a018480a80472326103c0318025209e085c04781cf1dd603a482384172959073ea4c9049039e52648249193081e0c1c2c0457f82221bca031c063209d148607b811a860f5264824853d0a8a522c8264063a9324124031850b2095018ea4c904900c6073e82284112935018ea4c90492326103c03185430b01018e0309015042e464c023919109e65264824840f1b02360c18394a32086105c82380e91dd6073c29086f300c609dc13d81f3203d148629d858080c70b840318f4d00c2405403682fb207a524c08f87ab0fbd0c1e0309015042e52648248d811b060c1c821850307c71bcc1efc1bf03b90c1e0309015042e464c023919109e6018c7a68417208e03a477581cf03b208ec04994992092464c0368069015a1e7c3d5811b01ee52547d041cf80c24054a4c90491b02360c0df86f30a02412a031d499209252c4031412b85fe049a031c061202a52648249193081e36046c18063208610448279045025604a410b803102120c1c0ee412b8a8615fa031c061202a464c2078063207a0c14095806f80660fda031c0631fd202540348247015a1e8c3f18061202a01bc0e782ae83d7082c0f941cf8d36103c82780b1842e187a031c061202a464c02382a510d2468c18283ca80c352648249193247a3d340308fe9020a52c40944061848a413c0f5923d1e9a52ec108901f03720184a5b904300d2025405883e329510186a5b9043209e09140f5923d1e9a52ec108901f037201bc3cf879b0f9214840e782e107be464c0318061024e468c07a8785012a3fa2a5bd04f048a07ac91e8f4d2976084480f81b929324124288919300d201bc2078129025e00cc08282e107e63fa40e6844d012a1f24a5b54bb808a52648249193081e46440479045004a10448218511025152e62848582a96f1e7c058523da47a52923e6c06d00d201bc0e687cd0f5e1e8ca5ac119001e02b291ec24509e6528491e9045082252b6a519042a94301b40348011002a528291ec1eb209e464c02c8245292e48f4821806d296a1eb4a5654b580d201bc3d087cb01660f8c0e7549780da01bc108821d203e40cc0dc82ed023e525c0e654958a8a04ea0f5d04f048a103ca5390430822105c822904701d23bac0f594b7292a09eca5a54b7a086105c8238411208a01bc20781cf037252d680f8609296507aea539043082e411c0748eeb08224114122840f07c652cc2fd8609203e06e40f5549580d21f143d29494a96702142668618a963143482554af820a04a2a56c11f05c20bb419d9032a9530914034806f295152ae3cf80aca95302b40e787cd0f45529ea5194a5a93241248c9840f0b05528ea4c948720915286056943b02351f4607c811a83d701a4037827b012607ac05892750fa1464e8c9904929331064821841b208e103c20a904507a652641fa549f813202eaa4ec0a502f1525e3e687aea327464ca4b9047082e410ca438578a92f525c827549ba90e410aa4bc089081e521635a861ea327020c2bb9193292e410ca4290472933119c82554858876525c821815d1f4201d403e8089081e36046c18413208a413c29d85430a7a0f4c205904d290a46bc30e86f30d164acc32a80a1038a00dc088819b1fd1525e044840f0822105c8279045208e102c263861ca327103c82794972326411aa4bc40f0826105c822840507e6410aa4ac0930189524e034806f048e0aaaa48c46f08ea411c20b9042a91f41342339043082241142488eeb291e0574a45548f9dd641342078581291b1514a45c1a51f4152262868128a90f142482554858a1e0fda363c6c70d9e520e8ed9481a2a60d0aa3fc21303b947ae8f591c8a8974844a25547d842a076a9f0c5bd27c148f6024923ca8f748e403887b7104204d400b8400a8f3106c2ef80df098151de2748556a8eb215439854738b8e4dc2a38c70f09ca1472a37c6f90e2a1cc444e8895251244ec2fa946d8c42476aa35c71b0e323002a34c7971129519e94285f4a8cb1b2c1a14f5b89f2292225fc03d008200fc7ad44b9897201a425f5463a056435e86c85df21ad51869648556a8bf1b943788556a3c310748f0545d84521952a2dc855117151660dc81cca8af096c0ed53d79a560bbc6d353a18dfe483a58ec6610cd22c7265dc049008611fa3fdc39f0e424f52384c7fb0b2a4e84a2b875f0eae16a43848cbb18fa29ac38a942b117220fca1f85cf19291c2656d8a6b285622e441b885528b22a8452a87090ad24f5aa2cc2d506be0ed4186811715421bec2b485cf09fa135c5575457a7421e0aa2ac163025d514e1158360a8a31b741b1544f81d60302a26c1590279512e34886548ff71fec55d5449813205e2a23c09f02f1511607180c0a7431df49d05443832e3baa9d0c5d32741510637b874ea87f135c9f9543d8e024bdaa1dc7a10f5950e61188364a8331c543b453fb821604ea9f1c6c90c5a16229e7c2cb064d4c5e45e88af0ed61da431086bf2391327638a93d498471c3c3794b2d8e4229aa3fdd419165a4c5c9e785ad27c62b6c611839928464fec36486d10ff63272a11c85310a2497445e94229847308c21a858d10a222f4a1853cfa7c62b6c9e7858b0b1a1b2436884d90c6a1fec6168399114550c6a158a6aa79f) (ReplayFast.packedGroup 6 0x136c2c85533a79222e2a97c1331fbd4d169a28a36aa0b1c848ed5345aa5e290417a85c52a0a28c427093451156229442a913b249228eca6f94e50abe1c5439753618876131c9b05345a9ba4d1451f54bda97a2252a98c43f0b395416a6e8a3f268a54bc52094df1156215438a929ea9e308540f05345a9be4d1451c42f5a9ba28fc17a8a312a5e2904a988a330b721c549a785cf14690bd6a978a410e8e54c451982f505aa50cc51d871d0b7249244338a3d0f020ddc51f870f29be28e43309314a86717b43958c2285eb219c51e94df14521e0451f82f50dba28e4a1988b70f124d12a19c867147a1e0451f86612a5e290438a8a3729be50cc1c6941d141a455c0e594f111590bd6a988a3309c254bc52085b92a661c544338a3d29be22e445b87e510aa1e249d99157145e2834337822b06f20afc1368271039228ac165832d05ea541408b855f2a7b147423a851aa4b315a492c4c2389c2308aa9dc8950e6554e638f953789b64d2aa9ad33f0ec9537643394dca6330ff498c5531aa5e290438f8a370b72159ca989533a85628aaa98d4df29fd54be433952d8efe28f289ac6f10b26166489a8364a9831c64a96486790ce28fca608a330e32196ca6f8a372a5b159ca95d1c92a534c6c45554eda9da222aa60d4c114821754a608a410e524f4ca6083a51481549e205943529ca157430891cf0422549601881f2aa4717443bd5521a9e61a72a8fc1331f5154761fe84af0945546e39383a5127154660ad813caa2f20ec4525515915a218c34e5513810604e2a7cc7290ba2156e34a855aa3f3169422591f8a9cb102c39585528ff31c7c3fc54db8b3244da93fc79324fd530651b94c10cfe17143b288b70f12533451f8867946e0dec3be8a410e2a19fc43385c50eca22e442a867f0e2a28dca6f94db0e5e15a45189507145e53e4a7255078b5a44e2433c77d148219fc51b94df0c82195c3398675145e283451c84b329b21a74a838866a9f3195c32f94f91419544604c8360aa1f16a489c51a58bda4692a86c3dd0be9542e92e88bf23b55426a6585f6aa0f0e349ad5505a9be1ccaa19d1db241a1da433d8a3b0b8228cca8286b5286554169068769147616e42e085bd146628d42229360a9f328dc3be8a410cfe53e451784b30cba536c34e550381b20aac05692750fb9536e51b887d2276536aa80d4cb0e5d53e63be8a410cfe1c5451b94df2a0244e45188a390ad21964397889d2512218c2fb85f50d3a1a7c0e483dd095e0a94a7c55018e2a28dca6f85ad0b5628c451a85690b7a48cca7fd31b117153f6397931d0bf953ee16c8109062153e6302847aa9ef476c317834289ef1f9442a888b05e613dc39954f58e6253ce42a8880a9e34a242fb4867945222040e588190bed209e2fa8457104e219aa77c2cb0f2d53b61658a2aa9d710a41fa54e98cfe539e32e94e589661a72a71c22306855386152869ea9bf1be451c54dd8f0228f2a6dc67f0e2a17143b254d98cfe1c54a5691daa9af09b413982bd01754d9e378949926ce0d8a0d5c39f03554c5645d88b9251221542fb873103924c52a6ac6e50615530ea6188baa9a70b548b4830b02c204a242ec85d10fd51d6a3a88b8a9a317dca658730a99f13842c054cd8cb64fd2a65c85d112d4d369a6889ca9934a24a1b54c7a276476a454c67f0b7a22a43b254c584ea09c40ea822d006d530e431869ea9831c8451554bfa55617daa5ed13b0ec952ee381836b0e9945768ae8764a973479c3b254b7873e28aaa58c65b0e064722a01c747280552b68f3869c90e31c048e447efa546079c43887ef0651518626980e9095904de018802b026e5182a54c13b294f043c08686f2a94b025c07191830176032ca51c43b0d3221a2242c693053511f6242863f08f911e623c84650ca9526e00b83eaa9330b6c11a8362a92f0464a4ac3350fee1eba3e4c411079e046c3e483e8a927057c0945491905212eaa47c7cf03d209dc06549518f1e1ea408d44ab885e186a252c4a5095524e6347877a926b254449c83931269523630e948b81121602a43c0f309a54bb60418580a56311bc269523d88be134a8f5c43f25d946be34a92b0a3271b54371851aa08718e43238480a03f15a42b38b0e90d319dca0647c9901a1ec23d1c1670b011e6608591ce8c13196c8f546058c7e194c136453b866e0f2a247c67508e31c343b0445f88be11c432a43078a06143c3794061881e52648248061204a0c1c07990470826105c822904307a6123ca4383f2891f0184812830701e6411c20b904308264114a4c90492326103c247853d290e15ea247d04d00c2409418380f3208e105c82180e71dd6413c20990452932412421d84a90c0a52348f0430780c24094a4c90492326103ca5390430822105c8279045208e086c35c919100860c1c246848f0922121ca4784830c8246bc33b860905460b1a183d4a72086413c0309025082e411c35c840f09a50186a4c90492326103c03090450822410ca5c904a839f044404c835102fd02f6437879880c3464ca4c9049081e160ca4c904900c2411c20b949a80db0b6419d406180c239bca4c90492326103c6c08d8300da11ac2389491091a123c24892b30b02150c3bd87830b0244e438583850a764bf428f406d80c239bc8279193008603bc8c88211203e13cca4c904909223bac13d806d2962)))) (q (q (ReplayFast.packedGroup 6 0x1fbcae0cde923670e1cad889352aaa08ec3a486ef0c9a0d8c2f88df71ae646cc0ee8da705d229141db833f1c1146ce6fb86ef0be21b64170830b06ea515c4048ced0f4223f606b88db812a02b23f7c6ef0c9a0e1c1b1840f011a56c449a95550cea1b643b085ed0be208ec3a4826d236607741708de902a237dc70c8dd11ae6010410480dd06ea201c40487f30f261f848d0804d11b623f41558717059e0cfc3f749358bda570449a920b2b8e24d2ae6c5f128fd24d633a86d9070e1d8449a95c12b961bbcaaa830d0c9a17c4136957503ba021404481b71b25572e0b1850d0b05570633a86d9070e1d8449a95550c9a1bbc2f8808701160234ae095cb04e209b405d81dd0056522418655cb885e571aae0c935085e023433a86d9070e555432686ef0be2570418681dd04da571e1e48d92ab8317bc33a86d9070e1d8449a95c10c9610ac23f842f011a022c04395550dde17c4aa6830b28ae571c0db83caab9303840698d04ab8f0ee46c955c1884e4b5e96b83f4ab730c340ee4935870e19d436c87612aaa24d48d98781079256ea8d9c64d0dde17c42f786d904e209b423a959723660c3404681dc926b1e043be95b907920ee449a55bf8dde19341ae8df71ba238246dd8d7304f20c6cae049358dde19341c3835d0cea09b413885ed0c2a555436c87610be2571c18681dd062602340fe92b1126a37a42f686151a5617b430a82eb1bed24d62f686151c82569c2f686151bd21934321829b0bda18540aa8e191ba238246dd8e33083209e449a831b2b7d571e33a864d070e09c4ae2c0eb2b87057c0db55c1867e2d0aadfc0e12a8d56e62f687812b7156f60ab8103025156ee2f695b98c2a364a5ccc31f173156deadb8d1905d23442adbc2eb05da366a689cdad05d6344aadad28700a2361aad9cdef0bbe37c2aaad5552b6317b4ad7c7810c2956b623780baab57010401f8d9ea4e306e49385555878e1e04aaa55a3ab461e3aad4c0d701be338aad2c7930f1e1e7ca5ac7a92969568e3d4811eaaab19d41c3864d2aaa0f1413655978a2a11d41fc4f5ba7ae3d6aaaad5550cea1b641c387610c86192c37695530602565cad1846f01de556c95880bb011610ac01580970a3a12b42d885cf027656946c955a7807a010468e55a59a16062c6a655a38c9a0f141385597878a554c18082e1042a55541c385ed0be208ec0fb87491b26566c7198dbb1a56013c0a5803d01be3894acb841310161e42accc02300e602eaac9c6430c96128aaaac6750db20e1c3b0864d2aaa564c1e2826d2b030c04aa9555580b219342f685ef083e1034958827304e2011c10a80f32aaa56040474cf7809e012c67b55938cea0e1c32685ed0be2564c8d881f6ab270f14ac954f3a9e61a7aac9c675070e193411d874904e209b4aa982e12b2655a4ace9598ab43364cacfce330bbe3902acece3308363902accd5952b36364cacc8e32ab3737441008dbaab33037c695803d02961e4c403959786ea37daacac04f1b7555a62109568ab27190c325864d0952038c04b83b50536032a71ece2f1b16363c2ec8d889c5f38f471385db1c5d38f62ef85dd1c79564669285df1a41536632c94d8ab1f057c097558d820a04b2ac5d1a300ea553aaa1c1572a85554e2f89552ab1337746ec845519b1561e01580baab0b01440268d3eab070374943558182b655fe37086ed0ab212342ab557d8bda17c40fb557b9b1a55e671585df1c6d55de31a858eaaeb17c410b81dca5d3198c1f392e8aae712cc1f38e0caae3361427c8d8aaadf16ec26d858aaadb17bc28483f6aad701ec04280ef01e64ae2ab4c5ed0bde14f420648cf919e234c047556791962334047556588ce558e21283f4aac30c7c697554f808a553aaafcda71a560bb46f4555daaa22922aadc42501de11ac2695559a33a146a958c0ef25614c0e98182aaaaab05a404782192aa9555e189829aaaab08541375553842a0772aa8cd7d1aea0bb4687554f820a02648f6554d8a1a5152aa5c67f0e2a476aaa4c5c70b7a30ca618cc310b8230e291ac42324691e563ca8572aa8f1e443fb91a0aa8b18e4320829e908f204c42355438206049a91ac211246954de1e983f68aa31114254454b8a96154437954ed841e07daa6ec10302ae04eaa5bc1bb03b14e960769182a12f09fc84b534585b608d41ae532d8c224cb430553198cee09ca864c17527b142160b191a29d333a6484282452191457607893a4914f03ac24048678d760f2a40bc5690e2a45742f142f581ca4c42173c867147a4d14519877f14821734a6e8a3f268a28cc17a82e7102e229c9c98a34914f537ca9c4817a68a28cc38f94dd147e537c40b95371469205e173934514661c7ca6e8a3f29be169c5178667296e4f52173d34514661c7ca6e8a3f0e72537c51884d705ce0d9c1bc8377141a28a4334943d2a6a22ac31494ec85cf4d14519871f29ba28fc518934f146a0bd446588cd05ce44dc515921b2a5d14be3298235114e1672173d34514661c7ca6e8a3f29be4d54518934f146a0bd419e8a370b6e4d7c8b38561089a10fc25782e70a5e1d94310867b2632128a297d34514661c7c45c883f031a4812173c4d70e3e1ce43b493d5117222dc31186610cd220dc41f8789111213ec27e852f0e9e105c1e783eb05ce0dc44058816a3f31bc48fc55418ca608d411b8a02aa7f) (ReplayFast.packedGroup 6 0x5ac6166836929c55abe196969d8e361cc2b00c14b2c0148f6077923ca89717b4a254001809a00029e8c74727a1492e3a3924aa2831cec8a053498cb64d22b25c65b2d39582e36e941cabd3081caf455b98822582a297c2370a5d552631d95b8a92f0534a4b547982a651e29f9c72527e54b2e3a392ca87b301641ec51478e7e451aa85c7212a1552260a29488a9b71c54b254c31aa9230c209bc07d026d4fae08193ea89570874255548d885e52322c9c59329b51b1e31486c6a87f1c94a1f52b98c764ae2b50c2cf2d415a7e347969eacf70534b3d5485885e52124f1c05513c557c60a695f0aca71124b29480983fe2022b56c14b02351c262dc8708ad571714a1556a98e2e4c22b31c2170f6d59261bf966288831104b245471824651c217cc21505f15a9e10b95eeabe71ca4af9545983fe5162ab5c63b2ad55a9632c9322abaf18ecaeb54578426515a599c65b1665226638e889891231c7444848798e7e21e2516c2e7145957e604b95f8ad47057ca575537883a54daab6c4272ad924e63938938aa0f19cca8351c1837647028dac0472369542e1c9950b10455a86111839306855a7e393932ca28317ac8a0920caa0b062c0c78f10a6934d24a82567185b259c2b4ed33f2a095a6e1599412ad3345cc1a15697a2661db2b4ac6210c4e520ab49c42f0b0505f610c817cad23084c0ec568f885a1ae4a3dc21b0c3d0c0e0b0812f06065832423c0ef01811ede214861a800b149c2ec8005108e15ca002c52708010006a3d800500021edc09a568d806204eab45c63f09515a2634c84a6ad0f05543c956858ce21af2b41c129025e00acb0981d723055a06020880f0f2600341f4567f81da5932b3ec0e726213b1e0c98ec6a94352843e6567b85da047ab3cc0ef08de527ab3bd3330c2959d631c864904d959ce05380a50ca9493e35c924eace30b5c01b566f88d60fd20f5c1bb03d559b6345843b0cde1952b35ca032cd305cc01b49e382b2278a9bac74726e9599e16b82d924215996073915ea5db146428b870f23450a8604392ec85330a843248298acc746f438696618c821d82b2fc697074e08c41e4829eacbb0ee49e941ab8b9a06aab2dc36d14f159662f783f6acaf19642fa565589d217442ce41aba85606ac3de88bca4d30ae49345653805e00cc27781770b4559461e486bcac9f03acb26c0992305592e37b9534ac9302d411680a8ac8f08944505645a2764912290c1430a41590eb03840c8aff044c2bf56418126033c057563f84aa1952b0ec3cf2c3958f622f80baac771084047563981ca584ab1bc05124fd58d622684baab5b03bcad6562389e6160a13ac0952c4509ae135864104e958ce041833aa8e300ac012801d006251c2b18c1b5296a1efab17c169067558b62ca85b2ac570f3c200562988461032b13c0eb017558960759182ac47036c22a80aeac430254057561f8e5217549e9561d88261002b0dc4e30b4558663df81b4ac2f025c07180baac2b026445a4813820a204ab09c01d004a023ab08c1bf05bd583e00d8023011d58360848128a96b49d4a5a55eda94e57b21eac3d507e9582e02883cf26490be617c81dcac13087430d56078d2218323e8c14b0fa1581604d809d0ca9580e2a095faac0300f40da87bf0f821ea43c98009023557fe21483f6a96f082ca5b4951807a2542afeca7b14a20dac56755fb82ba4feaafcc0e3230557de270855cabeb122c24b8654a92310ac269481188220f3c20083e910222072821c4a50876128c8218699292157ce2ea9404891f0e24247428f850e0a3c32a55f181f20bb408c528b84064a2aaf7c4290c3d57b60ae8541027557ae3c895e98fee0cd2087c549021e04eaa44c207063a0cd2409c163291100164099239000a1002af3c66f090557962958d4cabc7338c2ef8ce49c0338042ef8dfcabc339042ed8e48abbf027c8f64d6b9ad6177c6b255d78c9a575aaeed5b71b32374c1778d16abb7034468255d9881e4ac48d855d784e6573413855d58a1a56f2ae9cd0f029e362aae7c45501b602caaaac2eb029a0462945c31b066946ce431884ea363386420b8e32926b4a2c6d3480985de51623f7c6b70c291f860a9814b1a49096e1c3823b0e92555449a95b104b61fbc8d88de91bee37446b9820901ba060c6a691b306ea20243f082ab030a09dc68595c181c6524604b80caa3670b8417595431a5546c6aaa825b2b6237a415d91b28fdf19d41c3864d04e609c4109825b2b625554ae0425b870e193433a825b0fde09cc10982708fdf19d4326838704b646c40fe8089010a01dc2f786d90ec21fbc96b95b1126a527caa7844d0b5a11bcad385831c6636ecace959f01be013c695814b272b1e4ca48425b8cea1b641c387612aaa096c0399395293e16ac956539580ea009401186750db20e1c3b0864d0dde17c4139827103ba0c3409485a9272a05fa12dc675070e5554adc95b1126a1934ae8874904b619d41c395550db256c449a864d2ba21bbc2f8823b2b9d5746023804304e51fbead889352aaa19d436c83870c9a1bbc2f8823b0e9201e4040808d0fde56e412d95cf84e60774170830d020a47b40488df70e920dd440487a119da035c056425b8476096c04c954f23da03d46fb95cf1bd2052cadb93c506e9573eaa78d2aab73193437785f10db209c4136954f2b711fbe04695b12aaa)) (q (ReplayFast.packedGroup 6 0x1ccab4cd1c90cd22872aa3c67104e14a761b682230cd24a729f6c39906d60b34b4a9699297532961049546992b22ac4528849192a24e42dc97c919164fb4a034c95915620fc456886f194a32542dc93d2af97472432d8ac4acab10fcb2a57c990aa4742be3c36d28795f168e29406aef722ac9b753ed82de30ca65ac6fb2e0a5d046494c95992a5d1cbbd8c92992b32d464a871727d95f0e1ca96b296672ccc8e457c18db246d41854ca5994e5d1c6524027804e535abdfc8b910b55ef632984490896574401b57bb8e521bcab9ec7450e521744b2a91bf0c96112cb9e57b9844617e2bdbd25711095ed617d86f2af6716e49ea57b189d217442d257af8b6e456abd6c047008a0c42bd5c6972a455ea62e993d2aa471ca4a9157a782da4562bd2c6fb1032499abd1c40b0e561a4499651418d06450297cd2f90ed15e868128fb903163c1a9e8c36523ef1b943bd47858e564f42169d1f723850b4616982d10f0a1f140e6579f82de172ca11858aaf3b173464556f785665bdabcdc8552e81180e0f38602af3316ac3b05797911647fc98957958d16131c35e46338e7618cabc9c5c726e6221abc8c68723b55cfe923973f0b455e3e263975d2ef1531ea6388a4a9ef2b1c9b78ac08da71d14346919a8d8f1ff436346338c661b4c445925d0d8f22e4a7b46338c661b1abc6c68d24555e2e2e5934ead8f1a34b635789884e160abc3c66f0092010cbba57858e861a5c915578382ea05cc8f65781ace65cf2bbfc4f711555d6e263975aaefb0d4c32a5329898e4ca2bbdc5630e3248dab9fc4ef09e25cfc32a57798cde131ca1453cb8ac64f2abbbcf1f1f9a062c8255775898e10ec23f5773884a0feabb8d1c926de199c630576f83c65d1a8ccd67323315db6204932cae5b5a4c217972caed70ea497f54ef8e3653babb4c68f0c155d9e38c946923a1503633a825b28195d962dc8938907315a437d973710724a24364889d0e5d5d8e8e88bba90731bec1f388392e6d5d8615281c923e54fc626b93f0aebf10fc24054178bd6505abadc43b0d1619bc25192b32a6e5d6c23f575dabf2129abadc0b5016e032abacc64b0de545c6167870122e147f616b91fcaeaf59c43795755888a16828b8c4d722e15d4e0b78abea2e31c948b857518e5e13d4b52574f80ae0164308574d8ca609baba5c67d0d3d5d2638d82cb09ed21ee0f3887a850706240c285890c6a0a0a0fac1bb03e95d1e33e87170bfd5d16944973688b318b422c4de185963782ba1c0f902310fae414880f07d55d0638b8730a52b00cc01a9294ae7f08cc1178036ae7b15fc0bb51b3a3661a7ab9dc7052512499a6f0cde109ed5ce627486f2a3a31bec8e857058df65c12b9bc3e72d495cd60b685a0ae6700ac09457318d32128a8e8c71923a15cbe045972d8112187ab95c65f039653442fb86cb10c95ca6b52885d90ba1a72b93c7fd0b1e5c96318888aadf7089cb7d96f7238209b2b71c60d2dc61842a79c65929e65b02b91c68f0e4e1832429c73f109a214c445925d0c660d2a27bc6fb09ed5c868318ef5034a3eaab8fc63f0ca609cab8ec047008609aab8dc9390c295c660b78abcae1f00bc0198176aa0b064c78353f18e324fc2a14c43b090106060198180a33315fc0c0503987ce5c3a7e1c66f23313d4e38d94289e2f40b47f2819b1f353ba67748f9f034a4102773cef11f4e069482f4ec79dce3b1c7e34ee7831e062c78b4ec59d8a40e47ce81a51dcd3b16a828fc303263b12758cf371ea60694758571782c252bab8ac22b05aa0df41b1554183ce5bba8fcc23106c111deaa091f906c5118e23184770ca950e61d49438ae27218c35054d18cb25342b88d4d7013209cab87c6592d4a5c3642e869eae1703b40605661acc20d8ab84c6810d3d5c1e78a903f03163f128fac02f23e95c1638c85630e65102602c8409006d5c0e077964cae032174a16483b907621f2b7fc69905354c86324864d0ca64c82b69d6d30b395bf6053809909015bee138961705315be626c858eadef09c4b0b9410adeb46ecb79d1cf0ab95bc616d96bf06c95bbe38b867d0bfe4c7439856ed8e7a136444456ebaa8247e41b256e98cde1a2c21d92b3094657e4a9b847ea65310ec33792b32bf212023fcc7f909b6171c99488b6adcf026405f54c98df21964a61954b054a22eca64826cadcb0b54b72810522d251f418656e585aa534c0ed8089042a04a418656e38846187a3f6c225059e079c19282810fb21fb2a6ac6d529a94d8e1149362adc34a2443185f704861a7ab6fd519027a055c18656dd887e19bc92556db8cc21bfc2fb51fd8de20b648fe85a4adb3111492556d789de11242ce56d5887e478a9cbc435272e4dbab69c6ed0ca917e63a692570bf15b461b68a16ad9f19c4115826cad9b5afca4c56cba8ea552ab64c21d0c3d530e33f86592986552ab4cd33f114a18bcb4c56c7844e19c432a517d8b9605bc3b587690c5e18b4364917cad8b1d348eb942aad87455c8eb941ead831c1cb57521f8ce2111490f547f8cee4c64a3f8270ad7f00b40188178a9eb53d434f56bd805a08a4a6b56bb8cca1c1cb5794cb2859544605f809b2a215ae61ce96af2d6f516caa547d786de08841539157257e1f5c458533fa67e476ab5ac65b0e061c54aa588bb117222dc94488550f1217dc39882e90e995acea5d92572841) (q (ReplayFast.packedGroup 6 0x5dac91282c90b72222c6218e030a62322a43dcb55064a21ec1af8aef8dca5ea243dc3250efa5fc4c0d8cb92f8a2e0419286fb2d3222b445587d910aa607465a832d167e2bbc5e78bcd073621eac0ec5d31271606eb0f8324afe32d5419285d324492e065aa82d506be05b49a284f32fe22e04b724cb999722e0abf8c32516aa46f432482d506be4d1427997d30ef61b54b7257d38ba60c92be2c77f0649582e5e196c119454f2e19b81da99730c943be839b27952e065aa91bd0c924f34192877d0df61b543bf877b0b72582c37d8cb92f8a5f4c5c08b2eafa71364340865f054e46cc2c557c58d021bec6548b272ddb0a9c304560b97062e045bc4cb99972329c5c0d7c516650c961928ac895cf020c1634325afe20c94573867516aa0dec3c0960b283a0b248b6822b268a606c5c0971105f20774109939f07952e060b6871b0df65f845c097dd0df622dcbe996ed19452e065c08ca7192a5bb445b581ba83a0b748b6822b06f64d14c0a97e128fe02d40bc4ae7864a5fc457356eda3fe13642c786312dd95f761cf954a95cf1e04c0d8ac52fba2cfc57396bb16f95f7638d8c952fba2b02c0dcb5506f61e041cf8b5526b20b24c0757f1864a2d541bd936b05aa1c341af84f3268a5b9297cd31316352d865b085cb25f137ce1b791571be65fc29e0c5e927824dba192cac9064a1c6cc0cd78b158d601620283daaf5f0b740b9835ea79713cc2bc921b2796325a5b9c71b1156229441f913b192a4c4c5b94cb18e361bec658839d192a22e445b87892d322f4419682cb300932c65c18ae716fe0e7c9604325956a0c94564871b30362d52192ccb10f062b245aa82b904621a3414d81e3279a53dc455883f064a0b2cbd743258e3649e441f97af065a0e7c19257afa6262eea658cac9196213ccbd74cb18e761e0c38d8b550df619bc21f981906ce0ddc1df981d05ce325445c88b70f121d3c6588bd10bd20cb4ba4581d8e8e08c434692c305365e342f885ed0dde07dc1b2807f2f05606621f866f0e362d54c0c981b85ce602c64a58198e8e4d64377978c992b0e74bc84b55992a2d54c0bc77d1591605633a96faaf6f5edcaa553a389d24e8a64acc9514c9604e21f85ab2fc21b6c2ce58118e1a4c52b7dc2b12df55fee1c982cf0b3a168c2dc816d2ff61da264aca7907260b3c64a980f958a2b04c04d7d32a95601693c83251586079c51b580183ce1ff493c8324afff136426b8c8aaff300c40bb57678e3621b442a974706361cc2bb2c15d2d254c4e2e6943e992b1e045aa4c3b89d2173cbfc915896ab30ec61f8b54988722ac452888b10924c4a298c71b0ac65c1418e8530987f0e445324c398bd62b0a5f1c8ad115621bc42a976696ab310c3bf8c4118862d5461c8be30e361ce464a976496ab2f8c37d8b550efe601461f4c3da94e04fa5aad7ab2a461dfc5aa868f187e30f432d91c92f97545c9514c4397c630ec1cf8c42aecf5d0418d9746992713a42d29809237d30ee53c8c3b0df65ffcc00877f2f96324c532873f059e5d9c55457cb89d25eaca9185d10c8e16940b68a652f9632dc5c1927790f249dc95157cbaf9622948b98879146d60368c0826cb00360045645809887e16dac00d7ff1586602c90657ffaffe24e42e885b914ca13cc2bc873f2fde2aa2bffd7ff158d4d862e79360afff1e0c5328ac9059e5ffc38d84f3301e15e42f68745302216dc88b9801301a158c343980916e5604616797ff0e36603c2f686fb3002603436986290d0e5fcc26b8b72b01f299437d871b159213ccbd7980d0c424f542dc9360b01b476cc05c8b70f1253dac02c65b18661bec8e89347a68e225a9a4c67f2691600627985790df62c6cc009804b0131114b63580596622c6c26b97f29bff460414d4c9389e615e42f58dff0ac6324a61dcc3b0df613cc2d98e03300a2ad426c8a650e36222c4558ac72fe65f2cc03c77f159155deabb834ab00b29941678a78b0074914bcb88b90c52222abb2c4d90df6310461f865b239222ac452888b282e21243188c3d2eca1622c00c5631bfd5d4637d9750afff088c1b697c724ae0d0aa80d5012d49325637d82cf188230fc32d91c91156215464a97052c3e30ca64ac6fb059e30fc32d91c9115a21bc18b83192e8e30f4393961f19295ff637d9266aff7454c1a557f98e56102ca7287990ab95fde317834aadef1a348cd96f6afeb079cba351778c6a18c48bb88a2afe71ce4444888b116e22ac2b657f1a9de2292bf7c2cf0ac6135c38d86fb07224fcc6ff883090a70e44167816f10a55fb638a9232afd759cc0bf57978e7a1d9445c9797116d5ba626396e8aecf1bec26b976691270e5444957e98b56456abf3c2a71ba1589e04c96268fcf072ca1687e705ed5f961d091daafc71a2c263978f2a6e11eabf0c6732f314cee2e6933aa9070e5c343822529055f7eb398176afbb196433f88bb05c6218c5778b3f2fb70a9c34f42e38cb21c5437d82e2afb30a9ca6142e3917622e4be9928910aa17dc1718730afaf1a1c2e582d2afab222c4268588afa717a438a873b0df622ec45c928910aa5f46ba8888aae030a9c34097010d3d5c960b7873f282a214c3fe97250b215ede45b91512d6150f61b697b728795f3e39d8ca9257a13640b794230ed21644b9288b8af9b1924138546d8d0e536a2b6d46d23910cce37d856d0666) (ReplayFast.packedGroup 6 0x53fab05cc8b0c66582c38697e126c222e456697a515210d363a0834cac8f2a8454d8a9d19062a12b05c5690df61c6cb05832d0e662254b22c5c52c89582e1c982cf2c1558ce37c96e0ac172954c048a5095d70e4c1678b15143e6024b608aeaaaef109c28f550b888e12a2a63c125011d4fb61ee851ea79f1be433185f6962b288c1b48a54917f089c1364633917e2c541b3918b0c6628941c18a56a74721549b8c6fd2d5d45f62b385e0917f45f41b396a124ba22fc9b0c5c5248945f6319836723162b1a425c84b22a645f2911c2270d1a0acc14d518b8e361bdc4114b158dfa4d82363c5bd25b118ce1b3918b070e0e1431986fd162a488c27193708c670e141c3836707260b3c38d86c710aa1f943199223065a0bc43c093a32d82287a9d1c3932f6e072c56652238f02283c11196a12a16497433f88bf179e2f1c2de9244962b2bac111950b0cfe1e045d9463386ce1c6c1c982cf0c66135436388550fca2c542d4870b26e20cb41798733022e488a9b8c5a9070a0e1c38d93710446283a9b8c4452ff5320e25994d8962b0d9c38d8393059e18cc26a8385070e462c58a8aeb088a088c3af97fa962b0e1c1b38393059e1c6c36388550fca462c19682f10f020e4c64196c11629320ebdb81cb19054d861b3871b07260b3c363931390aa5aba97cc6cd0b1d4696205855ca3170c9438d86fb0ad20d9c1c982cf26361b1a5c1d43515a5208e16783932d2a1d344118b82a167089c14e4f53ac2e0a7265ec0852c650976324932c849f093c12e865499771a2430740bd8bd602f49514cb789aa310a658cc3b15a932a6343964698670e7c6194c8b864a2992631c4d90b964dc2620c32d279d30860998fda979b215437d85e92fa12e0eb4a933e96ff13646214823914a18bc8b9882296e710ecbf14b6183922cfe08b830893eb166c92549eb844a1d4a1a6c69928190c96192834d302d0c961a6832513ea27ac5638a79158a2f3456049f5874a2b224f5c77f069a2b2243dc24714390d3643d834d13d60dec38d8325071a1bec562980f1582552c16482cb0cb2604452749eb94f221ec1678325071a603a43dc7810699216e61d8ac2869b1d8c3c1832510b60e8c279834d0b6e1c6c37d887b2ee2318c5c18c212fae456c654487b8e360c941c688a516e644ec64a8b6122b62de242dc9eb069a216c65484f30b6e456c610485b956a0d34192838d0e361becbb888a52276476c317885b0b7245cc27985b722b621ec167834b088a5cd21a6c71b30320d324f5c5850ec61c6cbc58c8b18810d361928cbd069a32a4610868b13e627d4b6e9158869b2ad41928cbd07461d1c4f58377069a0de465885ed0d123f0a4f5c43f167e0c9465e866f0e362dfc64a88b9116e20fc3c48cb70d16131c7a98cbb0dde19344f596d906c53d4e37d96d527764be265bc3250d1632dc377864d13d227acb6e8362996f13a433785cf23152dfe1928cbd07460b9a59fc325197a0e8c38d8b3f170632a46108c95117621bc9519361196d2cfe38d8b7f167e2de25bfc6610e8e19bc38d8325071a1bec279936f27aa483c4528b730b7244ec6498c9506b246945bf4e03916e37ce3c4936e997b0c941d78ac10ec60c941d5871b0df632f456393ed14f132f655a8a4f064a1c6c1c686fb09e632f46f99159184219847a993d50bda16e48594df38d1a19bc192838d0df613cc6f992cf1c0630847a985ed21671b4cb744e039c062b1c7a9c661241e2b0a701c7450bda4e8cb3982d902ed37ce21f87450d1a19bc38d8325071a1bec279915b184219846f9864d2f665b4a6f9c43f0cde1b4cbf14cbd887e1c6c192838d0db632f42d285b930161da26f0c2cf069532f619283b50db21b5c346866f09e605ecb8796731f861b4c0bb822f020a0c240ed808d010a0fdcb269774967f2cfc9b74cb9859e1cf40b788532e4e55da65ac10d027d1d4e3a98342992f0db4bdc4c8b859e1c6c192838d0df65f3c65e4c43afe6188c31494c7239130e637d83e72a01308664b8325071a30849898c9698674c4c610c5cd107e5efa5e6c2cf0e362e0632d87390df647249e088ad11564a2442a975096ab19fcb254b3fa3ae325243dcc211866199c2e693d48a631f94178432594ca0c943be8ac709e60c943be85310b6621ea298c325170224e45aa877f0e7214c41bc837706ce1becb4c88ad115621bc42a8bcd167e5eacbb14bcd865a30e4ba4487b8df614c45aa837706f25a64456886f11560c945c089390e72310c1b3877f077a21ec59fcbcd179e5fd459f4c43864a1a5c5aa82310a620ddc1b3877f077e0ef414d887b03c62f34ba38bce97032d5429883250efa5f4c27985b30e720de41bb83670df60ef4b4c88ab149e21ee38d832d1bc114c6192877d158e0c945aa8531283a1b949e985b910f62d541928531283a0b748b68179014e1dd443d8b550a6250748b6816d0dde4dac8f18b8091671a5c4594b818df65dc445588a510aa2124a03960a90f72d54298941d0dca5ea4192453196aa4d14192877d0e361bec2798b8110f616cc56387392d3222ac452981b2ffe14c46458cb502da0d841af864905921b943bd85b9188532d627985791092215439c83250e361beca0396f90b7218c449c8f530f2e07ec65a8bbb062e158c8594c8b8e722f0c6f98b268a635ffc4558855107e0c9438d8b550df6))))) (q (q (q (ReplayFast.packedGroup 6 0x222cb57872f0ace0b3c51f8a93290632a4b938375020210cc26f880487a30cc419789d115d60b3c38d8393065e5b8419889d1159e1be42f482b1044e18cc39f88b9257a215452b888b09aa0f4433b94c915b226e455193a9157926e6113868d258619dc13681d704e202dcb8e91912686531a1e8c2b10c66089c167871b07260cbc1988acf117249e4ba483d115b219c413681c911764a249e78a9287a30cc4b70832f07260b3c641980913720f424e8d6e126c24c4c31982b12e3a089c19896e1065e0e4c38d88b9257a2154a078677087e09c413680b5176a4d8c0eb92bb153a274437c94c90e5e321c2b3922318e2173c5014bb5a5762ed2a07d40f1172215445d928926260ac411383312dc20cbc319871b04da072495d8a9d279e3162989d6e126264d828cdc7450bda1a4c8cd540f8ce250da989c2cf0e360e4c45c92792e92215445d92892626138c279863305625c7411383312dc20cbc52b8905159e1be4a0783d115262b648c89698a81f320c9e78ad9039219c41365313adc24d8495ec6fd262622e294fd719195132de95d8aa2988718d4b4a4aeba57a4912198c3930e360b3c37b8aeb06625f5c50d8cb71886285265bcaeb0dee0e4c38d82cf087e5be440bc661143d0cc637b83930e360b3c65b8331102e199cb224c438cce205e22296f886630b3c1c9871b0dee0cc462184d5196e10fcb7c86210c4e22840b685a50b721984a0785a70ada5b843198763067a4a7c15f9471153a15a4399832b102d5be662184d527aa47242dc88a50b4a44ec8b997bca8e319dc15f93632e3a10fc37b856d0d1a089c961826d04e2075c05a9223140616e49ea872f22b219842b38aaaa53f1c6c1c986f70ada5d8cb70929f1541503e65b83310b4e0e4c38d86f70ada462c1b596e1253e292240bc3ab281e205a65bc2cf07261c6c37b8331188613542b6976323165b8419786330b6616d465b97d1057e4644a388c95195222dc3c4936f02de2adaa38ca352f9e28e28c8c67726c65c74387868d044e4b0c136827103ae02dc05a847508de119435e872f0abe51c428e8037024a46441ed4cb786d60e4cbe98a4c86631bdcb7083930e360cc433388df8b8a4f52198c6f707261c6c167833111be32dc5428c4309ae456c5434cb7866210fca1b97872f8a1bdc31983930e360b3cb4c96f9044a32dcbfd56f99472310c26a859d0cc25ecab4cc2bf087e19dc3a2868d044e4b0cb9f826d03ae488aa1bc32f2431237ea1b88df11c25d8c548833109c65f14319871b067a2a342f486612df25a6451756f98ce20afc38784e3044e5becb2983b52df2048c16c830ca86f0cc427197c52ec61bdc319871b0cee10fc91d91eb2ff616e410f8627044a491445d9289286e0afc13681c903ae488c2fb8a38a44719dc15f826d0d1a4b0c3699223076a5522a1bc677159a28f4158943704d90cc637b96e10e360cc41c98a892f4a59163308a8c86635d8c37b96e10c660e4c38d86772fa25f5c55b85e90cc2591451a8c9511764a241988431098e5436a86847aac8b2adc33b82bf044e09b40e485f72c8a217abebd6e107261c6cbe9c16f27c15f4655d8acd2f9f1984bd257c5a3160dac37b96e107261c6c1678a472f8a293421f8c4309aa5fec2ce86272f655f168c5836b0dee0e4c38d97a50cc229422b6c897112a1e2489d856caf7f1e2c25785e0af7b476c0b697f6af6f05a41e553fd8d164ff2b4ccc952d3222eabd2c5bd27a95d8e37b839326915b8619787632dc25d4634d8782ae93013c0268328a98f1c3c28b851b07e2531aa73c2cf29ce2892b9ad61709515b86b708ac4adf309b413881d5006e5ef404c85a2adef19bc26783f10d7a10bc28c56e1adc25bdc38d86f715d618cc50e82bf0ce22b042f486612df228dc113826d0392172ca5f9244adf30b3c39f8c95195222ecb7c88b8adef5b4cb708aeb0dee18cc38d8ab5143a0afc3389735146e089c1368ac103925bdc45d92892db55bde1c99245241a216e2e6885b1551488e11386710e8a488cb7b85ed23015cd664a8ca9116e05b43c4923b2ee15c9e2f4866306615be6445858706615b861978ac6ada7322c54d5699844a0cc4b4ac4312ff52bae1b6918a8963191c24143318e7e1a1c1128876865f2bac19783932d2a5b4caa5432f95d60e4cb4a954b1172215433f86332d32541c279871b11e223b4545843515821be4a6196cb29b2592c198832f01c212c43fc8794ad7b0754b5e54e78446228a575c3932d2a552c45d88630cfe18ccb4c950715d62ad4a738a88ad2b1e04b4a8ac50b7a4914b69c8b723fe45449ee545da8ba5e8ab4cc3932d325b4caa588b723fe4544b7093dd15355b86b4c8aeb15310f461c9954b11764a2445c871b059e1cfc2f486f929865b2ca6c96a511160384198832f096a0f4499256d3ad325a863c08aa0ad332bac1c9871b059e1bec64593a92d32602455b56998e361bec64593a92d2b2bac3c08abaa7530b3c39f85bd09b2600a575c63307261c6c3c08aeb2a0e138c2d491390c7e19d4bfd82232752288ab23d6a52c96582e1ee855f0a2d4ea650e8a1f19062852575c7810c660e4c38d960b1542552c45c88b710aa4544b2386732fc216ac8b0843f0db61c340b697fb2752087c1118aeb29922a72b23c3932c8d592e37c872eac171e04645960b0ad20e4caa586fb0e36) (ReplayFast.packedGroup 6 0x32a443886210b8a1c54c0d4ca987d61c546548c8a995b1c5434397e4991b11142d240b1884602c25c3c6f5266e5f2431288ab23910fae1f58b86966710fc2d243ebad2e2b441f588a528e221c21f5cb330b722b44a8d83ea96672124b4b8ad10dea1b7436a8377074a0d7c3bf936b02da2ccca0388ab2f925ea4b0f8c8c94731a44a93485983d6075cb7146cb9156229442a917306961b2c95d43eb95960fac71d8a390dea322c2b48a6703ce4c7cc0844bd8e1a1e0a1f5ca3907d612f442c8cad1806318e9f4921495ff21bc95148599596322cb4b8377147212f438a86f510b20e342b692ba89ff00f402084fe90b309dcb4b86f50dba4dac1af934503f6216457f83a1258121661ce81e7215e16542e290b0897b38ec56843eb867a38ec51c969705c21bd46318cbf07d63304c0b81e718210fae34d8c8b0ad216fc92c937925ea06c40d9885925c60fac25e4c6398c65a5a71dce3b191544fe2f185e102a2037caf54e3b8ad25a5c37a8acb188a38ea407c3a526b619243bd474b86ee0d7a25ed37909b2506c9dd874b06e2213440388370f56203c27e84fb0232105ca4d43eb89b222ac4528837109213ec89f8417097a10dc1f54c0fa61e4c9a51cca391915303633796ae970f29ec1928a66947328e45c38c0f18194c7e38b931f1131303e38b8c0f0d061714c0dc765253f4a7c45c4c0fa79a60425c3cc0f170e30366068325279a29f2c0cc5410af1303e37a96970ad2303c622c7170cb654aa607d819279a1dfc6228325181d60663bf8b88b02f196cba3951723915a5e3868ace910f171cb4b8886a8eb1c54a3a97ecb02330441928c46b01f29dc1928a62b0170b8cbf65803afda6006259916eafff1c042b4871526b95fee34a84a2a4b719fc92d57f789465fce210840caf570e9cbd557f1813e05dabf7d3912c955fa62498654afc70afcaa353e1a5f608243985317a3be4c5c3b488510d921b1a995c85910ae47fc89d86c70d921da23c6c78d23de4f843b588510d7e188499557d78b821c7c91957d38e064f52be8c3872a1d4d3e2de934eaf9f16cc23d42d38b7a0b4abe5c40309495ec621f97b0af8b00b4018817ea4e307fc93857c184be59fabdfc4270092014c073817ca69b4d34b5457bd87025912bd9c15f23455e3621d84c708f547568ea92a2aeeb02fcb73823706c55da63559604800b10540024531a2ae0dbc0e5853111555d8e2e492daa48708c4921445988b21a72ba4c09d017d5cfeb6d9727a50a4dba940c3dd022e147a7a9d28111f90ace346822705663d4c13856f981ee2542b78c43510ed212e1cc884aadc31bbcbe056af8e8e5e32b4cc2352de13f0e3a28fc2aa7316f4a9c413780ea04dab4ac66f2ee950363a0940ca85b1994a1642f9837e0be298ac6f926290b9637e82e4917f0ac445f5655810a187a432c665285a072c43256458cea44e2a65c665285a532cb545521859e60044dc5501806208e2a34c7272ed132de1c6834a993719a464b4c398ef23f725c0c36916790c9665b877f19360c9426b8c390e360b3c5578b8115554e162e99384993730e419284d728d232da311d1c90cb61dfc52a43258df61c6c1678c9b196e0c94a80862319524722a80c6fb0e7e4f0444588ab239251c632d8e3b8efe2b3264dd4710bd232dc61c84f3064a15e42b4877d1c76326aa73c3a72f5151c638d8cb70e7e0b3c37d8889107a30e419293a928d31df45584e3b996e1cfc71d85b90ef25fba71dc5c31c754fce2dc937ea753170c9f94cb7a752135c65b545d8b5650de3398470a81f47fc44153a9864a15a437d871b02020b3c39f880515a14c760808ada996f30e40808ab28a670144026853299630e441a54c3998721dfc65b8c3b19620c9438d931d0cb64d866548870a63b32c461c8cb70ba21ca49bf8ad3147a325456653138b565952658ccb718721744394937f0efa1dfc1928cb715b228fc6438cb098730c9461c81010e362b7456892bd99524dba94fc85525754646bfe94cb257530e63c08c3888e30e142384c3982021c6c167832515b630e48c88adc987332dc080871b0ad25fa454a8c3915a14a4ea80964b07ba227cbdf847aa44745cc43c519197022b42575c67d15d532de8c8877f196d46961d3961e996f32dc55d8cb723221c6c167877d157a2e0455b5191820232dc55f4cb98cfa1a7265bc71b0df613644e84ca9a61e4aea64ad7cb26dd321e38d97f518874c7495d4bb58e861ca4379855d237605745c7d4a702712baea9092ba93a30e4465c49b9859e4a4a402c5e928d2592a319c72b23490dd630b83318c7e44e2197c7ab0a410406197833106ea2bac1c9832f06620dd445b810122a2539c55e44df8d16129a219c4b30cba1a821bad6e126c20404198832f06ea088c5124375859e22e41ba871b0df222dc8a8885506625b841978393069605b48ac926515610f4633f869c82030cc419783d102024a7c51f410187a20cc4b70832f07261c6c3a281012a96476c9228c950cf62e3c2e08b93088a17b45bb867128b9040619896e1065e1c6c45c8855196e04041e88331065e48ec0b68ca9147d040645c885511760f4419896e1065e1c6c167873f020216dc1ba85e90df2222c26a8c4325762dc4b938c5886eb0cc41978ace82030b3c38d88b910aa22ec2c283d104760cc4b70832f0e7e13cc56785e90df2)) (q (ReplayFast.packedGroup 6 0xfacb7188850cc2026c168936f115a22ac452928910de218c42a88492d4a2d1c60e869d09662d745858c5710223162168c2d10e1e1c341f596e3110a198433b85b326de22b4452928910c62124b5283dd183a1a74257923e85a35b8c1f5936f0dea1c3c1f596e3110a026c17086d5115a22ac452885522e62d1c1688b6b15c6319c34a822306da494c3bd42d18d024a24b6d8609040a5a9402086610e7217a41128b8710ee2c44490843708720b44a0a4c1d8c5a1a049268b6a97d35c7c23f4885910a113457bd37901352216b71809b07d61c3c4428b5d1616315c64a8be8910b10fc60e809b0db61b54bd485d30b4a0facb71936f115a4a24b6d81c9114a45cc0b68b710e1e0e3444283b718d65b4457189b915ed31ae33b838318d602941364c6b870605dc08292e2983b5b8c1f5866116e2026c38786db18562d443408c6b0d3e1a7415384af09661a542e98445160612a42518c1d0b4a19dc9889537016e11fa635cdf310fd31a626d816f0b21317e1b6888517f7495c94d4b718daa2dc4660809a96e3026c1f5870d0e1e1b7436a877f074a4d6c3a5864902da1dec2dc8aa116e22a8c54c939715092dc637a870f0e1a0fac36a809b0efe4f341d2936b18be4d6c324877b0cb22fec5b894c118cf17545b44bfb8dea1c3c386809b0efe4f341d2936b18be16cc1f5809b074a1b549ad86490ef616e4329864126d61c3438786f518ce2fec38d92930ace587c6384c678cb22e1ca60961f161d317e5898c7f18fa2e1c5b64c5d83925cfa5a3c71924c9026e3878b4701362a9262dc32506da2c0262cc7170d0a17f2628c6712d3512f60709394836313642df8659113a225c44f928910c647fc41a878b0bea17dc2c4858b09fa17842f183e50c5a03e425b81b10d3e0464102937c813712f41f58c51263e0fac628809b168e16bc6338c8b18a71c5c95e4c518e1a2d1c37a83eb013631ac6458c25affa4a2444e856925761b24974490f837a08e204dcb470e1a2b7462883dd17ba322c1f583e500823094329866f168e0b8437a8661167e21c445688ab251220dc42a92bb0e6e1b2438d975b09fa0534263847f0136095c8c180cd2fca1fd4487923898a30fac37a8c510cc2519c4384c51968e1c3456e4b3f97ba322c3308871115a22ac944883710aa5b6c95d873703921b241958b3f09f9309e33097270be9309636c86d72cd92fce1e2830897d70c9453745af968e2c2c3878c5b0b5e309c1928bf296172c2c645870f18aa2c2e58585af07d61c3c36d8beb183a30949bc8c5326de05bc452884922e6162c92698230da218d465b4c258b72170cbb28c5097d730942dc85bf0b8616bc5f586d518ba4dfc5b34c258dea2c2c1f582e1183f15a485488ab106e13fc457878b10aa22b49448661257617d4b6d87370d921c6c1f2820709fa44fc004949697d7307c1928c3b17d5307e61d8c1e96cb1dfc5354b0b8b5e1c343878c59184a0c945f845af8e1a16bc99b8c5f0e1e31645a38c6b07d61b743bf93cd06ee0e946348b6506be4dac49c86590d0205b458585b9280e0a9c8d953378e1e1c342d78b47266e31aa2d7cb470b5e2a525c3c6812dd916bec1285af074a24e42dc8b872c3e2a1a5b3c6db0daa175451c45af874a60945b383eb0e1a1c3c49c936f11565f24a918c5d17ba16bc88b93350a7a1dfc99958258e1e2a125b3c70f16ce2a12c11c58b09b6587c6284b67871a0fac36e8b67304624e42dc936f11562294be48849304a05b4a03961f18b960961c6874ab0472d1cc124b67871a2d1c1f593cd2a46608c5b355238d1e548c9b788ab2f922a1ac12d823279a2d9ac11c39b17e54c7e98f9326968b0e7c5a2582187420e645ac581faeca2f7ab5bc7152d6d606e2af964aaecb50d4a7297650c6531ee45688ab10de215444c831b2d512d1e63d8b470b8a322ab5bd6b72c955f96bad8334ae6f5cdc942932698f72d1c2e2870f18f6606c63a4c7bafca2d1c3878bf716da48542e688bb18de21bc61d92a318f5606e2e58b46afcb1c3c9e697cf985604045fb424b849a0364125575b840e5b6ab9dcdf3112d4d46424935097bb15a464547f9886a1fe25a3cbdd19162d1ab79cb75279a30d2b74c10114d92d1e5a381010e1e297a5a3cb4717ba1c3c6154c2f86da29ca5eecbdd185e2d1e5a396e38e1a1c3c55155278ace14d25a3c71507d61c3c37a866127aa0e841cf93cd168d30be5ee871507d61bd4617866127aa0e849e682e6985f30bca9356978e2a5fb4a2d964aaa4f1c345364c2f8e2a4a7ca154bdd8e2a2f74a1588b910aa4aec5ee942b116e1e2408083eb0e1a1c3c9b78c2e97bb0fac5ee88b70f124dbca93870f0e1a2feaa93cbdd26c322e442a871525752f7638a87650ed218841cc870f2a4e4d845ee55278e1a2f92a8dc39928c9431e2e2941ea1531984438482386da208a78ad0c71e2a09ec854549b82f6527c1158270a8cb1dac3b4862f28c951c6bad96e8a8371b6c36a96f30aa5471e1cf9348a29f0e648a751c38cb20f9c21a91c30966471a9f4c67f0ed54ede26b85610e7e0b3c0998725276d4de6386870f266f1b6c2db9384a63f5cec45652e3876a0c22960c69d07ba12bcbe75259880e4cb28a3c5d3191938ee2ea937e99830e94bd4434b8da20d2a65fc84922e6451a654c68d1f850fae1f5870f15390faeb4b83eb1916) (q (ReplayFast.packedGroup 6 0x406481582451ced31de31c968a98e3322c4e24c6d86de233a635c7150b7a1bec5ee93512a75319e5ee873298b316fc2c64c5789b651ca625c6670dee54549734c458dee3112624c4e92a61310e34a843b095930de345805900a610ec9204c358e2e1cba4d2c781134930b634787272e9d30a60c681871f29307e210842b0945307634584450e8a1af4b3284a698271c5c8c84bf597ea304a60bc05500b21572609cadb0b8a2b12603cc8b18f9301637296f497ff0ac41374bf594fe0e94b0f8bf497f317648234bf5958a170c5574bf18dc64f4a147c28f22bd2fbe1cc942522a649822c8c4370b212f9602c963a88d710ec23583d3094d2f860728b93997a0f2a3a5c2d50e952e361bd97e10dba0d725b8c6750ec12dbe0ad93fa96d704440bc4b67a4363f3a140c68505012d86343876696bb19d41c0822b28a21d825acc39322e12d5e1c893be96a7032c98893d896a306147904b4d8cea5f42588d20d23e22262585c41f08192c0e04d87450c96112cbab4af98e8a5d642d2498b8bd21984900929a92fb17b430d47678ece25f4362948092fb476c35f8766906b196c3a64281871e26e40f3928f050117e611385f88e6f026c0f581f3041e0c2a387c21703b51c3616d823506c91b2e0ed830a8bf31a5c8e94563813200da299d3730b1913fe33093a089fb1d14b9c42d185a21d321f5c09b008e0114187430381360c2c1818310816346d430880b10c190b4692b834883631774887409b8dea0fac27f82d10e32158c04d952926dd026e27e82d109fe158c26b871901360fac38686f505c21cbc44a882b0a6617249d7898b0efe322c0d88c1689fb0b4427f856307d61bd42fc84fd215222ac42a870e89fb0b4427f856309ae1c6404d83eb0e1a1bd436a97a90efe0ebc1d283b516061964b25889d112e4a2441a85f716c213f22fcc2d109fe17e41f586cb0cc221c4168470f8e321cba365c2d109fe158c38c83eb0d9620ac44a964a8d9713fc38682d11916135c9d48c0680bf3bbc0d18fa480331eac00c805f023117e6be488aa8b5f0ebcb0f44ff87d60b4439b90a9115621545ee84ff0e36592a27fc3eb05a2322c39b8c530bf2026c38786db0b5e1b2c27f8a7d17c21744c0f44ff8d960fac1688c8b0e6e314c2fc84ff04ee026c57c85d112f92be604d86d5101d1b2e1f582d119162d6439b45af87d60b44645873705c21bd45a884ff072a0fac1688c8b0e6e314c85485f909fe09dc04d86cb02da25f43bf97b114d65cdc2d7497d96ce301239bc5f90136175434a82d112fa0c9419e8bdd191613fc13b83eb0e1a1bd43bf8b0316ce1964340873718262bac61294fd095e2fc41fe92f092fb17e404d870d0daa2be44be8be495f30b4404d870d15f22c445854b3f8e36310c9514b118bf2026c582c3a52c3d2be61688c8b0bf213fc04d86d5190e25f42fc84ff04ee026c3868b6718911cde38b871b182517e62fc82d1169a1cdc5888bfe8e6f1cdc27f82d107d61bd459f8383170e2c141928af8969b1cdc16883eb0dea0ddc59f473789fe0b4404d83eb0e1a51ac39b85f91942196434083a519164aec9b5889d1646218cbed4b11864a30d2587c32514d513fe27f82d101362c3c58883250efe2ffa588cb0f09fe026c3bf96f2961f13fc04d86d5161e17449bf8b108b5f16bc5f74b1181362c443bf8b4a9623026c2e882d10daa0c94407877f16ad2c3e58784ff05a22c445a68b5d16920c945a94b5d87d60b446458b5985c21bd45a8c5bf183d2d361f582d11916026c17086f50daa4fcc60f4b11a79a0fac1688c8b18a6026c2fc8b6717192c3e27f809b0e1a2c3c3bf8b928e6f1cdc6004b0f81360b4438693cd16171dfc581cc17064a312a27fc2d101361c3436a84ff16064f345858e3b18012c2e1928e3b186d2c0e5a68b77064a2d644bec5d5101d1cde1928c3689ff0fac32c82d101360b8437a86d519162f7485488ad115622bc34a9289106e21543c5843909fe4aec39b871b2eb62c0c3bd85b9227e587c4be4b03875e2cfa571c04f24e11b2e11286ca88730f942fa42d18bf20b4438783eb2dc610e463e8b71185a2fe49b788a522e621249ee443985a2026c38786d508721dfca738c7688735b8c21c82d101360fac38786db0bf231dc5b785d3088a16949b7816d114a488c5fc45f98efe026a21cc09b05a22dc4387877f18590b462fc843905a25b8c1f5866116e2026c38786f50daa530471d8c288bf310e416896e307d6198404d870f0dea1b542fc94c126de229442491731c764f745fa45f98bf210e4b7183eb0dea2b8c57bd73b168d2b8e36a809b05a238ec38786d90dae2c3c63694a315ed17e621c82d12dc60fac330809b0e1e1bd436a822306da4a6c2fc88ab10aa2d1c71d8bf488735b8c5b8870f0dea30ac21c8b1319362fda442c16f28161b442c5443988720b4436c86d7294510e63878c5516e230ac16896e307d6026c36a936f114a212457b8c75086a05bc9f9858c85a35b8c1f586610e722dc42f4870d0e1e1bd444282d118ea30ac5b682250d0210e462a936f086a480221cc43b0d0219849b78b87115a2c4c94488630cee4b04b5242d18dea1c3c1f58b712dc6198404d86d90dae0b445a8936f170e53043408695115a2c0c61486092512218c2ea961f054a5b6c34e83af039212bc1358605294a12a2168c6f50e1e) (ReplayFast.packedGroup 6 0x1bbc31d85ed0be21b6412d8781160218546058e09075e0edc1dc8b950ec234b46fb8dd11b26076c1868247011a572c67692b12b3d36be136830b1602494c5ce49539822096c1c28b0103962e723ffc953077e1ffa6adc5ed0be208340fb4c95a8ce35f2579caf31b512f5e1f5896c8fff2f5c5ed8bd7074632543ff8a8315a2289c37f8c9a992b254c64a838314b11ffe3ff8adc9aab34bc0cb8cf49a33346c689c0450be217bc04f8105006d2f6e321864d17b60a6a64ac95305c22f5c18086430c9a17b42f883af07820a6c6c081f72302022468d91a32a8635740c18d3a97af32545204af3863e34d23ffc953070a1ffa4b7cb8b03962ba23ffc7ff0602254c1d78dd48fff32546898b4104b62bcc4b7895306ce0dec5d282cf04460d0c3ff886f0bda2f5c321864d077e1e0414d976f17b1344e2f8825b03be25bc1808d1b2a8634ec18f8daf17b725ac704496f875e254a4b5c5ed0be208440fb4953992a0c044a98deb12d6096c6968dd30dde1b64a05496b8602374c4b5832d060225bc3779359168125be3778dd30bda1b64185830d2302344a4b5c3010dde1b649db8d3912d64fac186496ba5064edc69c8ba5076e36fc4b580dd1afe0564a2681390216356c8ac8d5492d70c046e99283276e34e41db8dbf04122f6c5ea86610dfe2e944b587df2f720aaa4b5c3011ba60edc6df820927d634640a6896f12d61eac3c98df7081e0c944be811d011203d409c53b78602374c2f685f1063e36b40fb82111bed4a0e18085ed0be20b849418dad03ee07ec14a9181011233f4aee93b71a7250560cb91a31ab54ede0818138a5070c046e982e10be20c7c69c9283027202240ab81dd2b6d4a0e17083011ba6040cadb95751bed254e4a98c950dde34b452093591ab3313c52c4d5582de2f22627cadd06d62a0a5c0d283189e2e045ed4b9586022e52696c3010bda17c412d878103be18545cace09076e4af24a9cc9506021bbc36c830b12a62e463778b9115064d645204b918db20c04377830b1722443c2f69181061a0fac321864d172a04148f6809f053a29025cac3010dde1b6418693eb060217b436c86ef061646045ca85f11722076c046910f02de34b46aa863b0db22b74bcc8abe9aab0c042f686d90dde0c2c8c08b9502de1b8432186ed0c9a18ec2f783f514822b745688abf152a0a743c0950f15f2125456d8ac92ae62a92696c36d144d2e462f686d906021bbc185918103920c341f586e10c861bb432685e70c7617c42f7825b03ae2e44138954906c6290414e8097006e4fac0918b9515062b745688aa50dfe05bc55f915915f22acc2dc93b715912e566aa8d2d063e35625c8c25b0bda0a9415882bf17162e5c5ca8661172250524a9c5ed2302190c32685f100ee014c4a981db05620a72a33d5611aed5056b8696daa8170c34b708d13a7d6519a661c1cb1b313256a0585ed0be209dc0fd8cc3282a079c6d783b7075e344c6238c95189d344e6d68da90c9a1bbc1b1946b1a2633541238a269a2736b41808dab0dde17c436c8d1328e60c340ef8af304863652a39d54f00e65932a35c6ef0c9a0d8c1808dab0c7609c468986ef0c9a0d8c18086d914b24e34488954e9a270b84ac58d12a8cf34e418f8daca8a3193437783b7077e0d72661c5ed0be209dc0fd825b0f0218546dd8e0903ce0edc59c97e71985502ea0a833d0bda17c413b81fb03ce502aa0ac5ed15ad502e1d58daea52729f40f38b5a860319341da8643078a331414d83011b7637447048279148146ceaa18d4c9be317bcab24cc58bda17c4a764c898bda17bc2e7840c990b337c67284f919950b0631d864d2ba2190c04782c12d0a4a4c1364c5baae2343a59ed1b31b91130660d8b9d06d62f9a180c5ed0be208740fb86430c9a1bbc30a861b1be61edc045840f085e0cec3c083bd078a0f1c1da835d053613041808c812482322459e93bf03925cfcc088c84967b2c1c62d8b1686031e0437685ed0db2147418093bf167913062f686150d3617c411d870f098237c49204c898bda331460d8b97167e322259ecb3d166a2ce45748c95160113062609403944e37c6a018a82898356ac6bf8df11bde366c6d6815301be013c0ff84c0a8070db456e4c25885e4fca382c70518494fce10d897ca21f17c488753d99b46334c22a8d9ea75f1e2494d5283a75e4a0a9dfc64d0c760afc13653af86de0db45d247b78bda08743db53a9aa7a0fd266dccdb1bda11546f753a1a61e5aa29caccd11af209146ba4cf39a5a33cc0c58d4e9aa7354c6ab8245199d4de66ba8d7d05d235fa9b9c42f12f94cde1069202a57b18ec326826d257a3742978c087010a25f2974cd9b1b7e091466d52e39b9636941228ce6a583081c1048d969b3b0f7428e4d1b9b3a37541768d1aa57b1b64377830b1bd2369c6fb82e904862bca949c0470c9a18ec13881d701de023a947c5ed0bde151420652658a2244fa929c36f25194906ad98d7ea47f0bb4a4b5223807e081c93f4b918d0219f45c852018706076a8e9c0e3011d46ce68a84f91b8546461089202a2e319f437f8608a27f109cb2c42598be20964887c21303b53d4e6c28cdf1ac2035c0a58f52a153003cb5650838216577a7d2c5ed296538ee17582ed210537ce216897c9983169c91d843f0cde11ec24184d12c9932de04d97ad280532066458c8098fb)))) (q (q (ReplayFast.packedGroup 6 0x8040278b37007a337c3ee8f5293270eec6e18cc51b6200f402782ad0f8e07b410083c71b0a052c706896f04f63404029827713261ea42f885ef2622027c043807b010600dc07a94792d5a588c708496f93262cdc97d47dd8be208ec122947d1b3d0eee5c583bb1a0206443ee43c381f225ba1ddc2ad0f8e33146d881ed0f52014c5cb8d9f078636140a583bb0086025c8f680f5017237b45c8c2ef02310eee6628db1055a1f1c0f68b971b3e337c5c883bb1bd92e5e0298219055a49d42f880472aa6076ca2b82e10476337ca5a88db028635848418d3c9723092440441ed9c1a17c407080d501b6370c6808cdf0172515c0f68ded1b3e08ec4044b37881e2cda156ccc505592e2e1e18d84968308746f94b378bda2cda156c2ad1bf22d041d88dc296830ab46fc8b8b01ba2d025c5cdb104020ab46fc8db1009e00f42f68b8b0f1e103cb048e189717052c5a0c3b31b092cdeb0491b08fbb0ec46fc42ad9b620ab413c83c51b850ab66d887dd078a370c10087f11c1a038415689938bda1a6c4a9c6151c311fc62f691851c311fbe6e187911c3107a629185ed0bde14a42968e112fe6382a001cd1d1ab636c437785ed0db20cac001825903ce367c18782ed14a5000e00181510fb5000e0f48d3d00061f6a0f4d3eb03d11f6e1e48d848fa74fac69e41e9865609640f4831b076e37e23e7d28f1c15096637786d904b20c34ae641e99a3a05341018d9f03720bb40f487cf0fe20cd23c8c5ed0fdd0ffe20793f3236107b604b93a48007000c18f8203009e0cd44c98d9f2b5606e417481e91bda1f3c3e987db03da034406b80dd1a02337c6e180b9812e02e20f6c791081e38642f6861527e61a6c1568dc280070c7c101804f0dc21bbc37385ed0db21fc43fa87b30f9e254c0f68003002a04d4291818f0316385468084951c1a037c91c840f07fd264e18f8203066a263e1708971aaea38624b7c14b02310ffe1ff83d91c15254e101831f03d11ffe6f48da705d237da2ffc0d101ba33e2260c67f0d062cda194c7211ab60e7c19484c107462f6a260c5ed14fa2e7c34191db117622dc437878925a64a6c5d0878117450ca62f685f103ee02246ad8cc5236a015c26085ff052a0ca41d78d9a865317b453e868305961c843ff95dd075a55444a98193031645ec93d832892a733ec1768cee8fff4fac3ff8d39282a33f23ffc3ad0c02468c67946019aaa060c0c28cf08bff190c326829f1bd6346c6898d5d27d634ec0c183c11b011306321864d0dde0e8c1b28d19053d0c062ff84c10ffe0e34326863b0c020c04aba8391073625bc5ad82b1171609b2180c7ff098218042ff838d06020e441cd8b5b174a254c4c9496f8ffe17fc30084c107222e94196898e8c0313043ff838d0c9a1bbc1ae8379073625c42f885ff03be13043ff838d06022e2c300896f168125c63ff84c107361934377838d06ca17fc180864317220c745cb8bd712e22d044358d4d1ab6420c14f4b97865a13025c8c3011bd12e2e321864d12d64e1a4a9c6430c9a17b48c095cd053517fe4a983010bfe302c60a8b8b172e30644a985ed0be207ec3ff84c118220c6c18e8d3300aa30545c88dac98331bbc36c830523113056260839b0ffd30462f689530be207ec1808dab0c9a1ffc1c6935b18221302605c64d0ffe0e349ad85ed0be2254c0fd83010982302c6d58c1187224a4a605c3010ffe130436c86ef061e17b42f8895303f60c7418d93eb1a65254e26087ff071a0c04321864d0dde17b42f886d904ee254c961829b053e07dc8c0896b03fa0c2c18783831a2657e46e886011ae633b404a82452a05254e3ff838d06020ac41df8952972b1a7c8f48834932737a4aaf831d2365263e5838c47060217c40ef8cc31749254e321864d0dde1b64b70830b221e0a6a2ffc25b09821ffc18085ed0bfe1e041c286152dc221ae6f4831b1b7518066cc8da7063625ac6ca45ff8be2096c0ef84c10ffe0c042f687810c2a37a418d8dbb1ab64af43af8e4689830c0437786d90bfe130412d8b01221e0efca28830b0c022f9c1b48b9c8983306c2ff83bf28a22f9c2608c19057e2c04887836d0c0113062ff9451077e17b460a886b169e1a146088c1b0cc20a9418086ef0db21a7c440887f10321e24b6d929b03920c2c260486b8bfe0c0437786d905622c0488783bf28a20c2c260860198220c0437786d90616374a2ffcb950bda30544c7899318220c042f8895318361bfc2ff87171bd2374443581e303f6460413b8daf06ce0f0494d8d93115a22ac0a880dd10de21549f08601082a1cba2ffc953183617b460a886b0e2e17fa435cb951ba21ffc1c686430c9a0a6c6dd8279169d17fe2f68c150cfa30440f191810bfe36bc4358367275d254e5ca87ff071a0c04321864d0bda096c3c08b01183237441538b4f053646046d3895325792e562f68b952b5e306a5cacb9518221bfc32187ff071a19344b5829b169e17b460a868506ce0f0494d88ad115621bc42a8dbf0d6a302c38b872f0bfe09e46e385df1af136fe2f686149a5b38046c04b959b7e36ba3ffc7ff182234b460d86ff0bda305438b8b950fde185435a8c0b1b7e36bc1b383af07824a6c6c08dfd1156177c98d4daf98220c0432686ef0c761b646d74dd3a51a2e726dfcc5d18212e563ff8c111a5a306c70483af18ba2e52696c7ff0602) (q (ReplayFast.packedGroup 6 0x1e0435c85b51c22131c70682ab0f0217b45608ac301f62b1c37c86612699040e08191ec81f7000c68e8e130d7238442da84c71c1a106c325863b08fe113470c869b0c8617b42f781550f22370c0708209098620a441688450fc603ec1578523047658a4bae47c1ae66460a3d9c47b2c2e129a155c5df055636123cbc5ed12a51ae628685b28ad71ad430a42ab82be45740db41e988de211a00ace131c2a000c68e801503d20aac4098e110bb63614264c15f25c10aae00a86e10dda1bbc36c8af90556337c077846f0182096c2da42ab802a000c68e840f015607a400a8e150006347437086ed0c9a18ec70885db0d723614155855707820f246f68dc304e2091c50c41e99c2a00542b580031a3a1b8437686ef0db207a457c87991a021e5c264479980a6344a35cc5230a4e179c70544c9818638540018d1d008a190c32584ad083e179cabf89e3032636120f4c56b002a38540018d1d008a1b8437681e90d72155c60b855302ae040c20191ed099216b43cc960f1f4a38623ccc0850f02134a264c56b0dda1b8470a80150d72154c2488d01182e000c68e80450aae100c0ab85b50992023c3cbc193273e361235cce110bce382c2938aa88bcf17b42f78b0a83d315ac70a80031a3a1b8437695bd1a7a155c0f48aa88ad700540018d1d081f10acae5401580063474321864b002a36140af82ad836e039425442ab82be011402a8103258e07b607281b6839b040c022805523da190c32580970951005670a80150312358207dcbdd0ae500560018d1d008a063c0c98d3d1a02015484140118ebe16ca001c003055a376408b8209040e370c12c8d9e8007000c70682ad1bb205340088d3d01ee03ec66f81cd02321eb400a87cb03d907361568dd90be20b8417682eb1b3e37b413181de81f7004469e80f7000638341568dd9029a036c00a82ab0231005607b804d1c1a0ab46ec814d007a17b42f787a70f5a1ecc91c840f2362104c705840d0a4604d418f896b1b6100460018e0d055a37640a6803d00aa004407d87ad0bce1ae4680804b0f1e1f1c2b58d9f05da57c408c8d6101ea00540e6856319be09143f745638be217bc02185628ad7000c70685e7007a00441568dd9029a1ae4680804b0f1e49d407d87ad00aa17c42f7804712e20b8408c80f5001e03e401b8d61013215aa35cc0fb0f5a01541568dd9029a1ae46cf80472106358407c898f02311ae607d87ad0d72370c0018e0d0bce004402a82ad1bb2053401e82ed2be204646b08009002a420c3c780430f8e337c12281cc8d7301541568dd9029a045c12c8d9f05da57c408c8d6101ea1f7484145e781c2037c3ed8dc281f7000c70687cb01f607b607080d503da370c6808db101fb0834144920281f700f40018e0d00220ab46ec814d2472013c6d882ad1bb203ec1898d9f05da234207dc1170dde17b436c9181061d0046207841b08261f3c70840038006358407c82ad1bb2053400882e102321ebc3fb81170dde1b64187830d0bda46046d8928b1bf203ec1d68d8481f7000c6b080f9055a376400882e101f6525c08b86ef0db20c3c2f691811b620c7c69e804f029a04643d487bf04b2370c3d6803d01ba06d491c8189081e15bc70a8e1102ba15042c04011800635840088d85031206144c94011879203f46cf80031ac203e41568dd9029a004408c87ad0f42370c2f38cdf048a02522f3c5e7108e11bc70945e781fa367c0018d6101f20ab46ec814d002204643d687cb047651646d8896b1c3103f60018d6101f20ab46ec814d002204643d787f7022e09641898dc31b62468418d83b91bf1025604a80d90159004615680fd1bb1000e1568dd90022361400182eb078237b20e8c249141d000e15681170dde1b640e8830f12de37642f380031485179e6cf8cdf0c9a18ec6e1826f048a283a0e8c97103a2340415686ef022e1b6418680111b0a1ae42f38d3c8d7303c430cc159036d179e0d183ad1bf1074615686ef022e1b6418680471bb205340298495013e420c8f68e151a7a03d40f481190f4e1ecc0e881348023004406b80d119be34040218053092a420c70a818f1a7900461568dd901f60044155c2e101fb0bb44b88d9e81f717b40fe82091c32370c35c842d0c3100461568dd9029a03ec59b8df9036a03f43cf87df05560edc15681170dde1b641878d9f1bb205346e185e700225c0c66f4011807a091405694b5122e00443e6878e8bcf193431d896f04dd0aae15681170be209646e185e703be0c4c11d956b1b620aac13b827b262234022f3c2ad022e376437785f10db20c340e8949701ea003c430856b99be3864056823b0e1d07462f685f1230236c418f8d3d021604e4044920081fb0ab46ec814d0f56046408f856901ee38443cc8d3c81f70ab46ec8cc70bce07446cf897105c20ab46ec81170bce331c0e88d9f04b2370c10487c10fe61efc3d4814d007a046408f8335001203f407d871b0df61e4c444856b112e1cba0e8c7c10fe61efc3e387a9029a00f410382ed2cf6046419a8009002a03f407d871b0df61e4c0e681d10f2e199442f84388fe317c438783832ae90ab63f882ac966f06540c889939c2a1254680496facf2384a3eec07d02710eee1459310855b0ab43e3803d198a36c402781ed0776370c10083c71b0a052c4b7827704f63404ae08993078e33146d883bb1b86) (ReplayFast.packedGroup 6 0x55b4693400f800601ac21485ed2416000c03587b7126a031400187dd1be217bc035842907ea11d4ad495ff0b4e113428a92d70c86193420a8e271a4a33946ef8db71b9200f4104804f0aca38bc00784131c3e1274683829d12e205ec13d82e68acb2b042948ac6882b000c3ee8df1018a23d42948ac1082a159247ac5ef00061f74035842925ae37c40628ac7120a15962ef8dc6882b031400187dd1be217bc035842907ea11d4ad4844d2bfe23e456088f51c5e177c6ee8ce30412003c20a85651c362f6c5554905818a000c3ee8df10bde01ac21483f508ea56a422692d72bfe24244828ac71c5e177c6ee8ce30412003c20a85651c362ac45edc49d0a9a34140c58d40926b25ac03546cb8be2566ca2b893480d7337c365806b00ce07f45ed80030fba37c406285f12b3e34ac661955303b60b8411d8cef2c6233b2677cbdb0d96330c2f89457198a566a66fc6cb17b65604661ccc512691b2e3658e40801f000c3ee8df1018a13cc28a87e12b221e3c93a80af001e2542644ccc518151b2e062815300061f746f885ed0bde38ccacf80df0d9610748f0953707ea148c279844d09751b2e06280030fba37c471980df2b3e054cace85ef1c4a01446448ced007601c441786cb2c6a0fe2365c0c502a6000c3ee8df12b3e32246768e3301be5674712805100761e3c3d48bdb09e614543ca8d2b0a461b2cb56815b01ea04ea644ce2500a2031400187dd1be238cc06f959f02a656742f7959708ea34ac1fc803d09e6337a5edc0030fba37c4ace80c50bde2f6c6618c891c8238cc676959f01be565c23a8d2b07f20fd401e84f3083a38940288cdf8f2a1e3c36587a90ac61f446b94cc781f22542661c1fd0bda17c46f4820303ee36ea644cc89018a035c5ed80030fba37c4ace8cc309e61454b008d2a9987031406b803b000654dcb1b8e249913031400187dd1be2567a3eec7dd0ad6391a623c6cb11d1309e10282091b4e56046f447dd800617bc31d87dd0c9612041fa84291c8d1f76062800312a61f7460dc0df1c551f763ee8e46908b0164253410380aa040a3f3c7070fcd1f762f7800308520fd422695ff09e603144a995790bda38dc0a987dd23c2148c71584bb883612ec93785728fbb388471b80c500061f744a99579082a01440628153000610a44a9884512fa07f410b8c1b1b45211620a8051018a054c2f7800308520fd422695ff09e617b46df869b098620a4422861b2cc615cc0fe85230a561e4ca6e803f1a61306e01f927e983307fc6d44c17882a49fa60ac0dd01ae335a608c153028a3512605c051009e36ca585cb0b1c412f6e0a98bd782a2377a5d2c1fd240624d25cfc0df2bb525be01e803f1a2121866b981831a991b2e72095e51c4903160018861018a1b2c4b781ec966f29840808a748d97218459b800307820f1c1e486d90c9a1bbc31d85f10bde2e7c28a95972cb2563c138808d0d952e7e37786d9061a2e8caee8b9e974717c49cf81dc973f37dc6e8864d0c7609b46d38b978486283a062cb37018a342a59bc861273e000c214897c8ad717b42b548618006364c21493f30f6e218400180c519ea2e5c6c9842912fa35f46bc82091b120384687814d007a17bcaff84f308520fd402980490c9618ec2f88211042e35dc6ba9551009e2cdc6c5956d0902025c01b80f5023a1eb43d792392bd246b418f928f1a5d2cde0278d7901c2343c01e855f08361f7459b9270972f17bc6c995ff0a2a3632071cd811aea03f46bb81b901ea025c0718d0f0dda1bbc697811506465f04a478d7f0f4e2e425c5c21d236d0c161829574966f17c411d870f2729229e32c97288fdf237408088d6865f19941b692a4818b000c06287ef1b0e229c2f7841d07ea54dc2f691e10186190c32584a90a9a34bc19784751b190cbe22684f30c9618ec66884812c8214543cf832f1a1d229e6c3841d2a6e1bb436c8df1091a363c0d28d2f251e4fac28d47ef80062e5c00180c30c86192c3f788a7094d1fbe06186430c96129c02486e10c86192c37686ef0dce17b42f786d900b210748f0953709520fd4ab4854d2a7a146c3f792cc914f192c2f7841d07ea54dc31d8515114e2e2a062c003166e2e7c0624ba182865be25cfc3fd01861f8c5cbcdf101e22e2e4b781b68f4b17b4927479b882a5a1a062c5ed0bde3624212895307ea33442268093019e02bc3cd87a5018a09dc6c991911aee09ec9278d78966f0ff406186430c9612bc25347ef8fde4b3a585ce370a5635224c9c36d0e99263e37685ef0db20fe41fa84270a3525c66f880490c86192c37686ef0bda01648f09537258e12a428a854d022925be02486ed0bde022c04480750106059cb2c83f5298e1bb436c83f10a36057cb09812692a717bc212966e922f0ee43bd45298dfe309a293c9170a4e14a469f49179c3e14b46a2456380aa042c2b148619be2363242fc0f1105b059c0db47ef8c9a1bbc1dc83c106b91f8e321864b094d1f7637685ef0db210a49d495fe8fb74fac2ac47d38c8612a23cbc77f06010aae210928e81f71b84376805500b2156200ac05327fd000e0018d1d055636140af801501f6190c32587968557000c68e82ab0fa51f3e07581b68f9b11bc2db47c782c610ac2c04797836e488407880e51912129a155c0031a3a060c0c58d610f32340207dc79700063474325863b1c26))) (q (ReplayFast.packedGroup 6 0x296a034c32d14b5019e2db8b330b65019600780651a5e019c6a080e1079234d2033c00f00ca34bc03480cd00060f7437686d900ce11bca27825b0b6e20b4ae1851c80cf3524032c06900ce0194423846f2bf202e4035406580ca0334416811d00ce03b40628e4681db019408e800307ba1b643768517026a03b40338069019a01ac31d864d04da1bbc36c8165061a2e8a0b2d61702be1314b4141358782019208ec065019a20b412d806900ce11bc2db86d90dda019400183dd09921472076c3c700c901ae6e580d31a11019e034806700d5038e1ae817a80d7000c1ee864b0c7611ecb0b8e2b01aa3422033c06b00ca033400183dd0dda1b64033882d0a39019e03380b987920192033c06b00ca01a406686e10c86192c37686ef0dce17b436c8067002a57e408a825b0b6606dc910859502ce04dc1ec84a280d7019406695c280cf572467c80d51b8d0196034800f019a000c1ee86e10c961bb432686ef0c7617c40328d4f00ce362406a80e119ea35e4029809701fa0054b0b95f928ae02e46bb811508f608ec6bf836300d655346c580e3043246dc6c9821b084636046c38559067e0c8c2958bde81c74de464a8a4280cf003c032806901da003c6a78069002a1802032c00f00d2019408e8d8880cb01a4007806500ce03342f880d501c233d46bc80150f32515c1dd80e2823b59e46c640ed805656b46c6406b801e35d407e8d7703721bbc36c82e1061651643e2811d0762360200ac0430be217bc00a406980d6036403480ed2afe179c09a8dc51a6a03646e4852b001e35e406695c301b2000c1ee86ed0db2147459e8a96826b03b4062800f2b8d03b6076806a80d301ac03480ed81b6003c6c480d90792371a034c003026a01ac06c80cf19f212446e283cf1a6a03b40b3842b00d21b8437684950aba37342bd852d09e6100440e87a91b9614842868d14826b0f24076c06b01b2003c6bc800f018a364a035c06b19c2003c66880ed1992034c0be40ed801e3344248828a80d733340358ccb01ee03b40b28135034a332209ac52d00060f3c0078cd100ca01a417a8401034e208466e87b9052a04d466a831f076633620b2c19b199d03b6035800f19a203b4664841519c6038466b80fd19aa10a46658ccd00060f7437686ef0db205940b3825919b2321428e8cd3061e0bb45cc4429801e334406681b6882b33a40768495199103b606a80d319c603b466b428b99c603840bec3c919ad01ae0358ce301c2335c00783c919a101ae00784c919a1003e06b806b001e56a4076c0c519d901ae00780df019a01ac5cf80b900a6025c07e8def1b6a05f41458d6501da061c6fe428b8be2515c6d1954f1a42202411d967e8437025c076417d81be01ac2f8800f28ae368c5cf80fd1b6a06e40298043012e47b407a80b900ca019c06687c50f961eb40be8d41291e047418f8dfd076237720becdef0086040c5c88d20823b019c0668323291d01ae068800f00d60314685406b80d659e424a85631a92063c721406b812e003c062849500d606246b940ed8516032a035c00f019a01ac6b740c5885a1e92035c18701960a2c702400f81ba037c2ff8c151b8e025cad68dca8007000c06280ed001e10a460a400f8006003cab68e470006003cab69265131e01ac31d864b0ad61202035c003001e44fc279806b018a254c08e856302fa1f443d6956d084e4a3c710805102ba01540a5803d009238ac2098185247234240fe91d2823b000c4a9811d018a01ac0a5803d01da003cab6821b0f5a38ac6e58d490bba013472195691c42104c91c82091c8e1edc6f1421b80d6000c007913f09e655b42908d4882fb000c007956d1ad904760628003023a254c0768c1500d6052c0be84152c320314001800f24ca55b40768c1500d6052c4c7844d227e13cc3d4821b023e336417082ed2aea334a20ac0c50006003c932956d023a254c0768c1500d6052c4c7844d227e13cc676821b2c3105f608e8b4102f9086e93a87a9215202ba08ec11d02fb000c007956d1c8d047600187b70bda1854001800f084e17b434d861b00ee000c007956d24ca263c226811d105212e4715411d8c76000c007956d24ca263c3258481018a01ac0a5913f09e6012432187ab023a129c04b91ed01ea046a08ec63b0006003cab69265131e192c24084270092190c2f691e12ad24a3c29184a9012e47b407a8d49018a01ac0a58003001e44fc279811d031e379208ec7ab0f6a0474196813481db000c007956d01da109c31d9265131e192c24087a51c8d03b6001800f2ada4994693817d2f82000c007956d018a03b468481851ad903b6062814b02fa5f04076800312a6003c89f84f32ada109c93280490dda1bbc029809701fa47b407a811502ba4a3c0478c0b1c4207f410d847512a2104c719417d81da000c4a9800f084e012420a97bf02fa192c3218844882b0314035814b0006003c93285f128ae25bc89f84f32ada577408f87ad082a11d42b285dd1b4a378c72182072ad2388402887dd882648e22b2c003001e254cab68e2a88eb000c214c953001e55b460d80c4882b000c007913f09e601ac062814b0be2515c93295dd023e1ebc3fb80ed12a6105403380df173e377404b80fd066a36d418d80cb051637f220ac003001e44fc279806b018a052c2f8945724ca577408f87a92c3101ae001800f24ca) (q (ReplayFast.packedGroup 6 0x227c0318295136627241d88963103a01f403d807f0102261423a832d04620e8c5c689e109b213166358c7087634f3423a4063852a20743b188f511c60ec447385b9098a2564c098062898b1be440e87150cca0114021804700fe02043c08309098a187c195867f29a253d412182451d35239e40e829511ea238c1d8881d17ba5a5c47384c58f024f3426243b18df2011402389ad12b61e04a2e8309139a0ec4195947491c70a5447188f503960b8414a807d00fe0cec03e8045008e02042c18bdd1eba4204175907691eb20741bd88ef91b2040446a48e78f02259a44fc90711ee006444f83e700fa0114023804900fe239c48c832512364f341bd833b122a0cb47b8907305de4382473c8d5113e0f9c40e8043009201fc040832511ce4f343c083851346187c47748e7913e0c941f3881d00fa010c024807f01020cec473895706f61e0430f896711df19fc81c8ea1048e4402473c04700920cb40e59072913f0a5440e8979020226649e6895b103a04044cc89c910425aec48f484589f2448a3fcc929103917fe33f87f8852b239c2ff8953103a25dc0808995279a256414a89bb0cc21be48e488ab10aa5b0214ac5ff11ce25dc40e8101132a4f344ac832d12a61be442282950f0251d44db46c7809a4bca2ffc5ff103a1d8c94880190f0517fe2ff8953103a1b1c491897f020226749e696bb12bd1b1e03e80450092020427188450d8e227c04d851d1876160244fc84511ea1b1c27188ef12a61be4483881d0e2a4ecc4c788ab0daa142c42a889f168e1cc44bd832d12b91b1e4a9881d0e2a17fc47786c7126a23e4492920c926b207404d898f1253263408093cd134d249647c8925276624bc1dd94cb12d124964568c7b25122464a16895491f3281c49489651153072cb9f46c78df222e47018855168e1b1c49189d309c22712363ce0309c621144e2892e8bff01f404089530d8e17fc2c084e10abe198c37c881d0e2a01fc397889d112e22549448789227617dc97389f30e1622a44f685ed286a1cac30f898125220404492899f03964dd44b048a9903a172c92445ff8df2207402280490bfe4b9c62b88a513aa44ec270851d0daa227c4f6920d18f6260244fc07d003a25c22ffc81d008a012421a871513e61c2c28e84d50de213844ea85c70b12214445e8769071a260408085ff133d1b1e44f838d0d8d227e47c88a9086a254c37c881d0e2a011402489350d8e27a444f872f0e62157c4cd851d01361c2c1dd499b903a13844cd489f903a16f438a8953008a012444e8897112a227c94491ff26a21e2ca16858d09aa270428e855f26ad27a69779307168d271645d88b9251221544e246c791f220744a985bd11521c543b488bb117222dc944885523fe1b1c26a89c58df20114024942d0e5e157c28e89c181361c2c4b4499b933604044bd4935903a254c2de8935120223e4454881d12a61be438a8045009217fc36e86f105aa14742af872f113a4a24a16878112d117fe11885850bfd26c6080891891f322a440e89530b7a24d447c9291118923e647c892c926b198c33f84b3295a5fb247cc019141522a640e85bd0b0a254c33186f90e2a01fc04092db23be22a4bd2939724920e340b689b111f24a4430f893491f3207448c810111f2246a4d8c953103a16f49cb816d0cc61c5437c97a523be16144e089b106da212a4e0c38d11f126c640e942b12e523e63a488e704620d9436e85b511f126be3649232931f1c5402280490dee4ecc45588a510aa21243978b470abe147426a84e309c21b1c4e9497188164cba4b7c5bd2fd9254e473881d0ec601f403d8045008e01fc04089b313d2254c4fd84d30966261408089a1279a258c19d832d20ea3dcc177878306f6438a4a9c9e911ce26cc4a9878113fd254e9d988a5227620742e2881d28562612473c81d0ec6010c02488e72d2a1e0a49acb8313b924262dc91eb00c523e603e80450092020447c4905b036147247cc519299e147a298c2cb065a14c2422c4e3008a01243858844903b207448648f580fa011402480810a32456c2c048e7808601242d686730876120a418c4db10624eaa442c24720d51fde03e80450092020436a87f6908b16a428f48298cc2196c4fd481d874e23bc40e961f11ee239c37b8af690430de402d481d8efa241a3fbc6e30e52160428e47c5a49a18d444247b9833e065c7d447b79de6066c76047b5a0220bbc81847ab8de2147a3d2c6d50dc6147a388c6f10a3917fe00e801b02f20d922f3cfe928863e822b2c5c32a3d00661c3801889931ca4a3b44c593460c944c444b98492245223ac985064a2682216c6610cd2249a214c60b03ed107637b94c0882b25fc196895e877726341968968876327042de89c4852b26c42de89ae80c725b44b085bd12bd017660791d080b70ac4b8e4019844e19d4ae8400b883a018a004c05b001a002c004800700ba0bbc00c94aa8437515404d960c80df0224046806f025104d628285130de501a653c8135150617140348a7f04360a5409a8a8301731c5405c8768852b22dc3c4828ba6de29ea034c135150629e42e281351506026c52286f500d251d210dc781150106e63908a5a82fb1754a72416585da3df209ac13501361df43884135813629143858a7b15024dbc45588552d82296a08ec5d323d502f639180bc81db0cb498240b9873e) (ReplayFast.packedGroup 6 0x321c4e7438990460064498875312d2092c4b6880500fa007400f807f075e0edc1d283b52e3a07cc4aa813912ae0e249398fb69047092c4b689610ea625a437b880512ce196cb0f94c112b920869879370900b1dfc1e84281844a0a023fcc70728111d4e3be83d089730064112822312250f46125890c82cb059487382ef1eed0e264b382a71229092e1c4824b0ff20f4400c807d00f6010c023807f09720cec3a982c710420dec40289fb124e258c153832d217641941248e86900b1fe41e886f9100a208c15396b91229208e03f807d0676010c0238967125a072c196906f048e39f2402c7f907a2485445c8855073a1c54a618967065a4c223a9c4b902020f441ce824b0cea0e1cb8e95d1054a08ac41194c3134112e612588ef06f612e433a8804897323bc12583d10d0e0e2438a807f0ff2020430f837b0ea601ec00c82c7111a261402180470df2196483694f51d1e432c17484b8911b1fe44c447538ff2262412582a50ea60f44153891890471fe4480438984961fe41e88687008a011c1c2838909ee0c241958715104226244c289190df2196415394f490431fe41e8839d0202268c48d97d91341207633b847e8ff31e04125c24b120d1d9e166948287130114023838917e65c723a9c3872e3905961748164898b0dac1cb87f8865f0de4135424b84961a6c179c7492431092e12582f312ce1c0c19792e7114a44ec00c8949242a2622179c24b01360bcc4e6832f131e27c2125c24b07a30064465424b898a231412583d112c6455c452913b242a26121e8c07d00f601fc0408c6d04421a1c197873b00fa01ec03f80812536262c456928907a2114c8a588ce87a34a6c452913b242a22b43ea832f0442199c12681cb12a9092e262801909ee0f44125891287a3131419784f70cce1a1c1e88927134208841b6876687a313dc1e886ff253a2362262c23b07a2010c02384c506ce223a262c6f70ea61a1c262832f0cce1c5499f4753898a0cbc00c89310e0619c43338043008e223415f92a1126e09bc166821f0ea513161cc80190086011c262888d126d13161ce882112e50cbe00c8043008e0cbc262881d2f0e24ec4ac891d113e0e5c411489f9366198400c893b0086011cb598823911a2652410c043008e223240ec4c5065e26dc4b3892d0cee27ec3308821165a2072410c01912920e744c4481d8e0600644a486872d664cfc4d18367100b08acae844c5865e13141e8c01909ee0f441b38383076210b448992a70ff308945b043d18086011c44783d11231131619783d113110cbe00c84c5065e25244fd86ff253a13dc4d14767872e1d9a197c01909ee0cbc125c943126e24cc37f824a865f010c0249695065d14c61b68766865f26cc1978994898b0bcc29880190dee13148ab82cb065a0dbc45588a50fca44ec17892150396250a298c2f3131213148ab88a522760064bc38cad127513163348763003201f403d807f010224c44ad89590d0e242463694da85e7235448080190e421cec2628101126e0064380807d0086011c024807f111a244c27b833b1262455c1b7832d11560bcc9e444f7808a011c04d837722d113162629215116e1e249938043009213dcb4a895889ef1c049dd83d0898b485439088b910aa1c041968c668873006400f89dd2f4628121e8c09b008a010c0238101076245a448d888f13450ec61c1837712350cce9198315a3ae472a154d17322761714a8d42959176218c1e8424b8e42208a031c67f0d3d016e8ab9285229500e60268ba08033207414a80190dee016c031803912f204044cc93cd0a62256a01cc0630032016c334881d0dee1c5413b8039062a23041d8897306da5f1c45688ab25121f5442a843904964c7c4bb9787131219fcb2587310c120554154424b8872215411187150e760b340e592bf06662f3412593e087630c54031805b00324f344548954865322b4944942c862b016c00c807d00f601fc040831518da4f3440e810111b10c5640e873b00321c540318101253622b44559289098a0c545e68329279a268c02180492d2a5ff44ca432980321bdc40e871500c617a439d929b1156131418a888b09b222b49448bcd00b60ec4080823b12ae259c20a82310d1a0e8c15c829b03c60ca47e1931f12b10c5619580630032207494d88ad25121cec38a805b0bd20ec437b804300920b2418a83eb16aa259cb4a926712b113160318019103a4a6c45588550e2a1bdc398447581360ef4bd643b1a2ae0dbc19682cb2efd018e02d881d00321bdc38a82950e7601f4024807f00c622ac42a83b1067627244c28963065a0dbc39982f38fca0cb416584f705e613e46eb43b1852a4f341d842a9855232921d8c4751391018e00c805b0cd24fd202dc295103a016c48f8821133204044bc405b80b62084462405b903a018c1b3805b11c5018e00c86f70086011c031891b044e4a4415889a304de20d433b88ad132a5d144d04063903a006437b87150e76040448c929100b626241c1883512aa22b445582cd130a4a245e640198ff2018c44f8295103a1cec38a8019123e247449386fb0762248c26c84c5122a026c1c297ad05922f7440244c58032247c1d8892309b2207448c832d0989238e4d8891a8ff3018c44f8043008e26ec49782270cee2ffa031c0630ff225a44c696bb13fd0ec63398043009210fc2d5848280c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd435f840113de48cc45e878b0ea628241f985e513691d4e37f89f888031b14488800100b2014c25285d7088a5a2420089d71282226c1d088b924f247944c144018d7e016402984a50b72244491988bd0f1610042fac8e10bcb12cc2f244018dea0fcc48586ff11f50fce02c8053094a00042eb84450fda1204bf083870be900068ad88eb0052000403c840107e6456c03a807300a601540db92ad2b3223843a992af100a401c22a8e66880323cc000891100a601643f6840110522144457888b111b242c9d988e09053244400088f30802014c02c87ed094a16e441491ef0b1a10d44de888b86f644e2414c05300ea01cc02a816d100a06dc957480580a601540c18609830a3b42200c05300b212942dc8401086a1fe438a860926561da42f291df096626944d447f982de508c9264401932e05bcbcf942327be10020f2c72b2e9d000621d805900a6129c34887ed08f60f74b448c37122212942dc8523000207944a287f7afda4aacb5241e5a83e22ec94481e52d4a27e20f2d41f117621bc94496a52fea261a000c07900ee186c02c805700a601544a58ad313fa0e848928f31225642dc7f0946f082603540f381e5028e00023f6c6390c7e129a1f3c3e722411fae0c881a31f45179602980551faa3ca40c585e48ea7014c02a90511e4a062c7e946eb8732317a304c39f073225d22fac0730046460a2c7c019046a59a2132c10b2a264c42129c25304ca153e250849b0ca90c3e04d830e89ef15049d344f582b604e409e854f294d10061cc86c90da2509c3b44095848e025210dd2210b0104d60b1813504350cd60a682ed06690f3601d87930f0e1e7c40d9641080211341e683f289731d1c16a943288eb021c042861c885b1c6420ac5672c950fae04f914c87a309f413d90ae87633c2477e82791e3d0cbe273918e85e33174135424b89664bbc2dd884910ae45f2119c2b128220a648e09674830300643759263245502a6165832d0ff10206017818080ff19dc11680b504dd01f604d82d9062101ee11980c90151011e1bf9168808b200492e88511162163c3128750808708c414d4021876a507200fc01900aa465a00dc04108aa105c992401980360064164847507d5006619780430dfe092c00c8045132224cc00f807d1231007e010801e808b0114197807b06da011a03dc01f00422312024c6390c9209ca023c043065e4a6c4558855003e0cac37f969c808b0114197936f0085011600d83d112e61c6c00f832b065e010c37f86610bd21ce404d8045009222b4455928910aa222c26a85f50e6a13d42af851d1331007e00d832f00861bfc1e8824b003201140238309003e26ac49b83b1170e1dfc4d1401f8036011c022830907060d9c1978043097201ec00d8047008a0c241b3807f0032007c0f9832f00861bfc125808105e2253c499877f1292187cb91929b17c6251a178c01b008e0114184838307a20064953832f00861bfc954838f00fb1dfc5c3898880f72fec1a1404387a2268400d824b003201f403d80450086007c023807f010210b420a8a0107060bc40f989850612223c152838f06565b244fd97230d021fb44fb4415918a1054197836d085a26144dc925d11621d42216c01912851056216832e87a313dc00d43bb9d6a3d8413f8f6a85e30bc400d43899cb2062c726432f8ea6241a193cef504f6408a178c3832e3900860218047077a0f14135401d8876207200dc3d1064e008420a801b054a1d4c00c894d054e0cbc497401b882a0e2401082a5003201f400e801b074a0cbcb0f8913027624f41b7915711561f941c486fd003201f4021807f067624cc165832d02660bc41228e5c80370c9c00d801900f6032c20a8021054a0a9c1d2832f0712006403e801f00fe07cc19d8919065a0e6c1dd432f8086011c19744398cb65f0a20ac753120e0c9c1c48021003201f403d807f01020cecab3865b08720cb403f8019003e07cc00d807b01960a940218047054e105448d839b04d60ebc1dd4439803224ccbe18972882b0e3cb594327864e20143a98a0b00322524010838900fa01ec00d801f00fe032c0f9898906760b2c196871b07760e944d1836b284254843fe87eb08710eee786827b213d0c9e402801912920e6c4c440218712201400c83bb00420e3420a8949074a26244d193b106d6508414087fd087249e40998725065a0c9a20ac3bb00420e2400c807d00f601fc04095670cb60e3438196b30d020e944b9832d0e3653d2010c88d0102201439380212c3e10341dd882907121c0c34a87f7082a174c22284a3239212bc45688ab10c6215435293711311105640283890e060064304893f13ce10544bf954113c9182663883890e0620148e488a510921824a6089dc8c130e243818609003218b434088831279223600c93d30b725ea4b0f83890776201444689dd127a25ec34094f313b1223603e801d02760e24381889f09b623041c48805003225244c4832d111923068e588a5109216243168608913f006449f8415111a25fa411c19103463e6a1ddc75307761d4c4028a0b0ea600644a6807d003a208c2ea89df02761de44c6888d873604cc7dc83c51f7d208e3a9801b003201ec065894d0d021a5403e801d10460e341d2898d0272269c3f68a070e4e59741da8ec48fdb1c8c3f648238ea600644a6877b12721fdc503898d13e6) (ReplayFast.packedGroup 6 0x1a0415382210d4221fc8ff89ac8c6f26f421a87811056201439a877d0c6e2f4c5ea8bd9136e12cc12585bf0e361be4331870b104e2f041ee84e10a2e157cb2593910bc118de1bd89bd0f021df4238848f0c82195c56d82d5279a10d439e871b0c6e0b541b1816d279a10d42598a2710ea0b9a31bccb3170a2cc42f486810442273431b49cf8df6319a4e4c77d100a29624dbcbc917a62edc5ea8bd9136e2eba415c37b137a1cd4b66877d100a29649e6878106f6541c3be8c81100a1c6c2df8ad114b22a9456d82e7167e196416a8bdd15ae273495d89c9109a2254a03882b2f46060c9f88ab2939b1be440c88550bee1cc40e4832b06152726bf785e2938b08ac8b549c195922b6c2598a948e670cb438d8732937b1cd44ddc77d157d26e632e84b30d4926de2df91c2900b1df456889b1100a1df44db81c911ee26d44dc8ada936b47cc33a822b06f626d24dcd1f3054a19d41bd822b04e61cd43be83010e8226e436e876129e616c433d8478937347cc1db941c936f1c6c19687dd136526d6a839711076e45b2402c9b5136220143be87810e360cb40e587dd15b526c63be8a6e900b1df4598877d16021cd43be8b290e7a2cd42f4837b136205b4b608805112e13648ff8b172a0e2c3421a8c5893631cd43be8b2906f648b4a4c89b10f022cea4d8cae9065a1cf438385e9100a550426d8b392f462c9243ac65f0e7a088434082a70d4221fc8ff92f910e926b621a873d096616fc35092d910fe1b3443a4735935a1df439a8b4d15a2289cb5d8a6e8e6b0dec4d88781135a1df439a86750ec21b74a0e83b723e607245688adb14de0cb438d87dc8e6b1df4552877d06f626c43c089ad144e26dc9ac86dd0ec2195c39a49b795a22b6c17386652e011cd65688a6f03960cb438d8bdd0e6926c62d4877d154a26c44dac77d15a126c62d5877d152a2b243be878110722b6a42ec85d2cad26b64d8877d136626b455249b38efa1e0456d49ad8efa26b44d88c8110722b424d8c9ad0efa0dec5a687810b52543c32b8a5906f61df49e682d52c920ed418581c9144e2b445208adb0d020a9cb8693ce935b1df454a877d28ba29624d5c3b5061526a6b8988ba934f022c9c7421d842e087418749a58cba12cc65c4315862a5f5a4d1d5770a352686341867f27ed086610c821504d5267e07c923e84ab03bc12a96052c79267638a85bd0ec9266e1b194990dde0b744c143f386d60fca314c62d0c525f524ccc5bd132a1da43b5885127c5265e222915b0b9e59e4b9a49958b7a22f4a0c49939d3e09248464991870a295239ac6f92a121cd24c7c2a72e11263639e96f0931705b4404c3a306c91f2e04c817682070b744a6401390120bbc3e587ad0025006600c810293130064581498780322f924c2c0192dd5260e00c93fc93030064bb64477803211da4bfc01913e91e1600c878488130064204497b803247f24bcc0192db925de00c96d892eb00644f149738032599a4b8c0192ce125b600c966a8a5f00642974969803244d24b3c0192989259600c936892c700649b345938032164a4b0c0192895257e00c92c8856f006415b495d8032492a4adc0192595256600c92b892af006496849558032461a4a9c01924d9253e00c9136929b0064908494b803247ea21ec0190879139600c84e4929300648f649478032280a4a2c01922f100de00c8036811f006404749438e8e1d140bd4941803219c4a6248878d0e221a49fc24704863a0249ec271045a08ac0bb493b8dda4fb40014805a6e2201444a49378cc21be49b78c7b241d24d63a197ba92670a84a4849318dda1b8c37486db187924be00c842b24bd24b60738be092531994b19440180a2100210dc16704351e6e028879a924f0b5465b49258de23012491c03f15c5247e64597ce910f1c7c443491d8b7a4c5a159c6710565233e37f88ce8fcf19943f348c18d16230244fc651113d163e052858e92371d1c92149198cd2264a48ac5c92755244e37b98168ea71be43a9490d8b824d7a009c1430025242607c9554920f1044b15407b888e01ea023c09b008d0026124800889931744264459189ba1642275c4eb300917e61d385f880370e9c00d490181364e3247cc09b26e90c2e04d830a8623026c188430d81360c3247bc2bf06f25b3a47ac66f2a190a0e0c3828291df026c98a48e7872a5c92471c09b2dc92366b39919e91ab1c5c57548cf8e724f02465c70116fd231638f933a918310ecbc748b38cde2dca44fc6412641226e37e972a9117026cb6f48658e5628e2414c70710c9201637e94ee8fbb1be4a6847538e2a5b2a35fc6fd2d7117d602095b88bcb026ca7d41198136534a07bc5bd2695006e11388b2802703dc08c400788aa5a043cf80af000e004c00d440181be1f721fbc36f14b10fce3c49151059a52ec313834280530064bc192468003014c02c84a50002175c22284a70d16240c47984011222000402c8053094a175c22287ed0b7200a403c83f7249222dc3c491cb0bca11ec1f9890a8bcb014c02c8911094a0fdc2dc9249117a1e2c2fa43f792221004000805900a612942eb8445094e1a444ed97d7116e1e241fb91cb14110fde488805900a6129400085d7088a129c34889db2fae22f43c587ed0b7200a403c85e5136a11ec1f9c3f30e160fda200c9110002016402984a50bae111425386910b72)) (q (ReplayFast.packedGroup 6 0x4e23e8d2b12ab610ac28e47c98a9a04fa3d8c3cb074e1e0a2bdc14d292a047a1f4cf5500723eaa1e7c66f2f19059e0b383cf1b2216fc0b383cf1b2217143a28743157d0f3e3a287430e8227b40a583cf0bb617742bd8e290b6616d42798509089a383c4a18d6701f21f2470e83e9031e350c2a28aa70b7a2aca1f4c5c10b762afa1e7c9ed0e8a1d1c3a08e310bbe38fc72285b30b6a13cc284844d1c2e105c40a8e23079e0fa440687b10fa22e6240acb87172100360a587d1198e1eb4006881507d12e463a2874717222e660bd8d709723060c6a549ed8e8a1d044f68e311a52177c71f86b91c8927b63a287410bb617742bd8e290d72348a4f4c9ed13d12e1e21085450daf05742c0457b8bba38b2156c4230945059e2bd81670e8a1ba436b874107920ee41e383c1055a37d472285b5170e057c4a1953d1739193e02093248af72e643d187430c8a18f43a0842f2ca21e0a0b3cb991722193c3228b9f0bb22e840b3857a97431d143a085b31c712e7e3a287410b6639122bdcc1f0af52e766758dcf1bce35c46948e07048e0bac0a687ae97332e1c37486df02b2059c2ab4b919c620ab63a287430dd21b7c3278645071e2e442ab816705592e460ac8b8783da2e16327864509512e0e3a187450bad2dfe31d864b08fd2dce027804b1dc52d865ad8b61040242925b0d0c116b7080c104909c96ab0bac17790708a9315244984b45add22a025a1c15124452d060ae8986967f11b44d3480b841a07ca3d7d743067e1ebc4058370967b159c54b49158ace245259dc2dd12492ce61d08b44966b4dc45e7937125762eca596c72b0ab126c6a3084a291d71a443a3835d12c21b94ba7410387464d6448d9345020510563be8abf14c61c8419e8ab506f61e0455d96ab117622e4437885526e229349e68a2d2fea2ae44758aa7082a2ada475d3cd05aa026c47587852d7e5e8a482cf911fd2062c76d485d90ba06740c381991d8121762f3818503063b223dcc7b70f72060c0c48ed28f6f21743dc87b690bb3b5c7c581a51fe1001e20b800685ff1e0453542fb85f61e040e4817d05fe233c08082fa904f218ca7442ff94d6299caa586f90cb252fa17dc9b105f61d6c33a86e50f0218e405886730cae233c19282ff0efa1bc436e8adb154a27045688ad70a3e1be433e83dd10b90bee46783250e361e0417f82fb03921b743b0877d15b62a942d6950f152a270455f843515a2197437886dd0df24f3c413928907ba227448248cf85aa233c5408b2d0f0229fa596c2d514f2296c38d88cf15020e143be8a83165a5aaa467c2d5119e29e2577c3ef006d233e16a8a7b05aa296c4678a831c065aaa467c2d514f2233c52d82d70dca1de43bf937f14fe28b432d871b0dee472445688ab10de20fcbfa8a7d2f465a7c53a83fd0266170ca9348cf8d2a0b541648aef0dca1dec53b8a5b0baa29d439284db119e29ea599c1e712252cb645d88b910c62154a7492bb14e2541c5394b29a3ae4eea592c42509a52c5e203968882fb05f458b839916370e445374b1782fa30fc58d8b1707221df45364b1b87222d9258cc395072228aa58bc17d071a0e44b0f8a610b171bdc8e588ab10aa2d1a0bec38d05aa1bc43728a5b07360e7c5168a8326fe1dfc3be8a790b7229fc54086f72c3e29d40be818723962294424858b0ba629da0bec6f7239622ac45797670f1629f42f1855f0ace05f453a48dd91ba0db448547f98b7e10d43fc4b0d887a478a2c5c4db0b92162a0c0c6ef030114c61118530960f026cbda4b03820a5122580c1bd03b12bde36e86f10a2d2bae322864f094d029604f80a5053d2ba601e95a495cf0cb453547b9830a1ee2571c08915cd2b8676c8fe503163e3256fc72514dd27de2b097d70b8260024d6c02d13ed00fe01f89ac9473070c0fb4a0b94ba2a541c98a70941304c4957818303163b7a2e3c7631402171a503c2cd059e2e72502c08d09a5280e04581271345171e2e38b26940328042de85c11631280659485bb16491c76390871d0e3e2ff24ffc721142126b64d68b0693fb29e40b78ab493cf0e3c4f38c990b9232aa4fdce571d220bb474249f988761a4425349f780560b7a4fad15327d127ce02b8211011d27c61118de093b324fc4ec45c78b8e2c6a4f7c0e926220e8c0bd49ed93da16f42e08bb893db2f0c2e38bba93d32f4c5e485bb1781279e2e5979c93c33a64442c885048609247464885910a3a124c9cf8521fa42344c989e093cb0e7451649e3957e29dc1c98a6293c30bbc50749df86d229641c98a4293bb287c1b48a5093b7021c04682c693b341fc1228e9493af091474b498994d60e7c1c885b118990e3e2e285c30b7e324201fc989071d00ee020803f007639fa4eac39507422f9a4e9cb5b073e2d0a15ad4b703c20ad414d49c99f2e062c77049bd9f0e0bb487649b78526122c32a49ad87422b821c7cb01071e2ba24c4c39707262b7a1bfc09b05aa0dfcb30487f8d16154243ad07d21be0bb47bc478d873217140b7878c90db0b5c0ed482b89d224d2402c44913111cd6394937e8c6f1bcc28b83dd0005149638c886d10aa505c2fe85250e5d16c64d8877d10562a543c0877d0b622b6a301c6850c0516c631b882b0e6a16c41bd877d0e6a26f44e493cd05aa2b24402822b26d65c5401083b7120245ac0919448900b0b9c51384b30cba) (q (ReplayFast.packedGroup 6 0x192c31f87c70842129499a808d05421d0c1c18127006207dc2fc915e87ab042434a87430d36317c15083d5087619dca518c1f090619542c083ef045a08a404480750c3e00dca92972323c2457c62143d58542042434d893307aa13dc36a86e30ee61c9c3d289a323c22f9cbfd863f088e5bec065450f949e2b1c1b58a7889ef24cc150869527a64dfc1db826b198607ac60f8165095216040658089005e187cb2143d58d3624cc08484f70daa1b8c39387a5134647841ea97fa89ef04241d793d284c328bc2598a3682cb1a54a3097fa82131a5434d810902ca1b6431d864b000655a449d83dd0f8e1eca0b2c77904361a543a194a502ca10ec33b865504ae09441e5816918da2ffc2534165854224cc05d84472c0a129c13482612f6e31b2084c5d30ee21de410d86950e86042421d8677195a120c3e384950a1e317caf6920702f6179a084c7710ef2086c3a181650a26058c2c0808d021233341de84f68213058c63686a30d3624cc15083bf0562227c08480cb0056049cb3e8ba992b204d40be911c937b3e9c82581991fdd25666c98e0904e7061c6b94109999e1fb4084827289ef0f2c1c18959196d05963be855f02ca05a41de83c50d4631b4135946904a7072464c8bde82cb13dc3bc86950ba626f48b68c5f0efa086c3a1869b04a60f2c15282b10bce126c24e824f06123254a3481650d0219f451d49bda3ea05ec115941d26b60b7436e86f10f56280c1fa425398be1a6c499877d0ba61de42dc821b0e86157c1c183bf06f205ec670849d04a62f0c279946907d22ecc5d489bd19c7061c0c68f9899c3174c1bc817b0ef2337e10d85e687a30f441d84ccfaad21f8a666c26b02560422197c099065d332e31d864d04e533263d197b70b0132665e887190e2e2ab25efcac1159e162c555416597be196434f88811032215437c85f702ca293c5a38a4a97bf2944afe8c98933f3d545ef901b133e40ea095c63b0c9a09c2084c163021204ac09a4cc7861a0772661c63f27592b8631c97cc82872b840a14905a09e24147d54cb98e865e02281c4270a0511f6183847c8277057409d4cb782c64bf2659c9390d2e37fa656c677090131160de81de97a3196437c95092c952f0e64a971a977725342534bada0ce42ec1768f6897532ea45d684b317a12ea65dd8c4517512eee2598bc325ca2eea4dec9bd211d099e133963e983718fcba645038a06306c1fa4cab8e16147a652c03709ca0f6a4cfc99f1fe51ed60ae8581011a5a340ee457b8f6a3d1c7a482e91e950c6e7a79021206a411c18d857a97f72fec7a7414d829a254264cc165210d2fee81a82ed202d20d63818834979b07741ef8bfa81ab03545e64be3831a062c78d4ba180a22e825d1c18d03163c8a0a1c1431e6e051c7a444018802061c0c18fb888033fd40c68f8c80772ecc01d8ba302361eb45f18400992b10bc30f9677011231b25b0c69b0c2a104e5b090c116c2104a648c69b2b75035606e80d4979b035407080d91ce900e680d903b205e3d54176803887d31a6c30a91b9205e0fa406c8bcd1ce9321e1ab86f2990b32140c181891fc532167cc818f201d31ee252842117cd31c604f84a898d73bd46358faa98db108496f4c6b8346413a5f1cbe321e1319e4a88f3f031a3e0a62fc6d912750c8e0c681871f250c7618e90e91f920c7c855431d863a3f0418d8fb2863b0c7419190a098b340040c18fcc920b0c74191901c8bcf24142f347ab8dba1eaa5f2c61503f62f925ffc42b17fd31360b4833b011a2ffa5efc69b0c2a2f7c81d4c3f9ffa060c7e44949822a252260dc5ef252914864ed8ae30b01047e290811e982b064c75f4c0f838600da3f5cecd0fd63f225f3c69509521294221840c97cb2e7c7808ebd1daa3be40098f1881bf010406f8be690bb01345f24401880244922f3c5e710ba3b5c0d18f8a979b03845e64c059f1a06247dd4bdb830606340c79002823f2f6c08f4ae182962b821f4c3e920b12ffeb0f858096c308141048b6120f5033606680dd01c2034c06c8e4f1ce2396c73a9491089a12542488e790a5a39ca5f9d0d308224352209cb6117e50fa61f4841320a92ff6b39803697f717c43794b6186262d825f9c20720d92f9e20b927e97cb01440278fb097c7081c8494be1831e06340c58e510ef239525efc20720350f8eae6821307c52f6e5ed8fad05de3ef23dac7b505d60bb48094bdb85d60bb47d749d189b627423d8c7b12b812f665ec8ff503463e325ecc19d032e3ee25eac3b5074e07ac1844bd380921dea5e7c03d2b452f3606f902e828705340a581431f392f2624c9468920b21744828191031a3afa5a7c391169d035606a80d701be3a2206ace6d01b6409a068c0d101aa2f225cccb991dd9035606d80d51c9d2f2673a80cf1dd9034606b80df01a2394a5e0c7b917812e663f5904695c305440a28f388a5b14b440849ed8f722b82352cb9913da3ab2351c42f0b01188635286210d452e5632d86f717292f067578f4503163cd25dcca3923020c4209dc74302761dcca534bb79e7a06347bf4bb39fb2063488a4bafa256177c8974ba39eaa3d0c0c68f869743012c76540399cf6036480d8fab1cf6081412294a100712e7e0c9818b1fc52e760c9818b1e812e660c581911e752e460c68ed4970f062c0c88fd093db063475b481584f209f4759480d934e) (ReplayFast.packedGroup 6 0x3fca27bd02503323f9225fc4e327091206afc8695095246bcba44465887619cc240411b973e046c76a444785aa5dd2220c3a5244a14841e543e394ae29141b68a0e87ab09f477843898c76192c23d426984d20c3217ec43d15de3292134c86d0611099e13f909884bf16542da42578dde1bb44a4425392e20c32128cfab20c6066c7f9424f975a0bbc1759064837f0ebc3bd417f82c652ba09dc04d1741046e0c78f3282130b5c18740cda096417c0d38fa680db28247ca400d801a15e200ecc05031e060c7fb400d8d360424286850b0a02142400e82a10f6600340368099293e169c06685ed0dde5234aec824f004205ea066c10905420074036949f0b4e119433b800d0a1603341da811b0ede04ea08dc0990a1a1d0c8d3826702fe01f462640cd8d2a0424150801d00da527c2d384650cee0034285874308f203341288773037d01b600681090f660a8434d850b0a1a140400e85090abe046c05a86770b5a01b42f6864d291a576412783c504a609b2127d5a70dc219343778743061a2f3445a95dd07920edc15893372b822e9467b8d2b1b2637a4704814b001e073e43595ea80db1a540368109023616b400e8465001a1ecc34d850b0a1a14043e8874308f2099c128824f0dca1dcc188962f039d093e34d877b07720ed43d891ae80db042400e811b08ca02d43d982a10a12140428587430ee21dd437984790452093c0b4806d0b02261c03c8ca4849f00741288779039f00340dfc21b0795046e00681090a16140400e8743037e1b8412d85b50ba6046a0dfc01d02120a8405d809d0a0206fc2d2824e837f007408482a10176027411687430eea195433a8446801b04243d982a10d36142c2868501003a1424279825f04c6095c13484bf285e0f041c183af077a0de40068099293e113423285a7039e05fc8c6810b16c2050c0df86430dc25764648877b2ad201220dfc7430afe1dbc32a400d82121a6c1de83af07060f043d98509003a50bc134825704be143427981bf089a11941c485ed0c861b8400195d919222d843bd800f2ad20bf40a5800d0bea358a1c4c7430d2a19520dfc1090ebe007415085010b6a02ec22585d30b4904ee3a186950199046eacc85b50b4a2be431f8653013a25eca6b80bb010a2f32066d1a7233101260329585000648e42fa82fd0fea37ec6d08ddb1a7e0bb4a44401d8212142c3a1869b003a17b43938049027624e4066857f076e046c33b893c82371c9c27b40cd803a04ec49c804902124cd42c0815d02821e8c15085010a1646343478c2d0e4e17b4284850d09e608ec3a1869b07aa113433b937f076e457c1358441037e4cb4203803701ea1edc3dc89ed1782033408d87ad0f4202cc1c443d58092042400e813b127214043be85b5076e330c2d2413b8d36042400e804902760f8c393877d0ef20f521f1d3350a02142c8c685090cee0ac41f1847f091a4cca1f1d71f093206fcb4f424f8efa16d209dc7790092007499a8cc88093042400e869b0ebe0ebc5e189390a1251a42468499103a1c9c1ea401d8212143400e89a302760f141db8933049e19dc09d81090f660074284804900aa05743da892f17d1012600e95d71346093c33b810902760ac415085010a16143411d852d07c60124b8f931904521d0c34d828f17c90f8eaeb83e28a5b04ec1db81090f660074aeb89a3049e47ac33b844d0a121a6ca468b0704360a84280850b09e60f8c024971f08fe10ac5d98081081a14b25d9c3b70e860a3c2f343e38e860f8c3b78bb2849f007408489a302760edc1e2850d049e24ce18686e527a5093e084877d0b6a1a6c499801d134604ec15882a10a02093c024971f0b4a4c44254424f803a575c084877d0b6a04ec280850b0e860f8c3b78445049d2c1e115941d237a1b941ef8bd28277086c08487b30542268c34d948d003a14042858743025609ac5708b070ee60e941d3813b0de62f3416c8bdf0cee47acbf5915f09052f7e34d801d1346086c583877309ed2c1e5708cc3079605a460f858093470424284801d0a02142c28687430eea1df44d183c5088e2c1c1848259176710ec1274b078cee0f243ba87710ef21d0caeb83e32e3e478c23f8cb9092a57b42f349a382121ecc3be87710ef20074280850b0e8604ac661826b0de60be45e682d907961e8c03c92b5088e19dc4b347b3811a522a223c5d30b690bf60018d1f1a2e05442fa401d85fa0ebc34a877b0dc20bf422391eb06f20a841d783c10cee1d0c00e842b0b02528c0ae817b0f6514b682a90531f5614b483147b38e86457c2f3401d8212111c284801c8f4b18e43248643160e09ba223c1090d3614043af82fd0b6a24cc1bc8695088a307c2d297fb2e1e103217ec1090ebe1424280850b0e861de43b882fd011a10ac1c183bf179a306c40e83d5af5216d217ec1090ebe174c2da843b0a1219dc23f84950ef2086c1bc8581259e05742f34135826a0bf465b41098d2a04241ea844702c61f1c2c08421183e1ecc252444787aa042434d84470daa1b8c39387a51346556c8f08be72ff61ece21d9616888f1a6c3a1869507aa317c084821b27a60e949d394a5088e10ec8f58c1f02f61604044861f090732143db4447854224cca8580ba87ab042434a874307aa058c15087c70b02108460f84a50c7e192c2238cc30562457a223c69502120f540b18581183e)))) (q (q (ReplayFast.packedGroup 6 0x1854395857709c20f043c184990e821d644d640db875e587c1d780db07821a6c3c1849906f605ec34d87830e8226dc29f854704a126de2bb89ad971e179c24a84912bed036e1e0842b0d36160c0ae83af2c3e1e0c1bd817b0bce1254128400781b6001a4cbcec71dd1140638585008f7305b43dc498f932e4562275c65f131d0cd610383348523028414843e981d60fa2221c44309d50f3606783cc88b3197422c47c58b7e1f124d1c67d189526063958980933f3f34800819b223525267838ec303323b6248fc91f031206546af491f9c0e061c6b84823af42208c761818d1dc90d161cc8344920b0e841cc89d2903b063c0c98ed08feb06240c98ede8eb31d640bd47ef98d62e1c5c847d38fa643421a2c9f506891f4ea8290248fa3284c0808a108f8f1c8452147b1923e32023d2c64b0fa51d663a394008d4b175c222961a8b8f171c5008b3086372fec18d4291852246a2350c7ef1221182604281da8c035704b0b95f908760d322a8d1dd23ce018a290cb09054e2d7a289ca63020229da280d50716e2511217dc30905f60c3225fc243048e39aa258c21303c1126e7bd8f7505d23d7a24cc7590f05120e02c9607080e303a240c0f1292111f6a5c86a08883196432f8a1e83c309a40f040d1888203440c4818f1f2911067f78fa70336417a1f5ce651cb6066c73c43e9ab0e524a1e8c5b50b6e0ec627185a48237046cb904351936e457a128cc8504a10b1e0c481851e65007600e8f16851f23e40bd42898052321a0a0c14117590a1e4b8831084cf16549c5424f8c9218e413787a52c21071e16d803683834c442534165838207ca0a0c24f1ece0ba47ab411f8c0233ca064c67704e102be31c84b08147136c473406d89360a3a01dc06d14121824957403987a20ec413390ce801b1a6c00686950af20a843d9821b007610ac2698581087605a401c91eb014605ecb5f91f5074a110449c83bf06a65fcc0fb83eb2dfe032c25640a3807200ec215858102d2057434d82a10f8e15e410d87b309e61a5400680a3076e0e9c3b980af092257e4065802d265a52340ed87f4815f00ec3d99485043600e401d842b0b02057424140a38d3600342bc821b007200ec215858102d2028c15084d302ba01d43e387b30d2a1dec1e586e50dc60b1c186811525aa179c2488287051203240e382fc814700e401d842b0b0205a415087c70f661df434a800d077e0ebc3bd86e5014620741c5830f03b600b40de8cb30195028e01d842b075e028a01cc03b085616040b4869b0542134c21d87c70af2086c3d98695001a174c3bc8771091a1254290817b00720f2c16394512f0a4d6459f84690f5500e6b5f817b0542593421587c70f660efc1bb91d903b24cb434d948d0b0205a40ae84f300722e1c5d18ed4814716040ae8cde807715e410d87b305421a5434d803b02c6537428684bf0b021a8c4c393350146307c821864b02ca0e9c3479060814700ec0b185790a1a1a8c25f851304361d0c3bc87711752256465b403b8d2a1a6c01d80a3015e05ec8fa811f074a10ec49c97f6815f1ecc15086950aa2111498884a3183e4dfc1d387272fe64654057970e823f1ecc150877d0af205ecb5f85b5074a317c49c816503ee02be91282312711028e00685790076120410d87b305421a543a1869b01460334057843b235e128c4c381690882047c1d3877301960fa413489ac823f0a843d9803b0d2a15e406680af0876128c4c381691682307c10d800d0d36028c49c877b079652348ca86e5061a4b5448240cd89c63232057c00d0efa15e410d803b09021a6c05187b3054213cc2da8c5f015e0e9c9d38165266a187c06640d1a01a060c7ef40cd876e0ed4b918bd5296e1fd2057c77d043600ec34d8939291a4e9c34785b50199028e3d982a10efa15e434a83bd077e0ebc49c877b18f6523437286e3014632341c5830f015e10ec25181db006a5fca057c6950ef61b8437186d5127216d40b2851f1966478432984a2807715e410d87b3054213cc3be8695001a1d0c34d85d30ef21dc429095fb2c9a05ecb5f803b06a2113421d83e90dba044416a87b102f2076406884a701223254636814102d231ac3528b87023e1eb43d080ae86a34ab40bd82a10f661a6c12f8c5f06a205a41e582c70cf2040a1a8c7b3054216044c384270f560d749ac889e8077174c2bc852102f60a84006964d0ee21d0c34d835107d2325401d43e987d2142c280850916fe1bca1f4cc5f08f900ee00685d30af21484b5f87b302f60ddc0ec82a12c9a086c1df95fb0ee20ef40a1835306a21de4279877d0d2a1d0c34d825f18be0c1c33c87d10caa05e45e4849901ea00ec1f4493b893a0a2430849058d1e24144cf486d98523162290c69b192a21b40ae852090db4e9c35185218ef2086c282c68f0a4112fe28684bf0a0a144c0b18695020a468c43692ad2d7e47d40bc82d5129a027c8c697f3094d24ce47c8cb6815f02bc5f08e4a90db12fc0bd486bad7e4ab40bc894d18e1028e9148695103a032c3b9802f005a028c0f98c1f2c86128a0b2c6950e8631ec8af80cb0c7e00bc60f97f302c920763bd86e10e8648a49e8864122bd1fd664280388fa3027c66796728f6b3e9c0d18ef08f63511c24d95f90afe18ec001893b07ba11fc12f468f99c640140c18fd08a5b411c7d181991fd514867d5904f0332) (q (ReplayFast.packedGroup 6 0x19bcbaf843f007201f4b3f805c80fb059401f843f00720afc02ec66f08f65c3caff881c807f1e040b286a50bb2017401f895528060ae42dc87451786282436d8287079613d4436403f80ba059401c89550f021a94a0185d90b722f0c26a807d075600fc323407d8e762a045588aa33042506438a85670df622dc71a90090682222202ec165007201f42ec859b0e8a5b1c15c878100ba1e0435294030d1a0ae42ec85b914120a1c32383cb0a7602940be971702ee0c4401881da850f0e343e882198cd2181202ec6a5280605b42ec85b913da0864bff856921ae2e841238a1500ba286203ec16500fa1e0435294030756191c117c399074228b203ec165007219c42ec816d0b721a943c087450d1659ccb8797df02160414117807d04a628240e483b52e7e191c58c8a7a845f08bc6ac86f70e2a13142b492bb2ffe3f6c0c6856c845f2b7451f8a8114ae1c541668bee82cb131c0b284452eaa168c24a8549007508666178a1683af109420f83da82cb00e43a284450d161334a4f816518a2075cb6b859d0d5e27242789673045e00da0ebc781092a486c50489f50fa25c1c617836d14b630cc53a4165899a527c345844500721d140b281d72dae167435d86af13921bc437184f1128259cc487830283af0594266949f09961a2c22280390e8a5c3c0eb82192e2e041446c86b32fbd0866b8786af139259cc487828683af19c415f893d111e59cc08281d704a60ce4b09416582ca1abc0894165807208642dc84af0f0227b40b284c510e250ac8638a2a93db27b456e42198ce20afc266949f127a00c444781dd04320eac43348178cd2205a402c30b29aa1bc440285a292ab1a2c222867112a900fe01f836d13a627561cd89d490e322f43c588b70f1221c48b38b1c82cb2f245c0910682c3083c0b2403989c600e40b0866f22c62f7cbaf96fd0d4a460c04287810f9600c4088810503b6146c1888a0917aa01a25efc4c702c12f565c08b0986da1f420b0c1610b3d14661b6836f1489058658485d90b3600e43a2868b02c20ae43588be082c300e458481610d1617642dc84e30f022f9c3528519014a191c0bb81050a36026c0348399170114663458745071a0ed45ea93410a32026c0828b810c265f7a5ead70f0d160fd45ef808d17aa00c4088810503b60c3c5f24be78f0228225f0d6730caa5404bef4161ae1e1a2c2ec859b0b72138c3c0874503824d0428c92ed013604140b097df07960e345f086a517cb184c5c04be18d4a2e044f6ca81144a27b452b41c187ea002c04381c096131aec2cf803927262c243468be0941328245404be18e8a132cb87939b020a1abcbef4b0989c62f8404d93410a361094092859b0e8a1a2c2668b0911b12f862cd87450d16132cb8788d9233a4e6a46cc3cb0d5e272446c96732a01191e88b91110bbe412a309c6570c0b1bdc64e42558e2a52f439840b78e8a16742ec864704aa181201cc2bf0ce2138c3c08745088a2e94345859f2e1e5b1cbef810b020a146428d83dd17be5de4263881d2dee529405b889f2c5248d4309808f02d60ed4352809b007228fc29495fc97bf53acab186bc91b31a2c46c4bd9820a2f56005965302ee558c04f87ec97a726b424a911097932f742b38c72978711142d14bc1998259b41f7858e9767440c2958fc49717441c81f85db22151a96883903f0bbe44122ecc5d90d4a176c2ee91268bb3416c82f85d920ad134698091b7171623e41078cbb0e59133e26884cf011d2eb62ef8ea2845308a401b46a5a252177c896459f89c61a942cf425584aa330a5d4c1052fbd2e963a2923082271d1422297550d16167408997de974707541814ba19d4a5b9c8044b9f8b724ca21eac9ad07aa412a5c8ca5514462b6c5c7c9ed14fd272635489c896c319c49094b5f8bba446a03fc07f05f92cfeafc80bf108e02742544b09866e023a583ca7f263a29aa577c0b505f92826b748adc94032b244fcca65020229e240ac8151ec609ec75b49f5954a2fac54149ed8b8a0e644f642f7a2964a0417b49edad62454ca0c49c98d5e19524dec19d03463e52040d7c50102042c5fe42d18cd20b424dbc42f08561af2168c22305a121b643689bc935b26b40c6818b1e3d26b67e681911da125467eb818d2225252600184111c49247e38a86fd2d560cb4a9948cb804a008c029805502f2047a430c2cb119521767978185201920763379794898b29245398a9d1462198426247b9805a5fe23dbc8611b251d76773881d1fbe062c79740d5877e035230ec5cf02f514160cf8eea858f0b1c6b9425197b2252206ac69b04a2035225ac40b13f112666458c5486371ee43db89c9031e3052148cc930b6509463af85af0f0507162849788826b10ecbfd40db923e36446a881a11b05035606a85ed0d36185472340d5a2b616bc34d878306f605ec1d783bd070a0e1c3ae874109320f0406d836704a213cc2ba84e10aee1d6428281350a3e5a9c06a86150e562e3c31940d58d36150429e85390bce050cafc854f01aa50a414881c52412217416f861d01ea07f418d89c1096a29e44258ab4896b12cc25a8c67141625447a6431b86360c8e1918c3e8a0b141489847598eb22b242e58ab48a0b1504282425182f61a6cb6987592e5a094489847598b7e171455f4251b032141209ac1350e56185206dc69b01b65cb41d7961f075e) (ReplayFast.packedGroup 6 0x201431c863f0b461b8c05884d080bf1c7425897ed0cfe22ec45c885500be24a44ee8a7a82cb0cc4b0d403fa2c200fa0b0c3b50bcd043e5408a5706d2289205bca7f15b20db4511403f888a16842d189a7092a00fa030c0130a5e2dc436d8bc2807f043c01d4013807e05cc0ba852f0b6202dc0308039078a0ed4b249345233a53c44a5803709de5b5c90b85b900261a940b083f9097e0a2480f9803142905863a294a52dce19cc5c6847b0c9211aa009c17302ea0ed49a280372dae59248ce84ef242e252ca7883c516de16c42498495091a47640b283db05ce5dcc5c681610742004a01fc52f00c200fc2ec83b50c8e075c4fa8295873e0e6452d405f943210b450f403f816e14bc03080390e8a1114b81805f30262e2c30b859d078a1b6c37886e30ec218e401f830313ea02c43e8918521ba091c754405fae0612bc5b7849500be50dc2388b07078a0ed4aa2810317a6208c87d83fb048e39ba02fc49516de16648ce921706560f141da85b9095e2e44220805f2a8a1d8403482950732289c38e8a5911362b4202fc165085226b402f4295a1f60a5438e40b78a5e01845b886750db61b741e283b5016e00842cd83270c8e0d342a4432780c214bc1e2867516e21b6c05b8495095e1b74010806916de166c1da86d5169a05b401c874509260d3424697df0caa1524018821f160e27d40b0932d0cfe22845e98823230a0c9c5154287850e446a081cb19083d018601c852f00c217642cd8103079a0f2c1f3817502e64d1401b85d9098a4bfc34c86e509a224ec58b44c5867a107c32343f98ce65d7a1f3c0390a5e018408183cd07960a9432385d90d4a13142dc970f0c261accbf083f910e22b4455289c107ce2a52438c67f2fda22ec505886308651c765418a2706d22962359c09b00d2277c3e889f4898b075c2ec44b1962a29fa1e6c5d9071a0edc25883a303ae17642dc86a5160e27d43e8867f27d222ec26297e12dce0f32262c09b00d224a44ee44b18bb20edca31838d0b32166c2dc83ab0b620d5c0e082e70d0e1dac45c883f11b20a9c50f901f2d6d07063a2950722721c2c90b93410c6e131431c800b0e5a4c440e080830a5600d48d187370c1d0fee50a8a1f1906289a144c3cd1445075e2cc950722721c2c90b8bd92681040e03085d90b3614bc01c8b710dba040c1e5941d0562152432341038cea0d341d591a70d221342030c2890a5e0f2c01c8445095e0fecb8184b10b6205d40b993452c9200dcb4884ef2dae075c24a848d290e0f6ca83867310e2040c57182e727f60e840a1806089630a94257970f0e3a21c42588309172211044fa85c50cfe26a4bf643fb851214bc1e5968f054a00e422284af16e22d3424782b10daa1b6c36e859d283a124c246860b243601a458c83fa851300e4222852f0d6622cc1d185b1071a111425782890c2e167436d87610cae171417386870ed622e441f893e85130d5c2d8838d088a12bc3a285b90b32124c4ae86570ce61d5414487130ed222e441f8609127f0a5446cca6b154250fc5574609934e485c9a0871d23462c9401a8609061522ce5b886750db6469c1db8493016d1ace01c84450a5e1acc1c684af2e1e1c7458389f50882171414a4871a95e5634a1b89a68e3b541c385956326811ace5b886750db60edc05b8493281a0eaa20fca2d0742107a310c71f0e422982309ca6b14fe0e4c56d461186da2862030cbd300c115b656e83f7144d152603483950732290214ac29527d114be01c87828a57021cb2a44d18c2a04ea262d1390e164d0400587ec879b518c1e68247175a39da1e6cea5048e0f3225fc3d5097e435c63e44bf927e177c25f43cda1ae40a209dcbaf20c1018609d80611f4239bc8229015209240cc775852b040e0f321fdc3fb179210a65e9904887f716e438e805d117622e443188550c422cd453543d587aa3a2c124906887ab091c1218e82867706340c88ece802743348448013048643e20b2c16507aa208a143d1170bb6412a107cb4f13a5004e7e590ad21f23e04009908882cb15a42b38b6880bb26843b5403f934e32f4502833a807300e490f8287116600e44a7803f0bb2487c143868b0d4a1e0402e83fb268a191c0b282e726b2040c11882b906820a6c37286ad07961274107842882cb059420fc39b14dd0fee0b683a3076e0b9c0b28bc9144e2e8412390d8850f00e490f894f0e8a2f0401c894f007e17642c983fb243e1a943c0828700b90fee9ac83a305724f3436e955907950a1e0b682e702ca289c55983f70ace026c5d0905b2682091c86b86b10d6e002c60e41658bb216e40b283a10c8d017655885671562486c6108a6c807f131c01c894f02e61d1401f852f088a272201fc039129e12541a0848d0996164c2cd85b900ba12bc0b981750f020b9c01f828702ca4d1401b83fb07b50596345838d0c2625da01fcadd154615a41d0803f222d01762638039272612541a0848d099a132c34585b9095e01740b28286868308c41d19268850f2a54559856725ba4eca0b2c6af05ce1a1c4a7859b0b72138c0b9874512fe1954433832b09a2058428d91930c221bd438e8765117222dc42a878925ce4fbc543405d8f02133426584e3129e05cc56e8ab10ace00fc43384d114da146c48f809b14ad00fe34586af12ed00e601c803f00ba22ca03ed769274901764aa8165007e))) (q (ReplayFast.packedGroup 6 0x4b2438c4e10ab109f613c827c908f429c861827b1e251fce0aa81491f691f7e40e85b489cb0ebc27243358e8e5df218ecdc70bba3732157c06500060abc94387df082e1fcc18e8d211bba0cd46d148458d3646ac9438d7b1af22722243c4870aa920ee27682dd02291b6e36a86db0aad20167c48845225904be64589c3138e04ba3ecc6750ce65b9a3ddc543252d1e565aa8f5905d23dba13ec27d1df5106e12d87ba826f550caa68556825f106c3ca412d825e04b4a2a81368f7708ac33a8ae1198619523dac4e30a351e9e84b8f0488c3146c230851c8e67057c97e424d83961994126441d968e107444b8625281d1c7637e87328dd71c5437b833285cb0b9445c46b3900655ba141c677050609c2352c68b2bf24acc59f4637865a300215ec2bd1725185e0f9860c8c271bdc397460984de0e2a2ffc7152f21168e152974a8a4b5fd441d84ea862f5d0418b85248b3f4d6c4b288f88b3b048c08a459b8e1616a49a0448f870e591223dc6e1091d11e62dc91ea88c71a5c021409d8182460c0eb847908c619bc04e847a8b33078c2fc4549a83a26d49b583de8a6f058c636452f8e8e24ca242c38128a507be0f784848a5b0e045b8450fa1d6143c7e740bba3d6527c05d809d0761143e18f90b084ff09f413f909a86eb16a41ba41658b520592272c3650715044e7f3819b1f3d02c605881132099134608c8fe9034e3e2a01ec03d26fa2422262c09b187912fe36c86ed1b3a000a258c00307ba2dfa24ec4e5242d124e81b8f5105da4062247c6d90dde1bb431b44298dde443c18843238d762c920ccc3230a59065e0cc8f1f1f9a065c8004199937a3b7c0cc8ed0884b10a41ce81991da50cfe113955682e303e4484833f0f4e1eec0b840dd81ba123c82443d7884a0f5a247c0dd1fda0674777445fa9320d5411b8115006d116e82e8187223110a60ce839c8163044c058439d9e42400c0cb8fce85f340347ef8199133d0a1613c820126050a0e237816708f107060e0818716a1070680181911dc1044e08981c084430ae4b3e41c197b63e5c0ca8f908377190432486bc8233066c0d08fa08227061c0c18fce81bb03747ff81851e3903760c381911db900a65ce8eba8027004c01489e70bae390a014c0130dde1b6437686e70dc218dc01487b100261bbc36c86ed0dce1b8431b82891c6d004e00980dd038204640dd96d30b621e04a8381128377322c1ba8a9a82331e043d8950706ea2b24089caa9158a2a2c2ff8ab481bb004c11081130382004c08c894f245a2b2455488f111da299455a82e70e3e136c343839d0eda22ec45c88b70fb220fc8ff900d20be44b42c481530c6a04cc0c282830a6e0a1406e8201182d046608981c1002605b488582f908b6117c214845b020a05d4b6b91eb29ba00dc08c97171fbe06ec87790b5063e299222fc3272b1a08ac8f596cd160651fa22dd10b1f12117c24742f985f2124c22f442988b608ac58197e30851124ea6e8fdf155204cc532445f9202117c53242f9a2160c9c11584932346020ca4f82f92fc60b9c5628ac715922aa45458a4f14ca0e7432e871f2fa5124e8858f89091f293c53282eb21de117e5548b6f2a5d0c9e1938ac688a308acbf143d59e423f3c0c5904c85f30e8c158935907960be413541138382044c1ea975513cd0f560e0910b0026044c0e0850f201a03444fe94dd2a3225ec186411382f6044c3c1422195921734554411382da0704009822102260f546408c8b18fe30ac8a78b1287ab320464585cd18dd044e338811284434e4c0e0c013044211441ea85d70b621c5464587810b72166c2cc845f091e026ca1b847105aa4f34b248657076a0e343b481c111de31e20e0c6090381123eb6981750b3216c43c085b92a0e44e43859341242e195c00591a30106269c3f680cb07462b141988ac088bf16c464587812c8a123c1a68c0717ee2ec435f8b6c88a3004c50043318df219fcbf6947511760cac43194e107950886009822106620f541fc85d714f22aa45648ac70b3e2a6c5ac8a6487ab253c2eb4221a436004c1988451093a0f5422f8ac715922aa45328327073e04cc9e682211f99117e5548bb3220d116e5638ac915522ad45328327279a117c51b445398ae2ad2228d21b00260cc41ea9707083e0e8c110c5d70b722b1c5648aa914ca287451b87390f061c7c099866904421a1ca12868b12f2351c45d913b2dce2a2c43b8e611582114c22886ff08b50f560b683d48663175c0098331140111ae15880ca88bf0e744434429958e2b245328ac515821bfc8e3441f935a1ed4bbb43fb95c60f2a1fccac72cb628721f3c6b107950f565638ac9143a29e43758ac0879b11a4bf4433184562e943c14327949e0dbc50e428997ba2cf20ebc0ef0512211a02fc567143100fe1ea908113ae4312009c01300be00fc0eb83b7050e0e3c806818720bd075e02f803f0026075ca8c838f29ba2e2c01c900d20be39147c490ef12121eb43d08185012a3cbca528ea6860705f41864289a6ca117a0ebc03f00be0342058cff103323ea202fd21b00bd018626584cd236d017e009803f13ce3f7c82f805f031a0a1a02fc5d913de1d7201fc0130bad00e686d90d90bb640aa009c0130a5e05948b08061129e00e401f85d90b72017c1da8647160e27d450597ed104e22ea02fc5d90b721a944a7805f08e2) (q (ReplayFast.packedGroup 6 0x56140a281df03ba04ac3d9846f0b9e16d20b8c011002e01fcab489490abe190c31d8169191205c44db86d7198a566c0a28b1d2aa60854160414580ca18ec32186bd095e1a6c2dc800300821934377831104da2d6c6c98dd1028a37dc97d8327218e1e5a0b8d5691912252400180410bda1e0c3bc814d163a554c10a823b177234ac6e88d931c1236ec0a5800f0509053632686ef0c760c4413681159ba237dc6d393d7172d01fe00b80110dde17b4217861512fa582410e82172bba01262f68a5714a2294c521877f126e0c0200bc0112ad201fc4a48003008217b41de8115141658b4b018267089a13cc03289d32b0a01248c0959b264a17d400b8ddb029a347a024c9d31292000c020896d0092364a08ac07f075e256203fc011085e25f49de84f30bda582430a86d713a6019410b86ef043a1ecc0fe9569000615ac5b4807f1416099c5ac844d08b901fe37786430dda193431d85f1022a2cc4137890900fe263a048c9550f05004600884bf0dde17c43c784ff0122096c1e387e0812313fc3c78011097e000c1ee864b0c7616dc2d9962d22ba16141e3861904ae02441dc8df71a5638246f481711ae513fe3c78011097e1bbc2f884ff04b61ebc3f0c30d03be57745248bdd1c811ebe27f825b0f1e004425f80030dde2c741888df71c823d6c69544ff8f1e004425f86430c9a1bbc31d85f10f5e0f2c186838d0ef20c043c184ff0d7a57743e6827103bd1ebe3c784bf076a58b44ac478f802212fc2f686150f1e1e0437785ed078e0c34aba96d32bba292452b87af14a11e3e2f686150f0215ac00884bf0c9a1bbc2f685b72c5a12c41b196d324821e3c18695752bfa57745248a570f5f314c529478f8ad612fcb6988db24821f842f685f12c12021c21183b51a5a1e3c387955304760b843d78b3d1a9d1e3e321864d0c7617c413688b52bf200ac5dd401180221d7c25f85b70b6658b43f887cd07821fc42468941089a000c02086430c9a1bbc3f080d9077a0ebc1b2860916aa07f41058c0b05361e3c93a89ef0efe040c66e96211ab927be37097a90f05182632686ef0c7618223f8c4bf2da60f04ad04011897e00442ca83c1097e5b4c2b583bd0fe20ebc5778b3d1a59236eac88d0e84eb52bc2d2407184ea27bc2f686150d3617c40da80710f7e1c3c93a823b11b527be66c820319a920be4f78c191b2d01c600183dd001e01c49ec8b432b11207e58e830c8f87000c0208b4e8987000c719800719d907fe1e28b9280e301c40ff81b50f86207c2618a0080e3000c020807124fe20bc2618d8897431934aa98cbd11692e4e37783112bba2914524832514852e463cc87a493d3022c96245c793d2171c1b48c309717372c6dc827b1a112e1e6f482031b7524be28681630dde17c4aa6830b28ae084c887892f04b612c42db4b838bda29445298a5722e229525c0c207179d2dfe5238a55149e12cc7194b6fa50e2db6121824719a52da60018411082e386a0a2c14b028a3432028c0511c491826187860896b722dc45e87890f161784a7b4b5996a21d7c00180411416580cb16844d09e601225a8c14b16a12d5637086ed0dce17c436c920117992d460a88d16969f003c93f40fd962603f46054b3595825cfc5634015802a35f41048d78802b55d46b58b4f0246005459a4b4fab7a2d3a100c203040236f200ccd6b03062cfc00c809716692d3e0c18b3f9a82177c6a244ff8bda294452984ff14ad2cf60c38d6a966b06145954b318c9a1bbc2724aef8dde0c3c25f8aef2ab92cbe6658a1d07f24ba206cc00f1af2036466848db8006236cae78d64965b578c6684b2b99ea34142ef8d06963b17c4a3e4b17801e36240708d78928325040014275800601043c7927f24ea36246a7827519a107fe6ba81ff1aed2c56665800307ba192c31d847f19b6366c5468a47039628524b6c96d258208146cc414998220522502ca0517ae362a589c0510096340a57ec003082e106471347e18fc2574a577c00307ba316a54dd39f03b5098e131870e839b073437086430c961bb42f685ef0aae58a42514a0b8ebe097a3e6c7cd04b607a2502c15502a635f24b6d2c11b7905d632585f10bde05d44b641499b160524697404d809e01346994a019b6a07fc6d140c184b603024f7c205040236523ecc7d90ec104a60128075025127b60bd949d2379277e24a841e93bb173ca6e46d78c8618ec36b407780f201dc4be49d7863e30224e9c9d31afa051c69749d3828a054469b49c782f627f46b949c3a7d60c3a4e0c0f10c3212344168558821307ac08481f29267137c4999629037525ee5c1897a937b2d6c5f995ea936b1a8c30749ad8c9219443208ba88473243c0848238935314342bc46d78a821b5a4cfd3eb075e21b24c3c6a70d5a58124bfc1dd04d525ee91785d689ef100427b8f9a8daf26dc36b445d8bea361a19ac46d08ba0cd2244c489139125e67918b87209d25563bc83ca9283104420c8e1e927f19bcbaf416b8aee05aa49dc6b5091a32ea499c1bb0c0e137a3e5c1050f950ace33882b3044e6032484c5b515de16ca476c0d5001923662d987a70b6922ce2058b2c8f4f5a5428a977884fb09f43d348a189c257dc4c385568db7138436d93b90aa9226e84590cf048a3a7209bca1f15fa2cc45978937165504b609681368a2f15640058516910f14fc65b412d89c2) (ReplayFast.packedGroup 6 0x17e401f40918032019c6c9864d0c7609b400381e91ba239246fb8e331b4e090c2ee8a1c80e3019c00c80070dc2190c31d807100fe096c00a86bd0f060ed43bd407180ce0064003864d0dde18ec1368d93062257e416380991741019e3218019000e1d7c032864d00ce1dfc1d78b5504160a6c0818e0880cf1d7c31d86430032001c03286bd002a1934377826f077a0c3c30484e502ea1f7a032c6e10c8606fc3c1401581de005200cc0190ad617b430a864d0dde18ec2f8806504e212c43878311162a1e0437785f10e1e0c44003864b0dda17b42db85b5097e169425581752bba0f8a032c56b000e17b403282170c36108cac94065803217b430a80070c9a18ec01ec26d0d4900663af856b000e192c37685ed003212c42da85b70b4a12fc0ba842f12fa582410b860880331d7c97886ef003200f4b2683bd061e2cc201ec019077a0ebc00385ed0c2a1dfc3af856b0c86193411d8379007a12fc217897d04220a6c01fd5c10f4900f64b685ed0c2a1a6c2b580070006010437680670ac6050c4b587b1009a0abc18e8d78803317c41314015800e11bc3e680bb0b6900466fb8d931bd2369c6958d73001e2d44103803c800f001c1e480150022001c37780710032096c88781e9078a0c2c6fb8da70ffe07446764019800e01c400c8015002200fc032910f081e123407e80652b9a0b845028949000601041db82b11b2637a47049337001e2e1c0e74065854a1aec032407180320054008800700060f748d8803f125e28146c98d5b170e5654acf87c280cb1bbc18587ff170500fe1e28006803300540088007003200fc12d910f085207a4028c3c52bba283c6fb8da700930924676403f8032001c00a82a50dde1aec1e2830d04b257745c14019800e0054008800307ba17b400c825b221e10a401f84b11b260f14aee8b51149e29445298a47182656249ec8207098500fe12d910f0c9a1bbcb3f970b06c6541c0ff4019800e00540088019078a096200cc00307ba46c437785ed06220f14aee88d1149e295c5288a531b26314c0078b511a56369c5c08de8802b0efc00340118f22001e008801902be4b84008800704b600543af8019007e18ec32185f10d7a0f1c258804903be1ffc5bf4049800e096c3af8019078e1bbc2f88a9b061500fe0af80eb289e541c3e04019800e004400a80190f02096c0f480d9091a103c3af85b9000601043be8301007e01246e88df71c8237a46768e251ae6309c3cd879f01290126246840f0dc21bb42ca87db0bad00fe00185ed065656046e88df716da287c2608da70be6095200cc011002a005c40995d50f6d005e6c980031ba238cc720959f184e054c47880de802b56c4003c011002a057c9708007002e004400a8019078e0ee4321864d273e55f414d85ed0be207ecadf8de8800f005c00880150ad60064003842f2b95001e2f68615078e193437783630ad6000c31d85f12b8a09c4258870f0b6e0c2c4b684f32a862c543bf83010fa22db401f8dc70fe6001c66b40178782005600886430c7600544d495cb0d7217444db8782802b005c00886430c7617c400a80490122281434d86bd091a250403281e901b201440ef81db236a0b840fe88670efe01c404b811f04bd025e32686ef06c60eaa038cc0b000601041ee827725f64fac6de8af313790146001804112da01446e88b6f1bed019631d86430d7a1a6c001804107ba192c32685ed047604ac13695ad2a9e11bc04b8b13056601c40328d7919ea034c42240718bda07f40fa86ca80cb000c02095831aae061467c4049802a005c008864d0c7617b4195958104da364c02481e91ba237dc5b68a1f144a28849d0936e8093190c32686ef0c761af43c1877906ba37dcacf83f88033553c0384015802e004437785ed0be218542b58afd00ca281400a870f061625b4aa1896b009201349bc87c3167e060c0c58d6b0f322caa00aca050bda185409593bf2a9e072410b8b35002a17b430d842304762c5c57e86150d36000c02080192b6a35e2032c5ed0c2a1dfc180856b15fa1a6c00b80110b721934377863b2b0258241da826d08460d74644806509622cbc2db85b5165a4904279814d249222ec437889903c620bc0a289dd0291053653e8a2106da2b520a2c0030082001c6c48dc713b2560a038c4b104bd019632680112b02005c2f69609084618ec136856b2bf21f8a00bc0110c8618ec00b8065136e572a032c011002e190c31d80710d7a12344a083bd075e281403281e912b2282c08fc7a72c5901961d783bd0c76190c35e869b000601041ee864b0c9a08ec1c1954308260194ac28845250e37040c68d3480e3004400b869b060a15ac57e8145077a1dfc5028301029a047cafc93eb0c9a1bbc1d78365077a28142b58b1715fa25ac3e8804d272a354c03881871c01047e9f5811e829b0c141de896d075e15ac58b8003008208ec1c1954312d6013494384011af1051600183dd0c9618ec505954f08fd005e2f686151b261e0c3bc8e09031a3534aa18377259e09ca008c011002e096c3c085ed0c2a01fc0a640178ebe004600880170dc2190c376863b028a26dc3d1817113821af20b8d39f12f905160a28011002e17b430a814d00fe04ac075882c828b0f0400b407f8dde17c440f81de802f0044ab4807f1292005c2af86430dde18ec2f88171061a024420986bd0dae))))) (q (q (q (ReplayFast.packedGroup 6 0xc4e4430780062e92182c00316c10c0600197de8103000c04042c780060d42147c003051d01b6001806c8583000cbc042b5800652a2159c003196d0abe0018b0c855b000c41542ab800613d2146c0030a9d0a16001891a84eb000c6064273800624d2138c003183909be00184fc84cf000c5da42638006260a12dc003240d096600196ae84af000c369424f800659ca124c0032cc9087600194a2842f000cb63420f80065b52105c0032cd9081e00188f8840b000cb024201800657d20ffc0030afd07f6001854a83eb000c61141e98006529a0eec0030bc9074600194a4839f000c91e41cd800621a20e0c003060d06fe001915e8327000c29c418b8006469a0bac0030ca905c600186f282a7289c8ab8a5882a32254397414f8c421d920a6c65b0cce2a420a4c10114b905161c989e48287149456a413780061d0c3b98c86805f00bc01a8449128d04be4ea820e825b1114b98412b86ee240208fca2d227a283208cc6690cce285208ac51914260dac507400f8ce208ac0074113873e2d2207ec6f7239622ac42a87390cfa0c5c48940fb82f21a6405240f38dba1b9409692b681df0414a2340df8c6a0d2a06cc0030e8e23e497e402980523ac2069c5cb0b9a2a9a062ca5f020229ca060c763052a4f3408140bb8cfa17f204bc763120902560898189031e3e3a048c477075e2612028c0b100a213445ed8f9080ff0654268407780ee01fc0d0819503523b5a03fc07703823fc40ce8ef280ef01dc03f85051fd101fe0c481931db501de0e0904c80e32c6c541406b851a0eaa033c16d084901962b4980280b332d4445405183120462027c0f3064501361678cb08097170c9da404986f2114201fc645049d00f6392883080331d8c4c4400980125e5a00bd34511d5005662282b4801f1d1c4cd40098c5618a2003c6e50905001633485308007001c7238003000a4bc44164003800e003c723800307ba001c004400f800e391c003800525e2003cae18d26801f001c0078ce70006005422a856b1c5500560038e37000613e4373847b1509003e2f686150d36000c0038e3708321b9c23d80050082513cb0b83e904760afc684806b1a4e372c025814f250e08241e38de2800b001c002801718be058c00a80071b1a003c00183dd0bda309430a92f1085e4dcc34d960913e607f410b8de302a200f41e78018807b001c0018411082e3884715956909220aac3ae4019800e36e40278dcb0006010494392fb04764b8ca228b8a802f001400393bd26e6391a002c005002b001c7234005800e000c1ee8005001315ac1c440058ad61b9c003847b2af6126457e85ed000617bc6c68e371c56003c0a9845519ce00240029629084648d429193f32c1236e4100812e80134bc40604005800e000c6458d8d1c6e054c71080050ae6210c40d961c800b322c373800708f631fc0018c7907c2363471b81531c42001422a8ce70df22c2c2b1924725b631d2003c009000e004603a8073036d0026003807500f2004400485830b52232a004c009000d004600385ed121623ec47f80090dee4dbc38b855f2a51002607d807700b20154623400780120f240088009000e39246c983b7032a3822008c7910013004412d80170be22a6c00c86ef0c9a005c008800704b600240af803d07720d743be8301078e00543708e491bee0c2c09685c6802f00443af825b002e07a401f803d000e0124af08d9280933744676887b1bed005e01f803d002e002201fc009000e1b8437689a92b961084aea855c807b56c400840198ebe004200ac009000e192c37685a904e90046004801902be4b8400a80090032004400386430c961bb4377863b0be212c435e85b50b4a4e7cbd9803d03b601941e3830a807b0e0c09540198022036400480070006010437086ed0c9a1bbc373863b0bda17c436c8015003209c401e958103b646d404681fd2b9628149f58557009a0f6472489490a4e1e1c40d89071c4900f6008864d0c76006413880150012001c37086430dde364c6fb803d0ef60e941da83f906165534af0403d8022193431d82711ba237dc5b680070012190c2f687830d7a103caf081368033002400a800700ca0ebc0088d9311b2192c37685a50f3239240c9819519fd00560088009000e192c376856b096216d45c885a480230024ae280090dde1b6437680070dc2553c57c86b9002a190c31d8e3d00221af43c1877b074a271a008c007039a002600483c90012004400c825b0dde17c41e3830d03be56c408a40198022193431d801904e200f403f8dd11bee2db4377807f062201c201ec01925e215ac25880090b6e20b425f40198012001c37086430c76005400c86bd122e1e0a00cc0090022001c32686ef0c7617b430a83c7061a55d401e4011878200260038009002200fc00c804904b6443c21480508093004400c8007001200fc377806704b20c34aee8ccb14a2283c52b8df700925cfa033c3c5001100fe321864b018a0ab49f94011801217c4a2b80190f221bbc188800307ba00fcb3f81e907fe0f14aee88d1002100fe003800904b60afc370864327061e0a00cc3bf0013193431d801900ce00fc13880d900fe364c6e88df716da287c5b680031b4e34ac67693d7040a00240a58ae907ca5282038d3d7141d00fe00c86ef00ce01c4186809100fe096c18980070c8618ec00a86bd0f06) (ReplayFast.packedGroup 6 0x23cc21788ff0d12079437b88d711d25aac281d45b168d10be2dc82111222492445b87890e9230dc446421184221dfc4814211985a23fc33e874900ae014c10888cd074e17e434b829905462324152823111ba2e52108cc2d11fe2ccc46b41f18e46180a0e3c111038e05da063d435085e4824108872b0d225d3c0f8863302ba023c28184a5018e2192281c1f10c660574a1a872b0d225d3c21792090422023c266942e83e350d4270969309da1ba4904872b0d225d3c0418503094625340f884a30c7e06fc2524503a86a1ad4280d72f286913060b8848105ae496211cc9010471115e21d84568903026c4b8817088af19dc0ba4443919e07d2173c65b0dee0b9c8e588ad10de0a3453097f515590ace50d8a630a4a2ae2146c5670849082688d90b504f2436a09ad1e108ce04d20f6c5bf197d073e202939a832716f442788bb135e16220b0cb9917c61faa06fc16f24a2200c4f8408ba7d60acc2ab407b810e022c04684c080f3082434f40338b72456402e80330b5a1e043be824100f21384385807b152a2a0c55f865d096610d4928884f10922094431885708ae17841ee855f256e4fac45989a515ad01eebf688bb10c601eca748a7080f75fb445b915123fe22ec431839929d22a2427c858d01be5e7a03ccabb14fe2b6c3fc8a9080671e043858079273201ec01940a181420a3203dc3c1133d01e6019877d00ba0354247899115b62b145c78a2280671c2c3b095070cda00cc29e857500f601e4240816080f71c2c3b0866d0c8218e43a08501039d01e638580330efa1d040c9853f0a82017438587610cda15d42bb83d92a0e01e40f6807a87b34824a1a852b13e507b638587610cda185428895070e161d04281817d05f60ed4347904e80f715dc270870b0e82147c221838912e201ec1d5886c82c31c2c3b086390c7e129c2bb81ec80671c2c3b0866d0c7e18e45b8950709c24cc49cc800b27d615644598033094e05841bfc0e52b85058630a813b048100ce24a89a7164a558c9708085006600d40ed812702c253520c2d0251e0e06147fa405d8efa0dec1bf82d500ba16b42dc87810b6248b40818241023e1c249f488bb10c653a452e86bf148d0dfe02e85ad0b721384385874102e21c4c395837b06c60d7c11582310f0216c41c689a10eda22ec4318241023e1464384405d8e1601741bd966080bb0dfc38587410dca0b6c1bd950700ba4fac1ec8516839f073c3f6451789c2145a02ec70b0ec219b48b2838d16ba0dfc2dc84e1242e157c2d883a32f460174120811f1176218c28c8a6b123e295228cc4eb29d228521a8c3510fb5141e3c08b06848314643be8ac913f25b4c55a82410eb2149ca838a8b15921c5438588f312c61e049168ac5146e040cbf688bb11724a2442a85070e2a1d6c8a28a1d04565324560452795920d9c425852684831df4b69870b02f605b455a8ac90eb21c542a3837b04821e0456085d7158a5a5c3fb854b89c2582a120d7bd143a2b24385873d2a0e1f643b0910b15161e047538ac10cae10d456282410fee19fc22a83268a8f16b454584350a6214ca29ccfc703064102298c39f14c914be9c0944d0e5207a224cc4990a8e4e9a293c37b14f11466b69939d0a321e0456245198b725b4c2d484e30e161df456487152fda22ec45c928910aa141eb238ac0866b1a1419a45058c6254fa27fc15909fb4fac09c82d9061901e6039807909a60002101c203063e1b1a27cca8902de29c227aca4f0b8a296219fc26b15c20cfa272c10b27010a3e14797b289a31f4451340ef8b2a03ba262c7212f49130e23081cc898304e445044bf8266108a258c72513a1028e2e480a2895716fc167822521ea1b0c2df816f197e4984452880123922144312924c893307a48e7448d8856160a244d22d26b20ac41d180a516d5120e73c8e69030e3a7a23dc1e9027d118e0f182a508c511be16a88ee88bb17141cc836b05520fcc45288b722a9114638a929f283110860808a4288232c3c55043278bd221ca141c32d14dd0986428878b108255bc2f18183246d047e01e8a4108a228b201eca2d14560b3c51b82e729be2c6401e877f0efa28f451f842109c2587c1d78779076e1ddc13091eb146a05ec0b785bf201a047c8e58283114a087c8b988a284c328bc13089a310ca28ea01ec03d001a54b201eca371466159c5158133082228ec393803d2f521df451f8a371466170c3a18a2d075e1de48848fdd06d60c9c514403d946e170c51682cf0e7e0b9ca6f8a3502f605bc6b4803c882317ec3be877f082111460808a2a83ab0b5c0ea44298de2141c186422d83962f42114c62115be2aca08ac22d0451043e08a810e884b1bdca95412faea62a0a096c68b095102c6bf9812c80ff025c0974051816201fc028418b8ce2062a089c3a1022507560ea830a88471c6c6204149829229c20adc15b258a0d7a210ca31145a0c945154411947e28f45198a3b01fa28aa207ca61152e0c9453a403f807e2b82017d70f005d100689d83ffafba496c53043358bd608948ea400380060cd21fcc00309110fa6001898687cb000c4bd43e3800626b21f0c0030f750f660018886879b000c399428380060a0a1c4c00325f90d46001852e813b000c04e434b8006167a193c00309890c8e00183cc863b000c654407d800601f218bc0031745075e00181d6861f)) (q (ReplayFast.packedGroup 6 0x541c33a8945004211f4b6684851389022e3c080170c2a0deca8385b12d9a077cb7383b7221a2214190405386f6541c9a282bb06ba011c11b8c45017e264a019c7410e1615d42af80170b621c54270837b2a0e1e040b882db05ba022c49285b900660f541ab82bb01f647d4a23824107ea32ac384867f2466014c45d84af096621bc43196890a4103ee270835081171d0438584e1040e14f404580fb06f6541c00584e119561c2c304874102e20d5c16e82db07aa07943ad817483cb14f43a0870b0932127c0f240fb86f61d0438584e102e20b742bb857503de48b415b80fa83df005c29e87810efa18543ac825c802f1e0411c81ef002d0976081911e814b48b412e8360802f029411c80170e821c2c270872b02e20b741bd95070f020edc15d828f256e102c1a8428f8e56002c147855915c604e2052c2390f0215d42bb83d8802f0dec11c80a50e821c2c270872b02e20b6c00b922d2f45005e16e835706b6005a0f7c08d01120f62052c7410e161384395817105ba0b6c25c837b2a0e1e0431c86410eb6280c052808907121eac005932d074607ba052c72b0c3e4f9c30581f308120e8c052922c851f002caf7933c84730dec38587810efa08e489c8639051e5984a4c9165245a1b941dc80130f6650bc30b428f82da1df44f385b10c420deca83878104821054147923328610a3e45b91ff02ed08e61bd96cd051e18041bd828f0a8e08e4b66875b0e161d04296817106aa0b74293428f84721d6c1bd870b0e8247d41fd828f071a0edc296835702e207fc197893d08510fee9ac8693049e0002147c5b10c4247d40b6877d0bae0deca8382bb2a225b340ef89e70eb61c2c3c087410a920d7437286f10002093c33d8765116e47fc147899302264a6459c428f81b2467414783fa8c030dec1af91f906c21b9416e82370c0200da2a4c37b2d9a0aec0ef95070f0216c43be816d0bae5274082899302262ce400c929922665fb2296c6e506f65b343ad9507071a0edc1da8429045625144e2848506c510a63be85d713ce0decb6695070f0216c40ef977513c20c8650f8241142a320c51142398e160dec3a08321047210a2190c2d50e160dec3be96490a5a0ee41da801306161eccb6681da847309041bd95070f0216c411c8414808f0b541bd830d2796011a11cd3cd05aa5b3439b87130b7a0c840bb816d2e2a4f941b183b50c9208dc18582390e1e048c3078407006d0c862de884d10a220fc45e89950eca48cc3438b8916962dd437c856709b60024190923688530b540b8834b076a10a2290c11f151e5fd42758af4890b0d5ca4d8b03010a331a15dc67506f6541c2a48485010a0aeca4d444faa9622ec944871506f617a432c86f929865adca6c96a50bee0a940e491f317ba2a64a8385210966113c5bc9143164d1866aa588bb25122e6c60186fd0cb250b4a618afb2ec217da304c3550a2d0b068ac915b0eae1d6c16046038dee5d8a0a8d35102a1158e53e85018e56175420580c70a0249aa05ac0b50ac50a2614496d28c031a4492c434d87aa0d32193c681044a0c9a02ac4af0b7201522fec75315390b1e07482c68beb5e7c368839927b517ce1cf88de8be34eec51145ef95261df454a40c78816031a2f6c6490c8203a40df423387464f34158823303a20cfa14ec6752826180414e4381870208c41d182b122d61804119441d843a047a0e6c3310399071e37b841c800300040e344c180021302240c001090104560008114805f0004017400f8002003a048c001012117ae0008bba869700041a5445f8002117a24ec0010939018600080608027000400944cf8002133a040c0010101094e00082528bcb000465242fd80020bf2157c001055d163e000858e830300040c045cd80022612131c00104c511de00084768b8f00043c2459f800225da2c9c00112e515fe00089708ae700044b4456b8002249a2b1c00112cd153e00089648a8f00044b1452b8002164a293c00112c1147e000895e856f000415b45198002257228bc00112b511f60008956887b00044a9442f8002253a1eac00112990d3e000894a8663000421e42ad8002251a01bc001006d023e000808e836306c488c85df222506c62ed81b0842344445af904a8407026c3a18729055a07d42d94177aade163421a8a86828f19f405d951d0d3904a64e6888080eb0ebc186407383463e5a02bc72d040d015633f847c80a745bc3b240258e3e5e4a011c147040500469b097ec800301d403981b70252242c3be891111e6171400880250046014c02a8001063605dc956834f0f02604c1ba821112050006094890b0efa2444008838d00ae4ab42ca87810002240c25794d911f5015e00883310746047c46b812912160dec479838d0efa24442dc9419117621bc02b878112065fd41ea88ff2412175a1eac12912161df4488816522c20846472806511c10046094890b00220842198c129121608463be86a0804f1964198401180a6015400885e7004e240c09487811215009e03a8073036e04a448592ad004e232432f85b106f623cc2e2833111f5009e1bd802304564dac33a8b8d004d07961dc831a825308449b68211122223cc0f2874900ea01cc012802300a601540db85c5063605dc95683410e2a047c1d0942507aa22dc1d783b506ae1e2446b8ec5111a0cb48f588d302520c320f2c2111222) (q (ReplayFast.packedGroup 6 0x5de21381c10b05054e0b48580800b29a45378a110d06001207ec15315b903ee34d89a681c34e7c91081592c724e02066c39d017f02fc0cf819b1d9102fe76d81a51f21022e07f8a79019a047c112808b01c22b1405f8a65009a497445894cc819b02ec8d280cc817f02fc066c0e1158a03fc53c808b0cb6033407d8a1c819b2aa40668ab50b92136c05d874301fe29e40458a650dee180c38c82cf11ce107454540cd819a2aa405d80ff14f20384562808b0ba6299437b80fd23962b0c452872722e64dfc0a8c879023d033605d86950e8603fc120816d13fa174c0668c8d2eaa00bc27885b7022a115a05dc0bb159102fe05f80ff94ca1c6c04580e1158a196c07f8a1d06f2053c16a93cd26f64dac08f8ac9071a2b0434088ef23b5053e0458a65149e4e8cbbd8ac081ff299404580ff023e4f34527882122ad03fe532808b0dee038456296d30a4a2b0c07f839b02524d2456441298e4e044e1d2834a81ff022c0708ac5149e1f5c56040fb8dee325c53240e1b00e02ee29887630176293c0709419241a216c3ac40e1917221549b88a6481775b4c0708a7901164f3408f8a65242a22dc3c480fb09722aa422996d301161bdc3b180bb0b4e5dc207dca651586079c58840e1867a27e205fc16d22b227f205dca650e4227e437b8377279a12e4217811f155205b490a81ab117206bc42a9343002502ae42a88190136591c37889cc81170904563403d966e2acc01e877f155d00f6554808b15622cdc5598a75015600f41d386f70cb61d0c05d8aa70ba624e45308aad192e244c2cc8a18817705bc2df91cb114a21248b981770f8a087430840ab81162ac437b8a7501562a9c0f691cc8157022c5588a750872292c04d8b3715661a5413b86f70cb61a6c3a185d3088a02ac556872712720edc1d78a61081e325c27183b11432130442c809904d502ae2228b371566174c53a8a61081e49dc0b683b081171df405540638116018c543408b817e022c45c885514c22cdc05d80e1002e2d3450c40bb817e02ec543808b11722154530837b2a0e038600b828928ba1c7452540bb817e022c45d88630cfe1d8c21982a70176047a05fc67f156202fc50c83ff117622dc431878922ae292c0708a75279a13ac08f40e18732001205fcab100c62a1c33b80bf14ea096c0198a6107fe1a4408f88bb15fe2ab205fc5c507324fa445b878926de2aaa05dca6101560e049e68a1914965aec55540ab966e2aca045c5c50cfe053a031c4010966197433f887d0d3901761f7811480a70de424440478b9231a2020c5b1150500ce21d8284802f00cc02386590b62005c0208a992da616f40298715246622ec94488630df217dcbb0806280a716c400b804115325b4c019804700a619cc22685bd0cb217a433f873b0e2a267437c96970fee22ec45b94750ace15c42b783dd251221bc43191ff00f217dc34e8063095e12dc40880bb00ba10c421b847f0c9e57e44df84b51395017643b8589047a1374490864e80a75b4c5428435104e064a023c017153a010664580330b620dec0208bdd008e014c9ac82c900ba2e6c5e2839f301101765ee805d0b8a5a5a02ec91f1805014e01985b10226014c30c891f1789011e2e5801080834f342d8803326c21c548ee896f022500ce00b85b12da61e045508abb00471c5400cc5690df616f426c8150802f00642d8867f00461df44f397ed1176218c020801708821a7200bc0230efa279c2d897ed1176218c412801706f6541c15d838d076e53644e2803301561164630404186f65b342d880230efa175c4f38781002e1854a83870b0e921d040208675070208ac15d872d03f60e341da847b217253248798fe30066275a020d10d2fda22e442a88bb10c61c5433f833d0882018c0708041143e090c12390951d56111c0ef404190c621bc94486f926464c24b2589290bee010420b807902aa0ba41b98923100e5d1c4958792804f04a4a7440238b62006433f80170e2a008c0138765117622e44378855006632bc60497f526e22df49e68bca806716c438a867f0eca22e442a88bb10c60deca8394e917da3194631937116c64f345d340278b96011a011c019006613841bd95070f0216c401185b90b96014c9ac922d0d321b9416e886b101a155a011c0190cb21be42d8867f0066005c38a85230f02185438584f306f65a5c3b287f728ea055445d88b707ba010420c886323fe4adc34e806300f24fac07096cd004e07ec029802308de022a011c52300ba403c7f190b901fe008a045c41902da0414bd98591253205e425d864f013e177c5b940538b62044c227402787464f3491697b3004d006600b85b10f022b4c53580530d06022c37c801918c609545bd8ae7279a2f1a00cc0170b621c543c0808b00a62b4c30a837b2a0e00641d193cd268a0aec0ef86f90d0629ac12a8ae7073e2eac57890ff211e198c21a823f228100663c085b10d0629ac00c876d117621bc951811e81171e0456640538b96171465340338b6200cc2e58414808f171465140338b621e0400b837b00661b949ac89a10e2a541c3b28047116e0e340898b3923fe0d7c21a816d0b19011e3a0870b093200cc29f837b0dca150c2bb857509c21e04a8380470a1a44e431c863f1361011e385837b00a6011cb3083630a12194c1ed845e808f014c1bd80bf01165b3402340bf86f6) (ReplayFast.packedGroup 6 0x4a607e811d028604a20f8c3b92689050e07e91eb0b9e03f40a18025023a08b40f883af286e0f04385923b23d6096c3da95fb054259344ef846484b748ec8f58745210a0f8c3e5859b04b611920f8c11d03e108b61bd81f186ce022c8f581f115a22b7494d88ab10aa10b42e78ab283e319fc1b3865f011647ac2dc81f10b9e018c101d7d71172215421641f1a9b62b3a0a1c0fd023a47ac0128adb22b62abc38f814306ce07c453f837b159a2b643348adb0b721bfcb628a6a83e32b6c91d816d23d616e41a3414381fa0474094d5070f0503f607e8abd03e226ea07ec1f1157e1d0c50d86f701fa2a9c2708729025222b4452928922e6050c1018065285a2ada101c4e1040e07d453b82c902fa538a0a1c36d06de29dc10380648253455c97b806506da110a07ec14301fa080c08f40fd943603f455d81f1157e08b41b6836f14ee019409482b2845b0a9c5ca4203943603f455d8203279a01941b7883506522ada101c6f70406286a0a1c0fd15761bdc0f88abf143619f455c808b0286225c3c4915725ee01941b6812914ed080e1018a6283e303f41798abd002e144a07ec77f157e009446083fd265216e407e840b157249248f8889081fb1d8c01285d7265100962d3802501fa2afc3bf81f08407326c53b41f18b4e03f450d85ad157a022c37b93bb115621540128abf1576050c55391a50a020acc08f4143885a2ada07ec203004a07c407e8143144e022c37b93bb115a22ac437883f279a047c5378915156612e49518ad6840707c419e80fd119e050c04585ad0efe080c9e68129074a0d2c3a5871302da08b442888af0dee0b9c2f8422daade0b9c55740fd804a08b40a18065144e0fdc2d680fd11561f94054cad1015229ba116c14300ca07c404583a5045a455c4569289285a0ba4b0f8aaa85d322bc2dd871904cf159c130422d874a1c0c13391cb115e587c50c805f0e3216fc13041438b5a28940128add03e21dfc56c822d00ca4f34094811f028629b2116c08b0b5a07c40128add144a0ba43bf8ad91562159c38c822d159d0ba62d6802515ba1dfc27080250b5a2b74394820700ca289456c8a6d26e2227443184eb2be6047a0f8c08b05d200f42dd84db0b5a07c45408a25044643d453642e989c216b40f88a81004a2b7404585a70baa05ec06385bf02de1dfc30a900e84cf1dfc51141f1804a0aec17486f7277622b4455886f107e009454180690116296c48a803d0baa13848d280c704ce047c53e83fd03e10ba601282bb01160b06111836d0b7e05bc8bf87c50692214436288af12310aee0458a2714261bdc50884b10722286425582ba856f45fc019c8a510921f12012c025056e022c2d3803314220b0408f8a630b7a1bac52d87470462082c53542c18116298c34386f716522672019c08b004a169c16087d1143616f437b86eb144619bc0198145102e1312160c0250cd2169c1cf87630eb21812012c2b70116169c2d68a81157a16f4160802504621c541748ad90cde1a3413a81810862262c2994025856e0b0408f85ad1502169c55e808b004a2ac453685ad0b4e2af404589991172215445d886f25464dc456a84b900c900964ca88410f1616f426d80250ace23142f142e98b5a0adc5408a250b4e2af4045896f11764a242d693cd00ca50b456742c18b5a0e7c53642b78b5a0adc1608a6c85b7266445b9151132a21442fa42c18b5a0adc1c9808b0b4e2af42de9245116e45444ca885127b90ade19e87630b5a0adc0d5918a856f022c2d3878d14c508769248a6880cb019415b8a45043a005c52b421d8dee087452a8065149a04dc52c91cb114a44ec16085cb24650b0609b87c714b10ade09b842114b10a3e3c6808a843b022c0328a4d026e29642de821d026e0b0452c421d843a22dc3c4936f14a1019603286f701160a3c8ad8a4b0a0604dc52c808b051e456c52585c105810a3e09b8a59011601941478a4b0b821c542b382b7058350ac52142b78dee53fa147c0650dee04dc52c87151876294c14784f529fe4922147cc3b14a6022c032813714b215a452485a7148e4ecc452913b056d019652b82c10b56291c04585a91492019461d8a5318262942032c08b058216a452485ab148e04dc52c8a4b0b82019414742c1851e04dc52c808b22b6292c2e085672d2e294215bc4f5249108763c08a56826f022c09b8a4b0ace1c643be8a570efe295432d8424826f1ca42ea961f071a04dc526877d14ae4dfc1d2808b023e290c2558a44826f587c1c685d522b205b409b8a472626295c1d291eb14921c043a18a45287a283c10e811f056e49744588622826f04dc16d86950e521d0c16042db826e45640b68a57276622948b982b70577469408f42b7948a21e452141379876294c27491592c3e175434a859f2be604dc0b98755023e290c37a941b14ae0ff4973951703e10a3e3c08a54837f1a2c0df4289a162434413d8f2084d713bc1ed40df8722037a12ec3873029096e21d832280fb1ac403e425592860c02036c4a100d9090637c8c34847f1d0c297423d8e8e106a11ccb8d002d07be32885ec818f031ca7240e78ca624ca036c0e700d907b652d8a4306d629b20efc4e503bd02769b2809c83cb1b7438841df86be0b749c041c18f2a21d20d5ca091612500a0d2c139027a13b40868272833715fc24081f5062e147a0c9c497058d)))) (q (q (ReplayFast.packedGroup 6 0xcb450a8a9103961f72008c01104620e8c11c402380f2285a008c05700ca0104045876300c60e1c3e88781160e004406280e712de22ec944942d01bd004602087630f022c1c0458023301e16ac00885b90b82312401e406380821d8c28380412a0e031402b80650046603cc0997e10b7201a4c0580aa8047008c04540578082022c38a8385279a015ca2e9507018a006600c980e80af0104013814880131b343678008804f01043b1816900c60e14013801705aa16a42718b4d06ea543c8ad964900ae18e41da83b905f60c2c0098125236a14dc4da4027870a022c020817901be197438a802680c7022c0b4806500c6063c020837b0f02005c1ba85cf155e159c48f8a6a831f018c0bcc0410ec6141a031c041011605a438a87630cfe12cc0318c83114e53a41ee888110fa215489d964b133a157c2cd801713c5018e020808b02d2037c032804106f6005c1ba85cf00c6159c48f8a6682d301040bc83850f021c54b69818f0cba05a454e8027990605f4013418f959a1c14550417980825b4c03281792d422f7448f82fe82f301940b48a9d29d2220442a96c114bd05a6259867f0cba1c544fb82d3107223545558ab718762b2a0b2c0c50081037e53d80ab8202299a020c77d02d216c43be8a830e7e02ac03289b30082197456880df144e0e1c33a8b4d157e022c21a84b3064e047c11388bf05621a64189829c81bf2b441668369050620a2055c77d0f022b6c1c280ab008219743be844d0b62037c33a8a8301160bec4fa8ad12a1e0ed439f84b3157e097421a8327023d037e1c280ab0efa01042d88a8301160bec5378ad1144e0cac38d82cf04464c243ee889d112e07244319151062226e40be8243068502ae3be808b0b622a0c020865d070a2b4441c8aa50246037c55f8b4d0b520dd40b285cf144e05b4114822301561ff40268a6e81bf12cc541873f0cba113421a8327023e29bc06f8a270cea5af41a64117831e3962020c77d15a2045c3be8040822f1df43c087490bde2b6c33985b102d216b4a83848f08e20d9c07380bb02f2138406a9217140e045c03287e7144d05e60bc8567156505e62c289e72ea605ec2eb900b201e5cbc35141698b6227d20a1cf111d760bb477b40e98b7a144a053c261115d023e2e085673005022635386ad02e901be335914280c31d1c24580e904b206fa01dc77f00760b549e686a90d6a01841dc83c726d646f49f28901061608dcb518143069607ac39684070c1d018635786b50d521dfc01d874700c2240443382c729ba01bc2eb811a80df0184433877f014e00ec00986af0d5201bc04885970a3101be9e682d500c20c2c0f5877f007614ac49d805680c30b5401083b5066e4d140ed8061062100ee16a803b06c602240538747258a05a201dc6bb037a0ee411582d5011208d40de806f011e021401d81d2811f08ac16a823502f201be04681db135500ee32487470456075c118878106b207bc3298089011e0cdc48093eb024601bc8ac85b32bce00ea0e9c23103de06f43c08359011204e48ac84c7007716d401d41bd811206f426793e5258a08c40f792e10f021ad420f825f023506f60448085036e14ea0c5c27f1dfe09e47854089867202220abc74704c6048611b80368113029c16a874712020c2c0ab8121011206f40b4c30f07f2121a044c6a901120f540c581da814f10ac16a80a7061a05a4188821502f1029e2158163014e05e6266808e814f0b540b1809b0e8e029c3298237046a05e424681230a2217920bcc42b07c21602053c2d506c604143a3833706160c3c0e980a7069e05e2173c16300250b262fe8aa080e30a5403842bb89c209ca159d3eb27310a8645588b926a5069e4198837227622ac9a940bf817e069c0d481a11d7d096e9a2897e847b38ec83c82ef21c908b67b68f6504f63ae2075c22b045a080c07580890f9d03ae10180eb045658541dc936b07be4dda116c3b906c108167ef90b5063e43ba101c22b2a8e080c11e878284072b841d2820280533ac45ce8ead031e00a2101d1f726ed06c68ce9301020f041c1af417786c21d2c5804171a68a1ee20aac5770aea10f20a1c1bd121e00dc12981050e9504a60d8904917f2413207ec149152902769e2837080fb15cc103407980f2039c04e807d1449027603c877d144d01f650f936f115621540458a27057610b45828a1880f3039c2e58a1f00f2289437f807d144627fc1994079804a287c03c8707013901e6012807d144603f42208a1f0e1619fc46188c7089a5fb43fb969728ea22ec1ee81550832218c998869d0d3e01e402f84bc81fb287c2af9696813b50dc032407d943e00945cf87d1004a0f3c1f883ef07ba2304bbc868b08761c54337874704ea05d4102809d023e08d42a7807d010a1a1c01b8765103a0b7445d861b0c0e4a240b893230e16198451240e781fa47ac2e781290286289c0738a230116287c1018a188287047407e40e78252039c3bf8a2681cf03f466083ef0cde48ec8f58745004a1d8c34584c72ef2456c127964d01ce00040a1412981fa04a466083ef0cde48ec8f58745004a131c49f96fd2c9a00040a1817681cf593cb3f95f909c61d1407383e48287050c1504177a4760094263893f2c9e59fcafc866f2dfa33041f7811d09c61d148ad820b01cf004c2c780e70f721f2c240849d0715050e2bb853f02ed) (q (ReplayFast.packedGroup 6 0x5d1cba581e3054a010a029c7150cfe090c2e58765117621bc431974703c6014c08f820998c608ea029c3a30d32014c02184410b450806080823a83f30fcc45b836b28ca495c8aa41858ba6018a0afc29d0b4104d627191468263026c24c40b18ba62fc48a3408d8006203a031c0030ab5015e0019404806b0b6416b857f07a60bf2016c18500ae3f940c28057033a3b92001c08b000600d40468a11005a1c4c03183770476290c8ab88ab10aa184a046c56702bd018e0af85c30dca5dac39487710ee644641af93c31fba06340d1905d05ea3cb201ac6e5030500b6394800d16ca000e0af872900061dc4016921b0b8654ba016c3a50ee2000c372815f0e4e50e41af870d03f60efc08f85c30411000e3b886e5074a096400194390b9a0f0407a802d00c601da016c6e506ca50e48d786530c821c9c39495c1026a11fa001c259074a1dfc372818302be1c9c394874306a60f041de802d0d2e0efc14f829b000602343d981f7006a02c4b4c408da43608fa001c353000604c4100402d8e52486c1d2815f0e4e1dbc01685c3049e143a016c1f903f602340428035005a5a64065840d0b2e12b212cc3a50dca057c39493592786170c0998fcf049f0e6c08f423f825202cc2b241898e521b542e181331fba1dcc11f921b08b6402a0c1c3a52839057e0af87270e521b941d2941d0efe060c5088b1f16421bdc32d8b3315ca5dac9e6836715da20843a641838e4e1ca4556872914c2057c3bf81830e5206220c5d0af0e1242c20c4c11f0a4a2aba0c1c6f70e521b94bb593cd06ce4bdc530806511560cb4bcd415f8e521b941d2941d02be0b2c0c186fd04fa062c3bf818883171c9c394818b04b21c4c33e865f2a825bbca7a8463049d0b2e39486e5074a50740af8727031609649e6824f0efe14940c442c98b7a0cca163c6f70e4217ca15ec2d90b3909b631e865104d90abe0bd89ed020a04aa156d3eb083d0a460d9953d01e9025604a85391ff500260048290835700240d541ed801207b214ec00907a10a260048a08821f00240874283801215b213fc009168909f60048636816f002405b4279801258b212fc00904bd09860048c4e84bb0024b8c425980123002127c00916ed090e0048abc847b0024512423b801229b211cc009156108d60048a8084470024551421580122b52109c009152506d60048ad8836700242d9419580122b720c5c009193d06260048ca0830700245df4161801216da0afc009164504c60048678822f002456740f5801216d2077c3eb01de062408b40ef9cc6060c73440d7a07a177c87b401181ea014407780112c3e0162008c00901b601dc0e88131090603d407793e501360b8402893eb00e241348018f8501ae0f0c0a587ad0f521e843df88fd047601640da849922b20044143413181ea03bc028813100b245643ac40f581ea057c0ca81a11fcd057e81e81891ff104c602881312c3e4f0a098d61f007a170c04540ef8012036c03b81d100a2057c098892d16a603bc087413181b601dc0e8813102bf0024916810f05620cfa098c07700a204c4004811f020601944968b531ab207b4211927b0bfd03d687e8ffb030e4102077d61f00b204fca8c82bd005611ac1e540cf80124b3c12f962d004a08ac4a1843b03160c143c140b38116033c004818d032a06cc0d7894302c225440e88e5f1faa03bc12f962d0b2a2edc22684f3004a511c11d80f5016650ecb5640cf801206340ca85df1fba0cec7ed92cf04be58b42ca8025288e0444a0e40ad82be0b9a049c093019e1e74056420f80125d420e9cfdd243624c464641cb847a126a0dec6ab0d62093a053c5c30dee1c642b380a72395066e0118a14831f084c1ef418b8d2a115a0bcc035005a066a0b4c08b0bce165409441218e1a04841b24007800e182a0b2c1cb10321f9417b4149806200ac0ff82ac828b0b2c37e873d0e3604cc26d84230fd247fc282888881d311dc1d685cc808b1d3c3a886c30d8a189c0228348803300642ef85dd1e59037e04d973c808f0b3c1c8804681ab0fcc3f48422808f136c8bb804709b6214a066c16f1531031613e884680e7062c144406780ce03340398ee0812f1a5c8ec406383de1a549e840578322061c76c40558fa601540d481951dc9015678581912059010698682d5138500e610796bf055d009e004878280333cac2ed8f26802f0024008c5b5004a16ca004c0410022009c0048065070a5174a8380170116025c06280e908a100263c080270082004408f86870e2a00241bd80172a0e604c2dc876511720e8442a8019065a297c53582e314cd006638a89cf0591002601c80270082004408f871500121d9c1b3950700821c54045801902c900260458039004e0104008811f0d0e29dc02a950714e62f740044055811601043c08a7f007229dc4b788bb25120e1c509942d14f500e63c080270022047c02087150b0a16ac045805700d229fcbf0838707820efc50980e7054e197c031946300aa00e2031c0d50af1015e02086870e2a0e5c112876723b60d9c45b916122a205b497540098dfa1c5439d85bd09b2267400482e4804f1e0402080271522004408f871500ae2854153865f0742154202bc027152219d41c38011004e01043b180fd14ba08ac0a294c915190046013804100220524008805700ca0104013871507462a3452e825d0f02) (ReplayFast.packedGroup 6 0x42c3458019003e173c2a6886707ce17ac575800a80331a2c085801f10ce0f9c254887f170a0f54005d3450101001600283c9007a1dfc056800b01fa029400982bf076e4d14b48806505720b141e4814f04be2d4c1e286bb01d215ec0c8801881fb0afc005967f004a5de2005c0ad007a0afc1db835f014a489c012800a814b00f41db80ad000a0afc9a296910efe0ae4161962f009f040c074400b876e00f49a2835f05ba0d8411b8037057e190437280ad05720b0c91381e5002e002c1f680a50c36013c13840ad807a0edc0568105020d02b61db8005007a06c404582b92a860f241f388670efe1d1c15f812702c602b400b802501fa0244036810302d103f612f807f820604a2002c2bf05860edc1e28005007a4d1416a81db0615001600283c5057e0b0c1db93450ad6076ca6a40058572047c04581550d6e1aac3bf86bb078a0afc16183b7054a01a403f80fd061a0424181828903561b94306800523160a0456b40fd82aa0f2428a813a80ff01a404d9331004a5c2c07e807f03563a4a014c9971d8a0bac014411585aa0c2a074c1c10612019202cc20d02161b940e1880b14721f2499e400981d205640db80e50772002402c911b1e5e067480640e98772002407496d324aa0be42df961f0b862a9a074c00901d20be48df875881d300f404585cd071e0be2004c009036603a401e40c9822a03220a1c00327a504d601580ca82474714441410f838a09aa06acf15045a0bac78790a304f642fa049c143012627ea05cc36d05a102c638a873b09ae4fc4b828319111102ae04f921c814f286c62b8a18808f132cbe5403d808e00f202cc0591dbe068478f40598352067c800404d809a3fbc778819f20bd01363fa885c808f02e404580ab009a159c05382bf0ce2065437b8523045201a439f8a6f13ea01c4099804701aa2afc032874507064d8c02c83b50756085c22584490161016602c8fcb04361a2c1e589b702a502e60268026816b19dc9b180b5006d02c601b812304a502ae03480b1023e0e5c38f868723b622dc02682890f124dbc05540b1809a0a2414a80a70e3e0134034808b0b821da40fc88b9116e019493c878907061e34013808b014e089c158804d0a4601a4338868d2a8e0f9405c90b303c62d5c53193b3016102e6b0b81d1098e059a058c31d01f9029e045804d00d20a2426881ab0dee4bdc45282a9193629ba047c6c1278d0136045808f0476162c026408f80d2013416783910266029c058811f0172196c37b80d513d601941b3808f011502e632d8523001a022c37b856713d6043c7e540b1814e04cc39280690722148c026800d0e7e0e9c04580b10dee03542b38047193601947e58a1b07060162058c3a70116170c09980690722148c2e98b670161029e09980690722148c026800d014e0e9c04585c30ace3f2c88c921b1ffe174c12e40a7826601a4291804d001a047c053808b0b86174c2b381d2814f08941c882cf014d0136026877f0369029e121825d11461acc045404d80d21cfc0268b650e4a1dfc55d86f7008d01363bf8a6b009a047c1d3808b0b86148c034839102661dfc37b80d519360194511838300b2174c7e7404d811601a4112877f0172174c22280a702be2a44535816d2766495c02640b98efe02e4034410f86ce0dac02c806481730e5455d84ab14d5029e8f5841080d3022c05c80a315061d0c0348135014e29dc2e9810f007a1ca48ac826f02921ee446782de821f028c54180a714ee174c3a180690a46159c2e1800d14b60624099847b1fb9029e09a80a3150608d432d810f239622b40a380a70079051e431886f0d361a542ea850114fa1c5c0a3413581462a0c34d8235088a10ec53b8a71049612cc01e89a30ac5043e37b8234817329fc051877f1505028e11a80a314e24ecc452913b0b8a02e2051c0a3021e04d42c280e6826b08d453b85bd026a1bac53f413594ee16f411a8a7b0dfe4dbca9c88a5007a44ec9248a7d0816043c00b88c0814708d4539870103724d3c53b80a3007a170418a84d70ac24d540d39167054229fc27d84af107e0f748ba83fd026a29c4337843f021e11fcafc84de826b29cc051803d0b8206e411a8701054220fc902890d0cce06349ea40a394e608d40dc934f14ee456c0b0810f142619a4051410f821e04d445b8789051608d209ac715046a1bdc09a8a7f05925fb423c8a76826b1d8c09a8a7700e2266209ac25723d616e41179418821f08d453d8661014729cc5ee8715084a08d2047c5230266159c2e1800d00b230e200dc6fd03da006c1b58a7d014609840878a710e2a023c59b8c3b14ee0b24045408f811e022a087c2e1021e006c1b581ed14fa028c13087150dfa04d453b82c9017504d68cd822f2d6a29ea051c6fd014629c434d8501011600f4a5888ab05d25f2453b811d14e5028e34d8501011600f497385670966170c96e401b846a006c13f8261074e08ec08f83252746089411187fd009a05b409a825c803708d416681ed042a0b8408786fd06ce0a243a180a305620cfc0e8801a814708d4c0e8243023e587c11c8719014507b6170820105c217ec104805304c2043c37e96ef03c617e408f81e703d9082637e865b04124d1cba0420985c2080619681ec80a70854104811f040208d40298445279a0e8c34c828500ca195c11f889d26e208ea11fc86f10c6))) (q (ReplayFast.packedGroup 6 0x1c0c01e82cd22b205b40389338810301940348439023e5eac01e403381160194034803d006602041b5845d106a10e4452811f109245cc3e28735157d0206034817b0116019412e82430b7e03fc040819481ff01a401e872926fe047c00d839527f100ce032801b0b72022c034803d0baa03fcba98195157e45fc019883481ff0b3422e825d068902368ad85cf011a058207ec32d139d00ee107802680071a6c00140018d360002014c03b00510226044802880c3018401440f3837e00a2076c69b0a010016002802881d304b4014400f801e00a2071c3e9005103761f2802881af06ec01440cf868200a2024c0490051032eaf38028818b0c3c01440bb860e00a205bd7e3005102ce47b8028815b09d401440ab8d3611d2052cc510051027e47a8028812f098c014408da8e200a203fc20b005101f6447802880c71ad401440598d5e00a202bc68d005101563458028809f1a2401440478ce200a201cc66f005100b634d84d2804f131c01440198efe00a2006c77f0001000e01380018006000408f400380ae174c02b801f00065dac16e86dd074a47e41188697002e511cb2f80470546107c0d2972f00b1000e02b93cd0d2e0e9401483bf078223b41de837901fe011c0218065296e000c24a800d002e02aca23864701660414249400d8ba6015a001c003074a5ea41d283790782005c43685af0031000600681850001003600683bf07920e9413b916d06be0d8457182dd0c9204e40164001801a0efc1e2804f074a4d141e482772cfa47d401c822b0306063c000809928fe03d402a80648073003413b967d074a0f2457189db28f6018c09c803880c7003413b967d074a0f24085803880ab0ab40e5404f874a000c046874b00fa0aba01cc7ef12f100b63a383610bce1904124400d805200b401c83c1078e0e9400682a700061d1c9cf8063009e1d2c1af809f0dba28441e6839b01d1013e1d283c1268a0f1c027812b03b201940e58279004a097a01cc3c1074a060c8b680eb05ba1dd401c9627273e025a016c3a500064f4c014800d005a0a9c3a3805507960aac36e815a80ab000c1b3837906ee03fc11e8065106a0154bd48a1a80ab0ba42ea8a18805b00b400193d30bce033c20f402d80520034153800327a61254016916d0332022c259819b09e6174c0d9886c805b000c3a385d30baa511c08881ff03061bd40458a1b143208f417491ca801b00a401680630ef2015441184f70ba61754a23800d0222060c05b40558ef209dc1e083c700aa03945a94055a73e09dc9a281f304a2031402a807f009e2404032404faf66013cb51407f85c20bacbd9807e80ab42f47da81a31e0500b613b80ad005a0e940528054805b1de40568277014a00b4b0f921a816f022c00197a9002e1254a3140ad87820e940ef40a5ac3e028609e813f010604d2003c6e5000d027e8b68176812f4dac12d408187320b6a03fc815077501be39f8334803f1d1c00f406d89ce0af2023c3a9012d00ee1bb803a808b10d4343876b116e47fc2c486cd0d9201ba01fc6f1007d00be0798af68053011c56d8045005206d4a2083a5005e587c04582e9155d0116014802f036a29fc045816f008a16fc15b402980da1d0c0da807f06d600bc0b7833d06ce16140148aa1011604dc0bd803d016e1ca40fa8a6b02f205f416c84ab023e1a5c1d381cd01ea400203fcbf500da29fc0148aa106ce0e949a28743005e06d4027813706de288c00f945314d6047c0b6839b00fe051456997a3155d01fe535839b0bf6079c0fd818a80db2b6c023ca6b005e172c0da942b116e1e249b78acc805f011c017803c808f01b419e8bf5008e06d437b8a6b0ff62b6a036c1851575011e0da814d004e011c08e8aba809f000c089402f957629ac013915b0ba2011c8f5872926fe11148ac8695005e13249628265134e12a2017d4f9008e45640b68695088a06d404585d1005e1bdc394937f0e8a157c28582bb0292000412a809f0cae12a48e484af114a22bc8b9878b0bc205445fa4047954200a60138b0f14fe29ac0da8c8b17ba13cc1d2961f0af2050c38491170b7206141cd802916ea323c9e680ed177900a60da8c8b17ba13cc1d2961f0af2050c3849117073616e40c2804b026620f47ed92f500322dea00fc3790465006665a921b2871002e11c81330475001635d80052da60ae41db83c9001600643bf807e80330afc00c80170e8a001400f95bd00165b4c1df82b9023e0afc16183b7079205842ca866f00da03743bf83c5005205dc027402980d227540d580d6803f001415f82b9058a0edc1e48019019e005c0b085e70e8a19bc05080ca8033002c00296d305720edc1e486470efe040a005c00505720edc1e48579001615042e781b3083e59f4436400b876e0014b6983bf057e0ae416182c5079200440b3817f2cfa06f40b883c504d20194b4880290396042c0ae8b41002e058401b8331021d00161df83c500160edc002877f02aa0afc15c83c910ce02ec081864722b2005a005c00504421a2c16182c5076e0f240058019087a007c20283c507ce05ac082825502e2055a00fc3c9076e0b1416182b9000a0554110800b10e21b9400f835d0d76227a00fc00502aa0f241db82c505860884005861d0aa90066002815507920edc16282c30572088400584cb0806011c44f88710b9e1b94071400b93d2) (q (ReplayFast.packedGroup 6 0x2a7a00dc0030b8a50ac45b878911722154390870322ae4b9c07e819a801b0404001c0010032000c37b800d15ae006c0078a27277622ac45787e5003a007c03282830151007e19e809b119e0ddc25c96cd11c6171a00ec08b157e2acc11489e704cd006e0458003157e01a400d82c1144d006e5688001000a006c023808126c6003456b803d0e56013c00e973f05e2072413688bf03ba038c4c0401d801a2b5ca1a803c801b1c5c0018abf001a289c3348ad11152019404d808b002e314c0e38529084a2a942a58ab2801b003c03486f700062afc39c8ad10cc231740408001008e22fc08f8a6f00de49dc16785870179000e001808b0dee00342d38a95276622ac42a801d168e2aca00ec01d000600342d38a95276622b49448001000a007c268808115a24f3c0e4807d2cea263a00fc01d00d229bc16786f72f4e02e200ec003001a169c54a93b31156199c271800f144e2b44454806505aa0ddc1038713139900360018001154a05845ee8039087e00344fa82850119003601e8229001e10943348a268007456c01e8ab3001e08a45138669051a022a000c01d041e000401e87290e86000c04d86950baa002400681ff04aa5fc4b9e846d18ed00761078001007a1ca4001809b003a0aec16c86950baa4f4c2d7965d01da164c004807b076a5fc4254802d01f602ac27e811a803b05841078001007a000c06f817b0baa0022009c91d033500462e296ab0439000e001801a801b05ec004c00d0036026c00f801d002207a4009800927d6020c0458069007a00849cc85d9009a008c248855307ae00943ac900d100a0332012c01901f604e2011c48b03a200f400d809b03d24fac01180af019612448dd820f0ef64c2c03a402388d2064c9e9803a804300f4045801b013603d40d9801709c214740fa867705221184233817d00ba04a43bb806b007d0046009800d0036026c004801d27d6020c37286e3002200840268291007a005c139820f075602040524021803a0044009800d0012007c9f580830dc61b9400d809b011600f413983ab05260a5c01085d90916083c062402181ea06cc261801680231b8c3728013001a006c04d800901060044045803d04e601c40408017050d004e006801b0136007400f8498801b00240098053001a00740508cb504622022006c00d00421384004801d27d6020c11883a306ca01dc03386dd0a8a1474913869901ea11cc0c0400d80260204041801700260034004808b0206014c009800d00120ebc107821100b20182010c013001a002404181b30eb2417c8068187075e446a009c00d067a002400e801f27d6020c008838d076e004c01081b3009a1d640e890db20be3e24806910b04063a9c0a580f9048e284411e8a171436289c04e872110c1004e004801d010632d49d38363002608ac00b4021801200441da800900220edc916800d003a007c9f580830256008c1b18021001e083c320808501e6005c02640238a8e007400f93eb01061b7416e8499056600bc07a829107de03240124021a45a002400e801f27d604ac00883b7001a0d8c007820f0c82192458080510042018403181d70826278403280930281008600f805106c6194c32080e90042021c079402186c6194c00f800f09e600749f5808301d2074401b89e10a8a005c01181ce8013007400483c10772077a004c01d02b2002400f801b0136008437184e105690086041801d003e00240ac80e1273e48844ba801b00420f2409e813900620434a1981f700560a64039811e80570ecc1d684fe8043008404d93eb13ce04c425293990a3a04e40fe80f5005600d2010c09b0349007e04187470dd2006c010806d003e0022036c0db071a00843a186e90e8e020c0368d7113fa04bc051803d04ba05bc0638ab900761bdc93e84f880db1d0c028c0830eb100860b3808a803f026c970885f024a147428d846701e9007604b801d07924e7c048801f003601b404183b9078e0084072837f105a0c34184922703ca03d41f780b503c10076048801f003601b4041805101660edc04a83af0636074400e805100f219dc6618ae10326017204ac31b003e1b7c374808b02ce12442ae803c80f30c6c0e880ef012a091c03c405d88fe01740ba40b381ea034200fc01f001e03440418016803f007c1dc809100a20084072837f105a20ec36d945f0241007e3a38083012e48b400f83b701660c6c0e88203002e0342059c097245a0ee400fc0110042007c5a94097875e0f040284091810600240d980d08107024422285a509d200f201bc6490ca600da033cb3b06ca19243298231006f07bc2514021817e019a00fc03d010604f4072821b01e21c340cb83c106be0d8436e86e50de20b7432086490ca608dc06c8037094e0f4c0f2915d02c1003e006800f003e047a007c2770042019411587470102083c02380bb00fe001405980b7001e03d4581949b2c2e07ac65e80d4809308ec5308a630dee048c3a74021ae2a01240b9822b06fa0b543a3802103aa000c023809680930df400682d52e2a00844808b03041e0122040c38306f2006a029c3af00ed006e00d801900360194034803301161174381807114de0fcc38d832d112e1cc2019c0190511006e01e803300ca01a40408053032a1744394937f023e006c44987fd274608ea029c03d1876014a040c06500d200cc040836b0cb6) (ReplayFast.packedGroup 5 0x600340ca80110006003c003800d032a002411e808b0b8a506445d88b9251221bc42a80010472173c61d9159022e085433286f911220904a1683fd0bee157c032855503920102000c003001a065404585c5283222e441f80010446012c11d400180020014001800f0116159c00681950b8a506445e878b000e0024271800b0bc212bc009806505aa1d2c1bb8207076a0d8ca4c94d50e1e035a009c567000600340ca891f0475002e0b68003001e000404585670a4600340ca85c5283222f43de88b9107e49e422280550e2a001c11d800b097e14d40d6806507fa030c01484a6801f000c0068195001e00461cf823a801f000402a8003001a065412185cb000e1d1c004823d002e506445d800f00fe084c022811f002200149e683a3002a226a008c00700020024afc80ce801f4a240008007000600340ca8009047a087c3298231023e1a1c08b85e90cca1be44c68213004e027a006c0010031002600080190006003c1444007800200cc001c00700061d8c00685d70012486c003800d007a003c00080050006034c3b185d7002e436c04580110c4200240098ea7048e0914885857d21220ddc1de862d296e08140244013abf20264b12875c800f022c0098367001a00f4001876300020014003801b008e08ac06e80ea8037001c9cf800d035e004c1b3803d078e006c08a81f103b5006e00680030c42171403286f706de017c9ae4007800200140098367001a00f43a3801b023e015c11883a300864d649a283cb21925ebca7684450112001a00dc01b000617141d090c7117222dc41f885504321e2400185c5001a2864508808f0dee4ecc058819a80370034007803c80270034001801301161714334803d003601949e6946d023d006e222800d0006188404585c5002619a401e80010e065b0c8ab95352d8a047c45688af0c5e298405687d50f16159c52e8a6700b6093422a85e08027000c045800d007a1bdc007874f114a44ecb558a108023003401e8003001e029a006c003001a004414780688023003c045800d0022019400987150005004e3818585002e000c2e5874700025e2c8a480f7054205b426a86d10026047c11883a3245a01fc1b2836702321b74b628a671422059452f40138006172c1d096c30025004600680030b961d8c9e6871502065e2c48e82190335003604580030b8a00345318011052a1c543b488b70f124dbc53340118022003c5084011800619a400d806522ae229489d8c3b0021006e00185c501821812006c003001a01a4007801b00ca233c00e8119058e000a00ec065279a047c000809b0e8e0e7c2e280e700fe145c3958c6308a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38594 : (runProg 6 (evenMask 217) (s38594,get4 s38594 0) p38594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h60 h64 h78 h79 h91 h96 h103 h112 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38594 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7366 u46 46),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z4690 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),(R Z5479 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2637 u52 52),Z6582,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u68 Z167 68),Z3828,Z7526,(R u68 Z167 68)⟩,⟨Z1151,(R (R Z4824 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1974,(R Z5773 u112 112),Z1974,Z1974⟩,⟨(R u53 Z2810 53),Z6800,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4034 u14 14) u78 78),(R Z7746 u52 52),(R u1 Z405 1)⟩,⟨Z1328,(R Z5101 u91 91),Z1328,Z1328⟩,⟨Z2163,Z6070,Z2163,Z2163⟩,⟨(R u57 Z2952 57),(R Z6969 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4342 u91 91) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1535,(R Z5294 u112 112),Z1535,Z1535⟩,⟨(R (R Z2293 u112 112) u124 124),Z6314,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7140,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,Z7417,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z4763 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R Z5525 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R Z6638 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,Z7582,(R u65 Z213 65)⟩,⟨Z1180,(R (R Z4864 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u103 Z2023 103),Z5812,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2883 u64 64),(R Z6861 u52 52),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z469,Z4151,(R Z7804 u46 46),Z469⟩,⟨Z1353,Z5161,Z1353,Z1353⟩,⟨Z2188,Z6146,Z2188,Z2188⟩,⟨(R u57 Z3012 57),Z7006,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4398 u114 114),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1573 15),Z5336,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,Z7450,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1084,(R (R Z4783 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u117 Z1907 117),(R Z5570 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6682 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3915 u91 91),(R Z7641 u52 52),(R Z280 u78 78)⟩,⟨Z1224,(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),Z1224,Z1224⟩,⟨(R Z2055 u39 39),(R Z5859 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2916 57),Z6902,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,(R Z4228 u112 112),Z546,Z546⟩,⟨Z1453,Z5207,Z1453,Z1453⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7050,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4558,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5389,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2407,Z6458,Z2407,Z2407⟩,⟨Z3471,Z7242,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R (R Z7484 u46 46) u52 52),(R u4 Z147 4)⟩,⟨Z1118,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1118,Z1118⟩,⟨Z1955,(R (R Z5687 u112 112) u114 114),Z1955,Z1955⟩,⟨(R u53 Z2758 53),(R Z6760 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4004 u14 14) u78 78),Z7689,(R u4 Z353 4)⟩,⟨Z1288,Z5059,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z6002,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2936 121),Z6929,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4286 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,(R Z5251 u112 112),Z1497,Z1497⟩,⟨Z2243,Z6262,Z2243,Z2243⟩,⟨Z3209,Z7095,Z3209,Z3209⟩⟩,⟨⟨(R Z916 u114 114),(R Z4626 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1718,(R Z5423 u91 91),Z1718,Z1718⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6517 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3548,(R (R Z7288 u46 46) u52 52),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R Z7388 u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1805,Z1805⟩,⟨Z2649,(R Z6594 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z171 68),Z3835,Z7534,(R u68 Z171 68)⟩,⟨Z1161,(R (R Z4841 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u103 Z2005 103),Z5788,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2833 117),Z6823,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4043 u14 14) u78 78),Z7760,(R u65 Z422 65)⟩,⟨Z1335,Z5130,Z1335,Z1335⟩,⟨Z2173,(R Z6086 u46 46),Z2173,Z2173⟩,⟨(R u57 Z2956 57),(R Z6978 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4354 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1544,(R Z5299 u114 114),Z1544,Z1544⟩,⟨(R Z2316 u46 46),Z6326,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3331,(R Z7167 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7429,(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z4768 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5542,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6656,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z3875,(R Z7593 u46 46),Z225⟩,⟨Z1198,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1198,Z1198⟩,⟨(R u103 Z2027 103),(R Z5821 u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2893 128),(R (R Z6879 u46 46) u52 52),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4170,(R Z7837 u46 46),(R Z488 u78 78)⟩,⟨Z1367,Z5171,Z1367,Z1367⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R u121 Z3037 121),(R Z7023 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4416,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1594,Z5358,Z1594,Z1594⟩,⟨Z2380,Z6402,Z2380,Z2380⟩,⟨Z3413,Z7199,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,Z7456,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z4789 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z6702 u52 52),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z3980 u14 14) u78 78),Z7649,(R u103 Z323 103)⟩,⟨Z1235,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1235,Z1235⟩,⟨(R u103 Z2060 103),Z5954,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2921 57),Z6908,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R Z5214 u91 91),Z1472,Z1472⟩,⟨Z2228,(R Z6218 u46 46),Z2228,Z2228⟩,⟨Z3158,Z7071,Z3158,Z3158⟩⟩,⟨⟨Z864,(R Z4566 u114 114),Z864,Z864⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5396,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u15 Z2414 15),Z6474,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3491,Z7259,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,Z7507,(R u4 Z154 4)⟩,⟨Z1122,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1122,Z1122⟩,⟨Z1962,Z5703,Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6776,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4016 u14 14) u78 78),Z7699,(R u68 Z367 68)⟩,⟨Z1299,Z5072,Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z6936,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4306,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z5268,Z1505,Z1505⟩,⟨(R u60 Z2254 60),Z6273,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3234 u64 64),Z7108,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z938,(R (R Z4650 u112 112) u114 114),Z938,Z938⟩,⟨Z1734,(R Z5444 u91 91),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6526 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z7298,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,Z7400,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R Z5498 u91 91) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨Z175,Z3841,(R Z7561 u46 46),Z175⟩,⟨Z1167,(R (R Z4845 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z5795,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6836,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4048 u14 14) u78 78),(R Z7783 u46 46),(R u65 Z430 65)⟩,⟨Z1339,Z5149,Z1339,Z1339⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R (R Z2998 u114 114) u124 124),Z6989,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4366 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),Z5306,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2321,Z6340,Z2321,Z2321⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7434,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z4774 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5551,Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z6664,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3879,Z7602,Z251⟩,⟨(R u96 Z1210 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2042,(R (R Z5841 u112 112) u114 114),Z2042,Z2042⟩,⟨(R u128 Z2900 128),Z6886,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z493,Z4190,(R (R Z7849 u46 46) u52 52),Z493⟩,⟨(R u60 Z1404 60),(R Z5177 u112 112),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7032 u46 46) u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4486 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1637 96),(R Z5375 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6418,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3420,Z7220,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R Z7464 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1105,Z1105⟩,⟨Z1928,Z5663,Z1928,Z1928⟩,⟨(R u117 Z2750 117),Z6722,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3987 u14 14) u78 78),Z7657,(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2072,Z5970,Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R Z6913 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4251,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,Z5225,Z1479,Z1479⟩,⟨Z2235,Z6236,Z2235,Z2235⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7078 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z888,Z4584,Z888,Z888⟩,⟨(R u1 Z1668 1),(R Z5401 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2439,(R Z6486 u52 52),Z2439,Z2439⟩,⟨Z3500,(R Z7263 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,Z7513,(R u4 Z158 4)⟩,⟨Z1126,(R (R Z4814 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1966,Z5759,Z1966,Z1966⟩,⟨(R u117 Z2783 117),Z6785,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R (R Z7728 u46 46) u52 52),(R u68 Z378 68)⟩,⟨Z1310,Z5084,Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z6034,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z6942 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4312,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5275,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u60 Z2261 60),Z6284,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u128 Z3243 128),Z7120,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z956,(R Z4658 u112 112),Z956,Z956⟩,⟨Z1749,(R Z5452 u91 91),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6550,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,Z7304,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7407 u46 46),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R (R Z4759 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5505 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u114 114),(R Z6622 u52 52),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R Z7574 u46 46),(R u65 Z206 65)⟩,⟨Z1176,(R (R Z4860 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u103 Z2014 103),(R Z5801 u112 112),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6845,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4130 u91 91),Z7788,(R Z461 u14 14)⟩,⟨Z1344,Z5157,Z1344,Z1344⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6999 u52 52),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u15 Z717 15),Z4382,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1569 15),(R Z5317 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2334,Z6358,Z2334,Z2334⟩,⟨Z3359,(R Z7186 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z7441,Z35⟩,⟨Z1070,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1070,Z1070⟩,⟨(R u53 Z1891 53),(R Z5559 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),(R Z6676 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3883,(R Z7630 u52 52),(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),(R (R Z4878 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2051 u39 39),(R Z5848 u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2904,(R Z6897 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4199,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),Z5186,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2216,Z6194,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4505,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5382,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2401,(R Z6434 u46 46),Z2401,Z2401⟩,⟨Z3430,Z7229,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,(R Z7477 u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z4798 u14 14) u78 78),Z1113,Z1113⟩,⟨(R Z1948 u46 46),Z5670,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),Z6748,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3994 u14 14) u78 78),(R Z7678 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R (R Z4899 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),Z6920,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4266,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨Z2239,Z6250,Z2239,Z2239⟩,⟨(R u128 Z3197 128),Z7086,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z911,(R Z4598 u114 114),Z911,Z911⟩,⟨(R u65 Z1700 65),Z5414,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6502,Z2459,Z2459⟩,⟨Z3540,(R Z7281 u52 52),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7518 u46 46),(R u68 Z163 68)⟩,⟨Z1134,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1134,Z1134⟩,⟨Z1970,(R (R Z5768 u112 112) u114 114),Z1970,Z1970⟩,⟨(R Z2805 u114 114),Z6790,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4027 u14 14) u78 78) u114 114),Z7736,(R u1 Z392 1)⟩,⟨Z1316,(R Z5093 u91 91),Z1316,Z1316⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6957 u52 52),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4330 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),(R Z5285 u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6302,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u128 Z3247 128),Z7128,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4676 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1763 u114 114),(R Z5469 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2585,Z6570,Z2585,Z2585⟩,⟨Z3589,Z7353,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7367,(R u1 Z6 1)⟩,⟨(R u4 Z978 4),(R Z4692 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1796 103),(R (R Z5482 u91 91) u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,(R Z6585 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z168 68),Z3829,(R Z7527 u46 46),(R u68 Z168 68)⟩,⟨Z1153,(R (R Z4825 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1975,(R Z5775 u114 114),Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z6801,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4036 u14 14) u78 78),(R Z7750 u46 46),(R u65 Z415 65)⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨Z2164,Z6074,Z2164,Z2164⟩,⟨(R u57 Z2953 57),Z6971,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4344 u91 91) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1537 96),(R Z5296 u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6316,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z7141 u46 46),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7421 u52 52),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z4764 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5528,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6644,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R Z7584 u46 46),(R u65 Z214 65)⟩,⟨Z1181,(R (R Z4866 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u103 Z2024 103),(R (R Z5817 u112 112) u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6870 u46 46),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z476,Z4158,(R Z7812 u46 46),Z476⟩,⟨Z1358,Z5163,Z1358,Z1358⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R Z7007 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4406,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1581 96),Z5338,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1087,Z1087⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5571 u112 112),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),(R Z6690 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R (R Z3977 u14 14) u78 78),Z7643,Z281⟩,⟨(R u96 Z1226 96),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2056,Z5865,Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z6905,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4230 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R Z5208 u91 91),Z1469,Z1469⟩,⟨Z2223,Z6212,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7051 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4561 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1649 96),(R Z5390 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2408 15),Z6462,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3472,Z7245,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3778,(R Z7486 u52 52),(R u4 Z151 4)⟩,⟨Z1119,(R (R (R Z4805 u14 14) u78 78) u91 91),Z1119,Z1119⟩,⟨Z1957,(R Z5691 u112 112),Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6761,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4010 u14 14) u78 78),Z7691,(R u68 Z361 68)⟩,⟨Z1290,Z5063,Z1290,Z1290⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2937 121),Z6933,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4290 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R Z5252 u114 114),Z1498,Z1498⟩,⟨(R u60 Z2245 60),Z6266,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3211,Z7098,Z3211,Z3211⟩⟩,⟨⟨Z917,(R Z4628 u114 114),Z917,Z917⟩,⟨Z1724,(R (R Z5424 u91 91) u112 112),Z1724,Z1724⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6518 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,(R Z7290 u52 52),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,Z7389,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z4714,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1808 103),(R (R Z5493 u91 91) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z6602,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z172 68),Z3837,(R Z7535 u46 46),(R u68 Z172 68)⟩,⟨Z1163,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨(R u103 Z2007 103),(R Z5789 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6824,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4044 u14 14) u78 78),(R Z7763 u46 46),(R u65 Z424 65)⟩,⟨Z1336,Z5136,Z1336,Z1336⟩,⟨Z2174,(R Z6094 u52 52),Z2174,Z2174⟩,⟨(R u121 Z2978 121),Z6979,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4361 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1551 u78 78),(R Z5302 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2318 u46 46),Z6330,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,Z7173,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7430 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5544 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2727 53),(R Z6658 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z228,Z3876,Z7599,Z228⟩,⟨(R Z1203 u32 32),(R (R (R Z4870 u14 14) u78 78) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2028 103),(R Z5822 u112 112),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2894 128),(R Z6881 u52 52),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z490,Z4171,(R (R Z7838 u46 46) u52 52),Z490⟩,⟨Z1394,(R Z5173 u112 112),Z1394,Z1394⟩,⟨Z2198,(R Z6162 u52 52),Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7024,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4418,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5359,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2382,Z6406,Z2382,Z2382⟩,⟨Z3415,(R Z7200 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R Z7457 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z4790 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6714,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3982 u14 14) u78 78),(R Z7650 u52 52),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2062 103),Z5958,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2922 57),Z6910,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4240,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,(R Z5218 u91 91),Z1473,Z1473⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨(R (R Z3179 u46 46) u64 64),Z7072,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z882,Z4571,Z882,Z882⟩,⟨(R u96 Z1653 96),(R (R Z5397 u112 112) u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u15 Z2417 15),(R Z6478 u46 46),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3493,Z7260,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,Z7509,(R u4 Z155 4)⟩,⟨Z1123,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1123,Z1123⟩,⟨Z1963,Z5707,Z1963,Z1963⟩,⟨(R u53 Z2763 53),Z6779,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4020 u14 14) u78 78),Z7702,(R u68 Z371 68)⟩,⟨Z1300,Z5078,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6937,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,Z4309,Z595,Z595⟩,⟨Z1507,Z5269,Z1507,Z1507⟩,⟨(R u60 Z2256 60),Z6274,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3235 u64 64),Z7109,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z940,(R (R Z4652 u112 112) u114 114),Z940,Z940⟩,⟨Z1735,(R Z5445 u91 91),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6534,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z7301,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7401,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R Z4754 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5501 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R Z6614 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R (R Z7562 u46 46) u52 52),(R u1 Z176 1)⟩,⟨Z1169,(R (R Z4847 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u103 Z2011 103),(R Z5797 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2845 117),Z6839,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4122,Z7784,(R u65 Z431 65)⟩,⟨Z1340,(R Z5150 u112 112),Z1340,Z1340⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨Z2999,Z6992,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z714 15),(R Z4367 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1566,Z5308,Z1566,Z1566⟩,⟨Z2322,(R Z6342 u52 52),Z2322,Z2322⟩,⟨Z3353,Z7182,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7435,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z4775 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),(R Z5552 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2732 53),(R Z6666 u52 52),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3880,(R Z7623 u46 46),(R Z254 u14 14)⟩,⟨Z1212,(R (R Z4875 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2044,(R (R Z5842 u112 112) u114 114),Z2044,Z2044⟩,⟨Z2901,Z6888,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),(R Z4194 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u60 Z1410 60),(R Z5179 u114 114),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2213,Z6182,Z2213,Z2213⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7034 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4490 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1638 96),Z5378,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2397 u78 78) u112 112),Z6422,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7466 u52 52),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R (R Z4794 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1931,Z5664,Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6725,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3988 u14 14) u78 78),(R Z7665 u52 52),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R Z4894 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u112 112),Z5974,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2929 57),Z6914,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,Z5227,Z1481,Z1481⟩,⟨Z2236,Z6238,Z2236,Z2236⟩,⟨(R Z3183 u46 46),Z7079,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z892,Z4590,Z892,Z892⟩,⟨(R u65 Z1689 65),(R Z5402 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2441 103),Z6494,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3505,(R Z7268 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,Z7514,(R u68 Z160 68)⟩,⟨Z1127,(R (R Z4816 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1967,Z5760,Z1967,Z1967⟩,⟨(R u117 Z2787 117),Z6786,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z7730 u52 52),(R u68 Z379 68)⟩,⟨Z1311,Z5087,Z1311,Z1311⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u121 Z2945 121),Z6943,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,(R Z4314 u91 91),Z644,Z644⟩,⟨(R Z1522 u32 32),(R Z5278 u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2264,(R Z6286 u52 52),Z2264,Z2264⟩,⟨(R u128 Z3244 128),Z7122,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4666 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1760,(R Z5453 u91 91),Z1760,Z1760⟩,⟨Z2580,(R Z6553 u46 46),Z2580,Z2580⟩,⟨Z3583,(R Z7305 u52 52),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7409 u52 52),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R (R Z4760 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5508 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6630,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,Z7575,(R u65 Z207 65)⟩,⟨Z1177,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1177,Z1177⟩,⟨(R u103 Z2018 103),(R Z5805 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2859,(R Z6846 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R Z462 u14 14),Z4134,(R Z7791 u46 46),(R Z462 u14 14)⟩,⟨Z1346,(R Z5158 u112 112),Z1346,Z1346⟩,⟨Z2185,Z6134,Z2185,Z2185⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7003,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u15 Z718 15),Z4386,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1570 15),(R Z5319 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2336,Z6362,Z2336,Z2336⟩,⟨Z3372,Z7190,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7442 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4779 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5564,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2738 117),Z6677,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3884,Z7633,(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z4879 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2052 u39 39),(R Z5849 u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2905 128),Z6898,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4206,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5189,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2217,Z6198,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7044,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4506,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1643 96),(R Z5383 u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2402,(R Z6442 u52 52),Z2402,Z2402⟩,⟨Z3441,Z7235,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3762,(R Z7479 u46 46),(R u4 Z143 4)⟩,⟨Z1114,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z5671,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3995 u14 14) u78 78),(R Z7682 u46 46),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z4900 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4274,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1490,Z5234,Z1490,Z1490⟩,⟨Z2240,Z6254,Z2240,Z2240⟩,⟨(R u128 Z3198 128),Z7087,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z913 u114 114),Z4604,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2461,Z6506,Z2461,Z2461⟩,⟨Z3545,(R Z7283 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R Z7520 u52 52),(R u68 Z164 68)⟩,⟨Z1135,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1135,Z1135⟩,⟨Z1971,(R Z5769 u112 112),Z1971,Z1971⟩,⟨Z2806,(R Z6791 u52 52),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z7737 u46 46),(R u1 Z395 1)⟩,⟨Z1319,(R Z5094 u91 91),Z1319,Z1319⟩,⟨(R Z2157 u46 46),Z6058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6961,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4334 u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1530 96),Z5288,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2290 u112 112),Z6304,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3263,(R Z7133 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R Z969 u91 91),(R Z4678 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1764 u114 114),(R Z5471 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2613,Z6574,Z2613,Z2613⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R Z7368 u52 52),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1802 103),(R Z5483 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2645,Z6590,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z169 68),Z3830,Z7528,(R u68 Z169 68)⟩,⟨Z1155,(R (R Z4839 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1976,(R Z5778 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z6803,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4041 u14 14) u78 78),(R Z7755 u46 46),(R u65 Z418 65)⟩,⟨Z1331,Z5106,Z1331,Z1331⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨(R u57 Z2954 57),Z6972,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4346 u91 91) u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1539 96),(R Z5297 u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,Z7425,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z4766 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5530,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R Z6646 u52 52),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R Z7586 u52 52),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z4867 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u103 Z2025 103),(R Z5818 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6874 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z482,(R Z4162 u112 112),(R (R Z7828 u46 46) u52 52),Z482⟩,⟨Z1363,Z5164,Z1363,Z1363⟩,⟨Z2191,Z6150,Z2191,Z2191⟩,⟨(R u57 Z3015 57),(R Z7012 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4408,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1583 96),Z5339,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2347,(R Z6386 u46 46),Z2347,Z2347⟩,⟨Z3382,Z7197,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,Z7454,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z4785 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5573 u114 114),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2743 117),(R Z6692 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z3978 u14 14) u78 78),Z7647,(R Z304 u39 39)⟩,⟨(R u96 Z1228 96),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2057 103),Z5868,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2918 57),Z6906,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4232 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R Z5210 u91 91),Z1470,Z1470⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7053,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4562 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5391 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u15 Z2411 15),Z6466,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3488,(R Z7253 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,Z7501,(R u4 Z152 4)⟩,⟨Z1120,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1120,Z1120⟩,⟨Z1959,(R Z5693 u114 114),Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6764,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4012 u14 14) u78 78),(R Z7693 u46 46),(R u68 Z365 68)⟩,⟨Z1291,Z5064,Z1291,Z1291⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2938 121),Z6934,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4294,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨Z2247,Z6270,Z2247,Z2247⟩,⟨(R Z3232 u64 64),(R Z7103 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z924,Z4630,Z924,Z924⟩,⟨Z1726,(R Z5429 u91 91),Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),Z6522,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,Z7295,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7392 u46 46),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R (R Z4751 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R Z5494 u91 91) u114 114),Z1815,Z1815⟩,⟨Z2661,Z6606,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z173 68),Z3839,Z7536,(R u68 Z173 68)⟩,⟨Z1164,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1164,Z1164⟩,⟨(R u103 Z2008 103),(R Z5790 u114 114),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2836 117),Z6826,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4046 u14 14) u78 78),(R Z7766 u52 52),(R u65 Z427 65)⟩,⟨Z1337,Z5137,Z1337,Z1337⟩,⟨Z2175,Z6102,Z2175,Z2175⟩,⟨(R u121 Z2979 121),Z6983,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4362 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1553,Z5303,Z1553,Z1553⟩,⟨(R Z2319 u46 46),(R Z6334 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,Z7431,(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z4770 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z5547,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z6660 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3877,Z7600,(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z4871 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2029 103),(R Z5823 u114 114),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 Z2896 128),Z6884,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z491 u78 78),Z4174,(R Z7843 u46 46),(R Z491 u78 78)⟩,⟨(R u60 Z1398 60),(R Z5174 u112 112),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2207,Z6170,Z2207,Z2207⟩,⟨(R (R Z3050 u91 91) u124 124),Z7028,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z731 15),Z4474,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1635 96),Z5361,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2391,Z6410,Z2391,Z2391⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,Z7458,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z4791 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6715,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R (R Z3984 u14 14) u78 78),Z7655,Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z4890 u14 14) u78 78) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2066 103),Z5962,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2926 57),Z6911,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,(R Z5220 u91 91),Z1475,Z1475⟩,⟨Z2233,(R Z6226 u52 52),Z2233,Z2233⟩,⟨(R Z3180 u64 64),Z7073,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z885,Z4574,Z885,Z885⟩,⟨Z1659,(R Z5398 u112 112),Z1659,Z1659⟩,⟨(R u15 Z2420 15),Z6482,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3495,(R Z7261 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R Z7510 u52 52),(R u4 Z156 4)⟩,⟨Z1124,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1124,Z1124⟩,⟨Z1964,Z5753,Z1964,Z1964⟩,⟨(R u117 Z2781 117),Z6781,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4021 u14 14) u78 78) u112 112),(R Z7703 u52 52),(R u68 Z372 68)⟩,⟨Z1302,Z5079,Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z6022 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,Z4310,Z599,Z599⟩,⟨Z1509,(R Z5270 u112 112),Z1509,Z1509⟩,⟨(R u60 Z2258 60),(R Z6278 u46 46),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3237,(R Z7114 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z942,(R Z4654 u112 112),Z942,Z942⟩,⟨Z1740,(R (R Z5448 u91 91) u114 114),Z1740,Z1740⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,Z7302,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7402,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R (R Z4756 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R Z5502 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6618,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R Z7564 u52 52),(R u1 Z180 1)⟩,⟨Z1172,(R (R Z4848 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u103 Z2012 103),(R Z5798 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6842,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z436,Z4126,(R Z7785 u52 52),Z436⟩,⟨Z1342,(R Z5151 u114 114),Z1342,Z1342⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6997 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u15 Z715 15),Z4374,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1567 15),Z5309,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨Z3355,(R Z7184 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z7438,(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z4776 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),Z5555,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z6673 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3881,(R Z7627 u46 46),Z264⟩,⟨(R u96 Z1213 96),(R (R (R Z4876 u14 14) u78 78) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2047,(R Z5843 u112 112),Z2047,Z2047⟩,⟨(R u128 Z2902 128),Z6889,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z517,(R Z4195 u91 91),Z517,Z517⟩,⟨(R Z1415 u32 32),(R Z5182 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2214,Z6186,Z2214,Z2214⟩,⟨(R u60 (R Z3076 u52 52) 60),Z7037,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4496,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5380,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6426,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R Z7472 u52 52),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R Z4795 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1937,(R Z5665 u112 112),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6728,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z7671 u52 52),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R (R Z4896 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z6915 u52 52),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4254 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1484,(R Z5228 u112 112),Z1484,Z1484⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨(R u128 Z3195 128),(R Z7080 u52 52),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z895,(R Z4594 u112 112),Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5407 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2444 103),Z6498,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3531,(R Z7279 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,Z7516,(R u68 Z161 68)⟩,⟨Z1128,(R (R Z4817 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1968,(R Z5761 u112 112),Z1968,Z1968⟩,⟨(R u117 Z2788 117),Z6787,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,(R (R (R Z4025 u14 14) u78 78) u114 114),Z7733,Z387⟩,⟨Z1312,(R Z5090 u91 91),Z1312,Z1312⟩,⟨Z2138,Z6042,Z2138,Z2138⟩,⟨Z2946,(R Z6944 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z645,(R Z4316 u91 91),Z645,Z645⟩,⟨(R (R Z1526 u14 14) u32 32),Z5281,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2270,Z6294,Z2270,Z2270⟩,⟨(R u128 Z3245 128),(R Z7124 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z966,(R Z4668 u112 112),Z966,Z966⟩,⟨(R Z1761 u114 114),(R Z5464 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2581 u52 52),Z6560,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3585,Z7334,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7412,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5522,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2717 u124 124),Z6632,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R Z7576 u52 52),(R u65 Z208 65)⟩,⟨Z1178,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1178,Z1178⟩,⟨(R u103 Z2021 103),Z5807,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6852 u46 46),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z464,Z4142,(R (R Z7792 u46 46) u52 52),Z464⟩,⟨Z1347,(R Z5159 u114 114),Z1347,Z1347⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨(R u57 Z3010 57),Z7004,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4390,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1571,(R Z5326 u91 91),Z1571,Z1571⟩,⟨Z2342,Z6366,Z2342,Z2342⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,Z7444,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R (R Z4780 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u117 Z1903 117),(R Z5567 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6678,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z277,Z3885,Z7634,Z277⟩,⟨(R u96 Z1222 96),(R (R Z4881 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2053 u39 39),(R Z5852 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2908,(R Z6899 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4218,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7047,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4508,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5386,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,⟨Z3465,Z7238,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,Z7480,(R u4 Z144 4)⟩,⟨Z1115,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1115,Z1115⟩,⟨Z1952,Z5672,Z1952,Z1952⟩,⟨(R u53 Z2756 53),Z6753,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3996 u14 14) u78 78),(R (R Z7683 u46 46) u52 52),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z4903 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5994,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),Z6927,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4278,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5248,Z1495,Z1495⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u128 Z3199 128),Z7090,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z914 u114 114),Z4606,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1712,(R Z5421 u91 91),Z1712,Z1712⟩,⟨Z2463,Z6510,Z2463,Z2463⟩,⟨Z3546,Z7284,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,Z7522,(R u68 Z165 68)⟩,⟨Z1137,(R (R Z4821 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1972,(R Z5770 u112 112),Z1972,Z1972⟩,⟨(R u53 Z2807 53),Z6795,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4031 u14 14) u78 78),Z7738,(R u1 Z396 1)⟩,⟨Z1320,(R (R Z5095 u91 91) u112 112),Z1320,Z1320⟩,⟨(R Z2159 u46 46),Z6062,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6967 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4335 u91 91),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1531,(R (R Z5292 u112 112) u114 114),Z1531,Z1531⟩,⟨(R (R Z2291 u112 112) u124 124),Z6306,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7135 u52 52),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z970,(R Z4680 u114 114),Z970,Z970⟩,⟨Z1765,(R Z5476 u91 91),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6578,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3593,Z7364,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R Z7384 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1803 103),(R Z5486 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2647,Z6592,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z170 68),Z3833,(R Z7529 u52 52),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z4840 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u103 Z2004 103),Z5784,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2821 53),Z6818,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4042 u14 14) u78 78),(R Z7759 u46 46),(R u65 Z421 65)⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨Z2169,Z6082,Z2169,Z2169⟩,⟨(R u57 Z2955 57),Z6973,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4348 u91 91) u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1541 96),(R Z5298 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2313,Z6322,Z2313,Z2313⟩,⟨Z3321,(R Z7143 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7428,(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R Z4767 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5531,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6654,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,Z7588,(R u65 Z219 65)⟩,⟨Z1186,(R (R Z4868 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u103 Z2026 103),(R Z5819 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 Z2890 128),(R Z6878 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4166 u114 114),(R Z7833 u46 46),(R Z487 u78 78)⟩,⟨Z1364,(R Z5165 u112 112),Z1364,Z1364⟩,⟨Z2194,(R Z6154 u46 46),Z2194,Z2194⟩,⟨(R u121 Z3036 121),Z7022,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4414,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1588 96),(R Z5357 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2379,(R Z6394 u52 52),Z2379,Z2379⟩,⟨Z3412,(R Z7198 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,Z7455,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R (R Z4787 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5576 u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2744 117),(R (R Z6694 u46 46) u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z3979 u14 14) u78 78),(R Z7648 u46 46),(R u103 Z317 103)⟩,⟨Z1231,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1231,Z1231⟩,⟨(R u103 Z2059 103),Z5923,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2920 57),Z6907,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4234,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R Z5212 u91 91),Z1471,Z1471⟩,⟨Z2225,(R Z6217 u46 46),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7068,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z859,(R Z4563 u112 112),Z859,Z859⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5393,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2413,Z6470,Z2413,Z2413⟩,⟨Z3489,Z7254,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,Z7502,(R u4 Z153 4)⟩,⟨Z1121,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1121,Z1121⟩,⟨Z1961,Z5701,Z1961,Z1961⟩,⟨(R u53 Z2761 53),(R Z6775 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4014 u14 14) u78 78),(R Z7695 u52 52),(R u68 Z366 68)⟩,⟨Z1294,(R Z5066 u112 112),Z1294,Z1294⟩,⟨(R u121 Z2119 121),(R Z6014 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4298,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨(R u60 Z2248 60),Z6272,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3233 u64 64),Z7107,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z935,Z4634,Z935,Z935⟩,⟨Z1729,(R Z5430 u91 91),Z1729,Z1729⟩,⟨Z2507,Z6524,Z2507,Z2507⟩,⟨Z3568,Z7297,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7395 u52 52),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R Z4752 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R Z5495 u91 91) u114 114),Z1818,Z1818⟩,⟨Z2662,Z6608,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z174 68),Z3840,(R Z7537 u52 52),(R u68 Z174 68)⟩,⟨Z1165,(R (R Z4844 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u103 Z2009 103),Z5792,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2843 117),(R Z6827 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4047 u14 14) u78 78),Z7782,(R u65 Z428 65)⟩,⟨Z1338,Z5148,Z1338,Z1338⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨(R u121 Z2982 121),(R Z6988 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4365 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1564,Z5305,Z1564,Z1564⟩,⟨(R Z2320 u46 46),Z6338,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z7178,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7432 u52 52),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z4772 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z5549,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6662,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3878,(R Z7601 u46 46),(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),(R (R Z4872 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2030,(R (R Z5838 u112 112) u114 114),Z2030,Z2030⟩,⟨(R u128 Z2899 128),Z6885,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z492 u78 78),Z4182,(R (R Z7844 u46 46) u52 52),(R Z492 u78 78)⟩,⟨(R u60 Z1403 60),(R Z5176 u112 112),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2210,Z6174,Z2210,Z2210⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7031 u46 46),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z758,Z4482,Z758,Z758⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5362,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2395 u112 112),Z6414,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3418,Z7205,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R Z7459 u52 52),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1103,Z1103⟩,⟨Z1925,Z5586,Z1925,Z1925⟩,⟨(R u117 Z2749 117),Z6716,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3986 u14 14) u78 78),(R Z7656 u46 46),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z5966,Z2068,Z2068⟩,⟨(R u57 Z2927 57),Z6912,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5221 u91 91),Z1476,Z1476⟩,⟨Z2234,Z6234,Z2234,Z2234⟩,⟨(R (R Z3181 u46 46) u64 64),Z7076,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z887,Z4582,Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5399 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),Z6484,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,Z7512,(R u4 Z157 4)⟩,⟨Z1125,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1125,Z1125⟩,⟨Z1965,(R Z5754 u112 112),Z1965,Z1965⟩,⟨(R u117 Z2782 117),Z6784,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R Z7727 u46 46),(R u68 Z373 68)⟩,⟨Z1305,(R Z5081 u112 112),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z6941,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4311,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,Z5273,Z1518,Z1518⟩,⟨(R u60 Z2259 60),Z6282,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u128 Z3242 128),Z7119,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z950,(R Z4656 u112 112),Z950,Z950⟩,⟨Z1743,(R Z5449 u91 91),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6546,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R Z7303 u46 46),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7405,(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R (R Z4758 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R Z5504 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6620,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3859,Z7568,(R u65 Z202 65)⟩,⟨Z1175,(R (R Z4859 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u103 Z2013 103),(R Z5800 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2847 117),Z6843,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,Z4127,(R Z7787 u46 46),Z440⟩,⟨Z1343,Z5156,Z1343,Z1343⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6998,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u15 Z716 15),Z4376,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1568,Z5312,Z1568,Z1568⟩,⟨Z2330,Z6354,Z2330,Z2330⟩,⟨Z3357,Z7185,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7440 u46 46),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),Z5557,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z6674 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,Z3882,(R (R Z7628 u46 46) u52 52),Z270⟩,⟨(R u96 Z1216 96),(R (R (R Z4877 u14 14) u78 78) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2050,(R Z5845 u112 112),Z2050,Z2050⟩,⟨(R u128 Z2903 128),Z6892,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z523,Z4198,Z523,Z523⟩,⟨(R u96 Z1431 96),Z5183,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2215,Z6190,Z2215,Z2215⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7038,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4498,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5381,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6430,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R Z7475 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R (R Z4797 u14 14) u78 78),Z1110,Z1110⟩,⟨(R Z1945 u46 46),Z5667,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2753,Z6745,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z7674 u46 46),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R (R Z4897 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z6917,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z5231,Z1485,Z1485⟩,⟨Z2238,Z6246,Z2238,Z2238⟩,⟨(R u128 Z3196 128),Z7083,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z901,(R Z4596 u112 112),Z901,Z901⟩,⟨(R u65 Z1694 65),Z5411,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6501,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3534,Z7280,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,Z7517,(R u68 Z162 68)⟩,⟨Z1129,(R (R Z4818 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1969,Z5764,Z1969,Z1969⟩,⟨(R u117 Z2789 117),(R Z6789 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4026 u14 14) u78 78) u114 114),Z7735,(R u1 Z389 1)⟩,⟨Z1313,(R Z5092 u91 91),Z1313,Z1313⟩,⟨Z2140,Z6050,Z2140,Z2140⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6956,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4322 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),Z5283,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2272,Z6298,Z2272,Z2272⟩,⟨(R u128 Z3246 128),(R Z7126 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4674 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1762 u114 114),(R (R Z5466 u91 91) u112 112),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2582 u52 52),(R Z6562 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3586,Z7340,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7414,(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5523,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6634,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3863,Z7579,(R u65 Z212 65)⟩,⟨Z1179,(R (R Z4863 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z5809,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6853,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4150,(R Z7794 u52 52),(R Z466 u14 14)⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨(R u57 Z3011 57),(R Z7005 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4394 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1572 15),(R Z5334 u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3375,Z7192,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7449 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,(R (R Z4782 u14 14) u78 78),Z1081,Z1081⟩,⟨(R u117 Z1905 117),(R Z5568 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6680,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,(R Z7639 u46 46),(R Z279 u78 78)⟩,⟨(R u96 Z1223 96),(R (R Z4882 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2054 u39 39),(R Z5856 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2914 57),Z6901,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4222,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1450,(R Z5201 u112 112),Z1450,Z1450⟩,⟨Z2221,Z6206,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4555,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5388,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u15 Z2405 15),Z6454,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3470,Z7239,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7483 u46 46),(R u4 Z145 4)⟩,⟨Z1116,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨Z1954,Z5685,Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6758,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4002 u14 14) u78 78),Z7688,(R u4 Z352 4)⟩,⟨(R Z1282 u91 91),(R Z5058 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2105,Z5998,Z2105,Z2105⟩,⟨(R u121 Z2935 121),(R Z6928 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4282,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5250,Z1496,Z1496⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨(R u128 Z3200 128),(R Z7091 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z915 u114 114),Z4614,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1715,(R Z5422 u91 91),Z1715,Z1715⟩,⟨Z2472,Z6514,Z2472,Z2472⟩,⟨Z3547,(R Z7287 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7525,(R u68 Z166 68)⟩,⟨Z1146,(R (R Z4822 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1973,(R Z5772 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6798,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4032 u14 14) u78 78),(R Z7739 u52 52),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5096 u91 91) u114 114),Z1322,Z1322⟩,⟨(R Z2162 u46 46),Z6066,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z6968,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4338 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1533,(R Z5293 u112 112),Z1533,Z1533⟩,⟨(R Z2292 u124 124),Z6310,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7139,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4686 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1773,(R Z5477 u91 91),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6581,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3594,Z7365,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38594 ok38594)
