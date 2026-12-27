import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25456 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 918829990421299246) (lf 155655) (lf 155655)) (node (lf 10847144907794660253702) (lf 1144040757645852724) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 647243) (lf 972865490509299734) (lf 647243) (lf 647243)) (lf 974947)) (node (node (lf 1812062219) (lf 126452763656294) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 125352379449440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 127558248300648) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640382)) (node (node (lf 1812127763) (lf 1026922976333217820) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 124807858618438) (lf 12819259543) (lf 12819259543)) (lf 139652943691934) (lf 3309873)) (node (node (lf 1946378253) (lf 7896125284738862252062) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028280) (lf 999881590043754508) (lf 175926223028280) (lf 175926223028280)) (lf 1958091) (lf 3359083))) (node (node (node (lf 1597587) (lf 125353251864628) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1135009369001230394) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 103364831690778) (lf 112713566560397) (lf 112713566560397)) (lf 2056371)) (node (node (lf 81000834017453136196747268) (lf 963857187447488540) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015240155279) (lf 16845865059) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 8560118003799113007142) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 10182836931263069331460) (lf 112156629106716) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416516248) (lf 1022424878693253158) (lf 12416516248) (lf 12416516248)) (lf 107598678076773038304280612) (lf 3440961)) (node (node (lf 122608365609119) (lf 837764095133827116) (lf 122608365609119) (lf 122608365609119)) (node (lf 125907840311491) (lf 999906878811570188) (lf 125907840311491) (lf 125907840311491)) (lf 1941709) (lf 3219847))) (node (node (node (lf 1171591) (lf 112159246516300) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 927853679867445324) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 103365905481776) (lf 114912858300559) (lf 114912858300559)) (lf 8121147495)) (node (node (lf 113810124972175) (lf 1035922479140667420) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 124809469067276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 140750106329144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 3825410071) (lf 117655797940252) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 124807724630084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 135805324288199) (lf 3211601)) (node (node (lf 88521290481808) (lf 837765192497971246) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 7010555459613533536270) (lf 127007486173379) (lf 127007486173379)) (lf 2089199) (lf 95666571690012))) (node (node (node (lf 1384583) (lf 126452763508832) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786243596) (lf 963883576398102606) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092016033906830) (lf 127555966599272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2072827)) (node (node (lf 5435957261) (lf 102258474123292) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 103364160151574) (lf 12550824099) (lf 12550824099)) (node (lf 1024097) (lf 999913479639531588) (lf 1024097) (lf 1024097)) (lf 3195173)) (node (node (lf 32437673631771) (lf 1144052852273938460) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705567) (lf 124809469526084) (lf 69823216705567) (lf 69823216705567)) (lf 1049465172316979368) (lf 3473755)) (node (node (lf 55528894308389) (lf 963872580610506804) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 103364831641620) (lf 5973352521) (lf 5973352521)) (lf 15906709681) (lf 86870344859678)))) (node (node (node (node (lf 286739) (lf 95666572099630) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 1144016568389730362) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 999890386807996438) (lf 13893198019) (lf 13893198019)) (lf 679987)) (node (node (lf 13624254603) (lf 1144040758250029158) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1135033558256894048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 846773497975144484) (lf 14161584277) (lf 14161584277)) (lf 9445881521099734106334)) (node (node (lf 14161191059) (lf 1144016568389681180) (lf 14161191059) (lf 14161191059)) (node (lf 16577257623) (lf 16846143648) (lf 16577257623) (lf 16577257623)) (lf 1859683) (lf 3211577)) (node (node (lf 34636696870935) (lf 1035914782559698974) (lf 34636696870935) (lf 34636696870935)) (node (lf 4765294659) (lf 792721504743063564) (lf 4765294659) (lf 4765294659)) (lf 2056395) (lf 3482023))) (node (node (node (lf 106501) (lf 139646903238708) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 1035940071326974016) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 972865490777735194) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9224480056518695862450)) (node (node (lf 918813498284261508) (lf 86869471903772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 1022401787203895308) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110882003) (lf 8560118009296671146032) (lf 122610110882003) (lf 122610110882003)) (lf 3227913)) (node (node (lf 10256524826167014998022) (lf 1135019264605519900) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414164371814629402) (lf 1022418282294476848) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 128108474179749) (lf 3178821)) (node (node (lf 105014032031887) (lf 963864884700430380) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369609413) (lf 720657313769357326) (lf 15369609413) (lf 15369609413)) (lf 15906676909) (lf 3441021))) (node (node (node (lf 139271) (lf 112159112495180) (lf 139271) (lf 139271)) (node (lf 12550774955) (lf 963882478497087564) (lf 12550774955) (lf 12550774955)) (node (lf 122609439695047) (lf 140749300826160) (lf 122609439695047) (lf 122609439695047)) (lf 7986798679)) (node (node (lf 113811198697611) (lf 95661001654300) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526737) (lf 124805308334094) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 1153040264211398712) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 5973155865) (lf 126450683084828) (lf 5973155865) (lf 5973155865)) (node (lf 16912982202) (lf 14899708003) (lf 16912982202) (lf 16912982202)) (lf 9076870068535266394278) (lf 3359063)) (node (node (lf 88521290481808) (lf 1144009971319963694) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 999900281875922958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911055) (lf 9060220956))) (node (node (node (lf 1384581) (lf 138547391594592) (lf 1384581) (lf 1384581)) (node (lf 103915460059301) (lf 1135020364117311566) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 122058542678078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 208915598835820)) (node (node (lf 11879456911) (lf 117653515960348) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 124805308432410) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1024029) (lf 3162407)) (node (node (lf 2080595987) (lf 9297933719155262193694) (lf 2080595987) (lf 2080595987)) (node (lf 17114325179) (lf 140752723689542) (lf 17114325179) (lf 17114325179)) (lf 892971) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 963882476215304244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 122056529313812) (lf 14027399367) (lf 14027399367)) (lf 17248886993) (lf 1134993976576671774)))) (node (node (node (node (lf 1335429) (lf 1135002772535476270) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9298086856935755857978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996941) (lf 122058408378390) (lf 5167996941) (lf 5167996941)) (lf 2007251)) (node (node (lf 11476885643) (lf 1144052852743716988) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 1144052852273938528) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443285653) (lf 846777896021721124) (lf 16443285653) (lf 16443285653)) (lf 17249067261)) (node (node (lf 12013756563) (lf 6442975260) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 103365099675684) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 811043) (lf 3391803)) (node (node (lf 88521357615247) (lf 9298185920734395400222) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 122056529248268) (lf 14161600707) (lf 14161600707)) (lf 8389501029) (lf 3539315))) (node (node (node (lf 1155205) (lf 1135009369605242938) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 125351037239360) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 1153018271965249562) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566565)) (node (node (lf 1171471) (lf 94561490010140) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1022413881831981068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 1153030368069730352) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 14429659287) (lf 1026933971449659420) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 1022431476434206768) (lf 105016045559963) (lf 105016045559963)) (lf 9003056068993060733092) (lf 3162439)) (node (node (lf 122608365592727) (lf 1135001672419639340) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630687948871) (lf 792721504877281294) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 3383707))) (node (node (node (lf 335889) (lf 1135020364721520718) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 1035940071327137868) (lf 11745452171) (lf 11745452171)) (node (lf 122609439662223) (lf 936849888300892216) (lf 122609439662223) (lf 122609439662223)) (lf 16577781975)) (node (node (lf 7600842263877932630150) (lf 927837185984806940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 1022431474152505358) (lf 11879686313) (lf 11879686313)) (node (lf 12691900403601495359512) (lf 140750643232836) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326229)) (node (node (lf 14563877015) (lf 1035953265466703900) (lf 14563877015) (lf 14563877015)) (node (lf 35738356244527) (lf 17181409379) (lf 35738356244527) (lf 35738356244527)) (lf 66527500755017) (lf 3178841)) (node (node (lf 11208532131) (lf 963865984212058158) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 720658413683654676) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 9060483100))) (node (node (node (lf 1646737) (lf 1035953267547095140) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 1035945568885276758) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 1044943975939375174) (lf 14027448465) (lf 14027448465)) (lf 9445872513900345131196)) (node (node (lf 14026940557) (lf 8053489692) (lf 14026940557) (lf 14026940557)) (node (lf 12416606359) (lf 124805711134758) (lf 12416606359) (lf 12416606359)) (lf 8389238813) (lf 3309863)) (node (node (lf 837756402512576650) (lf 963857187447668766) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819226783) (lf 140752723837016) (lf 12819226783) (lf 12819226783)) (lf 811051) (lf 3457381)) (node (node (lf 8412490009117514285188) (lf 117654187327540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 846777894947979284) (lf 14564270277) (lf 14564270277)) (lf 1153052362330144976) (lf 918828887084204039)))) (node (node (node (node (lf 1204363) (lf 112159112134708) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 102262635233338) (lf 3825541159) (lf 3825541159)) (node (lf 5167947789) (lf 999913476552523798) (lf 5167947789) (lf 5167947789)) (lf 2023635)) (node (node (lf 42334217805837) (lf 837756396002066460) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 9372081021903331885156) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098997070428668052) (lf 6789194543922755797030) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3293443)) (node (node (lf 29139004465171) (lf 138546787123228) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023605) (lf 140752723410980) (lf 66524816023605) (lf 66524816023605)) (lf 1859747) (lf 3522875)) (node (node (lf 105014166282391) (lf 783720899605282860) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953832472922519257092) (lf 846777894411108364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389500973) (lf 3424633))) (node (node (node (lf 122887) (lf 8926462016) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 139646433230912) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551622) (lf 828752502127525924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2072821)) (node (node (lf 81605370651179753903570950) (lf 927836086473162780) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 1022424876948422668) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 140752387964976) (lf 135804653068487) (lf 135804653068487)) (lf 3326221)) (node (node (lf 14429708439) (lf 1144027563506122780) (lf 14429708439) (lf 14429708439)) (node (lf 105015911211163) (lf 1022424879901212728) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118798918) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 9371981911925203976236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 936836692953399310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735119) (lf 3506559))) (node (node (node (lf 598057) (lf 1135024762768031830) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 9371972922318135263308) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 140749837697080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872496543863466164312)) (node (node (lf 1140973581) (lf 1035923578652311580) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 103364025933844) (lf 3959857203) (lf 3959857203)) (node (lf 119311374549144) (lf 17181687996) (lf 119311374549144) (lf 119311374549144)) (lf 3277079)) (node (node (lf 12416458905) (lf 126451891093532) (lf 12416458905) (lf 12416458905)) (node (lf 69823350956079) (lf 124809469476926) (lf 69823350956079) (lf 69823350956079)) (lf 108807751456828358694338600) (lf 3342681)) (node (node (lf 12013854883) (lf 1135002771931267118) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 846761402273316884) (lf 7047028807) (lf 7047028807)) (lf 17248936113) (lf 138547391594524))) (node (node (node (lf 7379454317793767374980) (lf 1144039658134208517) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 1035945570093285462) (lf 103915460010125) (lf 103915460010125)) (node (lf 712787) (lf 1044949473497514064) (lf 712787) (lf 712787)) (lf 210015244697710)) (node (node (lf 7674638256168252850316) (lf 918836583665713180) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 15235252384) (lf 12416508055) (lf 12416508055)) (lf 140202699514015) (lf 3440941)) (node (node (lf 102264984453258) (lf 837756398552432670) (lf 102264984453258) (lf 102264984453258)) (node (lf 1144019321196232862) (lf 1152999579327774732) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1941731) (lf 3506535)) (node (node (lf 1368103) (lf 8053850164) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 828750302433181718) (lf 15638143177) (lf 15638143177)) (lf 1153052362061512880) (lf 1135001673023848492))))) (node (node (node (node (node (lf 155659) (lf 927837189676056622) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 139646433427508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 122056529330198) (lf 13893214411) (lf 13893214411)) (lf 974931)) (node (node (lf 9597722763) (lf 1135033558861054054) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1135032458745249888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 17181687968) (lf 14430134419) (lf 14430134419)) (lf 141304358953183)) (node (node (lf 10134659219) (lf 1035930175722176540) (lf 10134659219) (lf 10134659219)) (node (lf 12013854871) (lf 124808529707088) (lf 12013854871) (lf 12013854871)) (lf 1144036915261587614) (lf 3375413)) (node (node (lf 1946329101) (lf 918821191845249054) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 720660612170072076) (lf 175926223028272) (lf 175926223028272)) (lf 1958059) (lf 3391851))) (node (node (node (lf 1597603) (lf 126452763508788) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 963882476215304256) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 855771900465889306) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 81000834017453136398098436) (lf 86867861291036) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 1022395190134030348) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788998) (lf 140750106181670) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3383707)) (node (node (lf 10268876947) (lf 1026932871938015260) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 1022431475763118118) (lf 1531963) (lf 1531963)) (lf 107598678076771388835266596) (lf 3473729)) (node (node (lf 87421577519247) (lf 94564442964012) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369543875) (lf 1153029266142167052) (lf 15369543875) (lf 15369543875)) (lf 1941677) (lf 3375485))) (node (node (node (lf 1237127) (lf 1026932874152804428) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 927853681478058060) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945543) (lf 855780696961564720) (lf 122609573945543) (lf 122609573945543)) (lf 8121147479)) (node (node (lf 113811198713999) (lf 94566053412892) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908654132681310224) (lf 1044959917515800588) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076770979996205891734) (lf 7969885253729721565240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 5972893719) (lf 1135024762163740700) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 108864268427334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108608413863) (lf 3244369)) (node (node (lf 88521290481808) (lf 837765194645454894) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023044291) (lf 7674638246268285353998) (lf 127008023044291) (lf 127008023044291)) (lf 1958095) (lf 8925904924))) (node (node (node (lf 1646727) (lf 126452897726560) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 9298122896727891165262) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 17181409440) (lf 1712209) (lf 1712209)) (lf 2089211)) (node (node (lf 5436219409) (lf 4295393308) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1022424877619511318) (lf 12550824083) (lf 12550824083)) (node (lf 794653) (lf 1153035866970128452) (lf 794653) (lf 794653)) (lf 3260709)) (node (node (lf 2080612379) (lf 6420241643651337650206) (lf 2080612379) (lf 2080612379)) (node (lf 69823216607263) (lf 1044959921273897028) (lf 69823216607263) (lf 69823216607263)) (lf 909421) (lf 3490139)) (node (node (lf 55528894341157) (lf 102261024309300) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 855771900063236116) (lf 7047094345) (lf 7047094345)) (lf 17248919761) (lf 1026907585385365534)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026916381478387758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 918836585008037946) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 999895884366217238) (lf 13893197963) (lf 13893197963)) (lf 13651122103079349665842)) (node (node (lf 10403045515) (lf 138547391594616) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1144040757645852768) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 7010555471708161441828) (lf 16443449541) (lf 16443449541)) (lf 9445881521099734106302)) (node (node (lf 10403111059) (lf 112155286831132) (lf 10403111059) (lf 10403111059)) (node (lf 855785096216887446) (lf 127558583844968) (lf 855785096216887446) (lf 855785096216887446)) (lf 827491) (lf 3277113)) (node (node (lf 34636696870927) (lf 86869472444446) (lf 34636696870927) (lf 34636696870927)) (node (lf 13356277955) (lf 828750301762093068) (lf 13356277955) (lf 13356277955)) (lf 2056363) (lf 3359091))) (node (node (node (lf 172037) (lf 102263507386426) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 1144026463994478656) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 122056529362970) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389599349)) (node (node (lf 7527046280383705464964) (lf 1134993975837704220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 124805308317708) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 140750106263600) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 1144026463994478620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414164371814563866) (lf 103365904982064) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9003074085041039229124) (lf 3195205)) (node (node (lf 122606218076303) (lf 1026915279752134700) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 720658413281001486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980484301) (lf 3473789))) (node (node (node (lf 204807) (lf 963883579015348302) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 9298122895628379537484) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 103366442352696) (lf 113813078204559) (lf 113813078204559)) (lf 17114783975)) (node (node (lf 113811198828687) (lf 837765192095219740) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 1022413881966198798) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 140752388030520) (lf 53332287348809) (lf 53332287348809)) (lf 3227925)) (node (node (lf 10268893333) (lf 8053850140) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 15235530940) (lf 138551150198956) (lf 138551150198956)) (lf 9076870067985174806694) (lf 3424599)) (node (node (lf 10805772432) (lf 918829987938271278) (lf 10805772432) (lf 10805772432)) (node (lf 8486466154191170060422) (lf 1153022669206519822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911023) (lf 112159246352412))) (node (node (node (lf 1646725) (lf 138547525812320) (lf 1646725) (lf 1646725)) (node (lf 103915460059277) (lf 1144027563506270286) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 1044939577892864062) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 141304224719037)) (node (node (lf 14026940559) (lf 6442876956) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 103364428587034) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8389402701) (lf 3211559)) (node (node (lf 3959676955) (lf 9371720695450234617886) (lf 3959676955) (lf 3959676955)) (node (lf 105015911243935) (lf 124809469624400) (lf 105015911243935) (lf 105015911243935)) (lf 909411) (lf 3514795)) (node (node (lf 125905692565667) (lf 112156629106740) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 140748226986004) (lf 14564270279) (lf 14564270279)) (lf 17248886961) (lf 1144001175697211422)))) (node (node (node (node (lf 1597573) (lf 1144009971790233646) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 963872581281824826) (lf 1384489) (lf 1384489)) (node (lf 5436448837) (lf 140750106050582) (lf 5436448837) (lf 5436448837)) (lf 2007219)) (node (node (lf 13624369291) (lf 774706000279355420) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 9298194966416557129828) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154915823812) (lf 8560118002699601379364) (lf 134154915823812) (lf 134154915823812)) (lf 17249059068)) (node (node (lf 14161240211) (lf 125351036977180) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287171734) (lf 1022421580024102948) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1876195) (lf 3440955)) (node (node (lf 105014166282395) (lf 9371972897029367824414) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161633475) (lf 140748226920460) (lf 14161633475) (lf 14161633475)) (lf 7315693645) (lf 3252619))) (node (node (node (lf 1220741) (lf 1144016568860000314) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 126450683084864) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027648652) (lf 846777895350632474) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8389566517)) (node (node (lf 43433863553039) (lf 837764092583575580) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1022418279878557708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 999913478297354288) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 10671546515) (lf 1035941170838618140) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648939) (lf 1022435874480783408) (lf 103916399648939) (lf 103916399648939)) (lf 9003074083391570215076) (lf 3211591)) (node (node (lf 122608365592719) (lf 1144008871808598060) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 828750301896310798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735143) (lf 3408255))) (node (node (node (lf 598033) (lf 117656670437462) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 112158239883340) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 972878685319921720) (lf 131405532684431) (lf 131405532684431)) (lf 2023655)) (node (node (lf 7600842271574581174406) (lf 963865983540641820) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879686289) (lf 124809469083662) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 140750777450566) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162391)) (node (node (lf 10805780629) (lf 125352379449372) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244511) (lf 17181728956) (lf 35738356244511) (lf 35738356244511)) (lf 66527500754985) (lf 3211609)) (node (node (lf 11476967587) (lf 9298122879135705120814) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 999881590580625428) (lf 4899528773) (lf 4899528773)) (lf 17248936169) (lf 125353251864604))) (node (node (node (lf 1384601) (lf 1035953267681312868) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 117655798022230) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432081) (lf 140750777221190) (lf 14027432081) (lf 14027432081)) (lf 1153060609606975676)) (node (node (lf 11879587985) (lf 138546787024924) (lf 11879587985) (lf 11879587985)) (node (lf 12819308711) (lf 124806382223408) (lf 12819308711) (lf 12819308711)) (lf 140202699579599) (lf 3326247)) (node (node (lf 86871821664394) (lf 86867861471262) (lf 86871821664394) (lf 86871821664394)) (node (lf 17114325167) (lf 140753059471464) (lf 17114325167) (lf 17114325167)) (lf 614443) (lf 3408231)) (node (node (lf 1026913085091496068) (lf 117655797940276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 855787293226024980) (lf 15638012101) (lf 15638012101)) (lf 1153052362330144944) (lf 1026915281966759980)))) (node (node (node (node (lf 1335435) (lf 113258623778868) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1135009369001033786) (lf 7046766631) (lf 7046766631)) (node (lf 7315496973) (lf 1044957169407819798) (lf 7315496973) (lf 7315496973)) (lf 2023603)) (node (node (lf 80999653353768227677749252) (lf 86865713807388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 1144040757646000230) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154513055892) (lf 8560081975002093977638) (lf 134154513055892) (lf 134154513055892)) (lf 3326211)) (node (node (lf 83417800140907063963435012) (lf 139646432968732) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 1022413883576811558) (lf 66524816023577) (lf 66524816023577)) (lf 1876069) (lf 3350935)) (node (node (lf 122606352326807) (lf 94564442865708) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940559313576148996) (lf 999900281741705228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315497005) (lf 3449251))) (node (node (node (lf 188423) (lf 138547391594560) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 1144039658134208576) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 103365100175396) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007269)) (node (node (lf 81605370723237347941498886) (lf 963864884028997660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 1022425976460066828) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 1153049059767681072) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 117654187327516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029098) (lf 140752723574840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 108203214782563847118798886) (lf 3457359)) (node (node (lf 8191210140627843104910) (lf 1135001672419835948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 972865489972428814) (lf 118211393167559) (lf 118211393167559)) (lf 8523735087) (lf 3539327))) (node (node (node (lf 79791760605869320014184452) (lf 1144031962022789206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 9371981929517390020684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781587041621250719886) (lf 104466222415934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13872496543863466164280)) (node (node (lf 3288473615) (lf 95665565057052) (lf 3288473615) (lf 3288473615)) (node (lf 1532083) (lf 1022424877485293588) (lf 1532083) (lf 1532083)) (node (lf 679963) (lf 140753059151976) (lf 679963) (lf 679963)) (lf 3293463)) (node (node (lf 14563942553) (lf 1144040757645852700) (lf 14563942553) (lf 14563942553)) (node (lf 69823350956063) (lf 1022425980218163268) (lf 69823350956063) (lf 69823350956063)) (lf 15638257893) (lf 3359067)) (node (node (lf 12013887651) (lf 1144009971320225838) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 738678309751390228) (lf 5436416069) (lf 5436416069)) (lf 16040730801) (lf 138547525812252))) (node (node (node (lf 1138699) (lf 1144039658604183652) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 1135024762164019286) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761491) (lf 122060287508568) (lf 1761491) (lf 1761491)) (lf 1720444884563640382)) (node (node (lf 1204243) (lf 927843783054671900) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 16845865120) (lf 16577405095) (lf 16577405095)) (lf 139652943757518) (lf 3457325)) (node (node (lf 837756402512576650) (lf 8412553054010376405022) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356228145) (lf 720657313635139596) (lf 35738356228145) (lf 35738356228145)) (lf 1941707) (lf 3211625)) (node (node (lf 10846892702916925472774) (lf 138546787385396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 103364831658006) (lf 1663051) (lf 1663051)) (lf 1153051262549885104) (lf 1144008872278605868))))) (node (node (node (node (node (lf 286731) (lf 963865986829303854) (lf 286731) (lf 286731)) (node (lf 11745435815) (lf 918836583665762362) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 140748227002390) (lf 13758980291) (lf 13758980291)) (lf 974899)) (node (node (lf 10403029131) (lf 1135033558995271782) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 1144039658134208608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 140753058922600) (lf 14564352197) (lf 14564352197)) (lf 141304358887647)) (node (node (lf 10403094675) (lf 102262634922012) (lf 10403094675) (lf 10403094675)) (node (lf 12819161239) (lf 124809066578008) (lf 12819161239) (lf 12819161239)) (lf 6510288977) (lf 3424565)) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 6789095450437302304780) (lf 175926222979120) (lf 175926222979120)) (lf 1859787) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 8926462004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 112156629106752) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 882793498230161434) (lf 130306155323533) (lf 130306155323533)) (lf 1859763)) (node (node (lf 112711552835723) (lf 1026907583170199580) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 1022398488668962828) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 999913477626265638) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178761)) (node (node (lf 83572884127876) (lf 1035940071326973980) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 1022435873809694758) (lf 32439015923739) (lf 32439015923739)) (lf 130307766132901) (lf 3522881)) (node (node (lf 105014032031895) (lf 918828888426643500) (lf 105014032031895) (lf 105014032031895)) (node (lf 13758963909) (lf 999913475881435148) (lf 13758963909) (lf 13758963909)) (lf 16980484325) (lf 3391869))) (node (node (node (lf 1368199) (lf 1026932871938015239) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 9298086866831360507980) (lf 11745468587) (lf 11745468587)) (node (lf 114912858267791) (lf 936845490254381104) (lf 114912858267791) (lf 114912858267791)) (lf 8523800679)) (node (node (lf 96217938911371) (lf 1135001672419213340) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215908654132547092496) (lf 140752723214348) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9076798002144061472918) (lf 1153030368606601272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223)) (node (node (lf 3825410069) (lf 1144031961552699420) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 114361826566224) (lf 139100906021037) (lf 139100906021037)) (lf 131407143297191) (lf 3260753)) (node (node (lf 10805821592) (lf 9371783754641110941742) (lf 10805821592) (lf 10805821592)) (node (lf 127008023109831) (lf 1153018271159943182) (lf 127008023109831) (lf 127008023109831)) (lf 1958063) (lf 9060122652))) (node (node (node (lf 1187973) (lf 8926462048) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 1035941170838765646) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 936853186835775550) (lf 53331750412365) (lf 53331750412365)) (lf 2056379)) (node (node (lf 9731956877) (lf 112155286732828) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 124809469149206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1024077) (lf 140752388145222) (lf 1024077) (lf 1024077)) (lf 3309861)) (node (node (lf 1946378251) (lf 6862963501421172195358) (lf 1946378251) (lf 1946378251)) (node (lf 12819325103) (lf 140752723673156) (lf 12819325103) (lf 12819325103)) (lf 893027) (lf 3539291)) (node (node (lf 88253503491431971867082756) (lf 1135009369000722484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 882793497827508244) (lf 7047159881) (lf 7047159881)) (lf 17248919729) (lf 1035914784774340638)))) (node (node (node (node (lf 1138821) (lf 1035923580733145134) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 9298077849736501100602) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1153018271696814102) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023669)) (node (node (lf 11476787339) (lf 139646903238776) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 138546787582048) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564237461) (lf 8560081973902582349860) (lf 14564237461) (lf 14564237461)) (lf 9445881521099733975230)) (node (node (lf 12013723795) (lf 113254932676636) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270054) (lf 17181728928) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 843875) (lf 3309881)) (node (node (lf 34636696838159) (lf 1134993975838244894) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624713411) (lf 103364831576076) (lf 13624713411) (lf 13624713411)) (lf 1663147) (lf 3391859))) (node (node (node (lf 303109) (lf 1026922978548154426) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 113256140750912) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 140748227035162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121131109)) (node (node (lf 918828891447050372) (lf 1144001175226662940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 1022407284762116108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881991) (lf 1153025970023153712) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 10256777027746147745798) (lf 963883575726948380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414162721943142426) (lf 855780692867924016) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074085041039229092) (lf 3293509)) (node (node (lf 122608365592731) (lf 1035922479141093420) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 999881590177972238) (lf 1630279) (lf 1630279)) (lf 16980484269) (lf 3539325))) (node (node (node (lf 204805) (lf 113258623926350) (lf 204805) (lf 204805)) (node (lf 11745452195) (lf 9371909871923351961676) (lf 11745452195) (lf 11745452195)) (node (lf 122609439694991) (lf 855785095008075832) (lf 122609439694991) (lf 122609439694991)) (lf 17114783959)) (node (node (lf 6420178585566483398790) (lf 95661806960668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 103363623280654) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 122058542907454) (lf 66526963769431) (lf 66526963769431)) (lf 3277077)) (node (node (lf 10805780631) (lf 138546787385372) (lf 10805780631) (lf 10805780631)) (node (lf 16912982188) (lf 127555966140515) (lf 16912982188) (lf 16912982188)) (lf 1908841) (lf 3473751)) (node (node (lf 1335331) (lf 927837187193028654) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 140750105985038) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718415) (lf 113258757996572))) (node (node (node (lf 1253521) (lf 139646903238752) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 1144027563506466894) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 140750240350270) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 141304224653501)) (node (node (lf 10805715085) (lf 125351036878876) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 1022424877887946778) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6510190621) (lf 3227943)) (node (node (lf 102815008776339) (lf 783713203023888414) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 1044959922079203408) (lf 140200551866543) (lf 140200551866543)) (lf 909387) (lf 3391845)) (node (node (lf 125905692598437) (lf 1026932871938015284) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 846773496901402644) (lf 15638012103) (lf 15638012103)) (lf 15638077617) (lf 94566925893676)))) (node (node (node (node (lf 1138823) (lf 102263507337268) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1026922976333529146) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 999906879482658838) (lf 44535388872717) (lf 44535388872717)) (lf 2056439)) (node (node (lf 7453250302387237781643) (lf 783713199668314140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9371981942711529554020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761350267028) (lf 140750106165284) (lf 118761350267028) (lf 118761350267028)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 126450682822684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989973884518550) (lf 1022424878559035428) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1892579) (lf 3473723)) (node (node (lf 122606352326811) (lf 1035914783767707678) (lf 122606352326811) (lf 122606352326811)) (node (lf 8338874188302428700867) (lf 846773496364531724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693613) (lf 3375481))) (node (node (node (lf 1351813) (lf 8926265408) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 8053850176) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 855787293628678170) (lf 1695823) (lf 1695823)) (lf 7852564533)) (node (node (lf 43433863667727) (lf 94562295316508) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 103363489062924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 1153035865627951152) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 118208171532435) (lf 113257751363612) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399648923) (lf 124809469362224) (lf 103916399648923) (lf 103916399648923)) (lf 1892455) (lf 3260743)) (node (node (lf 7010483411371519295630) (lf 9371972904725949218860) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217785703672605851654) (lf 103364831592462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449927759) (lf 3441023))) (node (node (node (lf 335897) (lf 1026938371710943318) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1135019264605683788) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 122058140024888) (lf 131406606491791) (lf 131406606491791)) (lf 2023639)) (node (node (lf 7600842271574514024582) (lf 95663954444316) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 797232803100295312) (lf 140752723230734) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384969) (lf 140751448539216) (lf 14564384969) (lf 14564384969)) (lf 3211543)) (node (node (lf 12416393365) (lf 1135032458745249820) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 17181925564) (lf 69823350956091) (lf 69823350956091)) (lf 66527500738601) (lf 3227993)) (node (node (lf 12013838499) (lf 1026916379263762478) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 720660612706942996) (lf 5436416071) (lf 5436416071)) (lf 16040927409) (lf 125351036682247))) (node (node (node (lf 1646745) (lf 125353252028516) (lf 1646745) (lf 1646745)) (node (lf 130304812916909) (lf 1135024762163822678) (lf 130304812916909) (lf 130304812916909)) (node (lf 941365585509941392) (lf 972891879459455056) (lf 941365585509941392) (lf 941365585509941392)) (lf 1139548161054703804)) (node (node (lf 14027071633) (lf 139646432870428) (lf 14027071633) (lf 14027071633)) (node (lf 12819308695) (lf 124806919094328) (lf 12819308695) (lf 12819308695)) (lf 122609976598687) (lf 3375405)) (node (node (lf 102265185853586) (lf 1144001175226843166) (lf 102265185853586) (lf 102265185853586)) (node (lf 17114325151) (lf 720654015100207116) (lf 17114325151) (lf 17114325151)) (lf 13355938164704931299370) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 125351037239348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 140750106034196) (lf 14564335817) (lf 14564335817)) (lf 1071986469257216176) (lf 1026915279751708679)))) (node (node (node (node (lf 1597579) (lf 117656670355508) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1144016568389992506) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 792721505682587674) (lf 114912724082885) (lf 114912724082885)) (lf 2056419)) (node (node (lf 81000833945388945089052676) (lf 918821190502694940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 9372081023002843512934) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154915709076) (lf 1153018272770555942) (lf 134154915709076) (lf 134154915709076)) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 927853678659469340) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511056563710483300376) (lf 1022418281623388198) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 57731139018789) (lf 3375425)) (node (node (lf 105014166282383) (lf 1135001672419278892) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940561512800755716) (lf 855787292689154060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1941733) (lf 3473785))) (node (node (node (lf 319495) (lf 139646903238720) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1144040757645852736) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 140748495519780) (lf 114912858300615) (lf 114912858300615)) (lf 2023543)) (node (node (lf 81605370723245044590043142) (lf 94564442800156) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416622125) (lf 1022431474018287628) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571270) (lf 855787295641944120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 1253401) (lf 1026938369496236060) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 104466221916222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 108203214782563297027211302) (lf 3490127)) (node (node (lf 8191210140627843072142) (lf 1144008871808794668) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023060679) (lf 122056529264654) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 86870478536732))) (node (node (node (lf 1187975) (lf 125353251864672) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 1135019264605880396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297806) (lf 108864268927046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872496543863466033208)) (node (node (lf 5435957263) (lf 1135002771930857500) (lf 5435957263) (lf 5435957263)) (node (lf 1466531) (lf 140752723279892) (lf 1466531) (lf 1466531)) (node (lf 190221015138330) (lf 1153040264614051902) (lf 190221015138330) (lf 190221015138330)) (lf 3326231)) (node (node (lf 14564139161) (lf 138546787581980) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 1022431477776384068) (lf 34638576082975) (lf 34638576082975)) (lf 15638257833) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 9371972905825460846638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 792721505279934484) (lf 5973286981) (lf 5973286981)) (lf 17248919785) (lf 139647037456412))) (node (node (node (lf 1006739467) (lf 1144039658134208519) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 1144031961552978006) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728707) (lf 1044953871544025176) (lf 1728707) (lf 1728707)) (lf 210015244697662)) (node (node (lf 1543675923) (lf 963872580610506780) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 124807321747518) (lf 16577405079) (lf 16577405079)) (lf 122609909481630) (lf 3457327)) (node (node (lf 15944730714125) (lf 837756400163045406) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047669808) (lf 6789068428839538032652) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941675) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 139646433230900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 855771900197453846) (lf 5302231115) (lf 5302231115)) (lf 974965) (lf 95666437521454))))) (node (node (node (node (node (lf 548875) (lf 95666437881902) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 102261024358458) (lf 15503532199) (lf 15503532199)) (node (lf 13758980235) (lf 999889287296352278) (lf 13758980235) (lf 13758980235)) (lf 811059)) (node (node (lf 11476770955) (lf 1144040758115811430) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 126451891093600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 6789194542823244169252) (lf 14564352149) (lf 14564352149)) (lf 141304358756543)) (node (node (lf 12013707411) (lf 1135009369000722460) (lf 12013707411) (lf 12013707411)) (node (lf 16577454231) (lf 15235530912) (lf 16577454231) (lf 16577454231)) (lf 193520556769360) (lf 3473717)) (node (node (lf 17044242358287) (lf 1026907583170740254) (lf 17044242358287) (lf 17044242358287)) (node (lf 1597507) (lf 846761401736445964) (lf 1597507) (lf 1597507)) (lf 1859755) (lf 3285391))) (node (node (node (lf 1089541) (lf 138547391594548) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 1026932871938015296) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 936836693758705690) (lf 130305886822541) (lf 130305886822541)) (lf 1728691)) (node (node (lf 774698310208405636) (lf 1035914782559158300) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 1022399588180606988) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419007622332438) (lf 999900284157624368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211529)) (node (node (lf 1237015) (lf 112158239719452) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 140752723427366) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 134705812644005) (lf 3547567)) (node (node (lf 122606218076311) (lf 927836087681400876) (lf 122606218076311) (lf 122606218076311)) (node (lf 125907840344261) (lf 1153035863212032012) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 3416479))) (node (node (node (lf 1630343) (lf 1035940073407561804) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 963882476886474828) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945487) (lf 122057603153968) (lf 122609573945487) (lf 122609573945487)) (lf 8523800663)) (node (node (lf 113810124955787) (lf 1144008871808172060) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524526761) (lf 1022399588314824718) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 8560262128882793775160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773)) (node (node (lf 5972893717) (lf 125351037239324) (lf 5972893717) (lf 5972893717)) (node (lf 12685099180) (lf 118759873077336) (lf 12685099180) (lf 12685099180)) (lf 9076870068535266394310) (lf 3342673)) (node (node (lf 10805821584) (lf 95663954591790) (lf 10805821584) (lf 10805821584)) (node (lf 7896134315035445444742) (lf 7010591488410552565774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114718439) (lf 102263641554972))) (node (node (node (lf 1253509) (lf 9060679776) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 113257751511118) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 972881983854805054) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072701)) (node (node (lf 10805715087) (lf 113254932578332) (lf 10805715087) (lf 10805715087)) (node (lf 11363446580124630417428) (lf 138003608682518) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 630813) (lf 140752388292696) (lf 630813) (lf 630813)) (lf 3326245)) (node (node (lf 3959660571) (lf 774706003769131038) (lf 3959660571) (lf 3959660571)) (node (lf 12819325087) (lf 124809469542470) (lf 12819325087) (lf 12819325087)) (lf 893003) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 6442975284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 936836693356052500) (lf 13490512069) (lf 13490512069)) (lf 15906513073) (lf 1134993976442454046)))) (node (node (node (node (lf 1204357) (lf 95666438078510) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 927843784262795322) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1153022669743390742) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 13624270987) (lf 139647037456504) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 139646433427552) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449493) (lf 1153018272636338212) (lf 16443449493) (lf 16443449493)) (lf 9408965512754617893054)) (node (node (lf 14161207443) (lf 117653516058652) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270038) (lf 1022413883442593828) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 811075) (lf 3359035)) (node (node (lf 88521357615255) (lf 1144001175227203614) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 855771899526365196) (lf 13624729795) (lf 13624729795)) (lf 9224444023323630321834) (lf 3424627))) (node (node (node (lf 565253) (lf 102263507845178) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 117654187327552) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697804) (lf 846773497304055834) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121131061)) (node (node (lf 918828891648401540) (lf 783720896249823260) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 1022408384273760268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653084887) (lf 1153029268558086192) (lf 135804653084887) (lf 135804653084887)) (lf 3326217)) (node (node (lf 10256777031044682629126) (lf 113256140750876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 1022424879364341808) (lf 105016045559979) (lf 105016045559979)) (lf 8707908163813707907236) (lf 3342661)) (node (node (lf 122606218043535) (lf 94566053838892) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687899719) (lf 720660612304289806) (lf 56630687899719) (lf 56630687899719)) (lf 15906480301) (lf 3359103))) (node (node (node (lf 204817) (lf 113258758144078) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 1026932871938179148) (lf 12550791339) (lf 12550791339)) (node (lf 131406606491847) (lf 882806692772347960) (lf 131406606491847) (lf 131406606491847)) (lf 2089207)) (node (node (lf 7600770206283894702214) (lf 918829986595848220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702673) (lf 1022424877082640398) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438467608) (lf 140750240579646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293461)) (node (node (lf 12416393367) (lf 139646433230876) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 127558584074344) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 3490135)) (node (node (lf 2617548835) (lf 9298086850338686091310) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 999913476015652878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718383) (lf 8926265372))) (node (node (node (lf 1384593) (lf 139647037456480) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 1026938369496318038) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 122059079548998) (lf 14027448525) (lf 14027448525)) (lf 1153060609606975724)) (node (node (lf 11879456909) (lf 126450682724380) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 124805576917028) (lf 12819308723) (lf 12819308723)) (lf 8389402653) (lf 3260711)) (node (node (lf 102815008776331) (lf 837756396002246686) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 124809469689944) (lf 140200551866527) (lf 140200551866527)) (lf 909355) (lf 3424613)) (node (node (lf 774711505958748292) (lf 1035940071326974004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399365) (lf 1153018271562596372) (lf 14027399365) (lf 14027399365)) (lf 17248690353) (lf 94566925991980)))) (node (node (node (node (lf 1204359) (lf 8926003252) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1035930175722487866) (lf 3288670247) (lf 3288670247)) (node (lf 5436448781) (lf 999907978994302998) (lf 5436448781) (lf 5436448781)) (lf 2023651)) (node (node (lf 1155085) (lf 86864908501020) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1144039658134372452) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154915823764) (lf 140752387866660) (lf 134154915823764) (lf 134154915823764)) (lf 3195139)) (node (node (lf 1220629) (lf 8053587996) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1022431475628900388) (lf 1515577) (lf 1515577)) (lf 1859779) (lf 3506491)) (node (node (lf 88521357582479) (lf 1144001175227400222) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1153018271025725452) (lf 1613893) (lf 1613893)) (lf 8389501005) (lf 3408249))) (node (node (node (lf 1613957) (lf 125353251864640) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 138546787385408) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 140750106083354) (lf 44535523106831) (lf 44535523106831)) (lf 16980549861)) (node (node (lf 81604190059559036492267526) (lf 918828887084204060) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 1022421578413490188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 1153040263674527792) (lf 122609976631447) (lf 122609976631447)) (lf 3260685)) (node (node (lf 14429642899) (lf 1135020364117164060) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 103366441852984) (lf 103916399583387) (lf 103916399583387)) (lf 57731273252903) (lf 3293511)) (node (node (lf 8191075032088930599054) (lf 9298194935630231552044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217821732469624815622) (lf 855771899660582926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927727) (lf 3473791))) (node (node (node (lf 598041) (lf 1035945570965700694) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1144026463994642508) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 1044936279357980728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66527500640313)) (node (node (lf 1187857) (lf 1026916379263352860) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 124805308383252) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 140751985410136) (lf 14564384921) (lf 14564384921)) (lf 3227927)) (node (node (lf 14563877013) (lf 1144039658134208540) (lf 14563877013) (lf 14563877013)) (node (lf 35738356146207) (lf 1022424880303865918) (lf 35738356146207) (lf 35738356146207)) (lf 13282128667113555558440) (lf 3277145)) (node (node (lf 11476983971) (lf 95665565466670) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 6789095454835348815892) (lf 5973286983) (lf 5973286983)) (lf 17248936145) (lf 9060679708))) (node (node (node (lf 1646761) (lf 1135032459349426276) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 1144031961552781398) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 122059750637648) (lf 1728595) (lf 1728595)) (lf 2089087)) (node (node (lf 14027202705) (lf 102258876825628) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 12617777251) (lf 16577454265) (lf 16577454265)) (lf 140202699579551) (lf 3391789)) (node (node (lf 102265185853578) (lf 837756396404949022) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551768223) (lf 846754804666581004) (lf 140200551768223) (lf 140200551768223)) (lf 1958125) (lf 3457383)) (node (node (lf 1026915284316102788) (lf 126450683084852) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15638077641) (lf 720660612841160726) (lf 15638077641) (lf 15638077641)) (lf 1153052362329948336) (lf 94566926450732)))) (node (node (node (node (lf 1335443) (lf 8926265396) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 9371972912422530613306) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 828750302701617178) (lf 114912724082829) (lf 114912724082829)) (lf 2056403)) (node (node (lf 81000834017446539126980612) (lf 927828389891653660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1144052852273938552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 7969822193439333613606) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 10182836929063844724740) (lf 963882476215304220) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 103365233893414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 107598678076773038304280644) (lf 3408193)) (node (node (lf 122606352326799) (lf 837764092986343468) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758931139) (lf 140750105968652) (lf 13758931139) (lf 13758931139)) (lf 2072813) (lf 3187075))) (node (node (node (lf 581639) (lf 927853682350473292) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 139646433427520) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 103365234393126) (lf 122609573945547) (lf 122609573945547)) (lf 8523817079)) (node (node (lf 81605370723245044522893318) (lf 1026915279751708700) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622097) (lf 1022435872064864268) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191327264458147414166) (lf 122058408656952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 1677910037) (lf 1035945568885194780) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 107764756799556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 131407277777095) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 95663954493486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118211393151171) (lf 140748226936846) (lf 118211393151171) (lf 118211393151171)) (lf 1958119) (lf 95666437472284))) (node (node (node (lf 1253511) (lf 125353386082400) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292748) (lf 1144026463994839116) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8781650092566125265038) (lf 14899708064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872496542763149099064)) (node (node (lf 3288473613) (lf 1144009971319816220) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 124805308399638) (lf 1466515) (lf 1466515)) (node (lf 794701) (lf 140752388079678) (lf 794701) (lf 794701)) (lf 3178789)) (node (node (lf 1269787) (lf 139646433427484) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1022435875822960708) (lf 69823216705583) (lf 69823216705583)) (lf 15638241481) (lf 3440987)) (node (node (lf 1351717) (lf 9298194936729743179822) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 828750302298963988) (lf 7047028805) (lf 7047028805)) (lf 15906709713) (lf 86870344499230))) (node (node (node (lf 1812045835) (lf 1144039658738401380) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 1035953265466703968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 140751985180760) (lf 1728659) (lf 1728659)) (lf 210015244632126)) (node (node (lf 1812111379) (lf 102261024309276) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 124807724400708) (lf 12819259559) (lf 12819259559)) (lf 139652943757470) (lf 3178801)) (node (node (lf 1946378261) (lf 86867861569566) (lf 1946378261) (lf 1946378261)) (node (lf 1441187619047669808) (lf 720658413146783756) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1958115) (lf 3342697)) (node (node (lf 10847144904496058220550) (lf 1144039658134208564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 630859) (lf 936836693490270230) (lf 630859) (lf 630859)) (lf 958515) (lf 95666571739182))))))
set_option maxRecDepth 524288 in
private def p25456 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110607584411cc510f621e8e65871e0f22731c08f019d39862ca81e304b9397e16d83671b31397628c858703e60a0a72dc2d30e1d396623d84989caf056c0e54e558b86100c22e4be3971e060c5f14e53975e2dd40be8ba89ca3005400b81729c9f170c23785f68e1f170c23885f68d471a8c3874e4d8c6216443344e4b84920a0a6cac35b1b2939261aa8cce8e0f0ba412e87070df71e2437d4e47992a2fd41728cc09c8b019c03281c899e333c41c04e4384863412720c2650b1d38fe0338e3d80ca072a71dcbeb172605f4616473b8f121cea71cc6690f461ebe3d887af0cf11a063d887af0d0138de5c6817d184138d63d686a106fd36566ca86688df3078c37c4e3385b20ba2718c2e90ee31dc43c48706987b00c401a82cb048a0a0a3b7c03518791be631a850b0b2a0af411f852104ba1dbc3cd86f89c4b0af47124e1580b638540514e2f80ca01a416a4e2d8b821a2a715c031006a17cc2c182829c5316fc2a44e27806a00dc61c8c5798ae1474627437d84860b641be83271a4e1c72712c23f0529388e16d830c9c4314046414e1f8f121dc235dc0390f3e1aec05c4e1d8b6614e2354c7930d52016a70dcd59062138660a78078853b0a741084e178ea21b4e3cf86d29c0b0564702478d8f4e1e34305484b886e128442547538ea61b263d086c89c2b1acc3534e1381fa04aa708c043008a0c52707c6350f1f1e6c3c7860a8eab1e4c3aa4e0d8f3e1aea3a6c64909461d3429c47418e821ace3d086b29c1706c41884e0982720c42703c15b1c0b03cc03c4e03869e0c32393c043008a0c4238cc3270e321c9c3dd86809c0303d403c485f90ba217c03c4dff82b237f607a81ca9bf719941a44df981e637de0ac81ca9beb1d543c987429be70b4c03c4df180820ada6f7c87b10fe01e20bbc15d00f105d60bb801902e937b61658deb8b8a0aca6f2c32b1bca137224ec315061a042c0a7813a892b1254308849c9bd30e441c584929bcf0b8c1708d869bcb1c6439387649bc7198c32585c70d15378607981c88e971e6c3a5473d8ed61cf26efc7270e311dde3c487769bbb19ec6edc605064d376669387a29baf06540e24dd5838a2c326b6c50d1ad9374e32285b30cf1374607480ce9b9f0ec429c4dcd846e0c826e5c4bb06293726237845a9b8f0fcc03c46ab8d56016a386c7670e1937162a185608d471a8c37a47858b4217c22bac7850ae91a262e086889b87193434447a58c8e19f234ec69d0f49370616d8d749b7f093c2c74dbd9b0e163a6ddc0cb08b936e61d484289ad309246b44db788f613026dac6130c4e125a3adc7b10eb536ce0388075038536c61e281c69b5f16e433f4dad870636ae3d287a70e3d340e3328d029b53071462f4da7821605ca6d2c25502de36061b38d809b47167c2c74da18c72125a6b4c66505b635a26cfc66505b60d9c19e4cff8cca33fa23ec47d08fe00926cec66506de1a3a6cdc66506d233a26ccc65502720c52262c139097f131430c84be9b2f102c20480249b2b358c6c9c6450b6619ea29ec50d0a7936462018d7a9b1f1a443454d8d86e61a2a6c5c22f045214b23c0c5150a3208423b1c6a30f0215d234fc69f0ec536263d3875c9b0f101c20280248727024c1c981130049361647884e313f11dd63ba87b49b07145c28c80249b03199416d83429aff191c33c4d7d88f6130a6bdc5af1a7d35e628986370b4a14b26bbc0cb049e0dac1594d758caa04e41874d639ac61eba6b9c67b1ae31ebc35187a30cd135be31384c68eeb1e6c3ba4d6d876214f26b5c16b18551d363bb87890e9935a61b3833a9acf059c68fcd1f0d0135960ae83209ac71ec43d146fd8f121bf26b0c6fd0f121eda6afc37b06391aae3c386aa9abb0b7c314810f061d356e1c583c89ab300d411481d103e5042607981ca814f00c413980a6820f042408386289aaf195409d4d558b8a02bc05385a1011209442c74c7d80660b7c09241c78ca6071a63cc4a9095e18a263acc7918fa0f8c63a4c7987ca0f8463c4d538066055403c4d518a2a15142c74d4f83a207ba6a6c1d103e1352e023838f08060f1a6a4c5130a2e0eaa6a3cb0107aa2c0a224c449071e0f1a6a2cd411a860f341e58443071610a26a1c3e707d210a26a0c44919d534fe33282490b1d34f60ae83f91a6d34ee2e48d398806163a69bc045045a01e225cc10502aa049225ac4b9096a18a2642c04707da01e2640cc810d0e321269ac2791a5934ce0828124850334b405485af050134c619881709a5f03b40e04d2d8062029a370c7a10dc134ae0ac81c88e631e7c3984d2987ee01e22b2c5650ad2182c193878f0f361c4a693c7b10e1d349609c81be9a470af41c14d2186be16ec121867f1a3f341c19545238a1618d42ca85229a3b11ec09c84c08a57144c2954d1b8caa18a268cc24106551c963dd83830d431a843924d1785b618a268ac569064d344e28983a90a6534463198d0f8b3219a2686c66505b60cea685c67d0cfe17f42b186689a130ca4683c7b30e231e9c3884d0585b20c9a681c2db049e0cea291c1e30a45340618c838099ff0b6c19e47838aea1ecc3d3878299fb13343218cfb8c5e33e618c865c99ef05ac1954cf5857a33ce2dd835906fe19ec678c71d19df1ec43d74ced8c7219d20e3c5150b96083c2a541c5838a01b40e34ceb871e0f3a674c64f0d1d) (q (ReplayFast.packedGroup 6 0x248278fc0f31a55371e01b8dc69e3b190c26684a29e3718b431f865b0f3a1e5470f8cef0a3e158c33d46f78dee0dfa622c0db18893c660aa83209e2f020405c4bb181ba2ec278ac6d702513c4e10b82009e23194c2a54f0f839e07fa786c06d06413c2e547854f15093c2624084c08eff19146c987750efd3c1e31384c08f630f9c3d84f058e5e1ed266ec26f03e1332666e8cc906f632da253c3ad094d3c0e33282db1a353ba616d8ee89aab35541594f0181da02ba77fc0e701a53bf636486d49df717242c74ef9810a05ca77bc08b02e53bd62dd867a9de7061c5db46f78dee1c7a778c2db061d3bbe11086aa9dbb0b6c1b48edd1dbd3bb616d836906793bae35b86cc86530b641944ee986ca093c1a14ee78c7e19f2772c20f06291d063a0809e9dc7042c09d4ee186ae08fc14b4edf8c9e0da43454edd8b060d0a76dc24319ed0f162e48651078a151a76cc1e30c6a148276bc3631dab16ec33f47898c9e173c3c44ed385ba0842768c24505093b3e12282b29d9b09142c74ecb83c60ba2764cd970b1d3b1e6b1867c9d8b020c0124ec38ca21522661c5bd19853b0612a833e852f02d42de82968d5b1ab43d14ebf8d521afa75ec06f00e6070a75dc07103913ae624b84950c760eaa75bc57309b93ad623d84969d670e7c2494eb182c20ca2757cc5f18d230ac756c33102e909ee13d858e9d5717442c74ea98e5e1c4a753c24906753a961ad867c9d47023406a4ea184a6095423e4cc5810e34b2607ccc50942303a74fc4c90cb13a760ea81ee9d370e2c1e34c7f98fe151a74cc5c70c960fac1fc85469d2f11ec2494e958d3e1ee46e94e9387321c6c02d4e918b4a18dc3374e8f8c5a147a746c7a108b531fe397854d0cb131ce63f8c73094230121d3c5a7074e14aa745c24f056d38762d28e1c9d13022c0664e878d3a1e5a742c15d09b13a0e316854f0cb51de6397875e8ee7100423c87730ef2362439e874f09ba10ec0c384a69d031d2c3af4e7f82aa049273ec24f067539ee04580d49c0b169c7024e71820e049272ec6970d79387631b852a9b73169c6dc4e158116033a709c5a70c7638161d4852a9b9f03ac0694d8f8b5619ba6c6c0f50385357e11881f6858b1a9c38082c49aab039c03c4d4f899a19626a2c74b0945330e11f857488b3160422c4c9f993e14dc66147b187160f2a3d3c0291c291e860208e708f3f144c72e474d8a1a1d3224ece1109391e6e0188d548f3300d46a7428180620a023c9c6491b9d1e461118d5e8f17011c6a2453b8a1a14ea3c4c6631b191e1e01d8e128eff143470e429d808a0a723bec2371c091db63318d8e8a3f142c28f411b8056046a29cc50d0a71079e01681e683d300b40f441e5805a07921ccc02f07310e6e017839a813f00a404f40a18052028204dc02901350276014809c814700a4051412d807604b2095c03b025504be01d812e825300ec094411f8056047a05bc039016d02ee01c80ba817300e405c40bf807202fa05ec039017907f601e81fc83ff00f40ff41fb807a07ea101c03d040504860158120873b00bc1ce4201807a080208ec02b02390ed601f83b4876f00fc1db43b3807e0eca1dcc03f07711bde3d386f68ed71e9c3b646ad8f621ab23a4c7b10e911bbe3c386ee8dc71e1c37146b78f0e1ada360c7870d811d163c387448e6b1e1c39a46ed8f261bb236bc7930dad1b2e3c986ca8e9f1dac3a745758f1215d2397c79b0f311c163cd87048e371c6c39747678e361dfa3acc71b0eb11d1e38d87468e731c6c39c472b8ece1df2380c7670e011bc63b386f08dcb1d9c37246978f421a5a374c7a10e551a563cf86948d5f1e7c374460b8f22182a356c78b0c15016e357805a8d4f1ab402d46a58d4e016a34dc6a500b5002e34d800a8d331a6400546978d2e002a73cc35f1a3f16ec0b382431a3d39de1b0816b0652182419585730c0a15bc33d875d8f661e9c3ae84dc8a43142c2904e65808e399221ec0470879398e0208e629cb7168c72d4e2d8cc638b26e8c0411ba138a628a8e289cab11bc72a4e4f8b42393a6f6c2451bd91a2633186889b87198c6e14d578086355a053c0ef014d33b63308cec9b17144c6c54d5b808e356a6bbc5d11aed39d62dc8d7e9a83011c6a04449808e11226a6c2291a9912e601984b89a6700cc6994d35810a34d2108c04504210f2e02383ca879f011c1e743c9808e0f221e3c047078d0f3602383cc99d7011c675468d8cc61a32345c6630d151a3e331868e99d3198c67441f1806a07c21a1c665068519ce3308672815b00c405640a9806202a20eec51903b90e5628b8394824b00cc09240d18082034206ac04101a9152e28a854a8277010c09d40d38082034a066c0410199033e02080ce815700c405540af806202ba296c5130a5914c628985308a9314542a445478a2a151a0f7c03503dd07de01a81f683e700d40f941f5806a07d21d5c03707550cee332833a867b199419e433f8cca0cfa1a0c665068114be289852e8a67144c29946758cc219d2338c6610ce119be330866e888301042204c3d8b4630f23c0c0450f01352601b8d488d2b1a540054e7381c63142738c0cd011a39be047858e87230f2c28b83910c5139b65bf8bd102fa2fda735c629022a39a2240c48109060092734c5870b0a02546c14e0b9c160c32733c0210032103229dc5b30a75) (ReplayFast.packedGroup 6 0x17d24f6cb030b0a144c28a842915fe104c4f68319144e153c51449ef8afe057419082370be927b6289851513de153c4f6500b96061614289851900ea01dc1fc83f1064207cc585842915fe2bd4577851d0826289c18c89ec9fef3fdc5824fe98c2e18947f450098a26146411a81f2a00f0b4c2fb50059b1e3522801c06500de03c407b879ea003145428b84ad07953ffe14782c086fb0d441be47c58f861f1403c47c18f7e1f0403c4ffd80de01cc0e58b0c9ff30fbc1d54fcf9f9e0d1430785ad0cde1a442718ff89ff7041424d4ff98a12144c28a895f11e2241448b895312b20d5416c86350c8a364c3da87b30f1e1c4426d83288e4f185c31287269fef14145814fd980663f627fac1c51c7a3fce71f8fd5039601cc0a68ff18c2e189428a8519061e0c441b882109fdf049408183109fbf2aac0c0818315d2339c56b4e3d9fbe056471e4fed865205fc1754fd18a26145450a89f5128e3f4453f4feb82ba01e47f3c2371fcd3fa609b83109fcf08cc1414fe581e211d27f1c23303e53f8657a8aef05ca2b5a5b7cb6716de12845724fdf9faa37da7eec2cb0be53f6e311860f092d3f6608280851b053f5e0e58153092d3f5603780f301da1e7a7e9c06f03953f3e1a2860f0b5a27e44a58a35143219bc28a8a870d222a3c32283550b663f3c33d4fd19b263f3e3d987111f9b059c19446898d221a227e5c6370ce93f062e684f919d137161f68dc49f7f16a42954fb3820604926e2c22f1b893ce66ab8f389b1f18e46c74fa581de34b278ec4791e393e4e16d8653061d38161708253067534e60a9812499f314cc11a852a99cf055c69948dd81de03dc21648d98b4211cc076842e91a7039c7444895808601040df45b1919a34e44698fc111be191c2d8889506b633e433e45b191b60d9c7d285b0919f03cc72b45b19f263f0446f8d3911a6191c46a84cd05b6233c332865d0f2e1e5434e8cef1ba619e446c85630a2a194c7d9866911ba167c2d8834519ce332c70286391e8e156c2954fb39a72234c7e088df0c8e1e5467786790ada1e5c6c4833d11af057c457c47909b916c67d688af1f263f0446f8d3911a6191c6778dd311b2194c28a86790b621d2433588c91a2e11dc25183ad0a8e15342ad8f8f11ad3eb62cf834519d93ea62e08d9a9a73235469c8fbe8f5f1ebc3ca4dc38d22370a702c8c9115e235c0f18c97046607da69cc6391a720d144578e0511b23eb446b85131f5d381628a8fae9a7318e44678b4b1f5d233e46488db11aa3efc4668fc111be34e446983191c0a1eec35088cf112a0d6c1c04e058c7e3b9c33c835b0b72225427a88d0919f34e446984f511a2235431c83191f82237c31f8d3911a611ec7c98fb30f6a1c14397865b1f52153426484df119e18e42cf8f9319da38141a2849711ae22bc08b81e305d934e669c88df1f8317047e088d49f93167c338c6390ce13f1e26e8fc38d3e1ee473a4d398c8e34e433c8cf98f6a1cbc46688d50c8e3e4c46d88c9099a33e269cc6650b623f0c7e288df0b6616e446c88d10a2a235427088dd0b3e137c69c88cf0c7233b469d83331f213f163488fbf11a93f0e46a84e111ba17ee2cf86390cdd17e62fd85770bf11e4e28687929f833ef47dfc4e111b93ef63488ede9f77170476f4fb9829a04ea69cc6230f7e1f0433284df119e3a842d58d389f6f193c68b4fb58a7219641d684c909793ece6e98e7511b23ecc46943fd87fa10e27d9c5151e053ec62d58cec9f5f11ec7814d3b8a2a34ea68bc6651a2d344e31d8d129f5b23347c988db0c82153c7c788c89f571a443384f8f8b2a0c640f18f8e9f533e4c32e44c589ea13127d3c67b0ade0c9a719c3191c653e9618c88c89b8717046e14fa386320b643c687970cb53e8611a81f69f3f0fcc1d54f9d912a3e6e0e2817502d630b27ccc6910cdd3e5e12083269f273e4c46d4f958a9a384a7c9c62f11913e4632986289f1f14843b5865a9f1b11ec26c476b8ed61e5a7c5c15b1b193e2631986689f0f0ea424d4f858302061c7994f83852607ea77dc2e503c9352e1e583c71a963bea086c10f021a18a27c0c08301ca34b40548f2b019a3dfe20185d11ead3df639c86c49ef7172c1574f799ede1a6a7bbc151096604ea219c0fd023d10ae219857b08553dd61e98389023a3d541cc4f738dca1cb27b8c53703f93dbe36986af025207ec0c28f6d851603327b5c02901c21a6a7b4c57d0b1a10ba22fc7390db9116622c845e982f00fc01d8c168e03171c34742c18d4e1c041604f6787321c6c35c4f6580e613627b1c06d09b13d86094800903f53d7e1f683cc9ebb056c7a98f5b80e2072a7acc5770b0210ba7abc5af1d993d5638d86d09ea7056c26c4f519a4e3d3e38e83808d77020435d4f4d81da395a6b7c655027235bc6cc4f4b8ca6172c1078548884b107c212858e8627087c016803b02821aaa185c3130c360c2a7a4c14701fa12840964f47890a122c3144f45895a13627a1c1110c513d0607e811c9e7f07540f94f3d8a4e07ca79dc2fd05e218a279cc3030c513bae775811c9e6f03fc0be811c9e6b02140544f3380fa02e404e8f318d661af2797c06d08e93cb616f80249e2b3c5435f4f2b810603940674ddd8e3e1c743888cef1bb93ca631286170621180630086070e313c9e11881f29e4b365c77d4f23846607c2790c4e509d2))) (q (q (ReplayFast.packedGroup 6 0x42dc21450c58caa130a861c0e71c29430607690bf810a34b285ec62b1c7142ee05290b98496025285bc5af1a5a10aa85ac5bf0a8d42ce1d8854f0e99405607e90149e8304fc7a050b19aae043c31450af897604ea296c59d0a5927ce32b82e513e542b621180aaa0b30b7c08a4f43878e41641e5411382263d0a855c417030642a603e90a89a27169c6895077852641da7e9c0731fa542a606c809ca14f073c0fd50a5884a02a2851c02f07b61aaa850c017001e055c84fc3f500f14276040904ca137062c826509988a2067c7954753823a1d4c2685097884602a284ac1850389424e32b84d0a0ef14dc1004f4587d6056c7a24f67882a3d9c83b509188de0eaa144c6d9025109fe13f857d0511423e24f812ca11b04b422f83b6a11714a40f950899e2a406a843c15b20753e4600f821105be3e42842c1911f01420e0ae9068a1030fb41e5507f87f2136283ec0ed015141ee0768d2ca0f3108c23a507781c2105404e50758c9a13cc81b5073847601e2838c15b204b039c0e45015827e409480a4ee3831e3b8a837c10d02750c0618083070c5141b61f583c685ef020c07280a885df0bdc1778628a0d708d4642506984760c82833c3f509b14196007801700f1418e006801500f1414e0d39052a0c329fc72b505f87ea03d423a505d871a0eaa82dc23b0ac141662e48548a0af044c0bc5055810e02242c7505389624102828c5290755413e14980b68f3308a43cc504d886e02e2825c187051e02da824c1871e2d40160159004a08f00ac0a383e1200941161c485370769410e0d48e88813f01f420a809ea00f168c803504182a23b8a81fc0e51a5940f623d84c6a07700c407680788e830f6c06e841500fa1d0423450398dd21cca81bc5cd0d1d40d61a88e42889718ac33442a38896114c2c7429b85360a8c2c75033834e3b8a818c4a10255098607f82e50235096e12d856904c140be1f685431cc9149e2938d588e1b0544258813a863b073c378870d0dca07940fd82bd063940b601e83d90a6e1a9c777c6f103fd12de016814300760f94777410f896e043c09d502b88a20f1a814c215039e07a2813c4511c29409677e811ca04716842185021811a0a6c068501f87ce114474d4d2981ee34a280ec02f07ba1aaa80dc081016d40660458d82a02f04fc80ac0fd0251404630b8625062a38440998e68a01f185c312819d032e0c52786cf0d16c60f6c5b650058d561b3408e500181ca020c0664ffd806a00c41434f278a2614647934ff780ea3d6a15fc5ad0c1e0afc33a4ff38c4a185c1864fef834e05d27f6c0f31faf054c0e54fd5829a3ca27e7c1531f6703b40e54f0d87c60f7c5ae4923924a153c4914e3d802a01740544e17810603426a4c3eb200129fe0378f0c942b01d403b832093ef05344fac19903811e7e0c9818f061d1dfe0958e17099d1c8606c86aa8dbf052c7d942c59c1a02da15fc6230a26145430785ad0e4227d44fb8b0b057e15841fc83f309250afe4fa85ad0e4227dc58586170c4a01cc1178fef0b5a3f3c162872113ea27dc585900915de08bc57881cf007a08e45798af5043e00b428a879f04ae2b5c7f081451df6279c36f86e106f63ff435785e90d2207ec58189fd057e1dfc1ea86a493ef3fcc0e249f58e420b147e786230c1e16b44fa8af51c7e3f547eb49f58a2614543cf854f13ea0c64518479f93ee0c645194721858a3f3c1a2857f0a2614542d683171c7a3f445778fe7161635243cf8a1714fe27dc519862d0a3a2bfc39085f107de4012390c2d90a2a1a44545835507021c8438f87050e223fb23cfc5ad1c7a3f3c7f38b0b058a0d14289854f161a28543cf8a309fcf144c28a823b0ac201d41904fd18a2614647f14d498a2614544a4854f128d1e7e3488f0b06aa3f42381cd270e050b162898515058a3f9c1fa879f0bd23ff42b0479f858a3f9c1fa8ff71f9e161c30785ad04ae19bc585879f02ba0c8411682370466084c5788af315de0a0c0e78d490dd61b840f3851d20222bfa6a4c5150a2e07fc0fd8537051e2c04564844507911e7e1fa879f09b2352413c84e30a26145480788ef0a9e23b2807caef15ea144c7f08319091a244c7f4c51d15fd35265558fdf0f3e2bd41fa86230b0e144c28b860f04ae17bc579828301be3564578803d1a920eac24d8fe902493526555822707ea161428a8517081e10c4237848d07922b5c580814507b21e9a3cfc3f50c46183c039806702ae126c6a484230bde1e7a801cd591e513f9e1628fe707de404a7f3cff7058a3f3c311860f2006403c5858657202a124c2c385ad1a92108c7f38af4a02b2c2c32b86230c1e125c78c8af4a027188c3078492a023108c6a4500f9fee2c12801c5ad2006188c2c385130a2a183c2f490090ac208e48028d8f00e60a0c24c80a9201b0064092500b829e3fd27fbc5ad058a400c5b84fd79cae3f5a7fac6170c46145428b84c30982110c1e442c58b5a3fd41624b719cae28a60e581531fb5289e5b989ef96e2195c59d42c58b5a3fdc162857f0a2614542f885f705a20fe42b042c59fee3f3c2d682c493db030422e42c58a26145412b8b03160e402c8008d47160200fc4f685eb201215845798aef00e6084c11d822f01c600b426c8af515e212c40e78adf02820b1435383190dca07924f6d00b0afe161458589ef15ea27b46a4842f04e6) (ReplayFast.packedGroup 6 0x1c5e6ef87bb0e2e1a7c23c867b0adb15b426e51e7898219446ad51e58ab625228f1c5b90cf5478612482d4a3bf158c6b951dd8ba23b32174c70505d13bde0d58ef6a3b7010c02081b4a3b3183416251d787ee11d28ead0d702f141f6042907ca3a7120426151d185b218fc38cc35f0b76090c38c516f9b761634159468d880245ba345c64f0d161a342e684fca39f032c0de4d459a8a1ed2295c59d0a5547362d182829f4f33bc6938fa6a397153c76c51c98b6614f28e3cd031c0a0842356c2d90d5a3e228e2c35d22093b6e1ae8eda9e5b0b7479651c399ae336c32b8cc0a38319343144f998b3e3e6267ac3190c7e33d2347c5c10d1d46fe2e08ce8a237052c88d51bd86b23bd2770c2bd1dc146ee2cf86749a4b0dc469251b981da37da8dbc5c308de17d2303c7110c0d3c2e7858a8a9c53194c714517b88de45ec8aa51af8b7646ba8dac5130c6e345a37bd115057a1bda8d9c2d7064d182e38991b28ad715ac305878f1bbe46ce3da8fa68ad715c42b551b186b2270a8d7c5b9139946b62e28dbea35716646b951118b8a44428d4ce17036d469e1aa835113b5469611582d49c5b193c1ba8e2ca2e345c41a151a3866e163a891c46f2245181e303878ca343156c2fa4d9d8c9a13dc6ce51558b4211bc8aa519f88de4676201842ca3370dd4674519986ea13dc674515ba1ae456a8cbc19b038946560ad81c89cfb0db473e51938b8e151a766c5ad057e3b328c8c3510632463e7a89034a31319342e79188a31b18dc2d28532a31313dc8c4518b806e00d4299518986ee1a3a8c3c1d10505461608b82ea890704dc2418114a307194c18651818ab63d2a52dc54f14b545fe30f862321a545f630b82db06ce36040b78e1102da360a8bdd03f08b545e60a78dcca2ef415405651759a4e181a8b9cd811b3e45c6124834c8c0f15c43038326867f0d3419f516f8b7a15d28b6c045008e152a8b5c58d05051bbe0fd86ef0db145a603b8210a2cf057c774429786ae0a5a8b2c7b108ad458e0e88210a2970b6c8a5512b86d244aa8b0c2492201446616e9118a2bf0dc477243a180460e84893432b8ae60caa8aec1930381456e08981788d331b9434c477387621dcc3c942878af616341435159806a00c413f51578b9e0dcc6745155880610ba5e4c0b51791097e04c859b04bd454e039806d05a9454611b82d4a29f0e34206514d880213728a5c3690686160c6cd51498842109c2c75147a0aa02a2884c249221145161a28d68a28703bc05745778aee16042144d0386ca340a60ecbdd02fe30728a0c31912e944fe02383c3004944f61168210a277173c6cd513981e242fa746c5830b0e1634746513782a204ea7bdc20f1ef53b963298ee4a26b024c042842e9d9f0a1417b8ecea267010c02081bca26304cc0124dd1855e374415b512f803a033a896c2e1220e0d0a6c5cd8b042144ae686858319d144a6215842f006e361a893c53319f207ba3d2c35b0f4936ee2e88dbaa24b093c1b58342a247100c2d08e55207e10ba890c35b0cfd447e04280aca23b168c2fb511b820604ea88cc24d04120772290c5910c62148288bc20d03b9445615e823f1cc1157e3d1856f0abd444e1248d0ca22309142d1858ea21f05ac33f867d0ade15b43018de4a21b071c7a5910b87da0f1a884c2db0681441e00d801f02e544167c48dd91c853ac616c8eb09f2f0b647cb4f258a2a3c9218ec21f06391d4e0a38752a05b086c8164f8f8c6a3e3a1c8c047072143a61f290e89e2b061c78a5077843641da84dc0dd21353e463c08f90a17b18fc85e504b8102412a7c2c1a10389180606c8f848ad715ac30050e38b5610ba86ec3e521c542ee0a290dc9c03010c7004261828a098284ec0dd2139413606e904ca08b0f7c8225031828640c204fc0dd013d422e0ca81c29e6703647994f7184363dc277dc21f1df53c862708f209d0719047414dcf888e373a828c23521153cf611a8f3ca04f101c85d4cdd87e64142622c1ab204d1e4e2da8792976308c466e478781ba31123b6c0e3176114ee322853a8dff04fc3c3429d84560a72162c5c10ed90b0e06d82c3058a1bfa465c5b1119540fe041903ea04303a48104e1781ca385a7e0c3751f811c0632587009d370f9c74d443d87d210f26adc3e71ab5353601a8d4ca207174406582b6a2030da46864e338c5e38ca768c2cb1da1157e6938326874f157c1d34fbd8b823ef26b3c3551acd43fe327868a8ac7158c2b487189b97071c1078dca82ef08dc0bb50fd846207ba34dc3e101c61a6a87ac0f1015d14c631d85309ee70f7c28e80a91a5a103c12b839d1ee643d287dc3e908860f32244c489092218a26e7c1af1b9d43e601d81430d5143de03b80710b8a0b5287ac21b0a3a43ce0e781e6a1e303a406890211cdd43be12882ab1cdd3856075844703563852876c0ff028e43ae0bf811ca1d3089c873c1490d5143962d185f4a1c7052432b84d2a1c303bc85f50df81d23a2286ec2e50241436e366811ea1b303d472b50ad81e242b2694c2391a51435e04980910b1d4356049840ca12f03c484b50d38b86100c868c5a10b1d1c0e16c90350e060baa700c14d1c01433e3268e2ca19b0c647268e871d05432e14d80e90f4143261f483c89ec7054c0e04f15a092040478a42b580e23d8a156c2b50b060ab27e5c5a51f95431e3dd867ea16f)) (q (ReplayFast.packedGroup 6 0x3ba47728dcb061a053c81946a3a06a1a8c88a4a8186620c3a539cd991ba1299e81c83b694a707e43bb894a946b03347448ec0943311e48a649f99b261dd429d49d787d20f2a4c5c6910f11252e3248d6c8d0318e48dd425f84be28644c58a8f146a0d544a5816713f20ca46ef87bb146a262c3408a8e8e2f102c063846086570d54323847902ce137438b832a935f13cc8ab498ba49e2a34433c6391f3119a633487ab0f4645d491d48658a2a144c2b047659bc60842346c3531d611a0612f8a1906aa2a1a2a5c69f0f721d946ef83550add15262a58549071e442a2fec59d224d158e31d85130c9e198c2be824504a211f4314912707463cb21d0c23503e10ce617082530685097e12f83391dd1097e4c5836704bd0a5682a80a684bf35a44d78a3513ae0af42b1825f14fe45446fb8c4284bf17f454689f91296275c3408a8f0b7635a44d78a35057a08fc4c583390ac6219c43282db1b0235d412a825314e6191c8de87b70df61bf488a825f052a2a0452981f90c6e0e84898830a8bfb275c3408a8f1ad226bc51a85630bf91a064c5836f13ae35a44d78a35057a08fc2b18681062e29fc7e0915114ce2cb41bf87230d1a16647de8a8c8d03262c1b789d71ad226bc51a82bd047e158c16d8fc10c9e299c18685bd03f20a5437e8723070517f62dd8d231b561c742fe8680931744ac4c5894b038a0ce42b1866502c6308c574832f06d230ac28090d309ce294a895c98b1296071419c816318412c4e2029234867328d45898a8f1ad226bc332894b22560ce4198836f06da262c0e289d715f20af462090e121be2e345da8099016a294c8698a66a2572c4c547864f249e2a3458982c5151d3aae31c8fae9627252c0af8563150e1ecc6c48eab14ce100426e84e909ce11dc23c8a8d14a629cc31c8fb106623c0c4fc85631ad226bc28c851303ea2a040f18b129d5735a4332886709d2139c5468a531f6218e4201833722fe434c2e19155224645ec7ec8d49092d2a1e6d7867f0cfa374c53385bb0c8e2a1c4eb8db114e5158e8ef8d69069a44ac4eb8a3524a62a3c1ad898b10ca45f44a58ee902be093c1a786650ac629cc32384791d561a7c3dc92331ba6299c543820f22053aae26e84e707f610045298a670b563aaa2b1d12b13ae0b6c51a9253151e0d6c4c58ee902de0d3c43388650272195472f8d7507763b940fc82050412299c5438321090216e4322815d0cf2130c3db83ad0ac515b6677875b08f215b46bf5253a3be35a47de834c9adb16d46b651dfa3be44ae51a834f1ad226bc145835706b20af44c58a8f05b6193c929833d2256375c0d3830f062a29fc8d28c40a4a735a41a68a3506b23ef45474d699ad22a049278a8d068a3f2a8b0c693224307146314d699ad20d149278a8c9ad345845478a351ad2262c68189d70b76277c5468e4d0f4633bc8905251810a0092927c4e91295477e68189d6a18f377c86345638eee47222afc3550ac6477c2af8668a49b0eb478e4bbb9776063460050b38b6a42ca8fbc40323ed492e27b836f0d1d49262a78792a48f182426e4dab9a1e36ac6914d4f8c86353a922c3ed0791330e2858cc29da3168c7684fb58c823ed2921c58d08514906074829f2349430e0c890c2a47f034c5de523d841e47a2763c63f06aa3b1a661c59519853b1e7638e4c9dab0d6476a4ddb8c8e25022b7c67f0cfa15bc6ed523b84861a3212dc2bd04b548e6371870a8ee719243b952378bc2163a91ac5a12359454e8a98de0a46716e433c52319f4a17da917c457245b0fac1e5522b863248a61ad8cf11dcd489e1ad8daea0e70fdc839516f863218bc32d4dc38d2238b26b7c375237d349631f8678942f240c50b44c589ee370a1dfc5c123310eee09c865509ea174406583711a4a06f48b783bf041208146b78f09098a130404883bb0c4e0acc3be830e9adf056c03c83eb07ea11621dfc37109ea35bc6cc9103077e0944796516f8196174407a80f322dd489667791bc9207138c48152238036007c0bc52218bea17e42cf8692a43f0d6c4844f618dae1bb47b0521d80fa02da90dc27321c148661f88037008203a40bb521782a634ca90ac5a124271a4c2f952119716060c5ef520f880611bc214520d803201b4092520b8bb24152904c2bf21ad481e2d091250c4a379c8d6478588de170c3c25205849e3aaa901c0fd20093a1e7438e4c9cef0d8473b51cb8b2a472a8d6c66523590e862d383a0a25b094c896509b8102426a825c0db209548062c290e2a34316748d051e38c8e478a8e4c6452391467e2d0919e9d9b1984766517d8b0e45f288bc2dd222d3b662ca8ed89fc707547f14f79807a3de2718c5951db2078c71849df8b5a33b24e9c55b1c251dae2ca854f1db21dac74149cf93a6277c1d889cea3ff2fa40c18b90a3fb03440dd51fb87ea11d28c9c64b232547e681f87b1233d0cb63af87650f1e377c2b8832ca3ef11bc22b518b8b4a462a297c55b0a5d47d61218326a3e70e2c1d54fbf8c763efa7eec5a30b8a3f728f8c5c308b50ff623283fca34316fc8d04e9f8c76384c1d4854d1d3e124a764c5c31d911dfe0a1877ea3df074482851eb8a16164c8f551ed8e520e628f5c5bb048615d2174c2e90e254776397860aa21f19848ee469987e2126a0f3c69903cd3b3e1228ece9cef39dc683910ea3d309142e282cb055d) (ReplayFast.packedGroup 6 0x10460ce8d2a8623418c696425d87f20b3204cc25d01322dc45858a3b01322dc47f38b0d0bd22c0c57a831104be0c644fe43118c2e18942828b05160e0fe44328073045e13642588310859f08ec50042cd8472219212ec2cd04ba17bc04c8b711619097612e82bf059a02645b88411160614542898e5f0b0a15e42828b050a1213b421782ce8a1316142bc914321c210a4574817f091a2b5a208c5130a2a3c2a167c5130a2a28fc52c42cd8a2a097416682cf057e26e404c85130a322dc40fa887e859f15e412e80990afe15342fa82cd057e02bc2118b710a2614640fa8fe8859b144c542851509c6397a04cca3b04ba0afc2bf85130af2145428c807100de07c42b082cd059e17d4078847301ea026443f89b48133144c28b80710756146415f806f03e214544dc8a3f10f2104455680991cbd104628e8a3c859f01c428a851300de146412e82bf03e216142bc80ef01ee0b3c20888dd147e142428e8413162d142655c841716b910462c285130af2145c21783aa859f1454289806f01ee0b3c3c080e901de03cc15c825d057e142454a89b513ba08fc2db8aab15922bc4149838324021c8c2088a5886fb0c641be42cd80e21454289806f0ac20b3403885150a2601bc2b0857f0af217d407a8b0a947728e4271891a859b03cc585425d8d260b3412e8b72859b3f9c16648878a26145411d83f30ac121fe5558af304b22bba393c18f06290b362c38579110e0b3443f8af90e4e0a0c1a64727859a2be43938a3b110e0b3457c872704ba2c2c30b862506923ba48e983110dbe3f82393c0310e4e185c31285190a2e0214012834902162a0251dc2cd15d200c41668af9069223d40b1917d12e9289e32090cc943f08bc10849ff87f221924fac22b0f0126f61ea900490ff0b3412e8b0b0bd62c32166c5150a3221fc79480f3029a0b341158211059626f41a58ee913df063c0e049bd90fe09745a785eb16a50b3643f8f29029a185c31282cd061921fe4de86170c4a27bc187814d038a38fc0e5917d00e201bc43f49ef860a07147e98ff0937b185c312830d062206640e2488f80e201bc43248879e4e40244de487f8e4e44c41828d5490fb17a45864879961e1474597455188460eaa1bfc6230c1e126a18dc5130a3200d41188df303e10b4e28a851709660f2a166c0f313e909762a689bd10fe144c4438a970a9a09743498a2684bb144c4438a970a2a153443f8a3b1e522a542a985511532185c3128151059a0c6c6f782cf05a61e04701825c863715fc2bc83f50d2617c212ec5150a262a544ee85b714760ae4315887d10f226d416a85991a1e08fc06b837f0f560c6c18c86fb0dfa1a9c12e8e250dca40a2166c5130c56185c31282d1059a08ac4da89dd061a0d3c6d5488790fe2a6430b86250a2a164450f82b914b62a6c447844b0f5a1a84443822b061a0d3c1c148878a2a296c54d854d10fe221c50f87271e52297c2bf85790d2617c44ff89ef01ee052c84f4a5fa2ea1a4c5a94a5b8a9e21fc50f8f290d26297c4cb8a5b029a2c3252fc54d0af215fc2f8854f0a2a144c28b813914fa2d4c8ba8b190a3a2d941f783ab0f6211bc5b483b114d9296e0c28de11619221e443854f111928fe52d8a5e947b096455c4a1f8a9a26f62bc857f242521fe2a6857f0af221fc90949b9937a153c4dc4889869e0e0243fc69310fe1454444854d0af215fc2f88b5301ee08dc311860f22ea3c6458c851d16ca00dc1f78177092d21fe2a685790afe1a4c2f8823705722a6428985150a322a5451d8a970c5621fc5b48537164e08447ee89b51a1e1eb43508317070921fe289887f10f603dc11b86170c4a187428a860f07d237bc0bb900b07210dfe289887b05720b3c16989dd136a343c3d686a106fe0d441ab8a1f22fa264a447ca3d0a9e28fa444c8890a9e223a54ece351c992a66289851515322a742a78a9e9e53185c31285150a320c3c14e8f289fd33fa457751d3845e1e0259dc6170c46189430e860f0332064c7354add8a2a145c92249ff8a2614545b98b1916762b7417289fea38f185c31282a1053e0c328bac5130a3209b411881f0a2e31e040e2857f0b0e0dc47f88197056544c630b8625061a0c440a681990afe161c1bc9025056144ae18282b2a0730704186819906214066311860f1e070fc424b4dc1821640626aac57f0b0e35543c04a038a263702500c3f710c927fe50189ff0a9e280272fc95f12ae153c4ad4b93985a06045c94e11a2ea2faa6e0c47b0c763c0a596d03922fa397c1b38dc1045a195416d8e1102721994898807502ba0554895816f02da45c48e38b2d092947266e98775239144ae1b38dc102aa057481c8e5f045a195416d8e1102720d0c895848304aa45c28bac183172545c632a820d227e474a8a6c599089544c672f83671b8208b4190512ba24a0ce4108510ba2e20cf2835c023041a0f223ecc34d1a051f3e3e784e10fb140e61b38e5f1b8208b40338320a06748943ca4ec188f6368268dcf2d1a3537262e180470082100c6e44eb18b7234922e3c5c70c9645b22a4c5cb041e15247664dcb806a41aa6b6c11f001207a26b4ce5d0171106e32a82dd0c51104620d84110ae9310e05480af0b464152596c47b098218a426186390c76356c1c5834d06920eac2278d90951f03bc07b8f688ceb16b433a4a8d94fe37da543c2db041e)))) (q (q (ReplayFast.packedGroup 6 0x414c1d58d4716022b7c207842f226a10dc09f8af9014e2bcc0f9874308d107ce01585130a321aa4109821d03e62bba4ebc14b1fb5248e56b884b83062aaa0a5c0b1000200dc2bf85850a2615e428b848d020a052c4eb8a3d160a2c0c4258d831fb244d455583ab082e0fcc1f38b0b08b62c0425c843715ea195c521484b96062c14058857f0b0a010c023892315be116c4258b00947b161428985790a2e054c0ca8a3d075634bc2174a3d82a6065475d49d7a42e2c1a0a5c48d0a26145428b83ef0756108c4eb8d5b02960984583414b8a26146451d8b0515562c0406c83d709722bd40a48d3300e6052c0f98adf15de128418988650eae424c5854a3b82a606546c649d78a26145c1f790909253139c520409b9e62026a491c6170c462376021804709851e7e27088848e4f010476242c385220b0a385c15720cd0ebe790870b075d1c8e289851512451c2e27184e714a90ebe790894d09be24a2000caff16c2000456d803302a6375c0e281cb033e0684038806f00ba03b40798d5520210c7e0cf81c484c3054c6fe4201808223720f2c5150a2e275a000caff00022ae40768b7080030794000817d15da2bfc10081930389080610081e5000209840be8aed15fe3fcc30b862522e21e7c75e426195fe03cc5b841e584022ce4111821f165e3c9c58a4001875e2d741008b39028a000457180fd04c22ae418f811b03ca038c7948b2e863f080459c85130a320b9458a8b4105e709e40fa426180022b8c07e83af16ba080459c81450a2603840f2811b05ca400c58a41e581fa00ec5ae82011672051401585150a2e1b1c36686d30d560f441ea8b5b211e0f2a000c3af16ba080459c814500561454021872705e61c2c3668a3b00022b3c01c86a50dc21c8c58a82e504c2046c57680fb001207940f48a5b1572096459788ef063e28f452c4a5b8a32145c01892508e470ebc5ae8a3b0e4e000456782011e4e2cbc01c8b39028a00ac28985191ab207d459082571ffd00061d78b5d14760bcc36687270086080459c81450056144c28c8a5b165e000458a80351b822bb46ac900903ea2d045908b6304ae09e45408ab90d661c8a000c2f30d9a296c59783af16ba28ec393804304022ce40a2802b05ca098408d8aed000200246e086a500621b8455c825903c9296e1008b391e4e2c541308aed0346471c86f4a3b84022ce406b80e301ba03845978acf15722bfc5368083032e2c8414f80cc85e70ebc1798a3a947f08ac14f878094770ebc5ae872704022ce40a2802b0afe15e4355803f007a00e45ad8b21159e28ec03b83ed0f020a7c2fa4a3b80560ebc5ae872704022ce40a286ab00722b3c01f8b5b0a2a145c1e4845116c11c9e1e883e107aa28fc5af472380fe037c04d43af95fe0c6e07a8b7084032bfc6ff8200845b0a84821420195fe37dc1d78b2f045a0c6c10082f30d66185c31280ed01ce2ae4567872300fa026c0be8aed0e4e071218dc1170636019402e80ed01ce2cec0e2431b82b208b459083af165e085c179803d063600ac8ae81c115da06640ce8ae3159e04fc75f904a8e47144c28c825704b23c8c58a43af9bf22bfa179cb5d01c603740708b2f159e2ae451d8b40845b0c6c5ae822d0f020bcc07180dd165e0a7c567431b87a20c6a179c72305f22b8c09f822d0f020bcc5ab8a7d005615fc2c386ab0db22a541d74723845a1e0414582f316ae0be457185130a321c8c36c86c114b62cbc14f8acf031a487405e8ab9086a10dc5d88b5b162a2b741108b6294b7144c10e8d5916291c8e1798b5705f22b8c11687810afe161c54a9017165e0acc0c4821d044a2d8457f8aed162a2d8c0738c45006a2d6c69e8f4916bd08062bf85870daa080411682f905e62a543c08ae316ae0ebe80b8a9b056606245b08aff15da039c845431b8a26145482d8f0c84032c841d7820116c10a360d18e8884030bd45ab86eb0a2614541468055028e2bfc5af8f4503361c345ad801904022d8c1fc905a840341dc29b8acf0402039c7b6428d85ea2d5c375802b06361c8c1468b6314b6073c7e88b1494b73e0c0ff81fb159e14dc14581af01a611445ad428d86360bd45ab814f007a1bac11d8fd1162a073c7c181fb159e0a2c14681af019a2cbc006808320c62ae41e88a5f0d491c8e10b821b165e28f45b1431b829e010c0388723042a085c58a831b165d1c8e06b8071007a144c28a86a50e46416c5b143af964200f437586d50056185c312861d0a2a183c571813f01fa405c096849f152e2cbc10b8a9b153201c406b8a5b07221a945678b5b051e0ebc7894a9b827e03f4096849f0c2e189430e85150c1e01d40ae839116be3d245ad4a5b8c2e189430e85150c1e01c406b80eb0722296c3524a99830a072457f4a97830a3c7c57f4a95846e0bcc3c082f9053e2d5c5718acf031a405a540c03d04361a9253ec03d00762c8417c8ae294db07e453680f3062e185c312903894db0c5c7ea4a5f81c203645ae8acf008234a252dcb5d07aa2d6a52cc54f16c51c8e1e8872307b228fe1698b5a947b17ac5b24a3b8106029a500c7251b2527762bf85872256474a2dbc5b7008a15fc2c3836b1be216de31285b69373039c7b149b595be061c56448dd8066146428b808b020a009243ccb0115e214dc585472387be0f945af45b789da4492284cfe9161513b60b6816f1b05) (q (ReplayFast.packedGroup 6 0x73c57a8fd115dd02f6311860f15ae125c7a08adf02a212c426c40bb8296000405d816916021184289851707ce0eac20785151ab6011c058857f0b0a188c3078b0308ba352458283e1017a125c7ec85050d762ba2230c5130a2e118458041698002144c28b816907de03d40f983ab081e11a455d8a551e6511a6289851708c30fbc1d5851508de356a0b4c00113ae144c28b8469017b16142bc842e8177052c05880010afe16142898515075a05a435880bd0176116c5b689330d7224c205fc57f0af217d205dc6230a26145c30783ef01ea0eac20780bb1e66061405f9195092d02fe0a980bb0a26145c1f783ab081e3ccc0c28d8c817707cc07a803901622b0c1ec80bf1562036c11280bb08c205344f7446183e62a9c2308aa5027e480a230c1f3154e0fbc1d6857f0b0a123455f8ff5094224b451d84608177036c1f781f3006e2aa405d8aa7030e412435f86cb0dae234205dcaa90102089406d83d901ea00e405880431c02053473480fb02062a948028145156634dc1198aaf155a0a3c0e780bb1ee211ae37886c2817f07cc56183ef016200dc35e8aa9010211ac05f804f01721afc36586d711a22a9c0218e690efa040c5598145154902fe0f980f5006e02fc14589f5155e14dc1498ab713ee2aa423580b10c2e188c312861d0a2a183c56081a10fca37840a98e6a8d7b07cc53e8195158102fe0f980b1006e2aa42358081017e1afc36586d711a22a9c0218e6901f6040c08e8aa488d703d40c58187156e27dc55340bd875a02f406c80db08d607cc2f68ab0817b144c28b83f30756103c1d686bd0d6a1afc854846b01ea07cc2f68ab1140202f452ac18514d92806145828f23a62aba235c3f3016215fc2c2846a8d7b144c28b83f30756103c1d680b10afe161435e81851e662804235c45b157a29143e6903b047208bc2358b31051e2c8a500c1f30bd22b12468cf4102022a9481888d08d7b0eb40588a0114aa1af403e846b14fb03d453646bd81620eb452a8a010a26145c1f983ab081e145405d86bd0d66027423580f5039201cc2b048d1891a2afa235c3f30afe16142c3845b157a1f3452288d108d640ea52ac3f3059928061f9828b23a62804591828f059a2cc2500c28b23a607cc2f68a0100522abc1478ab09403280407a828b23a600e458d8a55163a088c3a391951649295607a8d2a940303d401c828f0bda28046958b28940308643a3919516651d1e1eb90e68d63144c28b8b0307de07cc1d58aab081e00a403e80d9013a1ad43588e0d01760a2c3a391d315e20a3c48ec5ed15e51d1e365803916160f643a28b05091a2b5c7a08adf0e8e2bd40a282270d511d1e17c8af105260bd457e474587b21bb401c90e915ea3f44577822121f22b7c17a82f915fa41dc57846b98a9e24d2234cff7075505a61d683d5029600040b486b908d11b1631185130a2e183c78183aa8d7316141d6857f0162118c22d80010a2615e428b8a55085e0eac48e83f1082e2afc282892e88d316142bf80b108c6116c06e85130a2e2ba435c892315be1f347ec8ad71fb60fc41d5840f1e821b343a284688d73037423185850a2615e428b842f15560eac03e8417013a0fc435c8b050e8e1414233416982d213840b484df0d891cfe34385008d8b02042c283ad0afe02c4231845b07aa03742bc85150c1e24cc49b82bf0cde22e4234873f0d22383404c890d213602ec15e8a0088d708bc15841698b0a02041d6857f0162118c22d83d501ba05a420b8a7d209a1b143a3846a94fb103c27281850a26145c1d5807500e224dc15f80af03822aaa0b4c3ad07aa0374233873f1c1a427484d8168939f03b47b1416981ba119c3a186cb0b0a15fc058846308b605a42c28579139e10bc48e49cf830a273c0768a6d948a07024e7c0b1136a2c1487686df15ad05a60c285850a2615e428b848d07e20eac217816914c626d457e8ad7023a0bd44e74a6381da46524e7c14515e9052e000814b14b22ba453181f3160603740bf8ad7091a2c1428283e1139e103c35d8b01086e119c39f8e0d02c6427235dc0dd016215fc2c285151ab61ec421a845d08ce12ec39f89b50d75273e0f98b03016215fc2c285130a2e0eac03883e7015e116c58082bf139d298e5748181155529660008a5514b1297e02f81ca94b329147ad8a58939f10dc4e74a598b0a144c2bc8517075610bc07a8e570c46183c24b85790b0a144c28b83ab04c210ba522c5130a2e01d4039806d02b629141d54a558002275e0768e5701da275c0e58073148b188c30783a5092e054c832812493af188c07685130a2e183c1d580a9092e01d480649cf89ce13a452245519cae3f6a0f9c5130a2e0fbc2a8414b816200042bf85850a2a052c0f989d714aa021484b845d1ab6290c30b8a551246188c28a80010afe16140588085212e11746ad84c721820afc52c8b6f02b6185c4918623098e430415f80ed16ce2d2c90d915d166a02c42bf85870a2a2d64159829109d2273a52cc57f0b0a02c422e84e914c5295600085850c46144c2bc85170c1e40641d5849721b210ba521cb6b086e2d9a51ec14d1dc5275e0f98b069247010c0858a5a9097144c28b83ef0756108c42541f38296000431185130a2e183c0f983ef0756125c2118923032a3e2a0f9cdd7029600e400085850a2615e428b8ad7160603744eb83f11a92) (ReplayFast.packedGroup 6 0x2ba44da85130a2a14644c88a93036a0a7443c40c78062146428b87268013031c0fa800901be03645658af301ae3f6c0a981c3033e2cd2004cf29018e036406b8009147e37dc56440099e5208042f681f50296079406380d9009e014c02880d7000207ec1508b0515e221e4580838909420edc846873700123bba150cd2b0bde403c56a41fb9e52031c06c80d70c2e189456f81fb158d052e30b86230296130a100c0c701be036407080d716062b445988f29147e185c31281fb88220c520fac0c703ea038458180df119e2cc20fac0d71cae031c06f8af30bde2c320f9c001072e404a063c1f515762aac0fd80c71a92067c55180dd157a07940a5c3e91fe9031e0fd81f515762aac30b86230a2a145c15084c103e60fac1e480c71546036c4678ab0818f011c55585190a2e052c06380cb004a01a410042a18c2e15fc2c286250c3a145428b860f03ca0f3c1c8845d1b7601dc100c781201d07ee0fa8abb0a2a145c560820103ca07ec1e7420183ea2aec5608d491556145428b8db307923fd40fdc451157a037455141f595822aac0fa831f154507d60f98aa71556035c06e80db157a2ac40fa81cb0bda2b0c552807502b2056c7fa8f2715662afc4f98aac83eb036c5588aab0942233c55f41f3955605de0a980d70395028e18a8239010600c430b86230a2a145c15080cd014606cc8408c8502ae13020b4c1771e51052622281358a2a145c864411b87120eca072c04f025102fe3778128817b08ec6e340bb87c2119c6fa84ce814715fc2c28e17019a06cc22b409d8c2e189428a851904220aa41874001800205a404e40a182021dfa04ec0bd01760004311860f1592027405085eb110e028c0fd84968147000405e80bb1592028404e83f310ca2bd45798ad7028a145c28983f30756010401b85850af21464117823515e22bbc7f0842f0106009407d811f063a1b3a050c5130a2e02741f983ab008200dc2c285790a32123458280a1160610bc1f080e50106009407d810302462b7c6e390090286084c117823915de2bc4579802d039e038c7bc40a18bd2027605f85ef07de03ac0f981f515de188c307887f013a2b5c24b884b014502760f98aab15e6037c0fa887f161614541668b0107b200fc289851707de0eac20780eb15de088401b848d04022c140508ae915ea060403f81550f4e027469b81430d6a2bc443c8adf0dda073c0fe828b1b9e2c1a05fc0bf02362c0c02080370a32145c09a80e11556020c01281031e52046c02085170a3200dc581813501c22aac041802502062b7c2468b050a0a28fc07486170c46145411b8d5307ce2c0443c84c3094229c209ac1f515de28fc57881cf01d2046c2468b0504022c2c58183e3044200b402080370a32145c09a8aab0106009407d810315be050c7bc413595e200f42468b0516162c0c1f18aef044200b409a86ab0eae052457a850521b905265858aef15e200b409a81cf046e354c1f3902d160104d62468b0502922bd411b8d5307ce21e41d28ae90a2a105c0c0892482372c2c58183e315ae046c55580e1017e04d40a2814715ea4864582413583ea2bbc51f8af1039e00f45858221005a00dc35286c9026a3cdc5744135947e2bc407480410a32145c0458dc1004a2b7c07d8f7882372b5c2bf8579023605140a38af5160a48642fa411b8082145c28c80370106009407d8ad716062c2c0fa8aef0c46183c16980e315e628fc57881cf026a0a2c150831b1b822ba40bf846102361b1c3578f71059e2c02230d1791fc10c6e51f86170c4a0c5209aca3f0082145c28c80370106009407286170c46189470b80cd026a04548218314826b15fc2c28515035e04d48b242d3961607d45778221005a2c0c1f182d30d4a1b2402085170a3200dc041802501f62b5c7ed811f1fc2486405f42d38c46183c01f803b16022b7c167c3e705a6125a0facb0b03ea3c9c05f41f59fa2144c28c82cf04ae07d2167caf5044e14541668b0107b200fc289851707de0eac20781f3155602842468ad71e4e212c0a28af301be1e9a050c5130a2e0fbc1d5840f03e62aac31185150c1e2c1424b83e50292195c1008ae9030201fc05086b50eaa134424f8b070f62111c58084fd094206bc56f40bd817602f458640a3891a2b5c28985170756103c5558037059e1b3435b86e30146028406f800515e63bec90c8af4859f2b5c02085870af214547a090bb15be2bd416981511fd634dc43c88c083f707cc1f785ed03f62aac57980df0a26145c1d5840f091a0b3c56b8af51096051405186b50d9604848048fe083f7144c28c8257074221fa05ec001017a056c6fe81fa859b11146ad41fb891a1b1401b85850af210bc076815b0a32145c56a8041010600940e1814b8c4618940cb8191022902f600080bd0c46183c16683f3029502f60fd80bc859b098424b41fb81ea28a20a5c57f0af20b342fb40bd8afe15e42f840bb8002052c05d8a59017905a62c285130af2145c18d816902a63fdc1d58fb3085d05a6311860f092e16142bc85130a2e0fc41d58f4d085d02f628a84351ab6185c31185130a2e2c0421b8b03160e0fbc0f983ab1556103c01480d921521ad43658755017a123458283d702d22b7c26184a121f2050c49f821309a2154c4328b0a82d31bb455580d9005200e40588745161617b44ee8af315e20a3c10b81fb0e8e))) (q (q (ReplayFast.packedGroup 6 0x18b418c90330cb510363fb837f0fde0d643f6863f06320f3e67891bc86ff00cc033806500d201ac3e084e3100d05ee272817b06fe0d6418d437f80660dfa18dc4e1106905ee18d859100ce0194034806b053e05ec42f431b8636138440f431b8c660aac6b8831a855718fc155437f89d21efa1bbc5bb21790c7e14f882085a31674168431b806600c401b8ef50cf620042dc919f10050b4601a80370a5d0b3e42c8831165a1f9a166c24f06ca3dea0e1ce3717c105ee27787d2806705ec019803700d201ac0e182cf0a360b4431f831f06ee15342b082cd1d6220fc24a806700d60c6a1bbc1c3063e0b3c168817b0c7e3d2c423854f1ba60b363168033006e1ed439782cc863f0b3c2c982d10c5a05ec31f850b0386003400983ff09be0c74264831f081a21342dc8eb109ca1edc3da88690b8a167c2ba872f0cc208f432c858f0a9e1454430431f80ce01ac16782d109be0c7426c84c90c5a05ec31f831f0cb21e5467783771b6221821bbcdd302f50c7e2a6854f078a218218ec033006e125218dcdb109b10b4e1278ee905b636c4107865322061272168c1c304be212415084eb11150b3e167829f10b90b3e14f81c3108613ac150887683870a8401a8d130386153415582cf10ee153c7a58882859f05ec15580351a2600c401b84e110ba16448cf82d085570a8415541c382f60a8461e81c30557097c270888a838700c401b919f054200d468982ab03860b3c168c84d0b7242f2167c0351a260a840188037233e138415542cd8cb2132424a42ab90ee1fe44288eb10f6e387c76c88268543019c019803700d618e4150417b82f60aa431c889109c221b2154c067006600dc03582a1892a3e3424d429f806a00dc31d822c853b142c707417b806600dc24a817b00ce01ac4d784d8845b1674299417b853e0a740bd8067006600dc035822d09c21f8214fc639006600dc14f82a1054711ec24d42a189fa455a14fc63900ce00cc01b806b23120ddc26c84990c320b1214ec17b00ce00cc01b806b0fce08b68c484d9092907ee0c38c0282f7455c0198037092a019c035817b093612a426c417b801e06140198037092a1c3472281fb00ce01ac31c84d9030a01940198031001e0034279817b019e0d243e78e6d1ca6061c61042018c1a186424d41fb86da0b6c127800f001a05cc1a141f598461a1c61541e598463bcc5fe41cf905a05a441841c38b2216643f9409b80fa036404d921c82ef142c3b186f51cc105a631b918a826b0114020858d0b020ada061c0c30b42030c60b859d026a070c60c803d181205dc061859d1a9a301c0b48b81082a1fc442282590a3a302c2f08c1a838700f46048177018616746a68c0702d22e0460b83e90bce177c8f98c0b1836305412c851d0fe905de2d180c282d3030c2d18039207e2eb209acc15018f0f9c8f940c380722eb401e8c09182e2b9c572813500e205a415282ab0186031c2c7416982ee00e45d6813501d603a40378071007a302460b8ae715ca0a8c83582110a8a05a20bbc039175a04d407480eb00de00f46048c170b06075c10881698a8617d209ac03d1812305c5738039175a2b9409a8149054605a42a18453088a17d401e8c0900722eb49208265182105a660b803d181204d45738039175a052457282a303ae114c2228211045608bc2fa414981a2007400d808d011e35448b483c8826b00e45d6803d1812305c5738ae5054a0a7c15582a30b1e40bc2fa8f4b0879037e0b682e32249031e8178f4b1cc902ce01480390e41028e04e89c906a6271204ec36106b62702029c6611bf50146243848f0c51012647f863909c2241a004c00915be035c5b8400b83860002004c00b0012035c2a8400b82ee002600480d70002185c31186250a26146409a80a30012037c09a8ae90202002c3118625022a035c00c804915e6036c56480c715de005c059809d15e2073c000814916020e24054840f009e014c0288f6f23d902ce00083970a1202ca04ec3f7045e354c04e40c78c2e18947e88b07088e3cac0d9830e816713a428984e1128d012600c80a715f1002e57480090062035c2898519018e2b2406d808115e62ec42f68aef0092002c02381e507d205a40a540498a32144c5d88001072e17b42848ae9018e26d428a89f5053a3ba40da897b02ce2292005c00116020e24585804900a200bc5788879039e002c34b87390dd6411405981fc826b002400083970a26145428c8135160607d452d80c7008a011c56480db15e62ec42f6850910f221ca0fac001020a070e1cb837e826b035c0e140df81ae037c09a8b03038703740718ac915e608b418d41358012035c06f90bf057e00041cb86230c1e3fec28a8a5b018e01140238885159221e406d891c81bf002400083970a2615e428c860f038607d40638ac901b62bcc5d885ed0a12037c2f7866e81bf17b457489b50a26264406f81b7088604d20fac6230012070c00c8625022a035c69682bf15d200041cb86170a26183c24990a103f607d47e88e1a83eb035c00480a9081e34b4080804f00a60144000839715de07d41398af301b62b240a48b0107120e643948509045e2bc40e78f6e83f7144c4aa84e3150507d606b8d2d0b0e0b4414041c38012035c00086170c461894289851901472c0c06e80e315922bcc0418a3f018e2ec4578811515de3dcc0518b0a81bf) (ReplayFast.packedGroup 6 0x37240e44439831a2ffa0e4c501087a213c21c805f00ba072221ec05f00ba072421c84e30f9910e6023804118ee2ef421b8c6e885b141463b440d87e60ea42b043b3859640fa1c2c7851c9e08e423785a10b86100c8aa842901de0e5c0008d91235a0b521c1c455089a163a1c0ca7f0391043e0a7810f1e750dfe8ab864f035e0c5218fc00d1aba36f218ec5b908f21004251850508710c6e22080d3019e11d404685c521a10b460069072853703a474480cf08060a6a008c01112ba139c52e401189ca0042003c6c10e6a02e400383b285830e241e9839a855f1a2c27f42aba1ea02a413b90548543195425e84c30272140214fc3b11e390a5e1858ed3061d05a606585d106d63a2a084cf691eb210ac141852921c903261b9923c80d700343108de71b7d01a600e802102f1019e636837b18b101961ee8398806f16bc12580a5050500d60a1812a806709440648094804f0d942e2824f055d004e00680431c3100462748926801f1634216400d801a209400682a1104e003c2c8831e801f004415c800d102e00cc3fe800f102a0d4415088271b5a112a008c00f054200441a491588023003440b80330ffa003c40a83510542209c3158dab0fd9003e150800d104e18ac008800f02d220a42e080330ffa205c00987ab0f521bf43978fbb06d217ac2ee881f004e353c3f6881d047e0af48cc90750fbe0a5c40d4013801a0a844138e4d063d004600682a1104e00444108e87002500c62d18d3e80270a840068827102e209400888210c62003c0b488290b8200cc3fe806700ca207c6a7881d23321f7c0e48357190231aa007c00d104a0a8400688270a9a004441081691052170401987fd00ce01a42a783211046192c8c983830fbe39343d18d27001e3b6c40a400f80ce003c009400d854205a4019806700ca01a40358321001a204c448888d107a0c64018854d002237bc1558e4d0ff61e8c3d685a31a4e1a8481a8833004e0ae41c2403182d22234018829f10f500c61508169112220f418c86330066204c1558e4d0ff61ea43d185a30e5e349c32d90350c8620cc42d8027165a0ae43f5835715390036084800d0635009e01880351c95004e1b48d9b05b642bc1874011806a00dc298400d806a00dc009853100d2019c1908109001a004c01380110066084440788750b22078441783512209078632783691c45009e019880f0b8201ac28a82d10c96151c43a8e4d0f561e8c37d8d27222a40d43fb882f0b4634fc1b48d9b05b6112425d830e802700cc034806706420424006880f006200d42a6829f10ea1be472687f70f46168c6939035105e09247dd85eb05050036319806900d60c64009851b0b2239343d587a90f5a387c382872f0d420c742a685610cb63b64290851f0cbe181432181e107ba0bac0a3837f0bd20e041c2834f0e02003427b84e110a50036019806700ca009c00680cd03922ecc739803905220b021bfce4d0f5a1a844448de2863b0c640098e4d0f521cbc74187a31a4e019c032831d0392389a18ec3190b8200cc033806b0706218440690351206367426c88571c7e13346294013806a00dc18e8531063a0c642e0803300ce0044009806900d621741bf8383042221c48cc83cb09b221542668c9f198d0dfe019880b00ce01940e487e306ae31341c0871f0e2240d41b4882c863b00cc18e829f10150c76033806b06fe136418e437f8c660c642e091990066019c0328031001a00dc06681c906fe0b443f18357189e31645c58dab176617a405a874118a10dfe034806b053e1582084c2a102120a7c43b41098542222c41d83190c5e01a403383210066204415587f902120dfc4188351231d0e0e32585c1002601ac2a391991f820f1a1bfc2a10066204441d82ab0ff2168c0188035006e09241418fbb0bd638fc62b41098b460a84019881100ce00c401a82e910620924141810918710ba616c82e920690aae019803504ae0af40f18e2f190d0aa633785ad068d073e16d831482f718d476541778b2a05da0b4c17b055620ec0b482ab106e073c1bf881703c60aa401a806700ca072c61d437f8556205c0b482ab106e073c0f18e3f0edd0df616c871885570dfc1ac81cf055618fc8de82bd0e490aae41281cf04ae00cc717837f057a0d6411f85bb02f600d467a82ab0c8a222c33081690b3e21d444085950d46078c28a85bf02ee20bc6448c8b07f60cbc2c742ab86fe073c143c2bd06b21c948de41cf86fe05ec0e782ab0b3e0a1c20691591ffa0ae4124843c850f0dfc14387ed23a21fda143c37f050e205c8e88838850f05ec1bf81cf0556167c8ac8031006a0a1c0b4803706fa2084412863f237a1edc1c185ef085a20641ff91ea8707073c1bf817b1f920aaa1bec37f059f0d7c2dd90c720690aae3fc888b22b2168c15c8ffd10760924413837d1061073e1bf85bb02f6073c3fc85a310760d641558827218e390a155c37f06b205ec01880351062092414182b907061c746778ef51dae191c16741cf881a073c154c66b0551073e1a2837f039e0ae4155843d905e20ac40a863f063233ca155c2b906fe16ec1af82431bba0aac16c87190c7e0e0c41c42ab86fe090c2dd835f1bba0e0c40b41cf8b3e0dfc2dd8031006a0a0c715823d0a9a073c15588170f86209431f8d6685570dfc16c82ab0e31073e1bf817b105e20ac0e788150c7e)) (q (ReplayFast.packedGroup 6 0x38e62380e318ed0b266158181172106ee0dd8307036d0b1e16482c700f1220e4418be0917f30ac0bf8be8913b22745c1818317a922760c0817f16f502de05b8d16912b102c85c41d9808a07643e9489189ca286a446cc7d061d21de0bf88768503006c0eb8280911703740718bc491133cd40db42a9855218e41a442a985520d22443c1ef0b1d22162d78d3f02e9116e063905d08b5044e15f8112910705fc61048818b5e09ac2c7487b891a10aa3e6c7cd185904560208f810106045243bc183170d21d60be8b9e8403185c10042858b5e0a12438c187186d2136273884c90db123c41b486980c6017c26c48619146217e26f889c90bb09ec74e4845908a2f9a42dc2732285216619f834a9073002c41c48579b3605d242ac4e11145214e6328bff0312309a428c40321c5213e0d29040801f15f40074095880e0252426c4e91309212e2bc8585085121261bd8c40908f15e42c284308fa7173c3e986ba822b18943118114908b05fc613427584ea39023b2c0771ec908e611c8764908701cc14b484182ba285426c47939a921e4a418c83117b909de13382770b1d20fe85b80a8907b2e340c18be090770fac1e6427b84d209ea41ccf47085520de0ab8e70840345241004835810a415a419c5af085d20c60c18b88863f0b7418f482f988e0dec634482d8ba2116a415c3691de120a62bd916a904f18e424d46bb8d760092412c5a5224d206e40d8bd102822f7a411d00109f2385a2cec57d2485045608a859c90270624610428f8f323efc6ac41e583ca0a3c5d7818d17ed1db63b680e3102520861ea8c70903f087c1138c8c807300ec01c8baa903b0f6c7b3481b828a04fc5fc476580821d9240cc04500f110e621c8bb88f0f30b45df8187180910e621c8c648edb1e1c3b68bc290170fbc078880a902f172c8b6481584a239bc158481381b62ee2408c42319b9203e02383e700f1203607e812c81370a4404d480ba0c642b2403c5a1241d200e37f8efd1e8120061f584b30ffb054426c47fb805e3a4a30ac6210c2a0c3a3fcc8cf0be91fde30f8615029a056c26047f58d0e1a4a3f9c437213a3df408d47f18fe21fcc112821719411fce3f88c99043632a23f8c219044e088c64d445f9eaa0b021dcc4a12062117c1dc46518ca2130a147c1e5031606245d54003851e000a3f7c8f702d6226a3f6cc2b03f707ec5de47eb833a3bfa3f3c1431e291f963f2841708262e8a3f2cce308322e9a3f1cbc5086e32c23f0c4df12151f7e0788c428fa70e7c01247cf8e5e3a7a3e6c17f17d50b1632582c48f8705ac3ad8d271d6e33da3e0c00d0a5d1efe2e78d7a85a3056407a82d080d7189403547b1820a3be20f7c1d303dd1eae1f080a08f4f184c31384928f2716142bf845a819b006409980cc8f0b10dc84d8f7d07691e060a282e51ad91df6073819f2056114489741ed884603c41f78153212e43d471e8079003a07b47fc477581e20fbc83c47738b9e417222bc2d90c66115a195c54b06551dc631f8ea48edf15e4337476581d201e23b1c7571146059c4bc475782d6058c47f47558a523e823a7c043008a0c2a3a3c895037e06e407380788e8b011411780788a4705ec3b885228e8318fc1e7c359079d1cf60e28c2286533d441944735917e138c4d547278d22363a392c62909261c861cb800085a7172c1278365041e3ba41698dd101160ada38fc3dd07350a7616c829c8a7707e429d471d8ab614aa1e0c20f07811a6634c84968e33110c27d427f8caa194c3d84237846e08cc13f43ab875618ec24b470da0aa4292362c0e7188902fe31f86470c8a1b1205bc6051b01001608b84968007085c7b086bf016e000c00280be8dfb06846f043c18b923c441e080cb06e20adc128824d0d620094099915e863b1b8c3a7873d07620c72377c4ad09f51b8e3dc867f0b7619f43238daf1dce364c2718959126a25046d888da8d9f230c4788f9712091b164ca8b2d14f119a61a88668845308a48b146c38cc216fc6d1447188e227b2055d0550155081e103855d1c510e5620283948d7b049400f81ee8d7711f41ca45b78f261dd473a40e5830e040470686d301ca406a006c00d0b6d13b600684ec8ac700342b146b9801a346a35bc00d240d1ad60068ec88d63003479646a3801a45f2345c00d227d197e0068e008c6300346944619801a3faa302c00d1d4117c60068f248bcf00347844481801a12022f0c00d1cd10e4e00683928bbf00346f345d1801a365a2e7c00d1b0d11f6006847c8b3b00346c14593801a34da2c5c00d1a7915d60068c84804b00340124079801a01e22afc285049609240b845538cc647022a8c94b0eea478a1ddc00d077515263c487648177050c25084370175151e326924a870305641c045338ca61522298c6351c6112a62e184a8890f162c243452f8cca481204ec3630139104607384108837146420d45218b6a1dca1bfc5cf06fd046e1e9811a8067102c01942d386ca0b4a28ec215214d142628b8b1289a3036490e448385be120a061c03b018512f60c888d28953100c8bd44878afa3a32234c00d07f208e470343918a4e150c1c844678d3a1c4416c8d151f11118600683a908fe11f46c380a50861115e323855e86ff0b741ba824d04120dfc15b44538b5634ea21ecc7d00a1072621e81c909be138c3e5443d8392210427387d08393) (ReplayFast.packedGroup 6 0x6c00c8aff00161ad459d41bb8692167c33082b5057e09ac0dd90d315fe2cea0ddc2f71886170c27d81bb162906a63498b92818718fc562408b849e4782001c0031eba2ada001c2b510d21d947ae852b0cc2167c00184ed02da0d1419b8ce701160b5459a86b5041205a2045c52b0006339c42082b502da261419883451eba2cd48aa857b106228945f140038a56167c31c8f5d00062c6c06181ad035219bc2f785d90bd606f4045887b23fd06f6034845908ba194c91640c380d2488c29580031636167c31c82b510d23d7433785ef01864554894810515e1030e2cf86390cde17ac2ec85ef24462c6c3308f5d0116030c0d5879321ae475482b810509361a645f1845b13ea14b416590fc818701a4911859f0cc23d74061890313ea47540828be2811701a433084fb20da47fc246810511a605e48ea8a410116290c56940e385960d1a061c0cb037a473c4008716800714ac2cf82b51eba20bc0d681a90006170c72a83f91e6a13640ab91fe800714ac2cf86390cde0ad441781ad00d206a442786610eca3d740c2906d0186295c2078aff166a47fc41a8d3504d62c5c4c288411262126c10080fb10361dd42e285d301c63e44110800318de0f5423687430dae1aa4094802b17a5295e15a882f035a057c7ae8f3523f647fc24688d314ae282c1b88d21139120be295859f0cc20ad47ae922300d220bc57f800b15e2170c8aa840311012bc631c866109f62cd48ff808504d62c5c0de82010b8a385a417c52b0b3e0ad47ae8f35105e170c1fc84d902ae2f8c4fa80cb1bda0d1a512c37b242120be15a8f350eca13ec8fd91ff091a3c64469882f144927d64fa8af08a573d7459886930a560e141d74a3f947e3a140334b3b89f622fa59cc4fb05912cd627d8a9895ff1c2c246815715fe10a2599c34b18c52cc63498f5d164914ae27d8c82845b14ac11685d304f52cbe12183511bc927d64fa91a723612ca62e282cb22390cae4e1832b13a12c9e2738a0a964b0d246314b23868a19d2590c3551a1219fa58ec4e914e92c6e90d80ef1f623cd258ccdc91c792c5e0428113217d2c5645f8b0710d92c4e7098b0f9c9a251a584c45711d52c1681f81c295ff41fc56b4afd86f6088c16149f5940e28e41af89c68af7139c512445d88b20fac48180691e8648b42a2845d0af627d22c4c58908b92bce61a8bf302fa2e72578c9db14720d4450e46bb8ba21aea40fcb9917e205f46194221903e0884649821d19512bbe0b38a1c93c305ac4f04aed8e9e275a311c2db0c450886112822095d311f46d046238c0a0d0a307c60f0c4a188c39243958e9e0c3c4eb862707292b9e6148c6703123002572c001072e211a571c07f01022de2161c08103160b0a56ecd8b1ab12b6e2c98f4295af15ec2c085f495ab12541f78eb895a30fcc3a2445588aa432a567c57d0b0617d2424cc5b1092312a565c4e913192b2623e8eb300492aa65548a90958f2e340c08c20958b190c53b42ab81ee0aaa561c0f1158643d2155c2ab04ee2b0e6628424958310047e34abf81e23cd255ec20f06152aee633850518c92ae668185b0949f482c7d249f78b3227da3d7c62f0cb718fc3d7865a8deb3e7c7fc85f48ae711e42b68d7f0dea1ecc6c484dd0ae60ffc5278e6113d51f8627187e08c0f0b643034ab78d022a92559c0751e5d2ac61238024885b10b463d4aaf88021d749194aad87f61372554c4e9129d2a9e2b687a2954b1a4c6314aa3946e13a44884a9f914a22a42a788a68bc7175c2f14037806e1f4a54dd03f015a43d4044845c953347fc85f88be80072f3c6598ca50006306254bc4e9146d0ba64fe8a1d13b60c6431782e888e313d42e88470952b271c4f38a3923a2281a549c4df11c92a1e26f8926950310942fb4a7d9e5603ac215459d89ce295a2bbc5d70aed10c62d0858d04aa167421884731a5929e621785d70b1d29b6000841908262af252ec63f06aa0b648ee8cfa94b33e5c6838ee686370b6c52c830e81d703ac18d4a5b82ba373252cc15d14fe28542c981ce8bc7178c2c749c5818e46846ad483980de042446c89c51071295666f837b19950fe61fc83f50be928fe1fc83f50bf128a61ad8c6885c30b8417183330d6928062d091b693ef164439a423184623a724fac58922b527ce4bf831912e50c36309830c93df1b5c37f478587aa1e123f8c6ff025604045ea40078dfe001c36c42218442089c3f88d59190d27b67a089dd8d8e2036369880c93af1ac418749b582ba0544410444583ca111c222903c8ac709342b146218c261882238c5c308e120ae1b28a86842b08547874433827e10ca3c9c7931369203609f880c9043193c415481f8446207a361c5150d8516a610a90f286bb170c8fb41098b520422051c3e310410276051809d06ba0d5c5044881a0aa22024e5c353243d06f60de9133021600923b7c60f0edd272627184e71395271679f88289383443c1a3406780ce3122089c661068a044a4dac5850afe1172089c11302f126be3098d7493572dfc0c18bd093232dd40c18ba8930b021485f834502f1255627089189103220469646218c42189441b494b808e009423e838b093524c631d8f86905f20bc62a491d9e56400417b903f0806443a481c5170a2a16142bf922e91e32c1c1648b091f01234e4698ba108262e92469c41708323382468c6b12305))))) (q (q (q (ReplayFast.packedGroup 6 0x48d486983fb026a1adc0af820505da26a453085b904be3ac43da87b30e0a362426e860913e218bc18c865b0a9a384c0bd8a6e85db11e426e869f0f7239d46e9910d14c908165178a2d1f86081212ac099050e08848a2800304aa0bb4196cdc908de167c33286391b1e3ec40d48851224612a48698a4f0f1618141998a010a821c92176d1af04be030c33c87bb0d420cb417682e9137d0bb68d786790f6636243da872f0e0a18bc18c916f19ea15344e889cd1c2611e420089d509ba078c0bf82ec865b266c4cc8319079d0ba61ac8d2284ab02641438221228a199400189c7145e16ec23c8d7f0f6e1ecc6c48fb103520ba4516840322aa434c19b825485d3268c4e3840119861374518815f075210c46c0425588de35fc3da874b08f2191c12a836706590886143859f013219941748221001a093c06f836b0b8a46b48bb83fb026a15ec12f84e7148e27ac4d283190c7219bc19f8d7702d21ad415c85eb0f320ce4105852d02be29442d98572867f139c523847914820cfc73a81810eb90cfe27d8b9b1cfe29fc6fb8b34844315ec27389c913d608844d242e981324514143c099067e0d3417483af06962a5c58e864709d20a1c4ec434b801a037c1b592351c0a04d42e7433f813219940018249075e2a5c58e864709d221ac23c81a921a629a473a84010f660cfc6c489d909ba057c35b433fa37a1ecc6c484dd02be3602170c3a905c10cb681f907b036a47c4195c127094d0ba627489b085c318ec89342d5a27a0c52132c4030f81088667a825e840b11e426e83fb08021f045164151868a367a091c1b505ee38ea065c3171c1502660a880991426032c7d88123068e171412f8a07142611e450e86470cc20afc8888f7f059609144f183fb141e13ec31783190b7248cc32d87b30a9a362456b84dd08e610940c08b911bee2e6a091c25f140e287432389c313ea46f43dd86a11a02278a065cb270133054412f80cb0b3a3ec41a38a7708f22bbc04c80c30cc227f416c862f065a048c5569110824727f451c89f505d23f340ef87131a260a7454240cb82a2097c06186390cc2000c0658fb1068e0afc73c822106e244441008f7f23d204d420384fb19d60824102847d15d21f4c24986df020a048c1d2874684430cac54a40cb82a218e406583472375032e0a8825f018618e43308003057e39e44e48371222247a46f6813504120314065847d229e124a100c653038e3d2c40b83c107da37a41e341bb8b4239548fc835c8353185c307415182a213a450d415189d229d40a88371152228dc1a486931c91054654889d906be191c68f40038006219c0d4893b000611e412f84c9129a35bc27c892f02a225241008f2082a3000c0a88e99136a13620a8c0031b8606a447f80031276097c264894d0c560dd46b784f9125e11e448884e5124208044a48e990376136445e815102ba166455e866911a908062da83b121661d340eccf95128d06ee12f864f127611e431586431d32032426c88d502a205741a88669061e0b5c2b240b78d4602da0d4c1a91b86000a0d4c003056a1d947ae81a903760dbc0ec85c11f820cfc2be824f04aa022c06883f90ffa06d20ecc00303760dbc0d483390cc60ad44348f5d04920d0c30d862505c618842e087bf188622720ddc00306ea06a400182b510d21d947ae8fc103b20d2c11084d920fe3a641a582210b82198c6b7864f037608040e18af90879080657c879a83770fd416a81bb07f22b3c1008579037908860a88157160a06d20ecc0030b4617040d488691eba35bc3278221107609946f680c506fe0b2c8f481af08fa0fe426c815d02ae0c3c82c834903b23b3a132cf5d000606a4110864f1ade168c2e0866310d21d940dd8151040213641fc827315f210f44414201835e054409985e1087a0802110cd6f1d32032426c815102ae06d441182018692070a0dec0af1a5a2b0c8a485a1011210a20d4c1a900060dbc6b7864f20a60c6a0d4c00306ea01a40018663056a097c2e08e2d23363f0432781bd20a641b40d486410c8629c20dec00302be17040348663056a1324716919b1f82193c829906d03522c742748a69151211e420083b109463a0426e41a9a16a17740d441bb9aca0a5a0d4c5151e2242d486b858b15d9000e12f84c90186000c4a781a90b3e06f448881bb19da0d1447588bd19ea3ba446a41bb929e23fc1aa8ee70f6a1cbc0dd41bd800624ec4a7825f018613240af89110ada1e540ddccfb11d506a6001893b129e0ad44348f5d129a06a44888693075e2c2447f86b7070a0d9c6d284fb23f906a6001825f02be06a449d894f018611e41d79155155e24ba0d4c15f04be000c4a6862b1276253c06182b509923cd42b687950f4619642a68b128007000c34080031eba2a92001c003056a21a43b28f5d037606a4330859f014e2ce40de834505aa00341709124837b3d7400181bb0352029c1a38b390cc2097c06184c905960afc13289f521a616744e485bb152a19ec3da872f19f639e44f140a78b3e198442d80a704e6363c04485ef149e1c8421441a983520ad4434876510b609cc1a586b705a906ee0018f5d03761994110859f068a08042cf82b510d206f2110c1bb1eba2a8c3498367147d06ee0018f5d0692167c0dd82019672170c1fc84d902ae22720ddc3490b3e198415a8869037606f60578d2d198a) (q (ReplayFast.packedGroup 6 0x150c50f4039858a2cb432a8139077e13d401c8195033e06840418053068e0d241ae8fd30b460afc6f6866b07822a342418d7506160a5c16b862705ba16fc051847301f220a485c868b0ca2436441989c90292138c12f89290b3a0c642de82e113c505263f08a9504bd03e62df8627057e168c1348d5910ba0c7c8d0871d071a417c56a40a381da09ac18f9146810700e40d0819f032a020c54682c50caa35d430981390c2a18941e0847308522bcc1618384810700e40d082c501da37dc6ba8613237614f201cc2c5165a195409c853d0cc2167c01c81ab035a01a4911832d010633b43358347022613e415f8ded012602442f1842f050603e40518add1b320c2c3138fe3142a08b430c83aa814712e44218d3281070b14596859f0caa02140898cec807314f42cf8661058a13d432a8139077e00e40da8083113a08144468d75061601b40ab86270f4e0a841c58149018a2bb2041c32d0cc2195417b903f0106385c15f82450b8a14c41048ecd0ac648848a4902f0b9e0e541028482807314f42cf8661058a13d45968655077e06cc2b9866b068e0afc01c889d10da39c423d87251d2e017c15082ff07161ae46ad90270b7e3b0c2ad86f4807314f41628b2d0ae60d1c15f866b0cc200e423d82ee80730b141df813909ea14f433081b30ae619ac5968347057e052c1358563108a1db460e82790b3e127c0c2881b0416088c23080390af61fc436c90a30d56028c2e9905509da10845f2817f1849028e63a86ef014515ee5e8817f17ed158e2cf86610ac5052e135865510da39c40a5847b1d2e017c150838b0d72409c4e245738d0214f2210c421229d15b625788368acb128c75a45638bae03c4386414b8bae052c21287de8a973da421785df068515162eb8ac28587088c161887717b10b0e0c082c316ed13e628a85bf09f114f61df86928a630ab48f4903e8a5719948d144f98caa2cb48ad44ed84d609f42c744a7897e011c2f344a38c1a1844260447388e606040bf8b7c88e72e140c18bd688db002c63c41138cd6044c1a34461805600b45ed445d8caa116222dcb2d0691115e09c84570371116609c8f071ae9115e09c83712351069e0d381ad09ea1954596830b1e520a848ad80690a8a0f2221dc13903690a067048629008a12040e88280877f0efc1624429903e0e141bd8af287f3363c592420594fe1b7c0aa8c7d04090f3e522884a86df0dbc61b43c182a639c21c2cbed172a05f4617437f9f4208d42d3888686df21d45fa436b956637f21aec05d14bd0d2e18c8740867f18fc18c82d906aa3e9c7a7432d80c2017c190874e86570d147d842658b560992176c2a91f910bae2a690b485c30d7c86391f4858b138c0014287868e3ec20bcc0690e9e05e409989d6815b02b490680ae8443006c06f420b983e05fc5ef4205862a0c3c50a85928403295465c41eb8b8640fc72a8a9a83b3008c1e5413585b604d20bdce1119ce2e4a0bbd1e9068d05a62e18c4305ee16220a8c653102e0f0209ac1c706563b92064c54b248e2c8204ccd131d3e07ac04c40c38c7e3bd2058cd43079902662d784608007000c7e0800301623ef4006892f1276000c058840101862524200847906de193c16d8d6f01320952061c36f04be190c23c82c5129a18ac272892113a6251c2858e4d0f521e8c3c7875b05ae13740af910a8163003449d800311fe02c44a48dc304be19244a6891108f2139449088eb0a1a289c0ec80308163000c6e1800d129a003449d825f0c56190c23c84e51242274c4a3850b0b221ab4475400d801a370c00140318c5e3e8a006c03109d22a24006800306de29d423c85c11f82193c67482db14d20954200809982be069c26e80c30629003627480311512000c50d816714ea192443585c106ea3f04534800d02f6097c20083b10b6a1d8439d8777087614f492480b103f22a0c2b182b68063000c12f864b09d228dc4fd831914ea190c2e385150b820dd47e08ce901920b6c6d2882b221627640af816d013205ec012847d0ec21d7c68b86fb0e5e18ec8b78a830a9a44548c989b1071e00c2064c00d143603247a5918105b226c42a685311505037e2d382e08187294c3b0400588ee001417540998e0208340d38314801b29d450d89d9146e29a40b3847908022cba001c09911d604d406180991276253c001859f0cc21f44488825f063218bc8a288bd19ea2354006824f01be46b41fd81510b6616e44a4892f02d2082c2f8415188f2191c33c87b50f661c146c484dd02be449416b91851b6904d604c88ff11d6253c49d864712220d5433e84790f66181c317825e818704d48b980c2826b02644a688eb129e24ec0af8135117a2a9c6884135813224ec06184790fa213b4332813502be253c12490d3158224ba09ac099129a139449040c381322534475894f127623fc22b8910813304d404c8221040a21bc00180c302a21adc4ed89b314720af411f89fd0b56363c19684fb14d6097c20085bd063205dc54282e10752384c00f84950bd639fc65340c3826a026411089fd02be451409a89b314ee11e404c8221147208140018639065a29ac12f8401018613743b0875f0df61ddc397916f0a9a384c54291152492276c1008a8a84ab0b6c8854221826a2aa2102c1350b3905ee53a8a1914d104d604c8665050e167c110914504aa0034127836b0a12) (ReplayFast.packedGroup 6 0x6b60298665007207140d481ac836b0b5418741ad835a1a0401c81c5035a20f425c86df00a620845524093812605ca0d6c053066206d40d68205a3b23e620d6c1b50b3e014c19a80390cca394488381690a0213fc29585d1020a06b20dac05306620cd419b8039038a19941a685a3040a170429590d71ca2441c0b983930216041410584fd1cce154c10e829b0369087688385a3038a0a0c79e90e51c2a06d60da8090841745541d74205869a168c02983370072071433286931c220414699805f220e1ad428041a99fbe06a20ebc43f0bc506d64c88be3031a26aa029c039038a014c1a38af9036a19840298205068e00e42cf81691f6245da0dac053068e06d401c81c504161fd40eb86df02260242105c03902d208140298347036a071444180ad22c216843319055158648c2102c053068e082a089cc5b10262fea029c039038a014c57c811300a6277a089c2050dbe014c0da8039038a08748b086631f02044c3fa81e501210876029820b836a082601c81c5158d081602981b503af00e40dbc1c51105044e02980f98072448204ac5a30b82451c078900680a70d24154866b057e014c0da80390d2205a427f850108f606dc36f856d0926044c07c8094822700e4280811309fd02560e486550836041c26186290ba20e2c04a90b90d6103e601c834905521a4407c41b780720d24154869109fe11ec28081690b5a0afc02981b5038a227441381ad09da415458c838d0d6103e627f80f90a0106d601c81748367176413a41b199ae141466a41ad8c7211b476041a784460874648419d959e15048f8417b82ce25f20bcc4fd219e14020b4c5c10b8614020aacd430791052e3c380908293396c72780a882470a9c1c1411388a2431207cc443218902462718aca807302445468039024605ec16280f9012200e4089813914fe363c17b888882470b1432a8d1d01f30b1459680f9032a052207cc12302aa00e471d82c5165a03e41628039012211ec73f8021002e00640a583470c72198433885790d71055604891b9058a2cb40a4c03901f205220a5c0f900722cca07cc039012203e425c81951c220b1407c8091165a29fc0ca803907f23cd207cc0f902472a3404840f9858a04e4596814b01f20afc3308091007211ec6c7863905de048a0a5c2c50caa02440aa81130cc20afc31c8e7081230b14596809100720bb20a4c34718c5030632a89d6814741ac0414091858a116c0518113119e0b140a48091018105260a481130342375c05188cf029636d4885414b8292044c6eb80390692031a0a4c0a31fda044e1628b2d01f300e459240ef84923312071cb9f03062fd2063cc3702fe2fd2060c03916a62d54162847b027219542608f4d02b610f41b740a3858a116c01c80a319b200e46eb819f034233046558c37179a2bf466740a38072318a03ac0751969025613e905509da0e3c012407599622f1465787f3186101a66c780ac807300e403a8df9058a01a40a440918326117203ac075007217942ec83bf058a04e432a8b2d1e52028c029834921ae044a03ac2c5027201d4034803901e63f5c467856480eb01a401c82c5027219547948075158e227402980f880eb01a41628139036e195401c8457018240fc17b888304ce201c8bf848d098101a601c85e50bb20b1404880691bae01d441e80530caa2cb41a483472412044a03ac039058a01a42f283bf097234cc673869308f618e403a8661034d01a61628039012201a444e88cf077e3b043494069812201a416284f5007217942f785d9077e1b7c7f68ac723b606d404a86932042014c36f85e50bd6176433580e3068e0ce41a190fd0c36189c3108d790986031c24940e385960afc878409580a62b942a580e321e1024603482c509ea00e41df80ef012a024409c8df7036a2c6c3494091807203bc2f285ef0bb2052c0e5853d0cc202440b483cf052905a6162853d00d226bc8dd414b80720b14034853d0296438490d89af0ce9052e01c82c509ea0254034843a812b0ecc70b40918cc203bc8a182bf188501a601c81a1035a01a404a80911139025601c806906e206b40d080ef22a209cc441809182aa3732034c2c5165a19540d881ad007206842f585d91e5201a4563889d0fea014c1a3886d0cd609b413a81071ce214b403a805f08f6124c20d877280d300e40d88f290bca17643fa8661052a33b201cc2c50caa04e401c814b00d241846db4069858a00e40a58095165a195409c84590e9e35d40ad862705ba0b7c7e98ff71cae131c238874700d205e404980910792236436183ae812b052c54682c5077e00e40a5816906e206740c98b2d0caa04e42b98053068e0d2433582bf06ba0f04241809521b2395c23d903d054620e420d8471138902562d18655027212fc26086271c1206cc253808321722254125809506d62b5a0d9c1d7230d05a60768df701da0dc40ce8b2d0caa04e40b48347069209ac72b84c106ba3f4c7fb86271c1206cc00d80890d8608420d9c4bf0caa179c0548e5520d505a607683710caa04e47a68fd316e2072c25f84a309821fdc3138e090502006c0448087010608442f185bf2441052e01c82c502932cb432a81390ae6014c1a38349057e03048ff80f990da36da060cb2d06920d1c15f80530caa09ac2b180c1010a044a060c13908ae06dc86980c102d1028e34086928107))) (q (q (ReplayFast.packedGroup 6 0xb9486d426d847615d2098c1310caa135c26041099a26384c7d88d8f04f209b42f48108894f167c18a42778b42100c2e18e4f05c209dc7d241b7836e24241af83511235122622190c888e73aa48b7447189ee11c4029847289070d54230447391d60cfc48844718072253a236c1751855118652e84c9000b0b6430587050c5e0c64002856a88bb0d5c6d544259492288c22e8a4d084a26041ad87710f761a8468089e888bb1174327868900a6247a22eca4b09d2247a212c039123d0356751842501a9116646688db08b2237c465833f11910a8626482a088b70d4c39e44599f8a16c44658e2d1f39115e23c87c288ab23e449388e514ba24aa220c4df129d10f63238d7f08f2351221dc25d128a190c4af4123830a048c45f443184962ac214ac5a3052910be5948429860211046f64425811e0a0a0bdc16302f5048e88d87ec8003000409141d78002075a04ac001012906ce00081b286ff00041bf4421800213b220cc0010ad9104e000854487f3000421e41bd800206f21e7c00108a90aae00082aa879300045274277800209da1e0c00114f90efe0008a788773000444043b3800241ba1d5c001228d0e76000888484f7000413d43958002456a1c8c001106d0e3e000881481570004055410f8002043a1c2c00121090e0e000838286df0004297436b800248d2075c00101d50d860008f3a80a3000402843378002310a19ac0010d710cce0008eaa863f000435a431d8002364218ac00123590c3e0008f7e8603000488842ff800243ba179c00109110bbe00090d285c3000482a42d580020bba086c00102190b160008f388587000468b42bf80023e02154c0011a950a9e0008f5685470004212429b80021e82083c001020d0a5e0008c78852b000469f42838002163a140c0010c5109f60008fb684eb3ba42d8427382c6059c4bb426992b216dc49a426782c63aba12ec63f1bb508c66348c2b03162ef2104c1f313960d8447b41f391360d5444c41f180020c020dbc35906be23da060c74f018106a62dd82e0816333ac0584155849210c2044c08908410526136823082230fb41c840bb81ba02ea057c74f11a101161eb83b88017087c3c040098c920c72000c1f3001243640004009801207cc1048000801307cc000888f1cad000600083970a26145428c800900c20114023814910f22c2c43188731fd207c415f879e80132be40f98001072e02bc42583f5108e03c4005815700f2084c38581a916160f7c207802f0b0a144c2bc85150a2e06dc7f4839d0e5a1cac2ab82730faa201c0aa8b07160221e425883890b2600240888e92835300041cb80af10fa212a057c0af00021874134825d155610640d4826684d302bc1348a6d04ce09ce0298b0684d315342bf8579075e0afc8a185f4815f02bc585425d84d243d2057c0af0bd21dbc1d740af961607cc4ff823500022c0c209825d0b0e18742bc80af10fe0a0c0d488b6815f223c0578269857e0eba133c723124d09568bc8314845b0d5448242098afe15e43fc41b78a26146417941ad86b20d8c44d41798072071200ec01d2101052e2cf8faa8293018c030886482232bd40a08ade812b175491b408580823a8c22887d280d3138c551405380a606b403485150af2144c31285870afe02141a0809521c242fc89c807100de15842fa409580d2161c3128053010a0cec15f87f50411021603485870c4a06b40298085057e025408883430d0e021403481ad057e00e400083970afe1404403885b015e43d44479220822300041cb911f2272212a04ac0690ede02161a68069012a04443438069035a014c312910b124600041cb86170b0a145428c8085104206d453f8ded1c2a20fa088c06900a602542bf8ede812b00e40e28693161901a60348149012a06b401c8111036e3ec4056411180a60254884806980d200e40a48053068a06b433281110cd619b434286830d0e4154696806d14fe199416d88211aba42c2088c0690222014a034c05302920d140d68039029601a40bc414b868a1994335866d0296140425490d3066612d427f414b8cca052a0bcc039038a02543e6414b82d245da0a4c149012a014c0d6866500723e047768039038a220c36f86930295052604a8053045a014c04a8edd012a0d340d680530cca00e47c08179204e09cc0a4850082f306b4029809502f208b63fa825482f300e43328f81007207143e686df0f0e2132088c0951db903e625691f0812b025434080950b3e06b40298665066e486c1a2911f01f217043488a8081f306b40298095068a199419b911f21a600e42804095812a00e40d6808500a603e43fa86930b82044485f8a7f1b4e2082088c5a31a7e3a9c088809281f303e404ac1ad012a014c19b8665007208b40bc86930b8245243d8849482f3014c3328095066e434c198803902f108b60298095066e06b490d803906620d3413e9053045a1a4c341831a845b199454085c109fe12bc18d4095835a3cd453f806f00e22afc1a6827d2436014c1988335066e00e404280950d26369c341830e812b199411685f7012a17e428185bf140615820d6c0530cca00e40d681c50351082601c8dd4835b06b4029820904ce1a44343825484cf08247dd8052841306b410480530072099c349866b1f5e13fa133c039038a06b45c9422d8b86163c21f85f6843b307c5d9818717f1) (ReplayFast.packedGroup 6 0x5427481ca801b003404840158082010c00a835d002e04940ed87e8802f014c0e540158396005c0308015024a05c402e805f0382010402180530fda07962718090824b00e40e540638b820a0a030c1cb0072017c00b812505b6394402e81cb00be070444e805f00ba0184031831101de0d141a04001800213fa0ebc5051775072e02f805d039607940eb87db1f621f2c26f87d083cb0cb40f282090f8e0dd41b887dd08b21f5c31f805f00ba0184031837d0f8908261b3832c83cb0cb400b80151a621f5c3de87c900be0174020804300c2018c3e28321063208720edce510fd9075e27087d0839311cc81a41a9848a0b2c7688f2b1bd505de0298da882d31c543db856e818312fc251847b23ce3a5a04ec31918a902362038019086202941df40858dbe0e442604033923639dc47b400588f618e4330821080030ccc23d86390cc2219c28086810b3e05a40028297095a027419988670a02014c3308639000a0a5c256800111360b5c0b48033115a22640d484588067167c33080330c7211ec330841b05be0cb4173808480670b84019408585ae18e42cf847b0cc2106c16f832d038e0c7c09786bb047a0e5c0468085132e25ac4ba91410a46264a046c96f12fa285c4b2897b06321daa042c3552366377c3dd8ee71b262652000c6810cc218e40028297095a12c4433833308f6021400081c500a6167c280866103ca0e0c046900122aa1f84106408d83ca0a940bb40018b3e19bc0b485010cc20de4000841b05be071c046843f08de075c887823d0411021634086610c72001414b84ad0b3e05a44338501066611ec042809d86f2000420d82df011a10fc4e0408d839220b2042c005095e12c42cf816910ce1404042838114b6420c22285f4810b001426b84ad0962219c2808085204a3e2c8f8840908160302042c0530cc218e40028297095e12c4264859f10ce1404199847b088a07944298383089a0f3c04681db159e0c2c152822f1f22400404e8085171e105c22a40058c723ad436f80048413076410484df1455082673b8a051cee0ffc50b899f0a1a16cc6e9859b0f05001631c805310ce0ccc14488ad1136226445482090c7e001444b42898d0218e475a81c500a6219c280833308f61984106828906f2195420d834711ba041c173c5d10601023604683828513079457384470a0a214a106c20d0bf50a1e2388286841b08343404287965a23fa114c47b04231954140420d841a000c596891111fe23ac3358f99129e097c31f8482841b1a44048825f129e244491588ea83b3281c73b8a38824723c4091419b8fda1b7c5f4417f8c7e1182048c17f131e193c451805302fe263c344809082ff05fc12f819b12f225fc19f89728337228c7d6809082ff259c0bf898d04be16640cd837712d9066e0bf819b0fb225e20bfc25f033625e433289670c7225fc0ec820d12da093c2e2817f1306363c70983a9074e344c17783c10bd61e6415841d992fe259c0ec896d041b33d44b941d9930e259c4bf863f12e627cc7c7876b0a9a3d2c4c441cd866613fa0cdc8a301220c8c143898302ff139c451412f8c7600941d185fc81cb000c45140b988be0472051c5c31fc901d62278e9a80cb000c4e740079892001c0e240478a7e113c7af4007989232e40cf81a1178a32b40038c9d055a0a4c01c8458800f001c24f8065008e3d4c65b406580ca0a2c003819b181a32e40ca8c310202067c5e2818500ea32dc0a184a119620fa465a888b211101d60388e5680cb32e40d08cad033e2f140ca8c310a2e011c65b8075042214d405183f507e20fac03240a382b6001c24f84d880eb011c65b815b000e127c0cd8c0d197206546188101033e2f1401d8185004607340e88c8f005a08349168cb109b202041fa83f1196a32bc84e83891cb901966588cb5195e0e243c2404799720654618819b181a04040c281430512001c24f819b181a12846588cb9032a30c40cf8517030a1b040328ff70342011c2a484fa80cb2f1421a84431e2e222c65a4047804608341e5400f87da020c2a181d8800f32e40ca8c31033e2f14040819b181a04040d08cad030a001c65b80350db21b040078cb511164274827901b017232c464e828b086a011c03280a3001e17e2032c3ed077a32ec11484b7191d011e65c8195186206140cd8c0d0202001c65b80350daa003c65a87ab033e2f1436c86c10102222c05c8465086a427465886e909f23fdc6578cb7078e0e1c032400f997206140ca8c31000e05fc65b40078336303465c8195186204040d08cad033e2f1428b81850992056c263800708c603d403c8819193a0ab41498809100a039409785070d8e1d3c6cc86db0ed20c5c16b80390ffe1bc43828f410a3a0b9a003c185197206540cf84c7186206840cd8c0d0a2e32d40038047095a421c2248b9700ea32bc20a84251066003c6c78859195501d625684f9091a1afc4f78bee800f32e40cf8cb51116066c6068195178a061465880750a320f5400384b4898f0fd41f883eb00e905fe0cd8c0d020200d436a86c902be09840bf84c68a331f8c0cf8cb88a2f3f4c6244515888e03aa0bfcc3102fe2fba289c0390239066e0e2819b1971140e1fb874480ef01dc10983c7070e1fea27cd01f1d362f144458435209113b60c18eeb2155131e7a08bee8987110c74d44b5891a2fba189c0fd0626)) (q (ReplayFast.packedGroup 6 0x25e0cd88ff1f520da40d98911021a097c0728357030a23ac18c81b9225a13944908097117a037c37b8946837303940c284fc836724440cd88ff01ca0d5c1458185038a083416d8fa906d2442c2798e7b125e02d45db419b91d6090c488810d01ca0d5c68287130e0a4714488810d0b22165c4a3892104be084468940e5812203940cd828704bd066e0728091165a06cc22c88ff0336253c048820d12220d541b88349199906ce12f819b129e23fc1af810d01861ecc23388ea833735bc048417f8ca60b7c1404155a31202fa062c5cb041e071c16282b7078603140e541339ba60d72098d2271ac23b82086c20d129904260c18f40806302dc072825f12220d4c01884e508ae24843d18b1280632444321854d021211e401888ea8213142c28691e5128d02de0988941121e23f405b8459232223a205bc0ad13162512056c941026202b447e8639121e0d540bf88e8815b043409885ab015a24b41b78459016e042445d40ad826216ac487863f086a3ac43db87b51c3e1cbc31c8b23117606e4474845922de171403584a70a1215342038e13127a472c056893e826324ec08bc4e11285043621284df1275042612e88e9121e46f43d98711206a3eb447e40b791d2250467a890e812f173418e4079921a0ec448a4037812e23d44af891b129e3ec403c8347121200dc2df85c512b6397c22c8641039101e64ab895f06660d144a2843b118e33f47c7879d0a9a397c37d8130806f23d44af891b129e19843178319012e255c28586391f622c8c48482d900f200dc4a280a599fa1e5c23c878c806f168432a847b0502106c16f82a700be116414181b304f61c0c1258037022e252a03cc6391646242404b89570a16246c33085a10c0618f421d80b708f601e4140841b05be017c1419023073e0c2a03cc8f5014a10ec03c8fb0814b257c48d86610b4218e47d880a71646108415185f51212100c2a681c908b214cc03cc0a50cc219ac210826b04f2101488b8078812f042404b85810bae36e204bcfcb068e0434463863711ea257c48d83a9104a463470e871d03a2077c2a685e90bd6256c2158641012e40fc8b782b10f3a16c437d825a821b0ea40aa40d1859609148e640b792be256c72f8641006102b62e5824f06ca083c539910c80e722c418c88c280d30da413e40419f5a18e47cc81c500020104774807300d20b2405688be80e707140cd820d08b20ef41e04041808202da000c6391f320002020c6390b3e19bc0e28f991f5a198416d83330ca613fc14091230082049405f8073041902de31c859f0cde07147cc8fad0cc20ccc77484ff0376010405f820d00e60cbc751823080e73ba416d8343016e035414187ed22360c1c08683b3060a017c89b807303ba12541d481f6816f16042bb85d7077e0e94216903f0ffa1fb2020c19b059222fc0488413085a0ad424680410aee06f2058cd9f066600e410682750cee02dc77485b1068a167c1de81bf09f6194c0588da506ce034419c8133052d0ef626f83bc837f167c89191550952029c3c58541140106e64878941117633d447440d1837e06e407380d0816f18e405b42d788fe0b8c1404275807209d41b38039068a18e433082e706720f2c6c780df0d22255c48d88c711ea257c31681e30df20af411f859506321c1c72f82d70ca60a021e5cfbd00720f06220892a877b239448588b719ea249a1ddc2bd118d09f6173827c82634454098436f88060dba1d3c4df0f120e9c3488a1a874f13ac33388908727358c3b8438988b2138c4e1437784d63da2151c26b05450d7650b83551229066e47888bf022e066a1a0cd85122e40d4482433594fe0c7e11d8012862305346c642c58272457a14ac31906a63d44346421183be38ca104c5c1052907ce6a78f051ba506b6104845880f301e410841319e96116205fc31f00d30c444568897012201a422c80bf113e226c0d682cf1b5e22643da872f115233f419988a0817f01a422c8897062222b405f8899059e226a05fc8a9062222b403484590b76024444d81ad0cfe1ed439788970c7e45bc67e854d114211ec1e28311115a229c322806908b2225c44d81ad1b261ed43978655236a22a454f916e80d3226c05f889300d2226444b8311115a0d5452c88a8817f02443308245017e227c177885e817f0c4445682450596226c03481f30b8a3b3444c88971b5e1ed438280bf0562247441481df1c6622a205fc069062222b431c81f3086a140433081f9041e229c2a891c911420eb432a903d08f604c408682c480d301a444983451a0501a644d8069114a0c44456889705a602fc4548a9f1f1d01a645488970c5e129c18888ad0c7e0d941698ee9225a229c0348dd30f6a1f3c430432d89c2024218fc855115506a627981a8854f017c153431181220c4427088aa86231a440488d8f10bd02363bc8cfc802b00540464099802a0262097c015025d0c2e00a843085a3005416842e7802a188a163c015159100de00a8036854b005416340b7802a02da14bc0150fa502f600a80bc80d700540354289802a421a10ec01508d1084600a8334841300541dd41db802a0c7a0e5c0150d61070600a903a82e300543184125802a1812077c0151b8d01e600a848080d300541c94061802a174202fc0150b9d017600a847c804b00540124043802a01e2020c0ef1ed1005e0348954802b) (ReplayFast.packedGroup 6 0x14340088ad901fa3d0434a803900362bac00f8ab500fa2b3486180e7086a0ed45a18c451691007e008871b0da2002c5708ad91e82143c01787290076144407e8695086600e400d8aeb00962a841c290c1159a34bc0ac8b3705ca2c441378b2b0446036c02d401b95b2002c550815f02fa020455a81151599004639486d3005e002c570803b00962a84288850f1a7203ec082869515d6020403f8acd156a0afc0c281288017002c58f8011029e006c59f801f0426086c10b8b4d165603bc0798af6803f007c56c802b00362cfc008814f00162c7c01e804d168e012c288850f0a1a07fc37986af0de21ce40118233007e2cac0278b4507c23dac3538ab501ae03744078af7159a2d0c0cb8f2b086a0ed2027c3ef01ee004a01fc011004608cc288850d00162c7c0ff86af003e2b64015801b167e00f40268b4700961a6c5a283ef0cbe2bda011c5110a1a002c58f81ff0dd61b8400d8b3f0022053c0268b470a162c442d4825700460f841f28b45169a05c411d8b2b1016096455a40238a2214340058b1f03fe142c008801f0de61d9c3788ad90056006c59f814f007a012c35380d7017a155c5a6401f80362cfc00882fd05e22a84179401b80220bd459e814f00162c7c0268b470a22143c286850b07ba006c56c810300a2086c10b8b4d16560e6c39687290de21cc41018293159a08e41f68b43076e127c5a481af0275006e0268b4707ba004417a8b3d029e002c58f804b0a22143c286804f0e5a1ca438d86f10e621b440ff82030436085c1458293169a2cac566823901d20fb41468b4315d60ed479b84351c2e2ad2008c00b163e01345a385110a1a2cdc10c81ff0dd61ba400d8011167d006e59b800b163e0864288850d03fe1bac364804d168e1bcc3b3803f169a1b7c56c86e100aa2c4402e852920a2008c00f801b007a012c28580cf12a2047405780ff15d606940b940cfa0a2007c00d802b0a22143c01c81190d2e05cc0b28aea80bb414400f801b0096047c09080ff007205cc57540558a22142c17281e880a31444286800b163e07fc37586e9009a2d1c008c50f0a161c7a005c6df060a2cf417c8b37009a2d1c0258ad900221c243bd800b167e00fc5a6822f07e647bc58882e50f222cac57b814d01e6010a01fc50d0a16195c11383e50ab1002e02682f906060c2456c802b166e0c145a38aa10a22143c285839707ba0e6c39687290e361b94368800b162207443cc8d59051e444c31d82811cb20174088807b168600fc34a80ff16923fbc575401195b22cdc5a3850f0a161b2437086e900162c446ac80110e3e2cfa008cb37168e0ea42948fcb169a195c008404f8a1e142c1cd404d95ee1b7c56c804b154214442858051169a087459580550e36013459f848b090a013c1b081f11622069c59b8b3d05ca07a491c879080ab01445a686df15b22a8428586d10dce03445758a3d0956015459f848b009e0d84588800b166d0156085818f1eee2d0c51e849f0a1e143402683d314cd014602a86df15b2033c59f804d0e521c6c36880d10e622bac0288a3c81a3012c07f8f37023a2ad401c8a62819f2a84288850d091612141b08b37044e07fc58f830306120a0202ac6df15b2012c550850b0dd61bcc36486e10dd21ce40268b3f091612141b08b3700162c440278b4d00a228f457580ff21d50146287850d093e12cc5a183d9076d013e1f8821d20a21d5411a802303a60a241428cdc809b143c285839b05820f445a184b31ea5012e57b804b168e051c0a18ad90dbe2b82025c04d0096015455085110a1e14340288ae1027e2b6402780cf163e07fc375921715d6040434b808100fe2b3415f8ab4819f01445708141166e04fc56c813d1542033a027c05115c2050459b813f15b204f4550804f163e033e17d83f8809f0154288850d03fe1bac37686bf009e2b34066c19f1691013e09f8ad9009e0204061d21715d5013e0c2804f009a012c288850f209e1a5c59e810103262baa028c04f00aa14442868051030a063c0cc819715d62cf4566808101862c7c0ff846b209d030e09e8aa105f20c2459b814507f22b62028c04d00960154288850f0a1a030c566805101f6042c0818aeb15b202040a28697166e1bac17c805783fe2c7a028c05700aa04f455085110a1e14347dc8f771aae127c5a183b70e6e1bc40ff80508187015c02a813d1542143c28680e7019a3ee47bb8d57093e2d0c1db87370de2030c028cb1f05f20c0c59b8051028a2b62066c05700aa04f4288850f0a1a008400c8137019a040c067828b15b210d40a28b3705f20bf458f81fd0de61ce41da8b4307d609b456d40c38a2214340ff40978062014c326868f06d2025c04780910eae05d40e28c20812f219c1b48348811f00e4018c20d01ca244404b84590186097c018894f0d2618fc3b88fdd0f6a1534397916f11d500c604b845901860b2c2e280e5030a198c180803106da44b46f6842f23d210a415f808f21ca03448ab805d0a4e1a0c16140318186025c22c80e5030a083408688ff0062455c1b983490351030e48880e5021a22f4061894f04be0e4c8a640c3812e116406188ff0b8a08341a683af01bf39f42d0806a8187244445e80e5021a0d4c0b58d191bbe1eb48a6825e812f24440728357012e253c2dd810d04be18ac31f91ab117a030c3d9869d0f6a1cbc7908099161d)))) (q (q (ReplayFast.packedGroup 6 0x6c631802d17ea4264362802e803700a466c8c63179a304c022804f003600f2027c03d003a00d466b8029182600b45fa813f099e20343a8401d806a335c0148c13005a2fd407e813f07c20f741f2801d19aa334466d8c6305a204b436a86c9009e391c219404f9022038a01ec03d0052304c01689ed17e900f601a8cd70052304c0168bf501fa04fc01d849f19b21284669811d0d9a013c823901d007a3352027c029182600b45fa80fd027e04743688759006a335c2508cd319b2127c5aa805909a6318c80a804f1982470c111821907da32ac6518449001e0a6404a404f830a012c66d82251e3e32aa025c02918260fb43be8bcd008b06347c28cce806b33640278c63186e012c0228cd5005a2fd40ad8051006a3d3443a40518052304c0168bf501fa04fc01d8185030e06245e68ccf20021fac37e8411173e21d422880071982038466982231379013e6eb8c6280970a2c631804b0052304c0168bf501fa04fc0278bcd038a06140ca8c3720361afc3658512809f067c838404b8096318a026c0532009012e0228cd501ae03748ca819f1799011686c8c62807f00b40634035805a2fd40149015182500b6631802d006a318c0148c13009a30dc01f80d701e6039c0768007179a2e7c0c3804b19ae050c1f0804f086a10dc6698e9b19a2011436a86d90d661b04059809f0576406a022c04d186e00fc63180e7179a012c66b80291826050c022404f80521f9c609404b809a30dc631803f01ce03b45718b9f179a118c01a80291826123466887e50c02060421a8437103a334c1c3906c808b04040c38128807f3f5c631403598c6485c61b80291826040401a8cd1007e335c1ee849f18c6012c3bf8261036100fe66c848f16aa106201ac48d005200d42518c630ce63f3c10580c0806b00fc5cf8cd7093e318c022804f036200d451d8c36806b318c0148c1302a6040403f80350db21b046c68c6302a6067c0d08bcd199e0364268904f0522328c65580f30456206440783ef19a6413466a404f98c602440ca8c37030200c2022c029182606140268c37030e01145e6404da42e318a025cc630052304c0c281871ec6039c5e640459372318a01fccd7007e012c022849f18c600a460980a10efe30dc07d81951df1012e63181530362363427a8774808b00a46098b55030a0afc5e687b110e100fe63180ed02a60f441f083e507ae00740218cd519b6334c2ae8488807b130c668402f90ea30da016c26119a900a666c919718c5008e660821f192a330410c8227194647bc66d401f84e214941d0401d87ae0f74669838b19a10046201863b0752384c00880230c3e12648cf846f03d640fc00f91f11a5a12b400e40238b4e18ec1d48cf91a2607bc177401f8b4e467481f8403056a03e40f540118b4e18ec1d48cf91a26467c35e806d044234b2005caf7038a06140058ae1005a2b6407e8029168e008c01a86d5003e14340088435008a2d0c2218b488023002c570802d15b21b240088b3f003e1dd40848ab480532bdc0178029159a004459f801f07de2a8406680ea805f007c0148acd088e2d22014c50f0a22002c570802d15b203f4014803b005e2ad403e86970daa405c00f81851f162bda017c011167e007c1f78aa1084603c40518336805b004459f848d168e2bdc0168ab50186008c0148011167e007c1f7800b15c200ec55085110a1e040403f86970daa00d40c2818716921454566402d80222cfc014801f07de002c570803b0a22143c2858423157e2bac0808af702a607b40e090971e022c44109807b04ae079a011c49f003e004459f800b00462b82014c01f00222cfc015802d00522b645888ab503da2bda011c4a11692130c5a1401f95ee004459f8023168e0fc45a2800b15c200ec02585110a1e056c0178aeb020200fc55a802900fe1a54363803d159a039c021801f1e6e2b6201ec00b15c204040c3803c803f143c288800b15c200bc5758101007e2ad4014803b00fe1a5c3758b4501c2004459f8023168e0fc4025806f04261a9400f83e3169900fe0118f4d168d00be0118b47005e3d3455a402f80462d1c0088b3f00162b842468ad901fa056c1f88b450076012c288850d01c2060c276811d159a1b1c07384bd0d5e010c145821303fa401458f83e315a22d32011caf7212a2bdc5a2802f15b2002c57080230202030a011cb450a0a0f840058ae1007e2b343bf8023169100fe5a2850515ee00bc56c83e100162b8401f803d0efe2bdc0148ab5093e019201ec0dd00222cfc0058ae10076012c288850f0d2e00f436a8435086e04ac5a1849f1d3500fe282802f15b20f842648011167e002c5708aa100f601f40408ab515d6041483e90c109220b1c20783a5073e109c3bf80bb048e127c1548b42805f004459f800b15c200ec01580fd169200bc24f84a100462d0c56683e71d3601d422480dd086a00f403e8081156a2bac83e90c1032a0e7201ec5110a1e35a2017c00b15c20f8437f86dd0eb2141402584ce8047004459f800b15c2127c250901f16850046008850f0a16008c5a683df0735008e008850f0a160e6c1ed8b450bd22d42008c01115ed007e288850d02ae1d1402b401b893e0032008c72d0de2004428683dd07b60f7c1e98b47168a2d345a1815b01ea140c6e58b1f042a2c42008c71b0da21ca4398802f00162b8401d85110a1e) (q (ReplayFast.packedGroup 6 0x15344898e130fc100de0148039006a02b40148039006200d431f84cd19fa29743ca8cef0e9246f47588ee71ba611641a7803711f624cc23c8134806f00a401c8031006a18fc67e879519de46f422c815106ba137c1328924806b00a401c8035125600a401c8440806b00dc6c740338c860292014c03510ce00cc028834500620714014805302be01cc18c8c5514fe12e454c4073838a00c40488a3904ce0d8c4e38333094e0b4c51783fb14663a54457405190ce00cc04881d90066024491588670066024450e8295006100d60198177006100ce43384e3006a00cc0e2891b0632014462c8037078101460e283331082251426684ff18f500d6019805100fe0c5c0398079006a246a03cc07900e700cc02881c51212014c0b1807280ff00cc0e2807f12122824029809c80ff0144019807912360c6401a407980a2058402981c508d900d60b58353065100ce028922b006601e4029803480670144019807980a201e42d985bb09c607340e2845906ca28a403f407989c634943da863f00f218bc397865d099a01449148333121d01e631c863f062e0c640408d250f6a1d2c2718333121e13fc26f84cd08f23c74252890b024e3ec459180411d5a448c7c98078810316cc2dd84e300ff1164169891480fb014c01c81c50d22320a03dc34502ed00d60e28175006a30aa03bc347003501d64b18d0312c901ce0c2846c80df0c8c1764065997e1a1c65e406382d6115c3d1844b0ad2159c6f2405d82ba41fa02dc2ad08b101667d08d5f0be5015e27a8d5a8097171402540558692006a017c02f058a071c126825105be1a2a028c4e3017d013e0f280be809b0b6c0ba404b84a20e3c17f82b2808f02fc0ba87ec8077198c031401f8072008a000c001118e219c02188c48003000439a8e1313a6230c2a688c10b6622d401180730f5d0006461851b0b42012c45c85c3100e448c8aa84a9072e0e7c00f88b304fe00ec46286610c723ec405382e1116a28040e583550a9a371478d83950196000201dcec71169007e02588b9100e0e941cf8397095245542e18403118618fc28d85a10cca0dac141804705c2007c22c8253024a00ec03785bb004a19e450082e30f6e15342b085411c3e0a0474786390b222312025c04d00621384462804b1f6101360af85b90802230c0188d2509c21ecc4628d89115e22d445d80c9066622ca023c27722a901162e080de805b1a4c00d402b82aa1162011c031004e238402388f50046239c20085b91b0a18fc758802b0f6608f42b882430482116445882cb11c60d545498e77019202fc19284db06e21e348f48f7b0c5a07e447788ed1f2a27e2015c0311526008c473804711ea3ac43d987110f6a1cbc3a587b70eee009c470863f005a18e43308fb111c60d1c1aa8327236617fc04c88ed00560a0423d88e91a9e3c7414f854d075a42d447740279b0a013402284590046239c02388f50c7e48cc3db87b30eee1a7402788f30b8a453445882cb242a153416680270a7623ba027c04f066623a2027c04711ea18fc01188e724661ecc6c4804508b210048b388ae808b0114332804711ea008c473840111c60d646d787b70f66362431c8fad116204c466180bf11da02c40af816d02de1374457812f08ee106c474404d952600c2011c03109c223cc0118a9280970d1c014c0b10081008e0148022808f011c71680bf0b823b7c7cd88e0808f00c4348802c808b23cc021c4e1006100fe7e080be805b1384479402b8caa194c474924911dd00a6015846f1f6218e442880a7100e0ddc81f8087068e0e7c0148253005a0092011c4030cc216ac7d885c322aa201c0538a01004601bc206403d81a6170c14d403b8bca0f2201ac2730fdd00be1b880c4805b199416b402b8cc2114a014c58d0339008e1dc83aa803f33140de401d8c1a0c3200dcc630036035c5aa801d179a037406c80db19aa2e7c65585db066e107c155401d96aa007415f819f19b1007600d8b55173e038466a8cd9033e111c6d980ea8037318c0148c13005a2fd407e813f003605e408e401b806a335c0148c13003a1284669849f0036335466c83e1005a2fd409f802b00762d5436686ab0046330418982190446089c64a8ca31956336c0e885430106011c00f8d4105320a0a011c029182600ec0168bf5005604fc01a8cd7003633541f086cd0d561b1c369801d0942334c24f8cd918c637e4003822519b6012c80b401d8052304c0168bf513ba00a4609802d17ea04fc07e804519b1006e66c8c63003600bc0118cd307d200d466b8029182600b45fa80fd027e00ec5aa80f508ea1684207801d093e132c74d83c721f6112466883870b7e01dc3fd83990506010c38d81590da2330408f8223044e391c6558cdb04c60dfa00ec029182600b45fa801d212a200a00ec0f50052304c0168bf501fa04fc01d801d007e01340ca8d2b1982088c1138cab0bda336a011c02f006a335c0148c13005a2fd407e813f00760f5c66c804d18c603d40118cd100a600d466b8029182612841eb802d17ea03f409f87531eea02e4207855523ae336a017c029006a335c609802f19a6128421a802d17ea00f463180f519b203f409f803b009a008c668811b0e661b24022c053023900f601a8cd707ae334c017c44319b1008e1f7821300460564021401b806a335c0148c13007a013c66c84a119a6) (ReplayFast.packedGroup 6 0x1a3c17a8a7f151a0dd41b980d3008d01f60208001005601f427b8080807f000401f8041000206140e283530106061403f4083830a3e6a040c0bf038a01fa015c35106a600aa03fc16b02ea07d203ec04109ee3e6c05f404180621384020407b88ce1ecc2b78dd91a15015e4a0825f09de015a016c02d1cf60d0a03cc05300610006004800080df01bc0184015802a138450540738cca0b5467f406f89c200ba016c24f1d450006000802c80ab000402a40178002005a035c0012215019e00083ae80c30004349405f8002284202ec00112b9016600089ba80af000453d405180022882026c00113c9012e00088c4809300044a140418002241a01bc001123100d60008936805f00044b040298002286a00cc001133900560008a0c802700044b4400d800226da004c0010691001e000834c800b3bfc5e340038002138c08b4001800201f40008039000600d40028009000e000c048835b04ce0002002c00109c6001400a89fc801305e4000400780a60002002c25f0007138c000c0310006008c00a8001068e3ec454340018666008c00a89410012167c00c800d000a00041a7849f0006001c01384590b8a17dc2f9802907ee019c641805d047613ec3878443002500a6003837b069e127c7fb8fd30cbe43641688cc904021c64607402786b20eea00cc001001a127c71680188027004c6394019869e07141578c82801b00041a7849f00961a4400681c509fe02fc514895e801b1a4402580050002257c1ac83550b3e1164482800d059a35dc2a68268800b000400280190b3e17ac025800d92be003411640198d220016000849f000600142e285bf0b86170487b845909f60f341ac802f19c900364af847906b211647a583151dd225641fd815f0eba374a002c001069e001422c835921fe06dc4af8015004d0016001807700020d3c24f8e910006009c00a88c3049e167c330895300b2078c64b90ff1dd2446427d84ff02da076a000c04b000a0c8c000849f040a10ec4af867d0f661c4401440058032167c00480310002127c0138015040a10ec4af86e30cfa1a7c3dd84df0d42249c00284590b8a0c54127806b07f6235c1a140058006009c00a88c3040a0ba44af4001800a00c426f800306ce0034000823f006d000600088b68053000c01180150d9d0036006801980962412006c00d0c8e19f43d987111a0a008a002c00d0062137c33b849f09fe012c0e289271f623ab40208004801b003400c804b12bd00661ba8369000602fc0b58049068e052a006c8670062137c24f892b1f62003448483310162071427f8c2a801b00c426f892b0006231c23c8d1904821c4c6f2874b080224e4254924d12bd002601488e28007000c0188009004600545434005817e35ac4824003800a0064001886709fe0714026800500060714091800c809b01440ba4019809a017c01c8175038a014c004800518f630ac15a82c902f60bdc0548015003244dc0fd805680bf00e403d4051868a317a026c03900f600e40e28053000a05d40288c2a80130024271804c80a300e40bd8015099a27844b8404d9f620d14004803902ea0714029876318550026004804b802a008a004c0090e4e257a004c9170cc2002449a830f08b23b543d9871106560d02004c00504ba00c44a08479122e39d43da8fad0046241414e835512a600244e98958800b198400286130c36189c0258039003e00c400a802906660134028895f120a0b3c22c8061150e125c249810706020b2c02f808903aa20a2030c04b003e005401c8031150e012c01c801f0052013400a895f00a20ccc48282cf08b224d426a84d7054a001430d86130cc20e441aa8daf0f661c44682856902d2387c31389310936254c1cb86350602147c20e854d15ad01460258333009a007c01480150072257c48282cf03590136262804b800a0b6c025804d004600a400a80bf000a24140ba81c502d6116c61580510a010136025833302ea008c0148015017e0714482816b08b630ac343806e80970014026804a80af059c4b7405186f2443c16e82df00c1012e0e280050c4e186c309866100a6021445f403786e2116201ac02913cd00be49c895b07622512014c01504be138c48b40258872075c55d4015802a370c0144015805200e401880350c7e198401b8b2d0caa04e4012804b0f6e1ed439d872f22de33ec2a684c900a200bc1e28459059e16ec67a804911f622cc23d8d7d0b5a106c0bf83ad07861a2c1fe88f9002a363a028c029007200d431f8025006e012c3da872f19f613248b7854d0272195459680510a9e0cfc480847b1afa387402b84c080a30cfc50b404b965a18fc8de8459005e04cc7734025805200dc5968039006a18fc31788f708f600942a6804b00a22452025c6550c7e16cc6e987b70f6a1ddc397804a804b00dc01a8029007211ec32a863f0c5e01cc48a85b31ba61edc3da87770e5e0094025c5391f6a19641d684f505410096014803900e624543308035006e2cb431c822905be11ec20d88f70c7e153c48985a51af238741d191bb004a05241be845906e2012a039c035005200dc596803911ee18fc028c02f06fa116201bc029007200c401a863f0c5e00dc48784cd00a224543298073121a16e4758843d0f6a0eb439782eb0cb101ce32984cd0c7e05442e484590b76349421e87b5075a31fa028c1f30a9e))) (q (q (ReplayFast.packedGroup 5 0x1600a80050026011c027801108ba193c01940158026005400480070089005602a8014800b170401280051b36014c01a40059f7600ec01f804f016a0d5c001836905b600b45db915317820af402c8005003100fe01d864f06d200ce01984588077000c02a4025804a00ec1c49157007b014c000403b80a2017c0268005809e02d41ab828b063200ec002838114fe034c5db4005800a313201dc04f016a0a2c39f803b17923bfc62a403b870229fc91f402580be01442e08663009e1e241c480b500ee01342d1831901aa2f2c1c08bbe803f05d400b401b800600fa00bc009038a452c02040138012000e0018013002e07140308e20802f092433282ef00cd004e001804f0492170410480270c9e0da467485a3038a01e404981050216208418d8a7f0036009400984948007092401c801f165a36040af803b011e08241fd80170006138402e808d115d00ee01c836704922cb46c0815f02da00ec22c8ded1dee0644020403b807210ec00f803b00de16ec01e856700ae011c71c4057806e0d2c02e403d8b7619e43d98d89115d00ee48780570696251200ec60d04aa007200dc03b0cca00f473183832275002602d81750012006c031802b00b6013c03281130dbe070c62d8c2115f6062c15f8bb480cb018c62f868700c1018e0e2805b807200aa02ac0071a05011e31586331b0900ce029868e804f0da416d806a80271074023400d80aa003467f8000801b0154000800d00aa316c42483231a0634348898583171a31045fd8013004e00cc0c68bb514fe28d2019c07504b230ec11981ee804f0d5c02740139a06116401382911b3606ac5da400d80aa212400680630c26189c0398000801b316c6208849001a2e3402a810b0066026c0098bb50b46068c2af4033909231040068055057a0be4032805a8027026c5da81a30022004a006c18518be2e3457d814f021e0be43068c3f20d228541908c61006642d4119823718ba30ec29b825900220032032c1a3017d018e19e800080ab006c0308053237d011e21f838d21a901060308c8280231384020832d13660d6c008899b008e01ec4d040478c660d6c501825f13ee1cd431f83191b2a2a746b989ad057216ec1668998802301044d9832d13521e943d9869d1c9a1cd400889a509e200c2008c9a91c26274c2a689ad002214844d3404180820cb427089a9008e26842e080791b35011e23c835300c6097a020c4e1012d00fe003801a802b0e9c00a4033897642bc0108f428057000400b8030801700dc000c03f00aa0024020800b00860174011862f05b200c40008033016d0006021805d00460c64020800900021934015807d00ca) (ReplayFast.packedGroup 3 0x346cd801e801b004c343801505b613cc327800d003a1274007822b0676022c0928018803b0b6c00180691dd20b9c00e8019234900360069101001f000c003400d8d0e005416d800309e6193c2e686630afa094c1278125003202ac00785f5088642d40da8311000e0032007c5e9001d0066038806d14fe0ad4410911b0276008475c400f849e193c24383ed001e078418f81ce802b13cc32785cd0cc6100c23782ef0b420dac4039155074a40048f8878b040e00542fa800f03c20cd40e74015951e022a008c0050b9a3b7c00880138052138c0004011800a173476f8f9b009d001600283230011001600283690011)) (q (ReplayFast.packedGroup 2 0x8c0218001005e00ac001804b006e001c67a8ab88003010c0188009004600dc00085471f82012402e803519fa10043cb8d8911ae009a000c043000200da001c0430006002a002c01b00110006002800d0c9e000481b8053008500061b4800100a6007a006c00500220034191803d001a0c8c00f400d8b9a) (ReplayFast.packedGroup 0 0x80390006014c00b4003800a00e403085c100a6215a000c04300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25456 : (runProg 6 (evenMask 217) (s25456,get4 s25456 0) p25456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h45 h46 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s25456 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4206,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),(R Z5411 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z7197 u16 16),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z186 1),(R Z4698 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R (R Z5840 u112 112) u124 124),Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R (R Z7486 u16 16) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u1 Z398 1),(R Z4820 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),(R Z6322 u16 16),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2451 u109 109) u112 112),Z3550⟩,⟨⟨(R u46 Z661 46),Z4993,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z6761 u47 47),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u117 Z2744 117),Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4290 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5584 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,(R (R Z7297 u16 16) u30 30),Z1957,Z1957⟩,(R u121 Z2941 121)⟩,⟨⟨Z253,(R Z4742 u78 78),Z253,Z253⟩,⟨Z1163,(R Z5914 u30 30),Z1163,Z1163⟩,⟨Z2198,Z7586,Z2198,Z2198⟩,Z3339⟩,⟨⟨(R Z466 u42 42),(R (R Z4842 u78 78) u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z6418,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,Z2582,Z3616⟩,⟨⟨Z741,(R Z5108 u112 112),Z741,Z741⟩,⟨Z1744,(R Z6860 u47 47),Z1744,Z1744⟩,(R u120 (R u117 Z2782 117) 120),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4488 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5656 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,(R (R Z7424 u16 16) u30 30),Z2007,Z2007⟩,(R u57 Z3001 57)⟩,⟨⟨Z316,(R Z4763 u78 78),Z316,Z316⟩,⟨(R Z1205 u56 56),(R Z6018 u47 47),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2238,(R (R Z7696 u30 30) u64 64),Z2238,Z2238⟩,Z3386⟩,⟨⟨(R u4 Z554 4),(R (R Z4873 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,(R Z6538 u30 30),Z1498,Z1498⟩,Z2647,Z3690⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5222 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1803,Z6973,Z1803,Z1803⟩,(R u120 (R u117 Z2834 117) 120),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4654 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),(R Z5718 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2029,(R (R Z7451 u16 16) u30 30),Z2029,Z2029⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4785 u78 78) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z6193 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 (R u45 Z2351 45) 46),(R Z7805 u47 47),(R u46 (R u45 Z2351 45) 46),(R u46 (R u45 Z2351 45) 46)⟩,Z3489⟩,⟨⟨Z602,(R Z4903 u78 78),Z602,Z602⟩,⟨Z1569,(R Z6618 u47 47),Z1569,Z1569⟩,(R Z2716 u124 124),Z3738⟩,⟨⟨Z879,(R Z5331 u90 90),Z879,Z879⟩,⟨(R u4 Z1836 4),(R (R Z7072 u16 16) u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2898 120),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4228 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R Z5520 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1909 117),(R Z7224 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z208 65),Z4708,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,(R Z5845 u112 112),Z1128,Z1128⟩,⟨(R u106 Z2171 106),(R Z7502 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3258⟩,⟨⟨(R u65 Z422 65),(R Z4825 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1387 91),(R (R Z6340 u16 16) u47 47),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2507,Z3582⟩,⟨⟨Z717,(R Z5037 u112 112),Z717,Z717⟩,⟨(R u1 Z1663 1),(R Z6781 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2749 117),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4310 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5593 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u110 110),(R Z7302 u16 16),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z276 u78 78),(R (R Z4748 u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,Z5966,Z1172,Z1172⟩,⟨Z2216,Z7641,Z2216,Z2216⟩,Z3353⟩,⟨⟨(R Z514 u27 27),(R Z4847 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6450,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2602,Z3632⟩,⟨⟨Z745,(R Z5158 u112 112),Z745,Z745⟩,⟨(R u106 Z1755 106),(R Z6886 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2786 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4502 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z5677 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2014,(R (R Z7433 u16 16) u64 64),Z2014,Z2014⟩,(R u57 Z3013 57)⟩,⟨⟨Z323,(R (R Z4768 u78 78) u90 90),Z323,Z323⟩,⟨Z1211,(R Z6042 u16 16),Z1211,Z1211⟩,⟨Z2242,(R Z7726 u64 64),Z2242,Z2242⟩,Z3413⟩,⟨⟨(R u4 Z566 4),(R (R Z4884 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z6557 u30 30) u47 47),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,Z2661,Z3716⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5246 u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1814,(R Z6989 u47 47),Z1814,Z1814⟩,(R u117 Z2844 117),(R (R Z4000 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4666 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1107,(R Z5736 u112 112),Z1107,Z1107⟩,⟨(R Z2053 u56 56),(R (R Z7458 u16 16) u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R Z4790 u78 78) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R Z6234 u16 16),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u46 (R u45 Z2358 45) 46),Z3498⟩,⟨⟨(R u45 Z612 45),Z4919,(R u45 Z612 45),(R u45 Z612 45)⟩,⟨(R u91 Z1592 91),(R Z6650 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2725 53),Z3760⟩,⟨⟨Z888,(R Z5354 u90 90),Z888,Z888⟩,⟨(R u68 Z1851 68),(R (R Z7079 u16 16) u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2902 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z5540,Z966,Z966⟩,⟨(R u46 Z1933 46),(R (R Z7254 u30 30) u47 47),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z218 65),Z4730,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R Z5852 u112 112),Z1137,Z1137⟩,⟨(R u106 Z2182 106),(R Z7512 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1391 91),(R Z6361 u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 (R u53 Z2525 53) 57),Z3591⟩,⟨⟨Z733,Z5045,Z733,Z733⟩,⟨(R u65 Z1700 65),(R (R Z6790 u16 16) u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2758 53),Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4414,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5632 u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1975 u110 110),(R Z7342 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2951 57)⟩,⟨⟨Z281,(R (R Z4752 u78 78) u90 90),Z281,Z281⟩,⟨Z1178,Z5982,Z1178,Z1178⟩,⟨Z2222,(R Z7672 u64 64),Z2222,Z2222⟩,Z3372⟩,⟨⟨(R u91 Z529 91),(R Z4853 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1476,Z6470,Z1476,Z1476⟩,Z2610,Z3642⟩,⟨⟨Z750,(R Z5176 u112 112),Z750,Z750⟩,⟨Z1782,(R Z6934 u16 16),Z1782,Z1782⟩,Z2806,Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4546,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z5688 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2021,(R Z7438 u16 16),Z2021,Z2021⟩,(R u121 Z3039 121)⟩,⟨⟨Z330,(R Z4773 u78 78),Z330,Z330⟩,⟨(R u120 Z1221 120),Z6078,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2266 u42 42),(R (R Z7747 u30 30) u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3420⟩,⟨⟨(R u68 Z581 68),(R Z4889 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1555,(R (R Z6565 u30 30) u64 64),Z1555,Z1555⟩,Z2674,Z3725⟩,⟨⟨(R u65 Z840 65),(R Z5278 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z7038 u16 16),Z1818,Z1818⟩,(R u117 Z2848 117),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4674,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R Z5797 u112 112),Z1115,Z1115⟩,⟨(R u120 Z2066 120),(R Z7472 u16 16),(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3206⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1370 91),(R Z6298 u16 16),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u46 Z2368 46),Z3505⟩,⟨⟨(R Z646 u78 78),(R Z4943 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1596 91),(R Z6686 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2732 53),Z3780⟩,⟨⟨Z913,(R (R Z5383 u90 90) u112 112),Z913,Z913⟩,⟨(R u68 Z1859 68),(R Z7118 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2906 120),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4266 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z5569 u112 112) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u46 Z1942 46),(R Z7280 u47 47),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2937 121)⟩,⟨⟨Z248,(R Z4737 u78 78),Z248,Z248⟩,⟨Z1156,Z5862,Z1156,Z1156⟩,⟨(R u106 Z2186 106),Z7567,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3325⟩,⟨⟨Z446,(R (R Z4836 u78 78) u96 96),Z446,Z446⟩,⟨Z1407,(R Z6398 u64 64),Z1407,Z1407⟩,(R u121 (R u117 Z2551 117) 121),Z3596⟩,⟨⟨Z737,(R Z5066 u112 112),Z737,Z737⟩,⟨(R Z1734 u42 42),(R Z6829 u30 30),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2762 53),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4458 u96 96) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5637 u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1998 u47 47),(R Z7400 u16 16),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z303,(R Z4757 u78 78),Z303,Z303⟩,⟨Z1182,Z5998,Z1182,Z1182⟩,⟨Z2232,(R (R Z7686 u47 47) u64 64),Z2232,Z2232⟩,Z3380⟩,⟨⟨(R u91 Z538 91),(R Z4858 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1487,Z6502,Z1487,Z1487⟩,Z2634,Z3651⟩,⟨⟨Z754,Z5186,Z754,Z754⟩,⟨Z1790,(R Z6940 u16 16),Z1790,Z1790⟩,(R u53 Z2820 53),Z3885⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4614,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z5697,Z1088,Z1088⟩,⟨Z2025,(R (R Z7443 u16 16) u64 64),Z2025,Z2025⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4779 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z6129 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R (R Z7767 u30 30) u47 47) u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3427⟩,⟨⟨(R u68 Z589 68),(R (R Z4895 u78 78) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1562,(R Z6590 u47 47),Z1562,Z1562⟩,Z2690,Z3732⟩,⟨⟨(R u65 Z851 65),(R Z5296 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z7058 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2894 120),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4689,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R Z5808 u124 124),Z1119,Z1119⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z7477 u16 16),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z384,(R Z4814 u78 78),Z384,Z384⟩,⟨(R u91 Z1375 91),(R (R Z6310 u16 16) u30 30),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2447,Z3530⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4972 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1603 u96 96),(R Z6730 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2738 117),Z3791⟩,⟨⟨Z917,(R (R (R Z5400 u90 90) u112 112) u124 124),Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z7191 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2910 120),Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4210,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R (R Z5416 u90 90) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1900 117),(R (R Z7199 u16 16) u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z202 65),Z4702,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R Z5841 u112 112),Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3243⟩,⟨⟨(R u65 Z415 65),(R Z4821 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1381 91),(R Z6326 u16 16),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2452 u112 112),Z3563⟩,⟨⟨(R u46 Z670 46),(R Z4995 u112 112),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6764 u16 16),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u117 Z2745 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4294 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5589 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,(R Z7298 u16 16),Z1963,Z1963⟩,(R u121 Z2942 121)⟩,⟨⟨Z254,(R (R Z4744 u78 78) u112 112),Z254,Z254⟩,⟨Z1165,Z5954,Z1165,Z1165⟩,⟨(R Z2210 u47 47),(R (R Z7596 u30 30) u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3341⟩,⟨⟨(R u106 Z470 106),(R Z4843 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1447,Z6426,Z1447,Z1447⟩,Z2585,Z3617⟩,⟨⟨Z742,(R (R Z5120 u96 96) u112 112),Z742,Z742⟩,⟨(R u106 Z1746 106),(R Z6862 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 (R u117 Z2783 117) 120),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4490,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5660 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2008,(R Z7425 u16 16),Z2008,Z2008⟩,(R u57 Z3002 57)⟩,⟨⟨Z317,(R (R Z4765 u78 78) u124 124),Z317,Z317⟩,⟨(R Z1207 u56 56),Z6022,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2239,Z7713,Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u4 Z555 4),(R Z4874 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R Z6541 u30 30),Z1499,Z1499⟩,Z2649,Z3691⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5228 u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1805,Z6976,Z1805,Z1805⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z3986 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4656 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5723,Z1103,Z1103⟩,⟨Z2030,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2030,Z2030⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z6202,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R u45 Z2352 45) 46),(R Z7807 u64 64),(R u46 (R u45 Z2352 45) 46),(R u46 (R u45 Z2352 45) 46)⟩,Z3493⟩,⟨⟨(R u45 Z603 45),Z4904,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1573,Z6622,Z1573,Z1573⟩,(R u53 Z2721 53),Z3739⟩,⟨⟨Z882,(R (R Z5333 u90 90) u112 112),Z882,Z882⟩,⟨(R u4 Z1837 4),(R Z7073 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2899 120),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4230,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R Z5525 u112 112),Z956,Z956⟩,⟨(R u117 Z1913 117),(R Z7235 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u65 Z212 65),(R Z4722 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R Z5846 u112 112),Z1129,Z1129⟩,⟨(R u106 Z2176 106),Z7503,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3259⟩,⟨⟨(R u65 Z424 65),(R (R Z4826 u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),(R Z6342 u16 16),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3585⟩,⟨⟨Z719,(R (R Z5039 u112 112) u124 124),Z719,Z719⟩,⟨(R u65 Z1689 65),(R Z6782 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2750 117),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4370 u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5597 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u110 110),(R (R Z7304 u16 16) u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z277,(R Z4749 u78 78),Z277,Z277⟩,⟨Z1174,(R Z5970 u16 16),Z1174,Z1174⟩,⟨Z2219,(R (R Z7651 u30 30) u64 64),Z2219,Z2219⟩,Z3355⟩,⟨⟨Z515,(R Z4848 u78 78),Z515,Z515⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6453 u30 30),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2607,Z3633⟩,⟨⟨Z746,(R Z5172 u112 112),Z746,Z746⟩,⟨Z1761,(R Z6902 u16 16),Z1761,Z1761⟩,(R u117 Z2787 117),Z3877⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4520,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),Z5678,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2016,(R (R Z7434 u16 16) u30 30),Z2016,Z2016⟩,(R u121 Z3036 121)⟩,⟨⟨Z327,(R Z4770 u78 78),Z327,Z327⟩,⟨(R u120 Z1212 120),Z6054,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2247,(R (R Z7731 u47 47) u64 64),Z2247,Z2247⟩,Z3415⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6558 u30 30) u47 47),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2665,Z3719⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5251 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1815,(R Z6991 u64 64),Z1815,Z1815⟩,(R u117 Z2845 117),(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4668 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1110,(R Z5737 u112 112),Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z7459 u16 16),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3197⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R Z6253 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u46 Z2362 46),Z3500⟩,⟨⟨(R u45 Z615 45),Z4920,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1593,(R Z6662 u47 47),Z1593,Z1593⟩,(R u53 Z2726 53),Z3763⟩,⟨⟨Z897,(R (R Z5356 u90 90) u112 112),Z897,Z897⟩,⟨(R u68 Z1853 68),(R (R Z7081 u16 16) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2903 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5552 u112 112),Z970,Z970⟩,⟨(R u46 Z1935 46),(R (R Z7256 u30 30) u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z219 65),(R Z4733 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,Z5855,Z1146,Z1146⟩,⟨(R (R u106 Z2183 106) u110 110),Z7520,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z4832 u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1392 91),Z6366,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨Z734,Z5046,Z734,Z734⟩,⟨(R u65 Z1703 65),(R (R Z6792 u16 16) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2759 53),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4418,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5633 u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u110 110),(R Z7343 u30 30),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2953 57)⟩,⟨⟨Z291,(R Z4754 u78 78),Z291,Z291⟩,⟨Z1179,Z5986,Z1179,Z1179⟩,⟨Z2224,(R Z7675 u47 47),Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u91 Z531 91),(R Z4854 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1478,Z6474,Z1478,Z1478⟩,Z2611,Z3644⟩,⟨⟨Z751,(R Z5177 u112 112),Z751,Z751⟩,⟨Z1787,(R Z6935 u16 16),Z1787,Z1787⟩,(R u53 Z2817 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4594 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z5690 u112 112) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z7439 u16 16),Z2022,Z2022⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z332,(R Z4775 u78 78),Z332,Z332⟩,⟨(R u120 Z1224 120),(R Z6090 u47 47),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2268 u42 42),(R (R Z7753 u30 30) u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3422⟩,⟨⟨(R u68 Z583 68),(R (R Z4891 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1556,(R (R Z6566 u30 30) u64 64),Z1556,Z1556⟩,Z2675,Z3726⟩,⟨⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z7050 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2890 120),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4676,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R (R Z5799 u112 112) u124 124),Z1116,Z1116⟩,⟨(R u120 Z2072 120),(R (R Z7473 u16 16) u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u68 Z377 68),(R (R Z4797 u78 78) u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1372 91),(R Z6302 u16 16),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2444,Z3506⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4945 u90 90) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u91 Z1597 91),(R Z6710 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2735 53),Z3786⟩,⟨⟨(R Z914 u90 90),(R (R Z5387 u90 90) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1860 68),(R Z7128 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2907 120),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4270 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z5570 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1944 46),(R Z7290 u47 47),(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u121 Z2938 121)⟩,⟨⟨Z249,(R (R Z4738 u78 78) u96 96),Z249,Z249⟩,⟨Z1158,(R Z5867 u124 124),Z1158,Z1158⟩,⟨(R (R u106 Z2187 106) u110 110),Z7576,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3327⟩,⟨⟨Z461,(R (R Z4837 u78 78) u96 96),Z461,Z461⟩,⟨Z1413,Z6402,Z1413,Z1413⟩,Z2560,Z3613⟩,⟨⟨Z738,(R (R Z5081 u90 90) u112 112),Z738,Z738⟩,⟨(R Z1736 u42 42),(R Z6836 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2763 53),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4462 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5642 u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),(R (R Z7401 u16 16) u30 30),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z304,(R Z4759 u78 78),Z304,Z304⟩,⟨Z1183,Z6002,Z1183,Z1183⟩,⟨Z2233,(R Z7687 u64 64),Z2233,Z2233⟩,Z3382⟩,⟨⟨Z541,(R (R Z4869 u78 78) u112 112),Z541,Z541⟩,⟨Z1495,(R Z6530 u64 64),Z1495,Z1495⟩,Z2635,Z3684⟩,⟨⟨Z755,(R Z5190 u124 124),Z755,Z755⟩,⟨Z1796,(R Z6941 u16 16),Z1796,Z1796⟩,(R u53 Z2821 53),Z3886⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4618,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),Z5701,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2026,(R (R Z7444 u16 16) u30 30),Z2026,Z2026⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z4781 u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6138,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u46 (R u45 Z2302 45) 46),(R (R Z7768 u30 30) u64 64),(R u46 (R u45 Z2302 45) 46),(R u46 (R u45 Z2302 45) 46)⟩,Z3428⟩,⟨⟨(R u68 Z590 68),(R Z4897 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1563,Z6602,Z1563,Z1563⟩,(R u120 Z2693 120),Z3733⟩,⟨⟨(R u65 Z854 65),(R Z5297 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),(R Z7068 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2895 120),(R Z4044 u78 78)⟩⟩,⟨⟨⟨Z175,Z4690,Z175,Z175⟩,⟨Z1120,(R Z5814 u124 124),Z1120,Z1120⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7480 u16 16) u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z387,(R Z4815 u78 78),Z387,Z387⟩,⟨(R u91 Z1376 91),(R (R Z6312 u16 16) u30 30),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R (R Z2448 u109 109) u112 112),Z3531⟩,⟨⟨(R Z651 u109 109),Z4973,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1611,(R Z6733 u16 16),Z1611,Z1611⟩,(R u117 Z2740 117),Z3794⟩,⟨⟨(R Z938 u27 27),(R (R Z5401 u90 90) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,(R (R Z7192 u16 16) u30 30),Z1871,Z1871⟩,(R u120 Z2911 120),Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4220,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z948 91),(R Z5509 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),(R (R Z7201 u16 16) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z206 65),Z4704,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,(R Z5842 u112 112),Z1126,Z1126⟩,⟨(R u106 Z2164 106),(R (R Z7488 u16 16) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3245⟩,⟨⟨(R u65 Z418 65),(R (R Z4823 u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R Z6330 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u46 Z2465 46),Z3566⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z6768,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,(R u117 Z2747 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4302 u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z5591 u96 96) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R Z7299 u16 16),Z1966,Z1966⟩,(R u121 Z2943 121)⟩,⟨⟨Z264,(R Z4745 u78 78),Z264,Z264⟩,⟨Z1167,Z5958,Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R Z7620 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3351⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4844 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1464,Z6430,Z1464,Z1464⟩,Z2599,Z3619⟩,⟨⟨Z743,(R Z5131 u112 112),Z743,Z743⟩,⟨(R u106 Z1749 106),(R Z6871 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2784 117),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4491,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z5661,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2010,(R Z7428 u16 16),Z2010,Z2010⟩,(R u57 Z3010 57)⟩,⟨⟨Z321,(R Z4766 u78 78),Z321,Z321⟩,⟨(R Z1208 u56 56),(R Z6026 u64 64),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2240,(R Z7717 u64 64),Z2240,Z2240⟩,Z3390⟩,⟨⟨(R u4 Z560 4),(R Z4875 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,(R Z6545 u30 30),Z1535,Z1535⟩,Z2658,Z3692⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z5234,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1808,(R Z6981 u64 64),Z1808,Z1808⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z3988 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4662 u112 112) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,(R Z5733 u112 112),Z1104,Z1104⟩,⟨Z2032,(R Z7455 u16 16),Z2032,Z2032⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4787 u78 78) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z6222 u47 47),Z1302,Z1302⟩,⟨(R u46 (R u45 Z2356 45) 46),(R (R Z7831 u47 47) u64 64),(R u46 (R u45 Z2356 45) 46),(R u46 (R u45 Z2356 45) 46)⟩,Z3495⟩,⟨⟨(R u45 Z608 45),Z4907,(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R u91 Z1590 91),(R Z6626 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2722 53),Z3741⟩,⟨⟨Z885,(R Z5338 u90 90),Z885,Z885⟩,⟨(R u4 Z1838 4),(R Z7074 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2900 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z5530,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1919 u109 109),(R Z7237 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z213 65),(R Z4726 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,(R (R Z5850 u112 112) u124 124),Z1134,Z1134⟩,⟨(R u106 Z2177 106),Z7510,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3260⟩,⟨⟨(R u65 Z427 65),(R (R Z4827 u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),(R (R Z6346 u16 16) u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3586⟩,⟨⟨Z722,(R Z5040 u112 112),Z722,Z722⟩,⟨(R u65 Z1692 65),(R (R Z6783 u16 16) u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2751 117),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4398,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5601 u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,(R (R Z7306 u16 16) u64 64),Z1973,Z1973⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z279 u78 78),(R Z4750 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,Z5974,Z1176,Z1176⟩,⟨Z2220,(R Z7659 u64 64),Z2220,Z2220⟩,Z3357⟩,⟨⟨(R Z517 u27 27),(R Z4850 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6457,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2608,Z3639⟩,⟨⟨Z747,(R Z5173 u112 112),Z747,Z747⟩,⟨Z1765,(R Z6914 u47 47),Z1765,Z1765⟩,(R u117 Z2788 117),Z3879⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4526 u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),Z5679,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2018,(R Z7435 u16 16),Z2018,Z2018⟩,(R u121 Z3037 121)⟩,⟨⟨Z328,(R (R Z4771 u78 78) u96 96),Z328,Z328⟩,⟨(R u120 Z1215 120),(R Z6061 u30 30),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2248,(R (R Z7738 u30 30) u47 47),Z2248,Z2248⟩,Z3417⟩,⟨⟨(R u68 Z577 68),(R (R Z4887 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z6561 u30 30),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,Z2666,Z3721⟩,⟨⟨Z811,(R Z5261 u112 112),Z811,Z811⟩,⟨Z1816,(R (R Z7000 u30 30) u64 64),Z1816,Z1816⟩,(R u117 Z2846 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4670 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R Z5751 u124 124),Z1113,Z1113⟩,⟨(R Z2056 u56 56),(R (R Z7460 u16 16) u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3199⟩,⟨⟨(R u68 Z371 68),(R (R Z4793 u78 78) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1314 u30 30),Z6262,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u46 Z2363 46),Z3501⟩,⟨⟨Z637,(R Z4930 u112 112),Z637,Z637⟩,⟨Z1594,Z6666,Z1594,Z1594⟩,(R u53 Z2728 53),Z3776⟩,⟨⟨Z903,(R Z5357 u90 90),Z903,Z903⟩,⟨(R u68 Z1854 68),(R Z7108 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2904 120),(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4258 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5566 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z7269 u47 47),Z1937,Z1937⟩,(R u121 Z2935 121)⟩,⟨⟨Z225,(R Z4734 u78 78),Z225,Z225⟩,⟨Z1151,Z5856,Z1151,Z1151⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z7530 u30 30) u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3317⟩,⟨⟨Z436,(R (R Z4833 u78 78) u96 96),Z436,Z436⟩,⟨(R u91 Z1393 91),Z6370,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3594⟩,⟨⟨Z735,(R Z5048 u124 124),Z735,Z735⟩,⟨Z1706,(R Z6819 u30 30),Z1706,Z1706⟩,(R u53 Z2760 53),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4442 u96 96) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5635 u96 96) u112 112) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R Z7353 u30 30),Z1977,Z1977⟩,(R u57 Z2955 57)⟩,⟨⟨Z301,(R (R Z4755 u78 78) u96 96),Z301,Z301⟩,⟨Z1180,(R Z5989 u30 30),Z1180,Z1180⟩,⟨Z2226,(R Z7677 u64 64),Z2226,Z2226⟩,Z3375⟩,⟨⟨Z532,(R (R Z4856 u78 78) u124 124),Z532,Z532⟩,⟨Z1479,(R Z6482 u47 47),Z1479,Z1479⟩,Z2613,Z3647⟩,⟨⟨Z752,Z5182,Z752,Z752⟩,⟨Z1788,(R (R Z6936 u16 16) u30 30),Z1788,Z1788⟩,(R u53 Z2818 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4598,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5691 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,(R (R Z7441 u16 16) u47 47),Z2023,Z2023⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z333,(R (R Z4777 u78 78) u112 112),Z333,Z333⟩,⟨(R Z1229 u96 96),(R Z6098 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2270 106),(R (R Z7758 u30 30) u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3424⟩,⟨⟨(R u68 Z586 68),(R Z4892 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1557,(R (R Z6568 u30 30) u64 64),Z1557,Z1557⟩,Z2681,Z3727⟩,⟨⟨(R u65 Z845 65),(R Z5292 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R Z7053 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2892 120),(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4682 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1117,(R Z5800 u112 112),Z1117,Z1117⟩,⟨(R Z2078 u112 112),(R Z7474 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z378 68),(R (R Z4798 u78 78) u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1373 91),(R Z6306 u16 16),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2445,Z3527⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4951 u90 90),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1598 91),(R Z6716 u16 16),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R u53 Z2736 53) u61 61),Z3787⟩,⟨⟨(R Z915 u90 90),(R (R Z5397 u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z7136 u30 30) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2908 120),Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4278 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5571 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,(R Z7295 u16 16),Z1951,Z1951⟩,(R u121 Z2939 121)⟩,⟨⟨Z250,(R Z4739 u78 78),Z250,Z250⟩,⟨Z1160,Z5868,Z1160,Z1160⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7577 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3331⟩,⟨⟨(R Z462 u42 42),(R Z4838 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1415 u27 27),Z6406,(R Z1415 u27 27),(R Z1415 u27 27)⟩,Z2576,Z3614⟩,⟨⟨Z739,(R Z5086 u90 90),Z739,Z739⟩,⟨(R Z1738 u42 42),(R Z6839 u30 30),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u120 (R u117 Z2780 117) 120),Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4466 u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5646 u96 96),Z1023,Z1023⟩,⟨Z2004,(R (R Z7410 u16 16) u64 64),Z2004,Z2004⟩,Z2999⟩,⟨⟨Z306,(R (R Z4761 u78 78) u112 112),Z306,Z306⟩,⟨Z1184,Z6006,Z1184,Z1184⟩,⟨Z2236,(R Z7688 u30 30),Z2236,Z2236⟩,Z3384⟩,⟨⟨Z546,(R Z4870 u78 78),Z546,Z546⟩,⟨Z1496,(R Z6533 u30 30),Z1496,Z1496⟩,Z2639,Z3686⟩,⟨⟨Z756,(R Z5191 u124 124),Z756,Z756⟩,⟨Z1799,(R (R Z6943 u16 16) u47 47),Z1799,Z1799⟩,(R u53 Z2822 53),(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4650 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R Z5705 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2027,(R (R Z7446 u16 16) u30 30),Z2027,Z2027⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z341 4),(R Z4782 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6166 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z7790 u64 64),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3430⟩,⟨⟨(R u68 Z592 68),(R (R Z4901 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,Z6606,Z1567,Z1567⟩,(R u120 Z2699 120),Z3735⟩,⟨⟨Z859,Z5302,Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z7070 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2896 120),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4691,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,(R Z5815 u124 124),Z1122,Z1122⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7481 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4817 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R Z6314 u16 16),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R (R Z2449 u109 109) u112 112),Z3540⟩,⟨⟨Z657,(R Z4976 u124 124),Z657,Z657⟩,⟨(R (R Z1627 u16 16) u30 30),Z6737,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u117 Z2741 117),Z3799⟩,⟨⟨Z940,(R (R Z5402 u90 90) u112 112),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z7193 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2914 57),(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4226 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z952 91),(R (R Z5514 u96 96) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1907 117),(R Z7212 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z207 65),Z4706,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R (R Z5844 u112 112) u124 124),Z1127,Z1127⟩,⟨(R u106 Z2166 106),Z7501,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3247⟩,⟨⟨(R u65 Z421 65),(R Z4824 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1386 91),(R (R Z6338 u16 16) u47 47),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R (R (R Z2479 u16 16) u47 47) u64 64),Z3568⟩,⟨⟨Z716,(R Z5036 u112 112),Z716,Z716⟩,⟨Z1659,(R Z6769 u30 30),Z1659,Z1659⟩,(R u117 Z2748 117),Z3823⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),Z35,Z35⟩,⟨(R u4 Z990 4),(R Z5592 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,(R Z7301 u16 16),Z1969,Z1969⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z275 u78 78),(R Z4746 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,Z5962,Z1169,Z1169⟩,⟨(R Z2215 u47 47),(R Z7640 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3352⟩,⟨⟨Z493,(R (R Z4846 u78 78) u124 124),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6446 u64 64),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2601,Z3620⟩,⟨⟨Z744,(R Z5141 u112 112),Z744,Z744⟩,⟨Z1750,(R Z6873 u64 64),Z1750,Z1750⟩,(R u117 Z2785 117),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4494,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5673 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2012,(R (R Z7431 u16 16) u47 47),Z2012,Z2012⟩,(R u57 Z3011 57)⟩,⟨⟨Z322,(R Z4767 u78 78),Z322,Z322⟩,⟨Z1209,Z6034,Z1209,Z1209⟩,⟨Z2241,Z7725,Z2241,Z2241⟩,Z3412⟩,⟨⟨(R u4 Z561 4),(R (R Z4883 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z6549 u30 30),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,Z2660,Z3696⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5240 u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1813,Z6983,Z1813,Z1813⟩,(R u117 Z2843 117),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4664 u112 112) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R (R Z5735 u112 112) u124 124),Z1105,Z1105⟩,⟨Z2052,(R Z7456 u16 16),Z2052,Z2052⟩,Z3158⟩,⟨⟨(R u68 Z365 68),(R (R Z4788 u78 78) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1309 u30 30),(R Z6224 u47 47),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u46 (R u45 Z2357 45) 46),(R (R Z7847 u47 47) u64 64),(R u46 (R u45 Z2357 45) 46),(R u46 (R u45 Z2357 45) 46)⟩,Z3496⟩,⟨⟨(R u45 Z609 45),(R Z4914 u112 112),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u91 Z1591 91),(R Z6642 u47 47),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u53 Z2724 53),Z3756⟩,⟨⟨Z887,(R (R (R Z5345 u90 90) u96 96) u112 112),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z7076 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2901 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4242 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),(R Z5535 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R Z7247 u64 64),Z1924,Z1924⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z214 65),(R Z4728 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R (R Z5851 u112 112) u124 124),Z1135,Z1135⟩,⟨(R u106 Z2178 106),(R Z7511 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3263⟩,⟨⟨(R u65 Z428 65),(R (R Z4829 u78 78) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),Z6354,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 (R u53 Z2524 53) 57),Z3589⟩,⟨⟨Z732,(R Z5041 u112 112),Z732,Z732⟩,⟨(R u65 Z1698 65),(R Z6784 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2752 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4410 u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5618 u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u110 110),(R Z7333 u30 30),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z280 u78 78),(R Z4751 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,Z5978,Z1177,Z1177⟩,⟨Z2221,(R Z7666 u64 64),Z2221,Z2221⟩,Z3359⟩,⟨⟨(R Z519 u27 27),(R (R Z4852 u78 78) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1475,Z6462,Z1475,Z1475⟩,Z2609,Z3641⟩,⟨⟨Z749,(R (R Z5175 u112 112) u124 124),Z749,Z749⟩,⟨Z1773,(R Z6917 u16 16),Z1773,Z1773⟩,(R u117 Z2789 117),Z3880⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4528 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z5687 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2020,(R Z7436 u16 16),Z2020,Z2020⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z329,(R Z4772 u78 78),Z329,Z329⟩,⟨(R u120 Z1218 120),Z6070,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2264 u42 42),(R (R Z7740 u30 30) u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3418⟩,⟨⟨(R u68 Z580 68),(R (R Z4888 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R Z6562 u30 30),Z1553,Z1553⟩,Z2668,Z3722⟩,⟨⟨(R u1 Z814 1),Z5266,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R Z7024 u47 47),Z1817,Z1817⟩,(R u117 Z2847 117),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4672 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z5796 u112 112),Z1114,Z1114⟩,⟨(R u120 Z2059 120),(R (R Z7471 u16 16) u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u68 Z372 68),(R (R Z4794 u78 78) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1368 91),(R Z6294 u16 16),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u46 Z2364 46),Z3503⟩,⟨⟨Z639,(R Z4938 u90 90),Z639,Z639⟩,⟨Z1595,(R Z6678 u47 47),Z1595,Z1595⟩,(R u53 Z2729 53),Z3778⟩,⟨⟨(R Z911 u90 90),(R Z5358 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1857 68),(R Z7117 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2905 120),(R Z4138 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4262 u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5567 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1939 46),(R Z7275 u47 47),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2936 121)⟩,⟨⟨Z228,(R (R Z4735 u78 78) u90 90),Z228,Z228⟩,⟨Z1153,(R Z5861 u124 124),Z1153,Z1153⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7565 u47 47) u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3319⟩,⟨⟨Z440,(R (R (R Z4835 u78 78) u96 96) u124 124),Z440,Z440⟩,⟨Z1394,Z6378,Z1394,Z1394⟩,(R u121 (R u117 Z2550 117) 121),Z3595⟩,⟨⟨Z736,(R Z5055 u124 124),Z736,Z736⟩,⟨Z1712,(R Z6828 u64 64),Z1712,Z1712⟩,(R u53 Z2761 53),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4446 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5636 u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z7361 u30 30) u64 64),Z1984,Z1984⟩,(R u121 Z2977 121)⟩,⟨⟨Z302,(R Z4756 u78 78),Z302,Z302⟩,⟨Z1181,Z5994,Z1181,Z1181⟩,⟨Z2228,(R Z7681 u64 64),Z2228,Z2228⟩,Z3376⟩,⟨⟨(R u91 Z535 91),(R Z4857 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1481,(R Z6493 u30 30),Z1481,Z1481⟩,Z2623,Z3649⟩,⟨⟨Z753,Z5185,Z753,Z753⟩,⟨Z1789,(R Z6937 u16 16),Z1789,Z1789⟩,(R u53 Z2819 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4602,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R Z5692 u112 112),Z1076,Z1076⟩,⟨Z2024,(R Z7442 u16 16),Z2024,Z2024⟩,Z3072⟩,⟨⟨Z334,(R Z4778 u78 78),Z334,Z334⟩,⟨Z1235,(R Z6110 u16 16),Z1235,Z1235⟩,⟨(R u106 Z2272 106),(R (R Z7762 u30 30) u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3425⟩,⟨⟨(R u68 Z587 68),(R Z4893 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1561,Z6570,Z1561,Z1561⟩,(R Z2689 u56 56),Z3729⟩,⟨⟨(R u65 Z849 65),(R (R Z5295 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z7057,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2893 120),(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4686,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,(R Z5801 u112 112),Z1118,Z1118⟩,⟨Z2083,(R (R Z7476 u16 16) u47 47),Z2083,Z2083⟩,Z3211⟩,⟨⟨(R u68 Z379 68),(R (R Z4813 u78 78) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1374 91),(R (R Z6309 u16 16) u30 30),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2446,Z3528⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4966 u96 96),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1599,(R Z6721 u30 30),Z1599,Z1599⟩,(R u117 Z2737 117),Z3789⟩,⟨⟨(R Z916 u90 90),(R (R Z5398 u90 90) u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1863 68),(R Z7173 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2909 120),(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4286 u90 90) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z5576,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z7296 u16 16),Z1954,Z1954⟩,(R u121 Z2940 121)⟩,⟨⟨Z251,(R Z4740 u78 78),Z251,Z251⟩,⟨Z1161,(R Z5872 u124 124),Z1161,Z1161⟩,⟨Z2189,Z7583,Z2189,Z2189⟩,Z3337⟩,⟨⟨(R Z464 u42 42),(R Z4840 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1418 u27 27),(R Z6409 u30 30),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2581,Z3615⟩,⟨⟨Z740,(R Z5102 u96 96),Z740,Z740⟩,⟨(R u106 Z1743 106),(R (R Z6847 u30 30) u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 (R u117 Z2781 117) 120),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4470,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5651 u96 96) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,(R (R Z7413 u16 16) u30 30),Z2005,Z2005⟩,(R u57 Z3000 57)⟩,⟨⟨Z307,(R Z4762 u78 78),Z307,Z307⟩,⟨Z1190,Z6010,Z1190,Z1190⟩,⟨Z2237,(R (R Z7694 u30 30) u47 47),Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u4 Z548 4),(R Z4871 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R Z6537 u30 30),Z1497,Z1497⟩,Z2645,Z3689⟩,⟨⟨Z757,(R (R Z5201 u90 90) u112 112),Z757,Z757⟩,⟨Z1802,(R (R Z6945 u16 16) u64 64),Z1802,Z1802⟩,(R u120 (R u117 Z2833 117) 120),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4652 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R Z5706 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2028,(R (R (R Z7450 u16 16) u30 30) u47 47),Z2028,Z2028⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4783 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6174 u16 16),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u46 (R u45 Z2350 45) 46),(R (R Z7795 u47 47) u64 64),(R u46 (R u45 Z2350 45) 46),(R u46 (R u45 Z2350 45) 46)⟩,Z3488⟩,⟨⟨Z599,(R (R Z4902 u78 78) u124 124),Z599,Z599⟩,⟨Z1568,Z6610,Z1568,Z1568⟩,(R u120 Z2704 120),Z3737⟩,⟨⟨Z864,Z5305,Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z7071 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2897 120),(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4692,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,(R Z5838 u112 112),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7482 u16 16) u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4819 u78 78) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),(R Z6318 u16 16),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2450 u109 109) u112 112),Z3545⟩,⟨⟨(R u46 Z659 46),(R (R Z4984 u96 96) u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z6749 u16 16),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,(R u117 Z2742 117),Z3800⟩,⟨⟨(R Z941 u27 27),(R Z5407 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z7196 u16 16),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u57 Z2918 57),(R Z4192 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25456 ok25456)
