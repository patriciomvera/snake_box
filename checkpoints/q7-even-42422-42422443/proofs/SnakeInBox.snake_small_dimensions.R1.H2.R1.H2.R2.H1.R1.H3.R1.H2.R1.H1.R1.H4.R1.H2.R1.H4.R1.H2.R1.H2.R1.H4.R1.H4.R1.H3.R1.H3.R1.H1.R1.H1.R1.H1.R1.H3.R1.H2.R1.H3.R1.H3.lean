import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29717 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13690830853) (lf 286727) (lf 286727)) (node (lf 7046832169) (lf 119859250413626) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 6936669408524805292054) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389566517) (lf 1153049061244076102) (lf 8389566517) (lf 8389566517))) (node (node (lf 112709673787531) (lf 918821190502891550) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 126459138850916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 941365585509941392) (lf 8117396139432208695322) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 963857191877664902) (lf 927836088755142700) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308765289750265880) (lf 9298194966416557129828) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353229) (lf 1153035864554209312) (lf 16980353229) (lf 16980353229)) (lf 3260741)) (node (node (lf 105014166282395) (lf 112162266251316) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 114358605185036) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 127555160834096) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506547))) (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 981886979791339578) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 91269531746326) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016089) (lf 1153049062720471132) (lf 16712016089) (lf 16712016089))) (node (node (lf 113811198713999) (lf 10604118046) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 927853679867445324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1540279456911376406) (lf 1153042461221421082) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3391773)) (node (node (lf 12416458905) (lf 918829986595913774) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 1153003977374351372) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280612) (lf 1153025969217847332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260753)) (node (node (lf 6509830175) (lf 963869283820683316) (lf 6509830175) (lf 6509830175)) (node (lf 1630279) (lf 82472901722126) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 120958627840056) (lf 8389501005) (lf 8389501005)) (lf 3359103))) (node (node (node (lf 204807) (lf 113258758144078) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 136353133035596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551566) (lf 108861718052886) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 14020088513050675216444)) (node (node (lf 5435957261) (lf 9150611968144450551838) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 9150611993433217990732) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384969) (lf 8117360113933724549152) (lf 14564384969) (lf 14564384969)) (lf 3522861)) (node (node (lf 981871590588432522) (lf 126455514972206) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570810925) (lf 87970325725196) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 8117423167627042734118) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 1351717) (lf 14362001462) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 8560009904213916385294) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 1153040264479834172) (lf 7449927759) (lf 7449927759)) (lf 86870479208478))) (node (node (node (lf 900812294652559494) (lf 139646433361927) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 130304812884133) (lf 136353804124246) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 6936696432321592819738) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884832075838)) (node (node (lf 1237139) (lf 837764095133827116) (lf 1237139) (lf 1237139)) (node (lf 12685090997) (lf 1035945568885276758) (lf 12685090997) (lf 12685090997)) (node (lf 120960977551514) (lf 8560136014899087638560) (lf 120960977551514) (lf 120960977551514)) (lf 3178809)) (node (node (lf 10478164998020239933452) (lf 963865984212058158) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 34638576082975) (lf 7969822179145682452492) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608659657) (lf 103365904662576) (lf 128108608659657) (lf 128108608659657)) (lf 3309929)) (node (node (lf 88858040197222780681601030) (lf 1117005965339246646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 104463134605326) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510992432) (lf 7969930296323065118788) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1144009971319816199)))) (node (node (node (node (lf 286739) (lf 13825531982) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 12483166266) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1153006177068728342) (lf 51132727140365) (lf 51132727140365)) (node (lf 2040023) (lf 1153040265822011472) (lf 2040023) (lf 2040023))) (node (node (lf 112159850864778) (lf 1035914782559354910) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015240155303) (lf 139653278580836) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 7674692296060883664922) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 3825410071) (lf 94565516967980) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 828739303894351884) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555735073) (lf 8560280130087163756576) (lf 53332555735073) (lf 53332555735073)) (lf 3211591)) (node (node (lf 87421577519247) (lf 12080382004) (lf 87421577519247) (lf 87421577519247)) (node (lf 111063963566275) (lf 120955675049996) (lf 111063963566275) (lf 111063963566275)) (node (lf 1958091) (lf 1153024871048380472) (lf 1958091) (lf 1958091)) (lf 3424633))) (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 102262098362426) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 7969822184643240591382) (lf 121510062301325) (lf 121510062301325)) (lf 141303956185273)) (node (node (lf 6420178585566483398790) (lf 7600977379558972555294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 963882476886474828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384919) (lf 7231862355198526914592) (lf 14564384919) (lf 14564384919)) (lf 3244321)) (node (node (lf 3959676955) (lf 7527109347266800336942) (lf 3959676955) (lf 3959676955)) (node (lf 104466222637226) (lf 6936669403027247153164) (lf 104466222637226) (lf 104466222637226)) (node (lf 130307766132901) (lf 17181212708) (lf 130307766132901) (lf 130307766132901)) (lf 3490135)) (node (node (lf 88521290481808) (lf 1026919677798645812) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 6936669404126758780942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 17181376568) (lf 15906676941) (lf 15906676941)) (lf 3473791))) (node (node (node (lf 598033) (lf 1117005966346223694) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 119860592590926) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 8560226081394077073430) (lf 131405666967751) (lf 131405666967751)) (lf 141304224653501)) (node (node (lf 9731956877) (lf 6862972516317008347180) (lf 9731956877) (lf 9731956877)) (node (lf 97318457409680) (lf 9298276018015710412876) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711884953) (lf 7010591498306157215776) (lf 16711884953) (lf 16711884953)) (lf 3178801)) (node (node (lf 2214813709) (lf 139649654702126) (lf 2214813709) (lf 2214813709)) (node (lf 103916399665325) (lf 8117306059743079727116) (lf 103916399665325) (lf 103916399665325)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 125905692565667) (lf 15435874358) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 8117315068041846112270) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 17181409340) (lf 7449731119) (lf 7449731119)) (lf 11543085061))) (node (node (node (lf 9597722763) (lf 783713203023888414) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 8117288053041151606810) (lf 62127843434513) (lf 62127843434513)) (lf 17114718399)) (node (node (lf 1482899) (lf 117659287601196) (lf 1482899) (lf 1482899)) (node (lf 31339772796967) (lf 1026940568519573594) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 8560145022098342395936) (lf 68725987057755) (lf 68725987057755)) (lf 3309881)) (node (node (lf 18144022454287) (lf 9150566940944269787182) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672815) (lf 7674692288364302270476) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117020816129425576) (lf 104465416306736) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539307)) (node (node (lf 8486285992611741450374) (lf 1117012562409111606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 8117504219226196017166) (lf 6107537483) (lf 6107537483)) (node (lf 13577312604388730732592) (lf 8560262135479863541828) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 442375)))) (node (node (node (node (lf 1204359) (lf 14630469637) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 7600977394952135344186) (lf 15637749925) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 7010483406417541988374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2039929) (lf 17181573200) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 837756399626174494) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810629) (lf 1153024869035114522) (lf 1810629) (lf 1810629)) (lf 3260687)) (node (node (lf 5973155865) (lf 1135001672419770412) (lf 5973155865) (lf 5973155865)) (node (lf 136351858360472) (lf 2097251) (lf 136351858360472) (lf 136351858360472)) (node (lf 1585320401323032608) (lf 1153049058693939232) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375437)) (node (node (lf 720663361889681550) (lf 136351522422836) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926681079912863791333380) (lf 17181016076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1144016568390123578) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1153022669743390742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024123)) (node (node (lf 7600842271574514024582) (lf 963857188119035934) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688749) (lf 9150566957436944203852) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 7010510433512864399392) (lf 53332287348809) (lf 53332287348809)) (lf 3227941)) (node (node (lf 102815008776339) (lf 8412553062806469427246) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155389082) (lf 84671790792716) (lf 104466155389082) (lf 104466155389082)) (node (lf 129757741613220) (lf 96768163708966) (lf 129757741613220) (lf 129757741613220)) (lf 3359067)) (node (node (lf 88521290481808) (lf 1135006070466281524) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023109831) (lf 1153006176531857422) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 8560145037491505184828) (lf 15906480301) (lf 15906480301)) (lf 10603446277))) (node (node (node (lf 1384583) (lf 117656804786262) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 13825343566) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 120956346138646) (lf 131405532684431) (lf 131405532684431)) (lf 140754468831420)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 981897974907617358) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388745191374874) (lf 101165807632416) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3391797)) (node (node (lf 6241345549) (lf 8412634127599762243630) (lf 6241345549) (lf 6241345549)) (node (lf 103916332548268) (lf 8560036924712169029644) (lf 103916332548268) (lf 103916332548268)) (node (lf 66528037642343) (lf 1153042462026727462) (lf 66528037642343) (lf 66528037642343)) (lf 3457381)) (node (node (lf 810742502202319010) (lf 17046683702) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490512069) (lf 8117360104038119899150) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 1153035866567475262) (lf 17114718383) (lf 17114718383)) (lf 94565516541959))) (node (node (node (lf 10403045515) (lf 6862999530218191224862) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 138553095848026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1153011674895384602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141304291885304)) (node (node (lf 47832447000599) (lf 126455380754476) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680279) (lf 1135026961187209306) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389369947) (lf 8117450185926272122912) (lf 8389369947) (lf 8389369947)) (lf 3473723)) (node (node (lf 34636831121423) (lf 1035923579323858990) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911243935) (lf 8560136003903971360780) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 108863462883376) (lf 909421) (lf 909421)) (lf 3441009)) (node (node (lf 1384489) (lf 138546787385398) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 118756785979406) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 1153049061109858372) (lf 811091) (lf 811091)) (lf 7516635143)))) (node (node (node (node (lf 1335435) (lf 1106016) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 927843784262795322) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 87970996813846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1693419988130136120) (lf 17181638744) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 81605370723245044590043142) (lf 119857371365406) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458746023) (lf 138555109113976) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106587159) (lf 1153035864151556122) (lf 48934106587159) (lf 48934106587159)) (lf 3227927)) (node (node (lf 14563877015) (lf 8043591159733843034158) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 78074720927756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 101166076067876) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 855771350710796430) (lf 918833286473154612) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369543875) (lf 6124994650483552600078) (lf 15369543875) (lf 15369543875)) (node (lf 7584194605) (lf 1153035866164822072) (lf 7584194605) (lf 7584194605)) (lf 3441021))) (node (node (node (lf 1368199) (lf 927853682484691020) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 13690994764) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1153025968278323222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072701)) (node (node (lf 3288473615) (lf 1026907583170740254) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 112157703012428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438467608) (lf 1153012774809681952) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260711)) (node (node (lf 120409073901723) (lf 117659421818926) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 6936696424625011425292) (lf 4094124077) (lf 4094124077)) (node (lf 13208364209916567371846) (lf 8117414160427787976742) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3490139)) (node (node (lf 11208532131) (lf 102261024309302) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 7674566188674247294990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523751535) (lf 8117504244514963456060) (lf 8523751535) (lf 8523751535)) (lf 927828393717252126))) (node (node (node (lf 1646737) (lf 125351842578439) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 119861129461846) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656526) (lf 1153049058022850582) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 210015244730478)) (node (node (lf 14027071633) (lf 918828887084285996) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 1135020364117311566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733373595) (lf 7674692299359418548256) (lf 121510733373595) (lf 121510733373595)) (lf 3359031)) (node (node (lf 6241624097) (lf 8412643134799017001006) (lf 6241624097) (lf 6241624097)) (node (lf 1564735) (lf 7674638245168773726220) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 8560118009296671146032) (lf 62129454227529) (lf 62129454227529)) (lf 3424615)) (node (node (lf 1026919682631073957) (lf 1135019264605519926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399365) (lf 101164599672846) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 1153042463637340222) (lf 62129856716849) (lf 62129856716849)) (lf 837765192095219719))) (node (node (node (lf 13624369291) (lf 8043591150937750011934) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994319) (lf 917600) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858317001) (lf 96767358402586) (lf 114912858317001) (lf 114912858317001)) (lf 17249042680)) (node (node (lf 84023517546408279848181766) (lf 139649520484396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 126451354222688) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 108862389141536) (lf 8389369933) (lf 8389369933)) (lf 3277119)) (node (node (lf 34636696838159) (lf 102266661453876) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 107761535320076) (lf 105015844126878) (lf 105015844126878)) (node (lf 909355) (lf 8117540266714912718896) (lf 909355) (lf 909355)) (lf 3359091)) (node (node (lf 7046766631) (lf 1144052852273938486) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 17181032462) (lf 14698537163) (lf 14698537163)) (node (lf 8389599349) (lf 118760544075846) (lf 8389599349) (lf 8389599349)) (lf 12483354682))))) (node (node (node (node (node (lf 155659) (lf 13690830855) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 12483035194) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 7010456384819777716246) (lf 1679437) (lf 1679437)) (node (lf 7852564533) (lf 8117540284307098763344) (lf 7852564533) (lf 7852564533))) (node (node (lf 112711552835723) (lf 963857187447685150) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 15301738596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912791199888) (lf 101165404979226) (lf 114912791199888) (lf 114912791199888)) (lf 3211529)) (node (node (lf 963857191810515078) (lf 963864885774172204) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11511308765289616048152) (lf 9298276031209849946212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944780) (lf 118757993938976) (lf 138553297944780) (lf 138553297944780)) (lf 3293509)) (node (node (lf 88521357582479) (lf 113261777895476) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 1153035863212032012) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 17181311024) (lf 1958125) (lf 1958125)) (lf 3252619))) (node (node (node (lf 873787397950750854) (lf 917509) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11745468587) (lf 981886980865081402) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1153012774138593302) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016057) (lf 17181769832) (lf 16712016057) (lf 16712016057))) (node (node (lf 113810124955787) (lf 136350046027806) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 8412643151291691417676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1540278906820018198) (lf 127553684439066) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3490077)) (node (node (lf 14563942553) (lf 95663954509870) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 5903651734897633214476) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598382910851810972958756) (lf 8117450188125295378468) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359063)) (node (node (lf 6509830169) (lf 981883681256456244) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 1153003977508569102) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 8560280143281303289912) (lf 8389500973) (lf 8389500973)) (lf 3383707))) (node (node (node (lf 598023) (lf 1026933973798649934) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 138552156323916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758518798) (lf 1153030366324899862) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 14020088513050138345532)) (node (node (lf 3288604689) (lf 9298185920734395400222) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 9150621000632472748108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885015) (lf 96767761055776) (lf 16711885015) (lf 16711885015)) (lf 3408175)) (node (node (lf 981886983952621714) (lf 11677859886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8389107765) (lf 8560009903114404757516) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 104464745218086) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 55528894341157) (lf 14630469686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1153009475066789902) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 120958896275516) (lf 7449927727) (lf 7449927727)) (lf 1116979578067157022))) (node (node (node (lf 1138699) (lf 1144052852877934716) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 138552827412566) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 7010483408616565243930) (lf 62127843434573) (lf 62127843434573)) (lf 17249067247)) (node (node (lf 1269907) (lf 837764096207568940) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 117655261151318) (lf 12416622757) (lf 12416622757)) (node (lf 14698496154) (lf 1153024869437767712) (lf 14698496154) (lf 14698496154)) (lf 3211577)) (node (node (lf 1279072875734843404) (lf 963865985285799982) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 69823216705583) (lf 8117396131735627300876) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835899593) (lf 1153024870511509552) (lf 136904835899593) (lf 136904835899593)) (lf 3359083)) (node (node (lf 88859811084653856798556166) (lf 117654187327542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1153025967741452302) (lf 1663051) (lf 1663051)) (node (lf 111225344864161882050265136) (lf 114362363281476) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 12080021509)))) (node (node (node (node (lf 548883) (lf 14362001413) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 136351925076026) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 6125039690877872898070) (lf 51132458639373) (lf 51132458639373)) (node (lf 2089191) (lf 120960238452816) (lf 2089191) (lf 2089191))) (node (node (lf 918828891648401546) (lf 1116979577059983390) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524477583) (lf 15435956326) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 7969840201240773361690) (lf 14832836805) (lf 14832836805)) (lf 3326217)) (node (node (lf 5972893719) (lf 1135001672419639340) (lf 5972893719) (lf 5972893719)) (node (lf 136351858458792) (lf 828752498033885220) (lf 136351858458792) (lf 136351858458792)) (node (lf 53332287299617) (lf 1153042461624074272) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 105014032031895) (lf 125356405981236) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 8560280119092047478796) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 104465953177656) (lf 1958059) (lf 1958059)) (lf 3449251))) (node (node (node (lf 1105927) (lf 16643981319) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1135009369001033786) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 8117396137233185439766) (lf 130306155323533) (lf 130306155323533)) (lf 141303956054201)) (node (node (lf 7600770206283894702214) (lf 918821191845249054) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 981896875395989580) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 90170691190816) (lf 14430036119) (lf 14430036119)) (lf 3277089)) (node (node (lf 6107160603) (lf 7896044228741662457902) (lf 6107160603) (lf 6107160603)) (node (lf 104466222637210) (lf 7674539165976971395084) (lf 104466222637210) (lf 104466222637210)) (node (lf 129757943210180) (lf 1153049058962374692) (lf 129757943210180) (lf 129757943210180)) (lf 3178841)) (node (node (lf 88521290481808) (lf 98963563479092) (lf 88521290481808) (lf 88521290481808)) (node (lf 127008023060679) (lf 7010456380421731205134) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 1153049060304551992) (lf 15906676909) (lf 15906676909)) (lf 3506559))) (node (node (node (lf 79791760605869320014184452) (lf 1135020364855738446) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 13825212494) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 1153035863883120662) (lf 114912858267791) (lf 114912858267791)) (lf 141304224522429)) (node (node (lf 10805715087) (lf 95669054717996) (lf 10805715087) (lf 10805715087)) (node (lf 97318457376912) (lf 9372081008709192351820) (lf 97318457376912) (lf 97318457376912)) (node (lf 1117012018962432152) (lf 7674674284960909033504) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244337)) (node (node (lf 4093911067) (lf 7600977388355065577518) (lf 4093911067) (lf 4093911067)) (node (lf 139100906021045) (lf 90169349013516) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 1153035864956862502) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 125906229436579) (lf 917558) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 91268994875406) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 108864402407486) (lf 16040911055) (lf 16040911055)) (lf 918828887084204039))) (node (node (node (lf 10403029131) (lf 8486285987109820284958) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 126458467762266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 87971265249306) (lf 62128917192781) (lf 62128917192781)) (lf 140754603065534)) (node (node (lf 1482905) (lf 119858310889516) (lf 1482905) (lf 1482905)) (node (lf 34638441930791) (lf 1035947767908532314) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321755) (lf 1153025968949411872) (lf 6510321755) (lf 6510321755)) (lf 3359035)) (node (node (lf 34636831121435) (lf 1035923578652721198) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216672799) (lf 7969840193544191967244) (lf 69823216672799) (lf 69823216672799)) (node (lf 1049465172316979368) (lf 8560145030894435418160) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3285391)) (node (node (lf 1035920284480454790) (lf 125351037239350) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 114358739402766) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 120959433146436) (lf 958563) (lf 958563)) (lf 113258757996598)))) (node (node (node (node (lf 1335431) (lf 14630469639) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 918836585008037946) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 7305631311597431685142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500640313) (lf 1153049061915164752) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 43433863667727) (lf 112160789856286) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 16643981424) (lf 96218744414351) (lf 96218744414351)) (node (lf 14765719748) (lf 104463939911706) (lf 14765719748) (lf 14765719748)) (lf 3293455)) (node (node (lf 1253527) (lf 6862999539014284247086) (lf 1253527) (lf 1253527)) (node (lf 1116994424494424216) (lf 5903597691702104670220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585320401054597152) (lf 7010555471708161441828) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391821)) (node (node (lf 855771900802187414) (lf 138550545711156) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11953940559313576148996) (lf 1153049057351761932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194661) (lf 8117504242315940200504) (lf 7584194661) (lf 7584194661)) (lf 3375485))) (node (node (node (lf 581639) (lf 17046683653) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 113263388508236) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 103364159832086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1040507)) (node (node (lf 1187857) (lf 981871586628550686) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 9298140910026889052236) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769431) (lf 7674593220167616217120) (lf 66526963769431) (lf 66526963769431)) (lf 3260709)) (node (node (lf 120407194820755) (lf 8486340039101441851438) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 1153006176397639692) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 10805772432) (lf 12482723894) (lf 10805772432) (lf 10805772432)) (node (lf 7896134315035445444742) (lf 6125039686479826386958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413527748780) (lf 8117450201319434911804) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 10603446279))) (node (node (node (lf 1646727) (lf 119855827910746) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 136353267253326) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 1153042460952985622) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140754468700348)) (node (node (lf 11879456909) (lf 810742498443296812) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9298140911126400680014) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191309338) (lf 8560118000500578123808) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3424565)) (node (node (lf 6241624091) (lf 8486421103894734667822) (lf 6241624091) (lf 6241624091)) (node (lf 138551150198964) (lf 1153012773467504652) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243913) (lf 127554489745446) (lf 62129454243913) (lf 62129454243913)) (lf 3506533)) (node (node (lf 1026915284316102818) (lf 112156629106742) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399367) (lf 96766553096206) (lf 14027399367) (lf 14027399367)) (node (lf 16040714415) (lf 118760007204926) (lf 16040714415) (lf 16040714415)) (lf 1116987273641295879))) (node (node (node (lf 11476787339) (lf 98966650126366) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 91269800181786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141304291885304)) (node (node (lf 47832447049751) (lf 11543642156) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 9298276025712291807322) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057741) (lf 107762877497376) (lf 68725987057741) (lf 68725987057741)) (lf 3506491)) (node (node (lf 17044242358287) (lf 9150620984139798331438) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 1153024868095590412) (lf 140200551866543) (lf 140200551866543)) (node (lf 893003) (lf 114361021104176) (lf 893003) (lf 893003)) (lf 3457393)) (node (node (lf 2751782949) (lf 139646433230902) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 120955809267726) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 8117504250012521594950) (lf 811059) (lf 811059)) (lf 139646432886791)))) (node (node (node (node (lf 1597579) (lf 15301640197) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 927843785336537146) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 8560009908611962896406) (lf 121510062301387) (lf 121510062301387)) (node (lf 17249018089) (lf 1153049062452035672) (lf 17249018089) (lf 17249018089))) (node (node (lf 96216999387275) (lf 10603986974) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 139654620758136) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 118757591285786) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 1319065) (lf 8412526041208705155118) (lf 1319065) (lf 1319065)) (node (lf 94905178124558541550600218) (lf 1152999579327774732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64328477483045) (lf 7010609514903689986084) (lf 64328477483045) (lf 64328477483045)) (lf 3457359)) (node (node (lf 1318945) (lf 927840485727911988) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 6493929531958414721038) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501029) (lf 8117540271112959230008) (lf 8389501029) (lf 8389501029)) (lf 3473789))) (node (node (node (lf 1630343) (lf 112157702848519) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 125358016593996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 107762206408726) (lf 1695823) (lf 1695823)) (lf 68727329366109)) (node (node (lf 5435957263) (lf 1035914782559698974) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 1135019264605683788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 6789194540624220913696) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309863)) (node (node (lf 120409073868947) (lf 119858445107246) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 7674566187574735667212) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208364209916567371814) (lf 103365233573926) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539291)) (node (node (lf 11476967587) (lf 1116994970222805046) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 7969714093854136991758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 114361826410556) (lf 7584211023) (lf 7584211023)) (lf 86870479077406))) (node (node (node (lf 1384601) (lf 1144039658738401380) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 14362083414) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416623758) (lf 6051252716781923729434) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1720444884832075838)) (node (node (lf 14027202705) (lf 1035922479140749356) (lf 14027202705) (lf 14027202705)) (node (lf 11363716799950966136882) (lf 1035941171509903438) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14765744330) (lf 7969840204539308245024) (lf 14765744330) (lf 14765744330)) (lf 3424567)) (node (node (lf 6241624077) (lf 8486430111093989425198) (lf 6241624077) (lf 6241624077)) (node (lf 34638576148527) (lf 8117360102938608271372) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227497) (lf 7010609521500759752752) (lf 62129454227497) (lf 62129454227497)) (lf 3457383)) (node (node (lf 1368103) (lf 963883575726948406) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 103363622961166) (lf 15638012101) (lf 15638012101)) (node (lf 62129722695761) (lf 127556100358206) (lf 62129722695761) (lf 62129722695761)) (lf 11677319173))) (node (node (node (lf 7453250302387237781643) (lf 810734801861902366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123601455) (lf 16643981408) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858316945) (lf 1153018271965249562) (lf 114912858316945) (lf 114912858316945)) (lf 3416479)) (node (node (lf 711652314142883974) (lf 918828888426643500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 66524279136309) (lf 1135033558256894048) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 8117504229121800667168) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 10551816850933027127318) (lf 8043618184630142189620) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139650796044462) (lf 1153029266142167052) (lf 139650796044462) (lf 139650796044462)) (node (lf 811083) (lf 118759067680816) (lf 811083) (lf 811083)) (lf 3391859)) (node (node (lf 3288670245) (lf 112162668904506) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1153049057485979662) (lf 13893197963) (lf 13893197963)) (node (lf 8121131109) (lf 120959567364166) (lf 8121131109) (lf 8121131109)) (lf 102263641866298))))) (node (node (node (node (node (lf 286731) (lf 13825064965) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 125356808634426) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 7674539171474529533974) (lf 51132727140421) (lf 51132727140421)) (node (lf 2089209) (lf 118761215164496) (lf 2089209) (lf 2089209))) (node (node (lf 112711552868493) (lf 86867861487646) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155307) (lf 136354743648356) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791167120) (lf 1153022670011826202) (lf 114912791167120) (lf 114912791167120)) (lf 3227913)) (node (node (lf 1253401) (lf 981879283209945132) (lf 1253401) (lf 1253401)) (node (lf 136901614280873) (lf 1144040757645934694) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555800657) (lf 1153040262600785952) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 105014166282391) (lf 117659824472116) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 118756651761676) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 1153049059767681072) (lf 1941707) (lf 1941707)) (lf 3375481))) (node (node (node (lf 106501) (lf 917511) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 9298140900131284402234) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 7010555464011580047382) (lf 114912724033677) (lf 114912724033677)) (lf 16711884985)) (node (node (lf 113811198697611) (lf 138549069316126) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 9150512914241415659596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384967) (lf 17181130778) (lf 14564384967) (lf 14564384967)) (lf 3522845)) (node (node (lf 14564139161) (lf 1135002771930923054) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 6493947545257412608012) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 108862657576996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 6509830161) (lf 981883682330198068) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 5903651735997144842254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 1153042463234687032) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 204817) (lf 113257214492679) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 139651667968076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920480632667160590) (lf 8117504223624242528278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 114852565098911132447113276)) (node (node (lf 5436088337) (lf 9150620975343705309214) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409704) (lf 1135019264605814860) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564384921) (lf 8560081971703559094304) (lf 14564384921) (lf 14564384921)) (lf 3457327)) (node (node (lf 981886983952621706) (lf 136351119769646) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107757) (lf 1153009474932572172) (lf 8389107757) (lf 8389107757)) (node (lf 128108608413863) (lf 1153025969352065062) (lf 128108608413863) (lf 128108608413863)) (lf 3473761)) (node (node (lf 88253503491431971867082756) (lf 786486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 7674593210272011567118) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 8560280145480326545468) (lf 8523735119) (lf 8523735119)) (lf 1134993976576671774))) (node (node (node (lf 1006739467) (lf 94568603549726) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 139652339056726) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 7674566195271317061658) (lf 62127843434569) (lf 62127843434569)) (lf 17249067199)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 12685058213) (lf 1135024762163822678) (lf 12685058213) (lf 12685058213)) (node (lf 1810525) (lf 8117423164328507850784) (lf 1810525) (lf 1810525)) (lf 3227961)) (node (node (lf 1302559) (lf 9150548926545760272430) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1153022669072302092) (lf 69823216705567) (lf 69823216705567)) (node (lf 136904835899561) (lf 7231979457584931782704) (lf 136904835899561) (lf 136904835899561)) (lf 3391851)) (node (node (lf 127005338427555) (lf 119853210615862) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 108861181181966) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510795824) (lf 8560226106682844512324) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927840488345157684)))) (node (node (node (node (lf 548899) (lf 14362001415) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 6493974572352735019030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089175) (lf 1153042464845299792) (lf 2089175) (lf 2089175))) (node (node (lf 112161729912970) (lf 102265185058846) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015240155279) (lf 136354877866086) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810649) (lf 8117414153830718210074) (lf 1810649) (lf 1810649)) (lf 3162383)) (node (node (lf 3825475609) (lf 1144008871808598060) (lf 3825475609) (lf 3825475609)) (node (lf 136351858458776) (lf 828759095103651888) (lf 136351858458776) (lf 136351858458776)) (node (lf 1585320401323098192) (lf 127554087092256) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260743)) (node (node (lf 105014032031887) (lf 126455917625396) (lf 105014032031887) (lf 105014032031887)) (node (lf 55530505183301) (lf 1153042460281896972) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 1153025970560024632) (lf 1663147) (lf 1663147)) (lf 3473785))) (node (node (node (lf 122887) (lf 16912449541) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 1144016568389992506) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 101165136543766) (lf 130306960629901) (lf 130306960629901)) (lf 136904835801273)) (node (node (lf 7600842263877932630150) (lf 8412634118803669221406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 8486484170782192386124) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761685827734) (lf 1153011675298037792) (lf 118761685827734) (lf 118761685827734)) (lf 3178789)) (node (node (lf 6107389979) (lf 8043618181331607306286) (lf 6107389979) (lf 6107389979)) (node (lf 855787295844155546) (lf 7969687071156861091852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 129757943210148) (lf 6936768496512700645414) (lf 129757943210148) (lf 129757943210148)) (lf 3227993)) (node (node (lf 10805821592) (lf 1135006070466150452) (lf 10805821592) (lf 10805821592)) (node (lf 118211393151171) (lf 84671925010446) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484301) (lf 7231979464182001549372) (lf 16980484301) (lf 16980484301)) (lf 3539327))) (node (node (node (lf 1187975) (lf 1144027564110495822) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 125358150811726) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 118757322850326) (lf 131405666967695) (lf 131405666967695)) (lf 139104127525053)) (node (node (lf 11879456911) (lf 7527055302971760164908) (lf 11879456911) (lf 11879456911)) (node (lf 97318323159184) (lf 9298122896727891165262) (lf 97318323159184) (lf 97318323159184)) (node (lf 1794139) (lf 7969822190140798730272) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 6241394715) (lf 7896125293534955274286) (lf 6241394715) (lf 6241394715)) (node (lf 139100906021037) (lf 1153011673955860492) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243941) (lf 118758396592166) (lf 62129454243941) (lf 62129454243941)) (lf 3391845)) (node (node (lf 99517413531813) (lf 16643981366) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 1153012773601722382) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 114361960628286) (lf 16040911023) (lf 16040911023)) (lf 1026915279751708679))) (node (node (node (lf 11476770955) (lf 9150368773764572102686) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 14630649946) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 8560009910810986151962) (lf 62128917192777) (lf 62128917192777)) (lf 141304359002361)) (node (node (lf 12080840850) (lf 11543511084) (lf 12080840850) (lf 12080840850)) (node (lf 34638441930775) (lf 119854284406874) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725718605901) (lf 7305793446681575456800) (lf 68725718605901) (lf 68725718605901)) (lf 3391803)) (node (node (lf 18144022421519) (lf 95665028595758) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216607263) (lf 8117414146134136815628) (lf 69823216607263) (lf 69823216607263)) (node (lf 1117020816129196200) (lf 1153025970023153712) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375473)) (node (node (lf 1035923583082487942) (lf 126450683084854) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107521091) (lf 1153035863346249742) (lf 6107521091) (lf 6107521091)) (node (lf 958547) (lf 1153042464039993412) (lf 958547) (lf 958547)) (lf 117653515976709)))) (node (node (node (node (lf 1597575) (lf 14630838362) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 918836586081779770) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 7674566193072293806102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988130267224) (lf 120960775323736) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81604190059559036492267526) (lf 113260301500446) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 16912449648) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 10805780631) (lf 98967723868206) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 6493893502061884063756) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 96768029491236) (lf 827491) (lf 827491)) (lf 3457357)) (node (node (lf 855771900802187406) (lf 139650057355316) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13758931139) (lf 5682272792713718054926) (lf 13758931139) (lf 13758931139)) (node (lf 8389533805) (lf 114361557975096) (lf 8389533805) (lf 8389533805)) (lf 3391869))) (node (node (node (lf 1171591) (lf 17046683655) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1153024868766679062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007707)) (node (node (lf 1140973581) (lf 8412697169198452523038) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 1026932871938179148) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 91270202834976) (lf 53332287348761) (lf 53332287348761)) (lf 3162407)) (node (node (lf 102815008776331) (lf 112161863598126) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 6493974566855176880140) (lf 4094124085) (lf 4094124085)) (node (lf 57731273252903) (lf 1153018272770555942) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 1335331) (lf 918836583665713206) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 6493974567954688507918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8117459208518689669180) (lf 1957999) (lf 1957999)) (lf 10604306462))) (node (node (node (lf 1253521) (lf 1144034161180262490) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 138552290541646) (lf 97318390243469) (lf 97318390243469)) (node (lf 936862535504150670) (lf 127553416003606) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104060407996)) (node (node (lf 14026940557) (lf 837764092583657516) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1035941170838765646) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 1153022670414479392) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473717)) (node (node (lf 4093911053) (lf 918829989012013102) (lf 4093911053) (lf 4093911053)) (node (lf 138551150198956) (lf 6936768482219049484300) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243881) (lf 17181229094) (lf 62129454243881) (lf 62129454243881)) (lf 3359079)) (node (node (lf 1026919682362613922) (lf 112157702848566) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14564270279) (lf 8560081961807954444302) (lf 14564270279) (lf 14564270279)) (node (lf 1144045712428351662) (lf 1153040264614051902) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1144008871808172039))) (node (node (node (lf 13624270987) (lf 7527082316872943042590) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 15301640288) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298454544) (lf 6936768489915630878746) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17249059068)) (node (node (lf 84022336846697872777953286) (lf 136350985551916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437260579666835947558) (lf 9372081016405773746266) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6510321741) (lf 7674737335355692335136) (lf 6510321741) (lf 6510321741)) (lf 3522875)) (node (node (lf 34636696870935) (lf 9372080992216517935150) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 104463000387596) (lf 140200551866527) (lf 140200551866527)) (node (lf 892971) (lf 8560226095687728234544) (lf 892971) (lf 892971)) (lf 3482023)) (node (node (lf 3288670247) (lf 139646433361974) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1153042460416114702) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 114362497499206) (lf 679987) (lf 679987)) (lf 12482723845)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 963872581281824826) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1153009475603660822) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018073) (lf 127558113624156) (lf 17249018073) (lf 17249018073))) (node (node (lf 96217938927759) (lf 125354929586206) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 139654889193596) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540279456911474758) (lf 1153040262198132762) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3293463)) (node (node (lf 1515673) (lf 837765192095285294) (lf 1515673) (lf 1515673)) (node (lf 94905178115550791936065562) (lf 7674521151578461880332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731139018789) (lf 103365099356196) (lf 57731139018789) (lf 57731139018789)) (lf 3490127)) (node (node (lf 2214846489) (lf 927840486801653812) (lf 2214846489) (lf 2214846489)) (node (lf 15369609413) (lf 7010438366023221690382) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 118759604551736) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 57349) (lf 1144026464598868044) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 126457528238156) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 7674737329858134196246) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675347548)) (node (node (lf 2214731789) (lf 1144001175227203614) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1144026463994642508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103972048137830297584074776) (lf 6936768493214165762080) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3375405)) (node (node (lf 120409073868939) (lf 11677728814) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107771) (lf 7969714092754625363980) (lf 8389107771) (lf 8389107771)) (node (lf 13208364209366475784230) (lf 1153024869840420902) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3318163)) (node (node (lf 11476983971) (lf 13690830902) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8117288046444081840142) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1153035866433257532) (lf 7584210991) (lf 7584210991)) (lf 1035914784774340638))) (node (node (node (lf 1646745) (lf 126451354222599) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 126458199326806) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 6493974574551758274586) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 210015244730430)) (node (node (lf 1204243) (lf 94565516623916) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785700) (lf 1144027563506401358) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14765744282) (lf 8117414157129253093408) (lf 14765744282) (lf 14765744282)) (lf 3473719)) (node (node (lf 1279055281669750796) (lf 927837188266770478) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 34638576148511) (lf 96766418878476) (lf 34638576148511) (lf 34638576148511)) (node (lf 108807751488355205353373736) (lf 7969840213335401267248) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506535)) (node (node (lf 56628003282983) (lf 113256140750902) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 1153024868229808142) (lf 14564335817) (lf 14564335817)) (node (lf 62129454063665) (lf 17181425726) (lf 62129454063665) (lf 62129454063665)) (lf 11677319175))) (node (node (node (lf 1155085) (lf 9371756724247253647390) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 16912449632) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791199944) (lf 6936804518712649908250) (lf 114912791199944) (lf 114912791199944)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 918828889500385324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511025036863824265240) (lf 138546787516512) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 114359947362336) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 88521357615255) (lf 837768493180338228) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796044446) (lf 108861046964236) (lf 139650796044446) (lf 139650796044446)) (node (lf 811051) (lf 120958090969136) (lf 811051) (lf 811051)) (lf 3424627)) (node (node (lf 3825541157) (lf 113262180548666) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 5903651740395191353366) (lf 14698504387) (lf 14698504387)) (node (lf 8121131061) (lf 1153042464174211142) (lf 8121131061) (lf 8121131061)) (lf 102262098051079))))) (node (node (node (node (node (lf 548875) (lf 13825064967) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 126456320278586) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 84672461881366) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040039) (lf 8560262142076933308496) (lf 2040039) (lf 2040039))) (node (node (lf 94567664820362) (lf 1026907583170396190) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524510351) (lf 138553766936676) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 7231970438291049119770) (lf 114912656949392) (lf 114912656949392)) (lf 3260681)) (node (node (lf 2214797335) (lf 981879284283686956) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280857) (lf 9298276032309361573990) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800609) (lf 120957017227296) (lf 53332555800609) (lf 53332555800609)) (lf 3162439)) (node (node (lf 105014166282383) (lf 119858847760436) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624729795) (lf 1153040261258608652) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 103366441533496) (lf 1941675) (lf 1941675)) (lf 3408249))) (node (node (node (lf 303109) (lf 1106032) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1026922976333529146) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 96767089967126) (lf 130306960662733) (lf 130306960662733)) (lf 141303956185305)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 9298086866831360507980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 1153049058291286042) (lf 119311441649815) (lf 119311441649815)) (lf 3490079)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 6789095450437302304780) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 1153042461892509732) (lf 130307766132933) (lf 130307766132933)) (lf 3473751)) (node (node (lf 10625756950164884619280) (lf 9298140896832749518900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217785703672605851654) (lf 6493947546356924235790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484325) (lf 127555697705016) (lf 16980484325) (lf 16980484325)) (lf 3441023))) (node (node (node (lf 335889) (lf 113258758275150) (lf 335889) (lf 335889)) (node (lf 90673421238059478307602444) (lf 117661569302606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 114359276273686) (lf 114912858300559) (lf 114912858300559)) (lf 141304224653533)) (node (node (lf 5436219409) (lf 9371981904228622581790) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 1144026463994773580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885001) (lf 1153018272367902752) (lf 16711885001) (lf 16711885001)) (lf 3522863)) (node (node (lf 981886983751221386) (lf 138550143057966) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11658900734477227950124) (lf 7231862344203410636812) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 131407143297191) (lf 108862791794726) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 99517413499043) (lf 15301640246) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 7969741115451901263886) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 1153042463503122492) (lf 8523735087) (lf 8523735087)) (lf 1144001175831429150))) (node (node (node (lf 1812062219) (lf 95668115193886) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 14630518874) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 7969714100451206758426) (lf 62128917192783) (lf 62128917192783)) (lf 141304358887615)) (node (node (lf 1253523) (lf 113261241024556) (lf 1253523) (lf 1253523)) (node (lf 103366442524836) (lf 1144031961552912470) (lf 103366442524836) (lf 103366442524836)) (node (lf 53332555817037) (lf 104464342564896) (lf 53332555817037) (lf 53332555817037)) (lf 3277113)) (node (node (lf 18144022454295) (lf 981880382721572910) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638307647519) (lf 7010609501709550452748) (lf 34638307647519) (lf 34638307647519)) (node (lf 1117020816129425608) (lf 8117423173124600873008) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457387)) (node (node (lf 783718705347707014) (lf 119854284357686) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996995) (lf 7969930266636251168782) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488242360368) (lf 1153035866970128452) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 102258474139655)))) (node (node (node (node (lf 1138823) (lf 14362402902) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 6789122477532624715798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892567) (lf 127557308317776) (lf 1892567) (lf 1892567))) (node (node (lf 112161729937549) (lf 837756398552432670) (lf 112161729937549) (lf 112161729937549)) (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777861) (lf 103364428267546) (lf 1777861) (lf 1777861)) (lf 3244303)) (node (node (lf 5972959257) (lf 1035922479812231212) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424494424216) (lf 12348842040) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585320401323098144) (lf 17181179936) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342663)) (node (node (lf 105014031999119) (lf 12080513076) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 127552744914956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857723052202) (lf 1153029269094957112) (lf 130857723052202) (lf 130857723052202)) (lf 3187075))) (node (node (node (lf 188423) (lf 16912449543) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 1135009369001164858) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 8560117995003019984918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1153058409375531192)) (node (node (lf 7600842271574581174406) (lf 927828391100006430) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189365777) (lf 981896876469731404) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777753) (lf 6789149504627947126816) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 50031738740763) (lf 837765194645454894) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366643761306) (lf 8117261023746805940236) (lf 103366643761306) (lf 103366643761306)) (node (lf 127558718357668) (lf 8117360117232259432486) (lf 127558718357668) (lf 127558718357668)) (lf 3277145)) (node (node (lf 10805821584) (lf 1035926877858742324) (lf 10805821584) (lf 10805821584)) (node (lf 127007486173379) (lf 8559982882616152113166) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484269) (lf 104466221613116) (lf 16980484269) (lf 16980484269)) (lf 86870478733342))) (node (node (node (lf 1253511) (lf 117656804655190) (lf 1253511) (lf 1253511)) (node (lf 103915460059301) (lf 126457662455886) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 1153040261929697302) (lf 113813078204559) (lf 113813078204559)) (lf 140754468831452)) (node (node (lf 14026940559) (lf 8412499018511429255212) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 9371909873022863589454) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388745191374922) (lf 8117396142730743578656) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3375413)) (node (node (lf 4093861901) (lf 918829987938271278) (lf 4093861901) (lf 4093861901)) (node (lf 139100905971885) (lf 91268860657676) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500755045) (lf 1153040263003439142) (lf 66527500755045) (lf 66527500755045)) (lf 3424613)) (node (node (lf 125906229502117) (lf 16912449590) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 7674638246268285353998) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 8560226103384309628990) (lf 17114718415) (lf 17114718415)) (lf 1035922479140667399))) (node (node (node (lf 13624254603) (lf 9297942726354516951070) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 136354072559706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1153009475872096282) (lf 62128917192721) (lf 62128917192721)) (lf 141304291885304)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 1135026961187078234) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 7674728328156437577760) (lf 6241869901) (lf 6241869901)) (lf 3440955)) (node (node (lf 34636831121431) (lf 1135002771931267118) (lf 34636831121431) (lf 34636831121431)) (node (lf 11732696719070564040734) (lf 103363488743436) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1117020815994978472) (lf 7674728336952530599984) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408241)) (node (node (lf 1035923583015338118) (lf 7516979254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 8117540248023215046670) (lf 13893214411) (lf 13893214411)) (node (lf 958515) (lf 17181474884) (lf 958515) (lf 958515)) (lf 9060483126)))) (node (node (node (node (lf 1204363) (lf 786437) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 7896134307331279798330) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 7969714098252183502870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1693419988130267192) (lf 1153042465382170712) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 81605370651179753903570950) (lf 117658348077086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 17046683760) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 114359544709146) (lf 48934106587207) (lf 48934106587207)) (lf 3162391)) (node (node (lf 12416393367) (lf 7527082325669036064814) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 7674485122781442850828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1153018272636338212) (lf 843875) (lf 843875)) (lf 3490125)) (node (node (lf 855771900802154638) (lf 7600977391653600460852) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840311491) (lf 5903633721598635327502) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194637) (lf 8560226100085774745656) (lf 7584194637) (lf 7584194637)) (lf 3416479))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 119860458373196) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 104463671476246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007675)) (node (node (lf 2214731791) (lf 981871587702292510) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 1035940071327137868) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769417) (lf 8560036935707285307424) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 120407194820747) (lf 113261375242286) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860085) (lf 6789122472035066576908) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029808136231) (lf 1153022670817132582) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 2617548835) (lf 981886979388424246) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 7010483402019495477262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 108864268189756) (lf 7584211047) (lf 7584211047)) (lf 918821194462494750))) (node (node (node (lf 1384593) (lf 139647037456480) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 139651802185806) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 17181098006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2089087)) (node (node (lf 11879587985) (lf 11543167020) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 113257214640206) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388194831515674) (lf 7010609512704666730528) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522869)) (node (node (lf 6241394701) (lf 927837187193028654) (lf 6241394701) (lf 6241394701)) (node (lf 138551150149804) (lf 7010555458514021908492) (lf 138551150149804) (lf 138551150149804)) (node (lf 66528037642341) (lf 101166881374256) (lf 66528037642341) (lf 66528037642341)) (lf 3408231)) (node (node (lf 1026919682631049378) (lf 1117004865827602486) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012103) (lf 1153018271159943182) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913457) (lf 120959030493246) (lf 62129856913457) (lf 62129856913457)) (lf 95661135872007))) (node (node (node (lf 11476885643) (lf 7896017198347805163550) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 15435874400) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 8117360110635189665818) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17249059064)) (node (node (lf 84023517438318590189256710) (lf 138550008840236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579116744491030) (lf 1035953265466703968) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389402717) (lf 8117459193125526880288) (lf 8389402717) (lf 8389402717)) (lf 3195197)) (node (node (lf 34636696870927) (lf 12080037940) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551768223) (lf 8117450174931155845132) (lf 140200551768223) (lf 140200551768223)) (node (lf 909387) (lf 1153035865627951152) (lf 909387) (lf 909387)) (lf 3506545)) (node (node (lf 3825541159) (lf 1135043453861691446) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 127552879132686) (lf 13893198019) (lf 13893198019)) (node (lf 13651140117477859147826) (lf 1153035867104346182) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 15435874309) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 963872582355566650) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 90170020102166) (lf 121509793849485) (lf 121509793849485)) (node (lf 17249018041) (lf 17181671516) (lf 17249018041) (lf 17249018041))) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 8043708269816829296716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1540279456911474710) (lf 120956614574106) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3375389)) (node (node (lf 1777817) (lf 11677384750) (lf 1777817) (lf 1777817)) (node (lf 94905178124557991190806554) (lf 82472767504396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280644) (lf 1153024869706203172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369)) (node (node (lf 2214846481) (lf 963869282746941492) (lf 2214846481) (lf 2214846481)) (node (lf 1026932878649893058) (lf 8117243010447808053262) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693613) (lf 1153040264211398712) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 139271) (lf 963883579015348302) (lf 139271) (lf 139271)) (node (lf 90671650296583557193433100) (lf 13691125836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920481182758551622) (lf 8117459187627968741398) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 14020088513050675347516)) (node (node (lf 3288473613) (lf 8486529181489698734110) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 8486529206778466173004) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691900407449987383320) (lf 7674638256163890004000) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3457325)) (node (node (lf 837756402512576650) (lf 125356003328046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 8117288045344570212364) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 7969849215037097885734) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 93469629776035) (lf 13825065014) (lf 93469629776035) (lf 93469629776035)) (node (lf 4899528773) (lf 87970459942926) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 118759872987196) (lf 8523735143) (lf 8523735143)) (lf 86868935032839))) (node (node (node (lf 1646761) (lf 126452897808486) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 14362214486) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 6789122479731647971354) (lf 1712209) (lf 1712209)) (lf 1720444884832075838)) (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 981902372954128470) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960977551514) (lf 103364830920736) (lf 120960977551514) (lf 120960977551514)) (lf 3522871)) (node (node (lf 1279072875734892570) (lf 9150512897748741242926) (lf 1279072875734892570) (lf 1279072875734892570)) (node (lf 69823216705591) (lf 1153018271025725452) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835916005) (lf 8117414165925346115632) (lf 136904835916005) (lf 136904835916005)) (lf 3539303)) (node (node (lf 56628540203047) (lf 113257214492726) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 8117423154432903200782) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992464) (lf 1153049060707205182) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666572230702))) (node (node (node (lf 5167751181) (lf 10603642910) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 17046683744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 7969822186842263846938) (lf 941365585509941392) (lf 941365585509941392)) (lf 3547567)) (node (node (lf 963853893275631750) (lf 927836087681400876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 139646433362016) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053766861) (lf 8560226086891635212320) (lf 139103053766861) (lf 139103053766861)) (lf 3195205)) (node (node (lf 88521357615247) (lf 837768494254080052) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 8117504218126684389388) (lf 139650795946142) (lf 139650795946142)) (node (lf 614443) (lf 1153042462697816112) (lf 614443) (lf 614443)) (lf 3473779)) (node (node (lf 3825606697) (lf 117660227125306) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 6493947550754970746902) (lf 14698504331) (lf 14698504331)) (node (lf 8389566565) (lf 17181491270) (lf 8389566565) (lf 8389566565)) (lf 1144016568389681159))))))
set_option maxRecDepth 524288 in
private def p29717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dbe2ff859b0c7f18c431f46bf8eea1afa320c6310c8138ee10f8e3a9d63092c2c74db1891213423d0c63f1d621e826d6cdad1b611c6e3ba871a9b5b14746d64f219e421baa780c6311e0218fa3a8c637043e0d6c18b46d585b21d443ba86d49edb1b1437847318e621e8c39f850c8eb31d643c587189ed71dd43a842c989d20b22390c88d0d570dac4d9447588ea069c390876b0d551a163c1868500953da623a84bf897e012a7b3c74f0f161e62395c72b0d2f1e3c34b4f65874628f27b1c75b0e6d1dee3cb877b0bed3d8624d883e93f3012c34287830d960aea354c6a90d311a4e366873d0d2525d61db845c924b24944fc89748db71e2c36d4f5f8c061df63c5877d0bed1b4616c87970da11a363c7868c8d531e0c3544f5b9eb628327aec75b0de127e61ad89f89eb70d7c4e7492586be0d8c4924f5981b201827abc75b0da93d56090872d81b206ca25fcf550d0911de1e5810f0a1612fc23b872d1eab1e0c38f46b18f061ac239cc0cf00c119860928060828b122426887390e921bcc3d5831b0af219820a1c145002e050a7a9c1fb03893d4627b81a10a213d3e1c284929e9b03640d8805d09093d2e37a86fd0e753d2631b835f0cb939762888e5d0e613b7627e864e8e4b1e2c39247638b02177c76e87628e3b1d2438e4f4781b60182737c637025a13bc7374f458dfa1bd23adc7750eb53af631b835f1d791e863d08ed49e8739943c94f418912133a79fc0db090e3cf602f82cc8e831e5c3a04ec78a2e3b1a79dc5bf0cb13ce607982f69e6f0e8c29c4f35872a008a799c4f50b4a01fc72d4f3187de10ba797c3f309f61382796cf2d065d1a1e343804a9e5b163427046e58f061b92795c2110ad91ba639e86e89e53122424f4f2786e619aa340c6810d793c9675f86588ecf1d9c2c04f2380fe2e4233dc67b0f293afe27886350f421e94340867b0f261ccc75f85730c853c8634087930c7d3c7e116858e9e3b08b41b983309e37029c22c4f19873a10ba78bc7470cb13c56116837306513c4e3d187309e2315dc32c4f0f80b201740d5465f8b8a197a3a3c6310f421e94340867b0f261ccc787467d8cfa1d1a753c04b1d4e0c0a787c4d309a215cc2f6863c9e1b03940a04f0b81ca040a784c5b90cb13bf66aa82ef18ad0b262d18efd0cb10b16164805705893c1e09c84e28cb7171c31983690cb53c161fd83f700453c0e319863d1e031b1c31985bf0cb514f628b853c9dff0fbc76d4efd8d8e190a3b2c6810ec61602361c58104fe1d943cb86c29df719f439c4ef98f263bde34087a11c9d3bd61f585c50c6617b432c8483099d3bce3cb87329ddf0ffc7774ef180f204ec777c3fd00453bb61fa83f10045120e24187329dd7007c0a04ee9869a16bc1344ee78a9a14ea772cecb0f4d1c563ba87149dc71784770c7950f2e1dba76fce2b0ed93b763d1876c9db716c474c4ed987d218cc3d2867b0e661e84340879309da18f42f684ce9daf16e476ac6330cb53b4e2d4858e9da3169c2964ecf814e08b41b882a49d9b08b415246c79d621e8233fc67f0d8d3b2e3c587589d93086c158827e861b0c342c04ec7874614f2762c0d305953abe3308eaf04fd3b0e2c087370eea1d9a760c12d1ca93afe31a84f1099e17b43204ebd85a60c5a75dc21f05a60c7a32cc6330cb13ae622f85de9d6f133c2098eb58e621e8c3884eb38e623ac63d187928d8b1dd43624eaf8d8a1dd43d44ead83ce17340f54eab8072079c2e68e749d530c040258ea78dce1a1e3b586869d4b0e141da4ea381ae06ca144c039040e0a240f34ea184b2021a74fc11d00c13a762a283d71d0d151e2a3858e9d3706e40e94ced99da0f041df8cee99db33d41e28cec9d33089c2c74e978b960fbc2c74e8780723a1a74ac03904120182749c0e301d93a461bc85d106f93a3e0ff82fc9d1b038c08e80ec9d17088c2d883f30b1d3a2602c8057009a3a1e0f58021076d3a1601d83d700c13a0e68885dd1a013a0612c82cc9cff097c0434e7d81c60b8c0764e7b810e022473cc5b104d139de191813e8c5318a4188805d0ad91abe3c886ae9ceb081401c81b903d539ce01c820703d91c1e3c787069ce318c437586f30d0219f43c9873909a2134c2f685730c8939be18e85f509a939b62d386509cd718cc1b586609cc30f7c0304e4d8c660d947308e4c9cd3174c22e4e67826604dc0114e658f461baa731c63305a60c7c730ce3f0cb5397e725850c9cbb1e8c39f44838cf61e9223ec47d00b2120a72dc46107ca104a72cc3ad0045395e23085108ddb18cc37686f30cf619f43d287390cb215dc26942458b4a091272ac63306c6171c10f865f1c7e0c6a729c193051a0642728c3f309c1393e31985c50cb13936319836502520ce410e831a9c9738ac39f4e4981e605ea723c3f909b539160e78e43873a14c2720c6010b460d0431f4e3f8f4a38f63cb86ec848b01fc1224e3b85a20c5a71cc30b19a938de230850c87b70f6c2b64e358c661cc439986810cf61e4c3d2863d0ae21962718c6330cba1e9433d873307d2169471885f1099d38ce1fc84e29c6318cc2e3821b0cb616043d2830d8f2e1d92185c30d00b60c2a717c5f90b4218fa716c2d3063938ae3d187a0835f01fc0b041ad835a01540d74e29870e0eea713c4fd09b538961f283a3087d15a602a805b0599159e2b3805f0ad1) (ReplayFast.packedGroup 6 0x18047eb505187161052827c5a11f6d413608980faa097073c29650498b4623f2823cee50f2941161a08644a087145c3be5041825640fe3a3865ca07b08cc196503b839e14c281cc3430c02190281bcf0b065540d63458792a0671a14347503185de1862817c5f91f4940b62c6826ca05703cc794502985a60c62813c1a118dd40967388318a0470464080502181a210ca4d8d02113620cd4517502186860cf44bf501f841207b280ed01d06860cfc488501d93620d14469501b89d6341a80cc0590361405e0d08d02a02b04841885013872a124a808c055090d403e0948318a01b0c8c0a1500b989a05b45f8426184c2163a804c11501f5401e0e790058b5614c2801c34b0ca9400610e831a9fff174c2c74ffd86460df225fc22d06fd11ce1e68203097e11ca7fdcefb1ff31eac32e4ff78bf238d27fac7a50cf618f27f9c59b0bfe18f27f8c22706513fbe03680869fdb13bc26941618d4605822afc55f1f413fae71385851db938d671a84cf0ae615dc31e86c70cb11c7e259850e8dfb1bf438f4f119c563c442674fe9835a33aa7f3c4e7025606ba7f2cefb09a13f8e363863e9fc30e141d94f8989e63e942308f890f393f7e1c58492813708bc04d82a49fbb04741844fdb9df61eac79d4fd99de6133a7ebc3430c893f560d08d0e9fa70e3c37d804a9fa3169c3274fcf9e6e18547e6c7230f090e6e2d4839b0a551dee3bd87a49f9708b41544fc985f20b9a2fbcefb0bed3f1e2d3852a9f8b01c40544fc38cf61e1a08bc11701f51d7610b856c8e531d3c39a471d87d612243ab875d1de61c7439484d7088a05cc2514fc1854a0a9c11581ea9f7f127439287348d9b1b343444fbd9f6e134a7ddc07101613ee60e782e69cef39dc7114fb79d6619127dac4fb1f670e742494f198b523c627d8c5ad0c9d3ebe03880aa9f5b039409f4fab89ce0fa43bf4fa989f6136a7d3c5d10cd506be0d081ae9f4b13cc7d1c5a10c793e862d4839d0a551e2e230878a9f37087c7cd4f9f8bf23e762d084ed1ea63acc31e4f9b867a19147a1831a9f33033c0574f978e361cda7cac5ad0ca13e4e2598e189f2316b4280864e9f1b03640d54f898cfa14327a9c48909da0fa42674f41978605bc5d14ea983fe3aa276cc3eb099d0af634486cd05793b2606580609d7712cc30a4eb7843e0c7a757c2150ad91c6638c8e818e4a127222ac58908a939de6d486131c3139be1c283b69cc70c343ab4e3b8a9e1852716c10d1d5138963198eae9b6318d475b4975806a3e323d1c00f12e90b2631882c88f2f0fa473741458c6e051223bc0c508ed1e462ca8ed88c53084c314478f86be398a3c5c5c11c491e2628b8f888f0718dc71d47818c6636c23bfc6351e811de60138f528eeb16f4764477386b63aea3b5c06b1ced1d560698e80863718dc18d451f8a2a147a29cc5170a71071601381c4872300a41c8438f80520e3a1c9c029072503de01780f681f300bc07c40f5805e03d204ac02d0129025e0168096813300b404c41e38062078a0f0c03103c11d3631b8e2c874f00cc1d343a980660ea21d2c03307491976319865c8a77145c29d46a18f2e1a82389c7970e251d263cb874c8d171e8c34547238f461d52386c7a30e451b663d186d88e031dac38046b98ed61ae2359c76b0d651a463b586908e171dac38646b78f061ada34cc7830d311bf63c1870a8dbf1bf436f46d78dfa1b5a360c6fd0d811a9637e86a48e531d2439447178e921c5a353c7490d4d1a8e3a486a28ecf1dd43b347618eea1dca3a7c78b0f111b4e3c586d28e0b1e2c3a746fb8df61c12387c6fb0e1d1cf639e87608d9b1cf436646bb8e7a1aea37fc7910dfd1bde3c886f68d6b1e3c35a45f78f0217da3b4c77f0bed1a2e3bc85f68b031da42c0404b8d16012a344c68900951a0e341804a8deb1bd437e87ad1da93b9e2db85171dcd1cce1b2812f063217d4319831b0afe15e476a87a50f2e1ccc26b465f8c66197a18bc637062d0c7e31b831e863318dc18c431d8c6e0c7231ec6310c79191631886448c8718c43214e2f8c6238ba269c63509a5135e31a84d6899f18d426744d18c6a134226ac63509a9148628a85208a47145429145258a2a14927c2c03b1f093e0e01a8f829e4f17447934eab840a3aaa756c0391d593a860698ea09d4b00ec7524ee9844e3ba2767c5d31d9d3c2e01b8f0a9d37081474d4e9d84163a7273ec11d1cf93e3e0358e7e83cf00e40f341e9807207a20f5c03903d507be01c81ee876f00ec1db43bb80760eea1dac03b07690ece01d83b2877300ec1dc4e29807638a20f6c03903d902b601a80ac816300d405840fd806e03f207fc03701fd040e01b8102820300dc08040af806a02ba054c035015102ae01a80aa81f700dc07d4e418c6239027c3c0351f0d28963188a24969b08ec11b8b4c9f1b02a40398f8b80ea163a6e0ca95128e0ac447b4db599c636f42858dc08803007c00b84009a7336d429a8d389f1316fc29d4f87819e111c7c14f85870e0ed27c1c0750155289631a863714493e062cf81c304813dfe01d84ac9efb2f8c13b8d4492eb006c1fd89749ef7130c2564f79824606ca7bbc3ef08b13dd654783a314c53dce5f08dcd087a372a7b8c00f00220502790c8a5034229f23d0c6311e411e5628b85c30f411d063a087948f43077c29d46eb8c621e82340c6810dd5)) (q (ReplayFast.packedGroup 6 0x38408980fea2bb06e40e8515b81a6021a85cc489217145661188328a2af046c07651558a620844295515388d6119c4a54d1d823e3a4a28fc5fb0a3d2dbe5b78d1d04723582810c0d92041454601b8035033145368a6832ea29f0cc48a6c58d09c5452e06b8f78a293083c0ec5147869619428a1c4892285451626b904f9df61eac7274f539ea613b48274fe39fc619628a1c4e91c693cde28b8f36a28318f47598ed8a27f13a4259913d8c7a3f0e7e18614a27703cc60c4fcf8b76145c2a88fcea2731c8c3c951378f361d842ef513580aa03ea899c5ab04d944c61f2843ea25f117c2a585dea25b3c1c09c858d066144ae2ab8614a253140432a51279c563cea892c1391c65448e2ce8920a243232430a511f8c2a3f3429c511d9daa15e418b51198c2e1d4e3a787708e2f1c5c3a950bb8422076281dc2cf0d153f261d18e4f0f521c6c21f4f8d9df61e743214e498b2e177a4a9c1c10a61253638b8776926716e42cb846b0bbd24c62a582ab0bc124b62a58fa0925716e42ab91171da90e561ca838892530dac72449218f521e9c48ecf6b0e9e148430b81c11f91127e24f893c92370e742d482e50a6105ee353817a9233073c2d58268893f165424f84f70c7a17e44a247498e921dba48bd0bb0f4d244e2ab85211192185a28fc5570a3d23263a487868f23048c7c6449f893e3e942ca84f30c8618042ff8915068a0ccc49f88cb039e16ac17386230a591e262dc87910cb115962d4842f086e14ac06a85650ac6018224fc789093e1654464891309ee233c31e892d0bfe3ed449849139252233e27b833d0c8523263c485950b7213a478b86430c7a17fc30088c9025a24a2464c8cf067a0d1446448cf919e245c1ce8912922f16c481d8913825a24c2467c12d12251e2624f85950b721e2488c833309ee18f42ff86011236245c1ce8fb51f4216a42b2853112323c5c093910d03a22336113832e8f13165488c859509ee0d1431e85ff126a24fc72288ca893f253426184af0b2a16e446688cf1242254c88c85ed0bfe0cf4257892b1262157c7d086591266152c3d487a70eb61c943c4849f05e624724a9c59512a52486494835f1241254630083370c7d233e2dc8950919b25341ac8595119e2334279864306660ca41a2822711952336466911989ee190a466c35906660ca41a282271199254688c8e4b0cb1233e25785950b7213dc321863d0bfe123432c87ab0cfa143422f8467091e2544467511b82723cba4accedf0cb1254e27b863c929b13dc4a649518c423e824a6c4af098612342dc8ed50f5619f488c87a70e4a1654321863d0a1a17b42ff845f08ce253424788cf1f42189c70f48cf92b20fbc21783450b62233a4a6c4af129a12744a884c70992436c310848f0c3a254c2978e210a6a39d46a8511988d613cc2864e458b623912825c5ab2095445e76f85de8dbf1e540ef875f0dbe0bda88ac47d090e033c22e511380d203240438089218602a434ac3ef0ba643c2005c00b000610f404b83a50e1e1a52888c1e50b9a0a8221cc56b0c0e15ba218c4390b0a10c2887c42d083e163a886c231065d434629a81e28fc30f7c243445b87c2434222ac45508b51f66019802f18811f5e3f087d906be1f5a885c50b1c3144262b6910780b6132a882c0db090d440e02a84caa2030354242508580b64212004c0f500120782090c121036543fe10982caa1fb0f5c1dc4fa987e63ea287dc18708b13dde2e78f76a1f3048c87790f780b206ca87ac5d106ee19aa879c5830b1210d2878c5b120b943be09184caa1db177471150eb80be015c24250e981ae0b2c02d81b2a1cf03447bc4ee38b2a3b8a872c0db090a438e02f82caa1c316bc32a50df883a10ac2c750dd83fa009c01781090d0d436e30384caa1b3112c05647698eb61da286bc44b0909435610281e6a1a7129c07f50d18c5a15b2867c0570ad543362a2856aa197112c864c0cf0901431e0358088a18b015423f50c380d2032405550c19daa42fe71f83169dc73b8c31e508f9e0a423a81fc4e9207d42be0b68107215e037c347869901ed42f61bd80a706f942ee3a78616a17312cc24e50b7896635ea85ac68b0f0942ce05c80b7197d42c608e82e1062542be0338096a15b031405d8bb4a1570a5c1bf5033878e0f3c1e58de48e7b40cc04c455d8d121cf42ae50a980ba017c18850a780ae01541884281843e0a02737c3d11cdd42960db81c4a1470cd419f88dea1430334161509f9daa392c288509d947e118452844bf865e12fc195509b868a42662d18642a12f089c19650958d8e190a849c0d1011d424606580aea11f172c2c7508d80d60502845c0c9011d2ede0b98bb6a1130d2c3288587065d421e2fc8640a10b0154165508387d2105283fc68720fd12ee39584baa103171c4b6469f9e261a7a83fc72f097541f62d7907b869a194283cc5a10c8541de07280fca0eb162c198507386ca2822838c5af0ca141be77d87ab20d2272a712c5c71c4941b61f0856ea0d7070c3018520a0d30dac32e5067859e1df2832c57f063d418e1b690628f070cdc3c150638b8e3b52830c22304d9417e11182a4a0bb088c2c750498b42412282dc48309a5416636586e50605415e31e86c70cb9409619e812d20493bf677e8da8a08b18042d19044a0ab168455c50538b4618f24b8c5c712e1051609681449faf) (ReplayFast.packedGroup 6 0x30b2964c22706920cba963c3491fe13f361f584d6999f077c7e64c818aa21782583c557160d2d8e6408ccf02922d8a489c59312254b161f484d4a58701b404452c1a38201ac13752bf81a6023a95ec5830b1210ba910d221065d4aee2de85e0a40f481c65e4eeb80363baa95cc37125294ade62e814f1669481e9038b54a56b3b0c26a52b381aa48626fcc3a31bf14ac610692a28e471c8c3b652af806e00d40cb52ad87ae4a9a955c0db05994aa693c8330a54f45542b6852a9f9b16dc2a8853b1f9a185a952ceed08690f6e29683db0a614a8e06682cca54314c48aa81d0a53f1d6c29e4f1b8ba63c6a94ec22d06e20cc22c0c3e90b021d9c7a287370f2d3f6632c84891fb21e9294dcefb09a54a66035808ca52f1b1436e5295845a0ca204fc09f08a94a4e09c914ca523044c080528f8b3617fc290528d87fe008a945c3fd09b54a262d88436a50f46b41735285838e06fa941c22704d14a0693c910c922f155c48b8ed6a34718dc8d1527f84363e0293ec59d0a2a070c10d833f0eca1af4122527b87ae0eca93cc019003a05027dec3e909da3ef288cc6330b8e087c1b187670de21cdc18f85f509a9254688c85e09193006411291c08c07167c301855724de2324835478392a23d0c3c152778a9a1e52937c2fb0c2d3fd62ca8ff4a4ab016492a44b9878e12e28f4c3bf23d1484e0849212835f13d40d74db187d236c2005c0bb00154136070904c9f9317147e4445b842e116a884c3e1221140962789024a4bb0b4c9374f59806e3d628f2c3c923c9473608591cca1a307e4868525981a64972926c11924b1488e1eb924ca1670d2c91150ad824647c2852c1f32149147e2c9851e9e6f170479b5049817642ca3b9c0c721591d562ca90488d9318dc3b9468d84261d5215dc0b905761a3436451df80d2477a93ac02d17f1469606491a4a25316b48944fe187a23f82755c1b91d553a961e88ea4a4e7174c05382a8a4e30d7c37a8ebca4df08741af831697b305b45ec4ff59fea3b52936c12d09a549ae1a78650a4d3088c15052679e960c72932c4d324c7120c76a52618ae215d4860525f87e6136a330c2130cc1497610682550599496e10a856ea4b312a407f525781aa023a92ad1eb092612941535253805e042c34252518a56074a8e2c05f00b20b327c5c0cd015a47147c5524f845e0a6c7c5524d8a8a0ed2925c58508b149262e98456a48f034c90c5245819a3f12921c58b0b1a1172920c0d50852431a91fc169238548f606c8f78a477033c0564e61842a398291cc07900ee163a91bc0db042a0b1a91ac0d9090d48ce06d847ea1ab06e486a523189c604ec0114f59822a3d6225cc4b9071d48be8e7922d819a25d2915c3e5081948a677085e4a06b3f5c1679034a44f17442c75103823606a2153c05922050a7e153858b053d48962d38654a4470ca4910c5870ca9487e3d28e3d205148763008fe28e5f1cbc21745258f363dac29249299e12392c28946a7a0d224a435387aaa437034490cc06b010d485e114807a8f1f087c3c7521597e2381421e8df88e5f16c404384308d0f060426f44bd8d0e1cbc25e521385fe1a7407a52118ace390e2d48e42a2df016c8b7520f84a2163a906c1b703c1482e86f8088a41300a41e28686a40f052463a520587aa01828d7c0d5235d09c61ef85ab0add099e133858704e11c062a181ea89731c0425c520387c2132a0eac1d122ca0752900c0d101111ba606581b08d3b1ba434e51ff8b0a117283bc17d20ed47f607280fea3f701a40648088a3f3084474251f781c203fa8fac7c700c147ce2e7866aa3e30f742654e7b80d639ea8f7c01100c147b60078060a3d7182430383b6a3d300cc1c18fd2a3cf0b84746406d80da01bc2c7515d840a45728f2c3830a6a0e9a8f1c18d1f89478612d82c4a3bf032404351dd81a201828edc447089a163a8ecc3dd090d475e1df8383074a47561c786ff0e11474e1a790e0a2e7173c8b9866aa3a3113c228858ea39f0a1c148858ea39b126c07b51bb80b601742a2856c848f07dc8dd423f847e15d412351cb87ae15147c246898d121ba417e51c9803602b280cc123203243ba8e3c217041e14b28e2c073050e02b2730c0db1cc1470e0338094a38309a413780d3011142be05b90ae8e431c8450789d106ba229a390c72106be0d9443f51bf94060d7c4e251bd86ca21ca8ddc2eb05f946e62a88a809587153456151b7819201a405451b58d0e184c3738302a1ef017487b51b381ae45c28d8c11b01a206ca8d7c429011146b608e8310a357033414682caa353003c0268088a34f04741098310a34b01a405651a38ece1bc418e492b8b2624aa8d0c115030a06a2395c0f70e5612e28cfc54d1519467605a8686a2c7044c8b1468d8d1a02528cdc2fb1389466600b8088a32f030c15e5195802e03b28c9c09f08b146460d088a0a31f004402780eca31b085c74f518b825a462624484d0a30f0f641cf518587ba440c24251838f4a38f418c518183d60a828bfc6cd057145ee0928061042645ea8bec34d06f945ee107826aa2f3035423f5177841e07528bac0d5090d45ce0c6845ca2e3046c0d9516f80ae06ca8b6c73b1e8a0c628b5c3eb09a545a61ef86fd81b61212238c6fd08e1459e2c18587054945962d5852aa1a70464869516381c203b2380c7010e5d458610481eaa2bf))) (q (q (ReplayFast.packedGroup 6 0x41ae11892a880170f04005459f8b3e41aa490c5fb124140d63009034a767015c243494d929a1e1e1f484e708251b562cf906b03861b52368c6d10f0d1916322900e9ebb1d447ae934aa6c30b4c9b087508efb0bec4ca457d8e6a1cec3be8f450afa0c729d8c1bd03dd4ebe0538e68a457118491547538b26155c895875327514eb60d08ceaa7573d0c3a8500f85a60d7480753a98b76119c2ef53a58b6e177a96bc38b0a963f1a8e3c98f122a0ac446851ad85f624523a8c2d30ea1448e5448557152d0c5e10f83169e9316ec23392d69257389c48bc5850ca91bb67a48611122e195c495932d22461e9471e84fd06be0b4c9b288eb0dda23b2891c92b122e16bc30886571d7b19dc32849179d7a245a777c22503cd245e48b8a7105a60d7c3768a7c922f3bbc3d28e3d26ca23dc4958611122e17ec54385ab1f72471c8d649179dde1e9471e936511ee1e9c495835f122e0be47dc8a87274a448a9d3c60f0acd448e7d4912314854e962ab8a94922f1d3c30b854b20962a1c48b8a949ddf0b4c4c982fb0bfa3bba9d1c385073d419671e8ef320c94e8617d8992a73f11ac2cb85e4a60316e42ef4e8b8b9a3a2a898c46122611cae085872a88d311a421f470f8e1e0e9a208c5df26021042498d04b12622462777c7a70da60cd416d44e184d209b40e380231dde01ac2705065a0ca135a9cec92d0f294e6e0938f2ea7330f8c26d4ebd867a3af29cbc74f27114e562c48436a4df17f493752658922401a376c12d09d61bb493248b7825222da9c4c51f22560e2c9bfc4af092544ae2fd912a9547119c2358aa2a64b4c9432f5265863e15e42bf92648a4317ec2ce8520a4d716bc9354e3f8ba64e22495ce3f06660d7c75e892b1e921e9471e938120513fa67908fe89c7f38fc199835f05a638cc093937f063138fe199835f05a638fc75e926112564e542e28ed50f521e943d587151c7a19f481481271e5e290c9c2c46127094e561998ebd125629529c9c5d320bd4e46259850ca70b13d49c28e5a9c7f24ac1998ebd14f91cce3998e3f0cb94e060968a708f5b3d143d686f31df6122476a937d8aee135a76ec60f1d493af62fc8ebc92570d7c32b861105a624ac2fd85fd270219dc76e834f26fa4e344774edd8c22195c33b9381125617f41af82d326fa23442d78edca71f154479b538d89fa3f429c5c12d20514e2605382a2a70f13f426e532389fa391a495c33306be0b4c99186d312564e0e17d82da92570d7c169938112564df61999383069e23cc9be88eaa7070ccc4c7937d130d24ae27e938106be195c30893830cee3e4476e8fd10b5e23bc479892b11c94e160a48510a7074e044c4834f11d94e06199925da4ba4dfe7a287ad1e914df6096937ba3063b5a495c46b12554b4e96984d4a58b04b427792c4a6eb119c2865271843a49c275ec2d306be498431f8ebd26e94de611182a2a4e316e4938416182c21bca124c24904ae163a9bbc14f16891da628b87690f291e3e2e3878ea267089c8995375a4c21baa75ec7930af2399475e5373843e4dba9b8c5d320b922ce09688b2a6df0c5c322cf430c891d262ab8748a6db165431e4ec38a2e170c761536b84263a7a9b4c3ad07114d9e3cc9038a6cb0ce492e5363843a49c29b0c1df0dde1b6c17a535f803a04fa9aec5511d961d3c29d82eb0c2d4d6e02b809d1f814d663cd87990eb61d3c9ac529fa53e1c9a9acd2eb05d614ea9abc6f5063d4d562a893538d923d743ca447f87be11fa9a8c5b91fe91d9610f8764a243155c890851ea69f0d2c1948587228d4d3610581eca697077c29d4fdb9fb61e029a4c7810907120c32c5347a472051a967c339043a1664967520180d64802993c5ad264d43061b185c7043e43029a2c48309a14d0e2cc859711f54d0605385d31e361634152533f8b8a292a99ec09105511d962e483e50ec94bf61f592fca677029c0cb4e819d021e9a99cc58b04d94a36945928d09b514f62df853ca66f1e7481c5335843e0c7257bc55715ed1d9e2c98766a667023494c806f09c14cc609c84dc85b3070416c532f9c561af2361c5170b86077c361532d8cee194a995c13925394ca60ef853ca64f13fc32a532589063b62991c6ef0f4e4472990c197032601c4056531f87ae12b298ed1a503210b0e10382c29e3f174478f531b86a63622871c05921c54c661ba912ca62f0c942c7531587de10ca989c34b1e294c468538120a61f0d347f846c1a5961b0439d505d8b5e4172986c45f08a94c2e2d38530a6130fcc21a53078a2e17041f587668daf1b5c3cf52cfa59e0c726edc5dd1bb54c162d48432872314741c853038ba61162980c54b071614aa97fc37f258d0cb6116837106594bf62e48766a5f7070412052f98b1a09aa97bc1e10d721a6a640c5b719014bd602f81e8a5e71e6432052f1814e11523bac1df0ee94bbe0938219066114ee2db85510a754bb62bb8412a5d7154430b519980aa4662974c3f909bd4b9e231922aa5cb0fe478d52e38eb63cda1cbc021072e4a82970c4d50afe0c6a96fc5d307f2163a96ec06b028d4b6e0c081a8a5b3070c48952d78b26155c2ef52d588c6177a3a4c51f0e92177a969c6370e6a1cec3be8f450afa0c7a38ec3a30e3a3cda942c22525094b461f78434a59f17cc3b352cda3be0652965c07f0b4a090a5edcc3302da2f6a5ecccd117b2) (ReplayFast.packedGroup 6 0x44dc7d1543d828604fc00c928ca87701fc46f51ff8b0647fa6fdce0b17e610f46fd513d8bf244f2a1cce111bfe10f45fc54378b9e0fbc22e543587ca3f22a19c3eb1fb150c60b68cf7087a33eaa17c43d173d50b61ea83dd08a5506678d9419275d50ae686853519f1399e9458e6709b950a61a18f6ca84f0d0ca12d0390dae0b721d9c3d521a6129c00f83b2919316ac0e488c8a40b126c62b5001807648120b0c33900fe0584800519783fe465a94bcf39252e0a0a800c33920014cf60ed933c8e1f1c3c025427f8b8609faa11c5c7217d50861a59294a83f449c3c94f9d8c023e72a0ec0a91f8a40f2832c16917c11eb624487ad20ca0c7c3d2941b8af23b527e6c4891f994c0e1f79302a8330f4c1db54178cf243d2a0ac3fb014611723b3c5150ecd4fc63c986428f431e8418e4417843e4fc2207c4170ae6103a85fc6eb1daa17bc85f541386be3b5a7b6c5950c7d09fe1ad875103be3db413f5411824e4cd2a07d0d503ce0824173540d8422074aa05c23106613a860368ea0a81330d40b68bdca80f49e40eb537d9c563c4c244937d0cb13b1e2e08ec69c6b122471a519389f216847eb4ffb9ff6134a75bc5f506c61bd475b4e798a7a1d642224d79832601c40cb4d5d88f6464a365cd5d0c9635e218bcf43062d1ac611383491cf1153e2ab854f151500060fd82b90d961ac4342800103894dbe19e84f726dd4fae30593ea8ecb14543b2876d25a9447e1d185c1223d4b562dd92d48ecb18dc3b2540589ee50147a842d985b22742a02c7411fe51c7e0d0871ea8070dac4e74eb99d723c6a9ffc36327fd50061b589c2a23f153c88f53ff86d226ca9fec4e51fe54b562ab92d4a7f704e47284f119e263c4223ac10f018a11d29fcc21b1c494fde1d68452a7eb01fc58f53f38b8e19629f8c36106354fbe1b18ed4a7db0aac15252fd843e4bf26d6cdad1a351ace35986e6a53f4a7c25148c58a9a23129f5c5671c454fa62a68f36a5c74b8c39b53e782724b2289ec5950aa244f29f2c5950a7644e431e5263a4c61e029ebc3eb27ad3b867708f6e960715442a68b02a7c73c242358e5ea7c3173c2294fad80e23eb29efc3d5076d4f76038813ea7b716e488bd1171e110b3606b82cca7b32fe40b68c569b6313bc6d853d78b8a3f629eac5b91fb14f4e1fc93ae9b63169403f8db0a61b14341d0930ca7a3119c2ca850d0e8218f29e7c4f125514f362748ff2a7974d6c24353c9866644a235bc019003a051a34cc71b0889002634c86b7001101960328094a78f096492353c5819a0b2a9e1c60902014f061a690e0a77f0fa42d2807f08260f14841477d82363a4a36ac4a508a9147e06982cc85b30b6454e8673141e147c53986170efa265416784fd0c221b5454486771fa1185e27e834b1255147e16c8a9d0ce6283c308851f1512169c30b89950cee451a976ce630f291b46046929904660cba30bc51f15120b6454e82cf05f617f497691291f42390c199854b03821b4430b52eda5da29fa9dcc017276f015407652ed8c220b5418582fb05b22a743398a0f148a184454b867708d641f46cc88f924ae01fc5b2451f85b22a743398a0f0a3e1df44ca82cf0da9448e2808a448dab17ec28c861122461b5447c8fed8cee41f236ac33f0da9247603f88f88a3f19cc50782d9153a184428f81270cee422228fc2d9153a19cc507834b225229142ce85192246147c290c3e91fd9147e2fd8737123a1cd216cc5f90ce6283c54b85950a42147c47c82270b624bb431e82d90f36295c3ad8e9715224d2c34a8948a5db13dc53f42d9952e16542fc863d0f321b4c3cd8761152e147c47c859505b24ea453f451f868a147a7ffc22d1ffd147e54b85950bf218fc3cc874f0f361d843ad8f6b0a42100c976926f0c2a265425793b71512147c9dc84fb14fe29cc9d4913f14ca475c3078a910b6e14e29dcc799152e1e6c9cbcf6b272d4ede53f8fb514e60e742d491551c863e849768a970b2a17e431f879b0ec218e43088671275244fc52b8a650c1e15b407582e500b211e40d98db4a5db152c7d091228a432a5c2ca85f9148a13e47d1879b0e2a1afc3b08a7f08d6148447c834500fe104c20b852d0afe0e2c2a59123048a070429745218a422912296d2ed0bbd14862fc84f91f461e643a786d30f363dac3398a0f05b249bc30b899505f20d241738fb90382148454442d98bf2152c89193b70b561df44ca852d059e0d0c16c53b585d2410a954c4891db13d9e9478f671fe536f604691df24ae01bc22c46738dda29fc6de8611276a19cc3768a9d067a0c543be92a89b7b1bb49da8a9d152e165419e85f909ee19043cd87610c2219cc18a93b9024e04b45398f2f1c66291423e8a5708d636f49d493b706a94ee637693b5153a2a5c19e85f909ee19043c98e650f321d3c169874d063208749ae88f915224edc30a84b30c1e29929dbc54b2096448a9dac6ed14fe4ed447c8339043a4ee427e850114e62914096874d0de63bec9db53b98dda4ed447c8a7f27721bc437987151df64efc5228f3314ae4edc7238a72a76f13d49db53bf8c224ef633b8f90a77713ac8b553b98dda4ed447c821d06721d34093812d270e29ca9dbc12d07d2134a9dac6ed0c224c6c185877d0c2219dc6d4531b8cee49aa841c4ef21054aa6185931a8e670d94399439187920e421cbc5a9072d)) (q (ReplayFast.packedGroup 6 0x15c2b650cb8b760e8c2a885390eb31d6421f50bf8ad239827e5c0a70ba60dc47e54745891213c48a04411912e228444983e508c61d144538fc9113e181c45088930b2e118c2dd88a71c9e1ea43b085df0a961c541f288a30ce24b5444e85a71f8e10441c5840d09ca489485f834d00fe219285fc88d0ce621fa3a2c8970e8a42fc44d4745912e226c3a288a108c6181445184f5272142fe38d860b0f16227a6a0c3e50b7610fa5efc0710f452f4613c82771a812f265e88bc904ea2f7a850c46b1f563c4c39f93909feb006c00f81469f7b0d241734f85819e43621c7c3c7071d22f62d88229010609aa442c071045f3ea40a340f7917a22141af888e814b042c07b407b845e029403d4a1988d6118c50c44a7894e434c00f83b6956313c45584f5f8052101c1e28fd29a67086c19c92cb0d021d425eacbd51ad609f46994e798c020cdc9b94e4b8b1a10ca6b7c2b124fd34562ca8c3b86b61e0a606c17102f23032610c5fd199d307e24484d4976f358c5af823d1a2d218632785af06a11d962c9876484ff087c13f485983be3b1a2c0c6350b0121162048d6e90770b44860482189b2051a40ec363043e508a401c33b217d1f4616787d08ffb3c24363936c8fe316e41b58ff48bc316e42f047d9854a3ab414f47d59c9e1b1c81747d39c6e392c72747299f561ca475d459d8b3a16e42ab846b222d1f4628a8f5e8f9f08ec68a47cd896618623e5ce5d1f551efe2ca86428a8f16847de452982e63062293cc63176e30421e8d16d09a10eae2d8826a870f029c9219272858717e489f429b87de506201ec039006a16342c482a8805700c401687d918422e84015803d070e2c7c1d5829b0b523a6c1e88c1f18aa0b0c61382390fa21f342a3851d188e108c61d42c3819a0b0a14dc02d17421f6414d8c47019e525214dc29b18aa151c3df429b85360eac1c38b1f007a00ac0168ba10062308410585270a5230ec60f84070f9608e48508c268f7f0eac1c38b1f0fa201fc41d429b87560e1c58f803118421f6474d83d1183e31542a388591076147414d93a318750eae1c38b1f005600c461087d90b6216ac1e88c5507560f4c14d8c470a8e20ea1d5c02b0b5616c40168ba10fb24e8c61d83ab2196311a1d5c7d90062308401585ab07a231542d88387163e151c203883a870f00f4015802d174200c461087d9234a112c62383ab0b62098c2d58c1f07a231542a3838710b10f4610583d721990eae01691df17410a6e1e983d1188e101c61d403d875600ac2d785ab0b6208d40188c21053639d460f802d17420a2c6138273007a00fc0208043104a000440e8821105e200c8c991391dcd0eae0188c21053639d460f802d17420a2c61383ab0472477c58f43ab853600c461087d90f9e1f441d587d50c0a18343e98e9d0aa231521d5c031006614f21c3c51d18760f449d1429b8fb200c4610854518aa00b45d0828b184e20942ee8c470527033c86b402b805a2e840188c210fb200ac02c80cf188e0e1c1498297053602740508c370b1e472c7c28c550c16151c4e5886106d61efa1c3c02d174200ac0678c4701922c7c0668c2700ae00c461087d903ce07b486a81bd0a8a307c1358c550472151c3e8402b805a2e840188c210fb200ac1c391d1037a0eac0f34547a78a177461343ab8fb200c461083ab0a8a31540168ba100560e1c2258c47040e309c2ee882487571f640188c21005600b45d08387276247421c3c0ad0036006403980750a8e4bd41da402b805a2e840188c210fb20a4c14582970536493c8e88c27186e163c05591cb18aa525c3ec838707c600ac4229499075638a40f2860b0fe2008c430835f0ffa2176098929c875700b401880330756183442e88610b8239e2a4cc5491f09525e0168ba10fb2177462390d787a6435a9e2c031184200b45d0828b040e4f12a4ac3d3089612028e4c0cf07a6112c8e483b4a33b0094016919ca92709dc15c49f98bba0f344fc519580ae016c8ca8086a92309347f7548f89e22ba23d6c2d30f5952361c183a4a5ef4bdc07a51e3819a478aa45c0cb03651cae06f872aa91308442b5548781b212123a4c5bd0b261d22a42c0d122053c062cd85ff1e01520e02781b2a90316fc7f14ad395a62b442788ad895a713dc2758ad2953f520455384f1153d520627784f915a541de08a9076857709e415d51f1823e47c2180c4f109d613bc55d41e182120bbc0f083010d731ae4373547f8852495a559c4f509ee2acaa3ec11b0e5951ee0c081aca8f30f7c2b551e3851a478aa3bd2530d1d1a0e01881f90d0551d617f86b3038907860fb82ef03c151ce1af8926a8e329a40e188eaa8df00d401c82a8a8db03a4011546b8196440aa34c0e30045519e19193dca8cb0c8c1a95463932a0d0c54e546180ba017c1845457a8ae2a5aa2fc13506fd14962cd85ff0a4a3fcaa21c11d28850b6616c8a9aa8bb283c19e8a9ca8b7283c1ad89d0a8b347b404341e9841607a2867c059219d515e4a482b111f1515610681d2a8a70f742425451a89e31bc0a88b44a89f05340ab8b32a89b0fa41f58a328e730f7439c453d9e763b9429e544b995a2d1411c8cc6a89324ec15888eaa88f342c70b850b1c1951168b3826aa497160c9254ce58a12141c7044cd799ca192c66b544385c20c22a20c78b0eb23cda7fbc4891fed50fe2d085f90aa2) (ReplayFast.packedGroup 6 0x10bc22f85df0c1616dc4a047438c2224f4161867909d624f42ab85190c22425449a846b0a1a1d0c3a7912aa12b14049d38e1c8587155c2c9859d128e0b0c7f2c60d1271167628c859d1f2224d22cec93f0bf6155c49e872912721674306894890ab4e142694473818a186430a885508e53ad69ff9473123d27e651f82b1126900267f28ff8800b08044fc400383ea002434780950006001497b420d841a0b9a18fc2d3025a0c7a69cc12d0f561bcca0d831a8d13044434445438a8639d25bbcfab025a499a40fc2b12575206e1cc946c902f03b400e81d0900316a42c78edb04660e5c01147c99a72371238bc595212a3c22291c1271c65073e40f8829039e182440541cf902e073c40d87170f92148c41147c98f922004272874b1c562ddc27b882c96ef16b432788230cda3c2441947c989ca139c40888230a9a510472388048e2f206c3e488011046148c38b8eb48f931f2489a882d0b5a193c411866d0a4620cc893874a8f93009c01485010a4a20b20e7c817039e20b43e4860510651f263e484e51fa22ddc27a880096ef3e843138fb509d620423e4c7c9244a208c1998f090f521c5475a8b7710013ad6012802922411f262df84fd0a022044400841587d23f620e7c817039e204420a8fa91001105627985a1004a00a4411846b081e1c543cd87c8839f205c8b681cf1002105475a8faa839f13a42d481cf1f42390c1ce854b104616dc2ca86431d661e6c402875b0ec20fbc2e785390bbe163c1d0845f08ae10cc03480c904a2021a8b6c81709d2122441985bf1fb23c442b987930f93073c32144158b4210520e7c33306860cf41a287e30fea1f240e78e45044e16ac96092c8a28301ac09f4db3841e0c225bbc0290b520e745bb8db28a47164c2914ee59e6e3b94727513f87462f927d2c3691f4944d601380290a491056012802907d213b420a4417867a105a291c02700521534291512188d6103a88fc5f506392dde0128029073a390c5bb825f05ca4a8400c801d276e39fa759c4f10c863acc95451178b56089c1a492c9039e391496050d98c020b44a13469d82ea042417680f50d3a3a3a869c1ed03de017c01083b48e330e8c2e083eb09121c6421f4ab386022acc57750a18b8e498a422c40b1089419e27c84ef14e13d9e27c8f669f4b077c7d25035a81a18ba818c26d0452089c09f4d1f96e608e468f483fa4de20fc3c24fa59d8e3b9432f4fa3854e47627a3c3dd1e8d3d067a0817902e2307207ac10901e911d61e584749cf30b4473c41e183ee07827c7c5fb223d3ba631a92fc9a83118c6a04eb789ce4282559c4eb15653576300942899ef171c75b4cf187de357238ec5c10e3930fe27793be982717e49f24af386b64d82564c0cf21a5244e1df948c8e03082c380407b87f601ea253c3d5094d07ce0f9920c90c702dc91f4065816a0192015c02f0055216e08e811f0c5d215e31b92ce909b18c481a48498bfa4b62234c5bb08d1210e2fd9120907f17f481d483d8bfa419a41cc5fb122520c601491e88fd7165c97347e584aa491a3e3cd0f1bba05c45fc47bb868a0d0c46847b9867a403a3dbc6751a1d005601a803b08aa005220bc129082d0e7e6298bf502da342a0d8cc5302e62fd200ac015109a1f1c42b87bb0f6e218c3dc883d07e606c478c885a8363005442b87c7109a1edc431804f009a06aca0281a109ee06c41cf47b988c213cc3f547b7802a1edc418883c8f6f005442687c710ae118427a87ea802b20643dc8015107e2b2427a87b6802b1ee486b80151f2d06c601a81b0802b20643dc80150a122b221cfc39f0a1200ec01a8037172e10f4609439f807600d401b942f187d06c60d88bbc802b2064027804d006e06ac0d08c1500a61f9400a883f073e20e440c87b902da05e432f87ab0cfa4dfc289483f9f521eea41cc03517d51b360fa86cd29251fae01a803715e51ee63f28819002a014c3dc88430fd6212c418839f10721ee4027804d035646a40d084f5167e33ec2038cf090631eec0268011001e0fcc2d684df261244a49e38f8f027e3ba404347eb8fd61e9433d84f71fe51f9640c87bb106220fc67b87b90fca18043f587a50cf63e9442488388fd741a43f54cf79062206427b8ac895e731145f481b1809e013401d81b1286121261f98f18907f2064418804f009a00ec01a8af3107e20e43db81ab09ee06848188cf7087a2ef241fc819106200dc27985a11f461ee4424883f18a203cc3f548498fd618241b590570bf22122818c04f009a00d401b8c4517d205b40d58cfa9f4720c440c84f315912bce3dd804d001e16a49848e45010d20c68c788310f7600440078af3027e4e1a7bdc4f91f452bce1a5922490ab043c086861890a73f443138fc68fdf126c90a47bb90aa2bcc3dd885310820fac86b8f9721b2197c3d387a50e9e3bcc3f78c41807600dc0b68bcb988210f462347ef90a61eec01d8039006a00dc5e58ba102ce135c2f68489109e12b47bd84af14f640c43f750d9806a00dc0b8816f1741435e027804d03612bce40a8af310113e5e01d803519fa2efc21e8cf89bf7141467e485590ae21544268af389d62b2601d80351bf52ac67d58f970f151c2e07291351f891a465b28b930c262e1a1d2c3a515e613bc56443a589f22ac2003c6910e16025c00383a4a1a7112c055476b81ca062c3b550cd80b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a657cb17018e02fc59d4ca3854e3cf42654b15962a383a5e0c867056221925d7cca302ce3152551c52915462ebc5cac5dd24112c562848e1c918b11541ea8fc0915322a44348cfe918701c422c48c1962a330a45fc935148626f44fd8d15130122d649c89351d6e2512457c46708d628ca0bccbc102f2306a434c8691182154445f417982f233a2455c8ab117122b617682f3195d22ae46188c1116a22fc274913c84ef2e5413b48698aae23123b2ca7b1156223c43488af0eca22e2454ca190e9a22a44568a7b11561d94457519f8aae467a5d7d2f7175d482664b8167188d43760648069218602b41bb92689953042490490dd19512e660178b98a6f315b42b38211261546d6454889a9f83173c5fec459174b11541fb83b68ee7030c3b945278c1617447e042778a4e09dc5d2817917f9302e1758c0aa2a3334c3b9504982ce05bc6494b15962a309a669c0c726f130960388ac8915b22b423588b8981b32ec2ee8cd2973300c40168b98973f00e41038060973700b45cf486d90da2c545cd4bd38a1635ea5e7cf4117c633ac0b68c3892d3080c8da496592ca0a264b48a7a83f307e41444b9d806a45425cac277173a05c40b78b94976b19d45acc6050cf10bfe17782fe962f2c5c05e80c516b12c5e59a80c1197d17a62f48bb5016a2cd2589cb1716262f3a454c46b08ce22a2589c0c101762c4a5e7cb3b016a2ee258bc0bd018a02dc58b4ba798de2f0c0b98c1c962b05b45e94af797da05b46254aa5806a03240304aa38a522e9a4b9cdd90a1237423b9d0490ee62f3a4b4c55115ed259655285571545257e446835f114d21b6606816d184917a605e80b71629104620888948bcf17a42b885e68e3b257c4b2896910da1c744b944ed947213b4533537f93f223928a9c2b1128941662318a4a929f07fc82c82b88e9b454c3a6894ea6f302e45dc48ffa6f223fc4725379856227e42318936a6e708e44775361817202fc58952e781864b9a994c8ef056224fa97ecc5902da2fea97bc16d18a94bd60b68b1ea5cf02e45e152d991da0ac449e529b819e4a6a8dac3cf23694b5e0c58f0a8d3b037c34e52d586b20bac14f891ea59f3ad44a452ad83164132848cb3d029e319a65bcb4118d6053c66f4bb3806200b45d941f983f2080c6574289996e07dc66941b983720a2282dc20703cd40f681e80229807169c9568fc6954b2a4c235846715492eae82d8658973b300c631816d17552e5e1b3892684ef09dc0bb816b02ea2e5a13bc52702d2059c5ce400384ee000a294cde70a52059c5d04de798d614a45df4d1f90e606844c44d17830e42425bdcd171a3e2e342028b7a9a3f101c2048dec9a2f379c5c1840b1c192ede0fe81ff1a2d2d365db8b4d1a3d1cc6259873125511a660ef83a30d314b060ef8c12a577159c1eb8ea5254d4ad67768432a5370f64243529799be2d040ad8d06a4ff342c0ad8b449f7f12247df92a8a4db165c3b08715081a4b5c2ef5267941a1b244e74edb9dda3b6a88ec5ab0b1d200e10e8802a08f399471582d306be447279cd0470cb51b76071908c8d33024c2e48f39252e1b742bf8698a4c700d439c41bb83760742395c3cb0e55493e125825b23a148fe038807705492ffe1ef848488ff036c23f452982d214a25d3cba718ba05b45ff4f4b825a0c747a58780912304b444852259f824d6c02f8486a443017407651ef803a03b26d8c46b1b6123fe23588fea2a303340304ec99af2051a459cec91166223a764c129025628825bbc21d16ed25362cb846b129a24ca72fd15103323b240c94d398e7e143a42bc7370e761c5435f8f4508264b2c2ec885696df00e410580609697447c3d28f3a8f9f04b419a929b1a71146638a8ef30cfa146211ece5f1dad08de5b787cf046e08f45ae47cf8f9e2d2a885d10b1c211d364b6846312ad1a06340874c91ff118c47f40f781ee0d948f7456b8c0e15aa90fc23d0a3a23ba50cca191426119c5084c7b98f632642ee8ca6a41b029c8b35135867244d2905c5b9082947be4f9835d145947b62c3858328dd2d1e0148027004a2d1a8f4c12d2691472e0968008a31f47b48f78146a2db301c0b68baca26b08742d28580a2570a547c3858ea23f38f4779812d085e13442bf911e8c770d2c91045ed8ae617b431d84cea24f0cd441d512189b2050284ac4f11c6914661f4859708d6146426946a783421a9a808c35f205125c627a89709fcb0d2c99647418a221d043214f8da43e504a7a4c0550611167e2a6859e892f3b2c3a790430a72125c30a4eef82620caa75dc5c326513976071814092e30fa423588558256068472e84d290870bec30c47778c6a4ad23a9c4fd23a51d0e02e90108e53165c23593a48e2716847c68faa81430284160937888e712cc75d855108e51c162df85b912e11aa61118eee8b3b084c1078266834f0354128806d241503d617681a70d5203d228cc51102921e1a217c4eb24d90b0e2ab85190c220b0c4a38679085e252478487a90f4e1e947b5874f0cf64ff49c4442f8c224faa161c2c3085e24da161c93d0c224c8c49d859d0cee0b0c2598fe4885f24f47a487770cfa1dbc3898ef30ee21d3c38285932712139428084fd126a24ec1f48854858724f41618753126d0b0e308893d058619e42ab85930bf61d0c49c87291d76210c49a878d071614042d683ef0ec2) (ReplayFast.packedGroup 6 0x316408480c7106132f62ee8dde9953160c9ca47738ee64542624c5890b0603640688c4897db35dc6a58d9918962fb405c81090005323617982ef1b1931b661c8c2305d630c2624d0f32041306e82c8a38974706c45d14c0d97da32640b98c4a9813047c90141b1836232825e8cb3b02b633625e4c40118f605345aa407580ea49fc6714ba79a16371c0a58ca0974721a47104b9582ae2caa5afcb5f172617745c14b8ba2122db62768b559c1a35fc2ee8e209653096495f4169974e05a45d8816d181105a60b48167174522c696c944909ce4dfa454cbd1179234bc6b344019d06331a039cb29080201cc2468e471152173c0718f7124f23bac0a08f0500e2182c9ef84568803047c47f848d091e22a494884010c3a19e46518fc70c1622c47078b95255522c6039811f0c3a123433c88a911fe182c2478fc7080222c40d68c6c967f49e47b888c382823c144614b3987de3c62454c8a9165318748f84b15962a2ca40ac920e96532cd40ad8cc0962b357c65e815716a92ab67a188ce915301cc4548aad0232047c24680e31d26391c58a8d79176a42cc0a34b158b9e06341ba845907f6051a583d1531b824dfc2fc8fc31c5d2ab630290f891734b646e084e9289122c68ef85cf08b23ddc1fd808c9153337408f91f70cca064a21ac3ef0b5a10d237cd28b1dd510460848bae877b161c7254073880201cc8ef811f23ee0ef494c921b00d6038c7d48141187a051a1dec11f23ee1234200807323be18748c284af0c1610441de8fa10cca06640d688b104ee3cf445444118c16047c8fb840100e6477c30e9185011e424c95f90cd08210ef65839210861f03fc0cc40738c3a01cc816861d00e6037624783bc80e701cc18740ab815601d603a8b2916d902ae59c8b3f02a6056c59140758296056464640738156182c17280dd252203a408f848d0c3a10041538dc5099619e46518053069650f403a85d10cca01cc29340dd8c3a0374247848d077b47c421843a582b2055c5b4436f874a13c427c85511559037606e830e85130a2427b8b00861f047c30e88ff0c16123424790f90cf232a407ace0f1685037633284010c3a328c055811f11fe123c172852f05c20a9c7bc84cb077a3714800860b091a3e8c0b2865723ee4c841398b17168e383c06e8b1519d222e46068c1b06de331206ec9c5149628e4231919e8157187408f8dc5061e458c08f80ed0c1623fc247848d0c3a47c42188b8b002e0a9c05581ad0802371440b852f1d261d9458980dd0cca09dc79e91b50df22c546248dcf01ea365a5c5d163023e3a4c30e82a719ba064c1bb8b8a80e701cc0554179973a05e2436c86d198543ce24590f29e6b3bb479a8bd4a07b4564777903ca51333ec6dc815516fd483e0aa8b5aa20f0c8c1aa4d2f84fa34ba86ed15f03252ebe1778002972b2ebc5ca8c27984e059c63c4eb184b63ac2816c5010cf14016446833d11493a9e44681a11405371602f9106880312342004d09821a20c245dc8bb10d12ca60ab814d16512a8e2d592a6880310042e78aa30c3a047c8f884cb07aa50b422a83ef23f52a8e08f861d23e2182c24788ff22ca47dc66e8aa31d2619940c98c6d1c1e2ebc9554c6d9c1e31b267fcb3f16da052c646c155165d2db65b6814919192cfe59c8b3f029e31a2180c30111312f465e88bc899c30fbc9444cdd8c3a43e2559c33506862832208c191082113b655984f709d922260868ea6910f22242a68886880318742004c659676053c6324b8b81da458c00b80ad03210936126825d0b1d100620090048823104467f4b39967231840a88cdc96e3003c09f4b43968633845b88159171533860aa81571b892d0e5a18ce102b63422802d0e10cf11cbe39780889f1f16148164cbf8b064ce261ec375032d2afe2ab8551157d2a8e8e9867884c30f541dc424f849e098245dc1a1051122e658b8c3d197d100633c91d3054e3de4200825904be123c08f80ed22c640142658e93003a017c30586630cca07ac0c990dd054e514c7bc84af221222c45518e0f115122c66f388691a191006332840080eb0a9c05794531ef2442476887651546383c03a48a9962a228c4588a4b11763e3c45c47659bce21a46364401a41e137433c82a728a63de48e993c10c164424247811f01da458c8b28431002e064c33184010156417413b8f3d0eca2c5445452ab962a226a934d08521c6132a907c67923a63472636cb431a120544636441195461042904d1fd032d46e68dc88f485870b0c49f46ab86ca1aaa8dcc8d70ce6237a8a9d15311e9467e8cf8dce972f0d745cb51818ba20a8a039c01900e646028cfcd9705da3122131c263241d44de2c292f89fa7260c23389889edb16542c98a869e57281c67ac54d140933be49b82b111cd33b615888d711e23d7446f4bd58712008a47fc62724051d3614f89650e9a23fc5ea4b078c4e32ba08cc11923f92c0e2ca913719952c065818b071601332e3008f6c995f0f847954ca99f8e0f849bc4c2f9d6e239258bcb17195d1be6083810d185d0dbe01781ff05da32a437c836e987b30f46768cf519de33ec59d8ccb182a0e0c20581ff02123f4a61ec033005e30f279ec19104ee21a2707d19f23722a1268ad0eb2555328e2b48ca2973b4bdc5fb4075962a1d9200dc0cd173a0afc05480af003601d41db93e099ff379c2084b178186)) (q (ReplayFast.packedGroup 6 0x65a5e8c4c31787183433b4bb78b6244dc21b4ba38a122b645c5c4f91541000e6638bc30172000a5bcc3ef257a114a5b8cd0f02ae2e425a5cd0f1b52360c6f78dff01863422583cd97010d2c0670890ed1b052b0e6d48bf91b0637746aa827925a92b0626e8feb09b604e468e835505ca44da55fcc4919e110162028e0b1712101c6f54a9f960213e43b2cabf0ec9284676b8edf0bc1102e6e68ddb1ad11026889886a880b10245bc840517011026204840b1bc525966868cc30bba33f24acc959018a030c6b949599986031c67e486b90d625640a68157166125666358151168123168af8190917f49340c842c185820afc03040b7818a02dc5f548af915e22fc6358159193d22fe0a581531a0d22be66f8c8f029a370a454c10d020e30aa435cb89193e052468347a3a1aa0b9a1d2d289074a2f423c1c8e511d223b47d588ea8dd322bc60d4481a3860194595445b89d62d2a1b7c9590bc903d62c9859911dd01d603a8d0e8117033c7e24075994a059c62b4073a8a2342c5c681491941006e07a848d00e6173c302811f0036193c2c2902c8037022c07a80730c0a01d48f8801a80eb022c1b780f5091a391c24780730b9e181430584af0902152c1f08dc5219a159c22d8c0d154601d4302833306aa3c9ca288b071afd116e5ef8e5c811701cc30290f524d201cc07a91f306ea43d41b7848d1c8e123c2e7860522be182c24083e11b8a4334657856708b64de4551808b0dd20d540c682e719fe419c45f44818c0a47c4240476595862b02374c7a3032216ae0718146890303d42468e4700e6173c302811f099650b42c283ef0c9e2db21b7c0f500e647cc302811f0c1642b469786e9118903d63b2807322be03d406985ab06de12047d486dd0c1618147578fa12186123445444818eca01cc8af80f501a616ac1b790c3091e182c3028eaf20421e0a1b7c86b09020dba3b2c11f23ee16ac246848f00e6182c30280f51d5e47c406e87651f8d1e0e4b28ca28ecb43d493445aba29603d21b7d0f5263903d62d580f50eca3ea436e876501ea1814039860b1b8a12341b785ab21864a443c148a99b9e05a4434478382d2377a3b2c073091a181407a82a7023e182c04490c7011e442400b84dd01da49ac5b683dd22f116ae07a860500e643d48d2915f06de0a9c0c88c3d090301ac071822f218d0dbe87380f486032edc662417996e250f207ac48d0c0a03742d5848d0c0a01cc3058a11221203d47e886530c9e3fac2c1866b201a383c6e740f580e605e42c1848d0b0a136c3358587142216ac948848f0c0a047c30584af16da0f7484983010eca403407a430196da120402b845f2522182c551852f102e0b9473a8b43162a46044548dc1252e3d0c1b78155171905e650885ab252212342478605023e01cc30584af21c614ac82c83dd2126120402b804d0eca038c749943d1e4e07b430592910eca038ca1e8f27153e05e480690310f0505e6800817906012a7e26d928d0b124a147e187828ecb1d94a278ba2942316ac30290188f072d0c58a91530aae4ca22d5c60523e201cc50885830cd616ac0c0848d0c0a182c88490588b5701cc50885830cd60dd4246848f0c0a182c2d58dc50b5a3e8421885b1215a0d5407a45ab891a28442c284db00e6457c302860b0b5606448498783171516ae039848d0c0a182c856878320ea116c2d547838c163f442b390748b5701cc87a8a110b0619ac68b8605215a0dd41ac848d0b22123c305826120ea32bc2b385ab06aa0b9c3c14a11891a123c305860521c614ac8648a1106ea060484580f4942301cc302915f21ea2844864848d2292162426d848f195201cc305860521c6193c13090ad02fe2d54a1c8a9ea19343cc246848f00e6182c30290e322be43d40cc90c920e94526039866b06ea422c247860b0c0a438c295848d21e6060407a50f3891a0dd4845807300ea01cc3058605091e438c24690ad20e9438e1f092a70acd422e03986050c16098484550c9819e424c05683f5086d424e1ee90c8a1171234327848f06a60d5407482e5200e09ac89b85670452089426d8437028e2f54029804d090241d65aa8b5f02a231ea82cc40116be055c5aa502da85a132a757c3e11d5d3e9e27185028117422c3d1808a9a973e9c1429226981b444c3d1808897db0984a1c4b9d885211f2454c8951132227c38c88968037182c00d91f290df3034437486ba1ea0dd44358c3c90df352c5f6486ba3e6469238ecb9d1a190c0618088a90e3a21bc89e886a8037231414682c521c6421400d502187ba48ca800c7c710d13f1e9348ca31f4e0a344b2d16512c93f0e335832306f134be856818711892846153932090c321841a94997a0ea19aa4a5c07f11cd17a669785e88f072deca1c8aa7129628443c18996984f309c6614f7786720cf447b4d4b9896352c1778d989e8750246714f3d85c6452257bc1bb0b1d25966d58f3d10d2259457b4f3da5fa46d47094dab9a2225946804bb7976e36aa741cb451a161024680470f88ce11b43874003998e2f0c7178c1d000632e234cc3670d312bde57b8d009c97015c1844e2f99aa30741778cb89b9f373c7104ddf9f422e8c4348dcf994e05346884dc587c215b41089210837b06f40f34d978b62094c2c74d6787de49226afc48f086134be061936099d316c41364cc59b5636147098e011be2) (ReplayFast.packedGroup 6 0xc1e1838ca28f771eec47b833f132539fe7bb88df068a2832700ce011a0d384e02e90c49c03382c2858e1482f3038c0bc4ce599ca34142828d009bf738046fd8d029c03141c2848e049bfb376c33a8e1e9bcf29f41a288ec9bbf3bd48a14ddb9b0a371627b8dc49ba3343c2838e189b9f337c2838dbe9b8b13ac5384d4994f627143398a02975f2fac6b98d951a922ebc6234dab891a21aa6cbca09025a29b26c2ca6709e229f26bbca9313960bec4c7408381063cd24f9ca2d0ce627ca6bac2d91402270c3768a6e9abf329470f814d1a1d2bc627b84eb15e12abe27584f5155d31667b7948e8a6b310c62c8535184534be06180bd16b9345e5048d098ce6272a67fc9bf05f6260a669c2d313dd331e01a803b08a933161af89ca92db25b43a889ee8c8313dc81c45ed8c8617b43204cbd832e0c8c0c8477b8c661dec79d4ca3860a0182650c35f137d31c677a8ef90c813126788873e92a7169c4a94b7180324d7a2c0c5751fad07c610f858080c71834031914b091a2dc426181f10cee3e442f38b2917f7123c5bd8a3890fb46fc53f487190fa46f44384bdb891a179a5b8c0632296130c33c8bdb278e21a65b8886897b7018c8a584c30cf222aa5e7c48d09b922ae6878ca5029a21a62468e1e903b0fd405647918b2a20722f3ce1f098338442848d0e83e3018c1ee910503e21302142c285051e163a260cbdb00c60f7437e88690c1a19d4254910507de0ccc2f3844b089a183c3048eaf245e108c26045e78f220f7437e860d0cea44141f7845f055612bc5e78bfb09863ea47578fa1200222ac68885e71dc23c82615c28b05952fee1d885cb08b92f6e03183dd0dfa21a4254910507de2f6c22680a718912f6e91e819690d321a4332867490d348f403183dd0dfa183c254843b220a12546158bdb09863abc7d082891f5221a48068c591a222fec6534c2ba47a018c1ee86fd095244141f78c2b051a1134624ceb1058930ae03183ef03224f1c2468cc4981b341c628816d17e52f6e146844d23c248b25e6c59524521efa463c5b90b6e231a13ccf7d04ea09e45e64bd18dd235da5e4ceb528b64b3a5bcc0cf23b114a6294916d1bcd22ee1f78f8280c712340314289a7b2343a031c063209a0a22349c0e52119130621d8403092a3e843078e0f0d250a262618bd100c606b414488bb0982123c5bc8d1d01c605e419192c72532328c26d8585181a41625bcc06317a2130c0d682891176130424a8bc900e647ec5bc84ed09be16146064b7982d2342c6298e0d19422fd48da843b215d130614484c317a21304247860f26f22c0245dc28900c62f447c8848f08621294889925f28722de4454cad31c3d0a2603181ad09862f44615828908fa476472380570166033c27690b11a1622a46298da51afe2fd4790816d175e183c44f8c1311450a2692f84c3091e018c5e881ad051249e477581431a3a40347b886dd01c6008c1a4891b0c1e32a4038923f274e1f1c8008bc11b090a26261848f00c62f4461581ad00e610ac5ed852b0c1e373c45d82891a152fee8578bfa98573e4423e91d9094a193c06791fe981b123c5edc60f21c52e8e2fc8ee288eb142c23a4b4b97b6337a3d1d01f0f4514a60938528960f18d4983482180f2208240fc599103d2b060618cd28e1706243854aa387ee4da2366c0310d99000601380008a5b165c29640c781823d7a002c0c700092a7e0fe9474916316dca1f4885966608e4638484586ca4dea3b2ccbd1ba11d3635589d0898b15344e3441d8aca004c95040c980da2c1a031c06305c2130c185409786460dea031c09721ce123c04b84c309822f44031841d0c1e129425484c500d2032439c91df23f639fc1328aa30806387c87182890601107626080d522ea107488084c500d2113458347399f2247ea349ce0123ae37c204bc06309ba1a4c6158b6d00c6025c615848f09861304307937920e91a4e6af809780c60f7404b923523b2033c2624097891e07c426186790806047c91e86931892112c04b92628d27018c91e84c5895206420f8c4c317863e4204ccf1b06f5018e031818d0132477c8fd811f01c63a4c963888481332f44560806302fe2f440388035023e038c2478e93028e13041a584a5194631242268447222a1ce4201809783e22d2a031cbd10986018c72384db24be3fac2c2847d012e431c94c920100ae097c2478531094a183c83694391b562d5454f8ba31c25025e0318e4724be11f45e884c309b61614262848f1d262dec17284a50c1e12a429887650ace0c02031c06300d6038c0a3832321ce3032031cbd100c6193c2c18585094a11740318bd11f223f4432785af098611f404b818122ce183c2b38b5516be123c7bc88b100ae21140f687650e9a35d204bcbd100c63f447c884c308fa183c2b3905880c713145e881650d2610ec74982e500c6060404b84ed17ea36946bf8b8d1bb2349c0ff82790472026204bcabf1ef1018e25485e9091e131474982e5168e038c93a843b02ca065c191814700c60fec66284ed18a6342c5fa8da51afe37b4083809703fe12943478685077e37f2662c48f1952129422e469397a2123c349923d194710c45b6c4ed1c3d1a4e25484c51d260b9424784c317a2065c8839007176e11f4307856716d9026605c809905731a4c15c4c49819e514a615c60d1837182433b4c0d8952))) (q (q (ReplayFast.packedGroup 6 0x12343378d851c3d2b0e270866f054e019c0918868957f4b6453c4aab8b7222f24ccca03067223b247fc8af14f224f496c88ed131229d432c821b265e3e02462c8af117922fe1a69096917b299c52d8a39082b13bc20a47b78f4a3afc33d87b6915f16e484048ab99963c944d1488f911e23fc55c488f99961efc27c8998903329f419e8a02886b140421a47b79ede2ba22b2c39d0ac91ce6199833921c223b2358cb73111e371a270d08b0d62138439c848d1156131c88288190f6e0b1240cc5af0c3a193a3dbc0a71e36181c5d24739898e1ac439c84e100ce1edc6d580d3103222bc59488ab8c3a3e4240cc501011247ec00b88be8f6f1bf409387b7091a123c218840515522aac55e901f15411ede9e380d32252431a358c0670d62019c27086750f6e21a49e38dc9091a056470f47398c3a13842638fa9220a2afc2468bfa8e3313fc72844e18c3a1c642708067091a21ac39c88c48e33138403386b18cea22aa270c61d09c21ac424686528d6318742708ac31f223fac26384c91fea1234071864f028e436c31085830b0a01c49ef8bdf222a2bfa270c61d09c2379c6e484e10c3a1c641aa44e18c3a131c26484e10272089c45e8d1d16da16c4358826d039a021440c8060917b13841a48d1c8e330c8c0988625249a1c62270c61d00ce22f424684e101c6051c03b806b04da3f0c2d8906489c304cc7d4928b09b616142c68f8f2352138468e48bd8c3a0d4c24680e305ca2fb40a388bd16d92fb67d48e4709b6188423e913723f62bfa561c34b1a392afe06981228e0348240ca462d846206fa1d9cd8b158630da033c06721f1048e7d490c7011201bc271406780ce18b4315914b247a0eca033c0670e023de491e8181179e2fb404f8abf1ef20a9c02c812319ba47ac00f8b6d211203b25f6c067030e452c91e8f79054e33743108aff9602181c5f68ad68e03452c87c908b0e0123fe8c989aa8e033de405990e7247a019c0c28181030e048c0b2837b0e0223fc139802b1c22329462b8b9117f236a46c191c30212009420881ff0d1e35543428e9d078237fa380c06706f63de402c923d0302061c57f8bcf0c0e1c045d28f1a8e0312bc3808a7895ff48f41ac8fa90c3a3e445808afd145227bc57682d32049019e91e806695870bbc6a1441181721042033cf7900ce027c153805700b2048c66e8ac31cbe181c2534067a11633740338ac3a0ee1c6662b8da91bba0bb44e2470194b6292c53386e90e3229da04dcead01350ece5808a7880cf33747bc80cb00ae01648a581231cbe0ecca058d8317f236a46ee8ca503fe019c561870116010ece7bc82a70196452c31083b315fd2db62818b6c925713f44954d5ba872210257fcb0115fe2b5c51489ef06be3dca15dc2bb1ab5422e00d8a7897c735b461c8be31b1a10446a2506d8dd229e2833cf0517a9245e27e8916945b13c4516506589da371a3b2c7651ad9416627c8ab8a0ab2bb42778ab8980f16142c483f3258505d60ba8c0719cd4126374909c96df0f5c8dd8b6e8a9f383c541854f1525149654a852515053e7652f8f9d152940c65218a711f56298a725d4610e86392c243502180ba01542424f9d947e263c7ce8a6c9b5b298c4ff83371309346e2ce826705c60c4a5b3d10b1a1d0aee6d68d1b26e62d9a033c06702ee0aea5f0c033005a2f920bacc0702e905ce5f08c9302e630da80cd0191af92eb664d8507193d07d60fa917e82e3195433a416b82e205ac8324171992605c45d64c07a0424124603502d8b2a41523f0c0db0fc140860b58167186d3a166ee816f18ad2c665a092f5163105b65f08c3702da339a20ec39d0b5210722d5c06b0b55359e3378dc89243155c49048e19ace0d1419e88e09acf242c19c8a2a945b17fc9a847ad825a1eb2447c15719c503de07b8a2d111e0dac4dc46d785ba1b5c31f4c29821630a25f4c0d517d2495a614c111181d2fbe086810718510b1e10a8e851ace0b1a5decbbd17dd2fa67f790de82eb31ac0ba8c18977b2fa42858bbca03f12241f59144a03335ec2838cc2a0032d042838b849faf368470e86131c29245e48b84de9f8f3cbc9994fc3a4fe05540ac8b8c9f0716b49844f7d87e60fe423e4f7781aa431a1a0c8e3068225fa4b4c11112d1305e0848c169ebf0f641e983889e5b0794151495b8cb23cec2e285c712b506f610481bc9d6317e482b4dcf8b0e0a8a651cca31b9e3ac48948ef994b6299c53f8a3914f238061f484ef27a9120e2dc848309ad37ee6fd8e009deb12240044dfd9bfa263c77d87ab1e113abe09c8f2c9b9f3abc6518eb121c244a46e786d11dc2341c0aa8b889dc313d42758a369d6324ac6514eaf994624ac7578a0113fe283c89489fb1dc22822757d12921c23ac45328a73148a23e47578a969d6343848948eb11b9d3b8e2dc93489d6b49c44e04eb19d623ad419c88eb11e63b86273920a9dbf428c19c88d09d6b0ce44744eb1867223926e7cdcf1b853abe2448db09bfb261c7d589809ba3433c3f04ca39bfa3744651867514fe29f453c8f090f4a19ec6ae89891d5e371c7b784f914ea3ed451c4eaf94fa379c88b8a751fe605646874ca39ba237f433a8a0314fa0cf46518dc69ba319d45c54ce599ca511a5c5cdd11c3d23ee53e83431311200e47d85a3100617145c548fb89f223ea55ac4f91569328e27c8fa91471) (ReplayFast.packedGroup 6 0x27cc9a1851709120fa43bb44d794f6299c4c489c5059e135a40cca2714f60894270806726322064447931314ce18d453c8a5b14ee262424485170aa220fc4e2488f9032289c53d822509c2019c98c888f2782299c31a8a791496296c53b893d11da27cc1f58517271e086c2cc8e62911f29ec98c850114ce29e45258a5b14ee513437490ca89af18d453c8a5b138a29dc49e89890aa212242fe876885373e444e9406794b6280c26b8819044a138499186370c0a29ec0338a6714f2271453b8489025a145c2db855126aa24f41bb883f1312223c476913514721404809829a911f16bc9b8869504460d3c1fd9273107b39d48e044d794b6280c1128819107a299c3028a7b14f204b42448a7714960fac26b483d9032289c53d8a79149629dc2dd938f0aa23ea476586e914721dc472444d789ae3d8c9c74745825a13c4268857309a5138611284e106ea4c645138a7b0e8a2b8c57e8aed0bf213c43058af9107a26ac963890920a61e4c78992a9092e2b5a41ec51709e218c424489ef107a4d9a3dbc48912ae3b623a2ca2714f60894270931906ea20643a28afb0f6e4b1c4858599092e223a391d34b0e46207a447c5b70a2e2bbc31a8ae515b20fac9c787571de60c3497788fe8f6f29ec2a88517044a4c64577863515ca12244d6883f13e11d1640c8a2714f60894270931906ea1d1424bc67923e50ba697582e9092d1d162ca85f90e8a1edc4cd47459aba1e6c3cc875b0e9e1d144b0855124dd20663058224900716a444747b7a58e379c51247a19db6140a270ca7d0f6e0894513892306ee206453d84e10b2a17e44f5863f0f361e643ad874f0f42287451089b90912182c503853b276a4baa3d0c86914f6182c40144d18c7e1e4c789812d09e2134c268857f0bea1e82401c5950bf218fc3c98e650f361d6c3cc896110061d149ae938a9247289c3db8225103229ec2fc8923145224bc2ca863f0f361d6c30589b92696281a491ca7b09c229ec2fc85950c7e1e6c3c987611e2639944cf89670bea0b4c09684f112464b8430589ed13ca304a3a2c5950bf2200c570874515a91ede3db8a7c92d71c8c2ef47b7940608947d4902d0c0a29ec30594170f6d25864f189a313b91ede19e85f90c7e1e4c732896d067a17e431f87931cca1e6c3b0875b0f3225843db8e471c661394093896b05a6248c4f68f9b0a76279613a8c8092d74cd418c892326ba25aa4b0c9610ea2278c4d1d38f13d925864b0938f12d5267e4b384f1025a267c3d089610afe307a4b3c9670ea227924cfc21f0ea21e8409689e49337267c4d187451335289e3028224944b296c5338eb3149527ce2de85b712d527ae3188637145525f67e581e5211d255e77d9336844b089453f49318a2e21322a3c6010a8d245e1a5912891ff2b945778fcd15b123161a69128917b04e448b48af89fa124a447c39d2541089653c8225111e22f447f834b257222bc49888c50b5a3e54801867709ca296c95c895706560d6476b87a90d8a181c49e88ed138a1dd453b4957824e4d2453348c5844a22f4447834b257223fc4624931844a223c45e88ff06964ae445792c923a6049c2728a672692296a47fc34b252522f652d8a79117a0894447893112ae2aac8948333253a2afc476893d138a23fc2cc83691f42152c50848bd911e24c42dc88bd024e089444789310b7225f44f585ad0cb21e947798a670912135c1f183eb1ffe292a4f5c931155525f619981271262255c5558abf14ce23b449e88ff26fa166410d8e430d7a4bea4abc225111e0d342dc8931117b44a445e4931844a223c482c139270d223e53c888f1bce089444789050b72299c7928a7c920b04e49958f2f1c6619d41628abf08fa2f42470c4f10c0238d2447c225111e2384963911706b20dc44578ed50f4a19ec53a8a7d1b0a3fca470c88f11f629f45338a7911573afc784488f844a04e45748f2f1c664b2499f8a7d131240b490e42259406223c11289ea911f089453d86ed138921f60968f4b0af24d2240dc2d10bfa15f631b857c90072b7c575938f15a11eb60968fcc8e7312249624225844a1eb41998739225213f477c47fb90c2194a3d6ca7f10fa1fec52d89c50f5a299a3fdc22510fa4c8c99f8ed50f521e9438d8e3d0c0e29e452d89c5149629dc81483a3024e35047978a388f6f255c3a889dc8dd717fc53a422594fe28941ac86eb14521fec51585b90b2a3b543d487a50ec219ec6ae897d0f6e1efc7f9833311c2289c4989007044a08a440d47b789f213c45098fa914411bae53e8a79067a28941ac85b90b2a3b5c37587a50bde180471e867b06321efc093812d09ca17e453d86070f6e4ba44828c591156268a3dbc359067a165476b87a51c7a16e437585ef063219ec3df84f9025a019c3db888f10063ea4722890493d727cc53d49a99f5238cc97287431d2522ae72284ec90072aa455b8aa113a63b941af854b2096200a3dbc7a50cf60cf47b78e3d0f6e27ac55a835f273640a2447c5b91156223c7da89a8944b19d443e8ddc920b27949b18904935318042ff89a890d32ed48f94067a116019a270ca2515c62bf45148aed0bf20cf42788cd30912182c57c904325e50a9e42e80ec80cf21a42708ac3054e019c33b8f91091a01cc32785af011d21a62708ac300ce0a9c33b8f91218e21a2574c8fb2592379a561c4e11586)) (q (ReplayFast.packedGroup 6 0x25da37dc06707a2178402589090d2a176c27584891e221e4c37d8777141924262d883ef044e3ffc74b87050cb21ea43d2875b0cf61bec4a38a8f139e4e744f546fb89ee1c5c4d689568bc33ea402545db9402176c49d45bf956625e419e89928a7b2e440aa91571a1d14666c184b59aaa36a45fc841118ad012e1e880670bc63b8402584b194b228d452f840f9e1205163d487a50a321eaa025c5e307a2019c6fe804b028a428c1f38a0914da23cc55b8a3e87cf3b842dc879723d224220a2cee1046a09145048a6d066a0512122cee10b723c243cb87a90f56449c8f487610cfa20444098a3712664e7c235823f8402143428884b1096a06948bf404b87a2019c4e985e31bfa012c1208a6d11e628fc19f8fab0b4a01fc1f487370e2a1afc841838b048a250c7678fcb0556457411f81c326162a0a122c33f0c66171c10d927d048a254c541424180ce3b842dc8f090f521e9435f87611de61e0c2cc833f072617849cf854b146e3f642bf82411f0207047688a3a87270aac76789ec8097089c2d7804b104e27c42e385bf12862a2c42e897c80970d342d780671dc216e478487a70f4a1b6c779804b26923f647d581270afe0f8c4de88bf065a3a64167835913de172c51e81df1e7214f417b8e250936177411e404b9e121eac33e87a90ec21d6c38a85b9069a089c2d782351dc220444098a37138611ac2cb8933273e143428882ab040212c425a81a504da45fc025807d0df6181c209840f14d60f9c0ef8ee707252b0e19a8ec0956f0b445bb49d38bc60f444e9878994b2298c51a878914bd274e2f1806707a226a66fe8f9d1e121e94779867b1aba40c22f1d3231c6604e433a83530a47148c4bc8993067a3722291c353156637221e8c06714ca148c1e885e289a323e454b859909d6265419f8357153a19d43df860113a61e4c2688f13141e4624093832c8bc723e45398489152e36c452283ef09d6265419f85e30b5a20dc4d1cfff06a244a241bc8f9132a0cfc2f182c528ae1dbe2808d7c8bc70d5c33a8dc88b03158c1cd452380ce0f4499188f9132a0cfc1ab8a9d252613dc507904505a208743c98e650a460c721e8c837141e265416883350c6e29940338a970b0229cc2758489025a0f4488f918906b21dbc39b87350e761c547a2831d266a15d42bc857f1292029c34a9393148a0aac235840d0bc60e2c2a591651355160699188370b0124c62be918891931804268458180ce517454e8a0f132a299427b82d1119229cc09691891ce23bec18e879d0b012326507899505a2019c54e84f728ba40e43c98e651c66049c99a89a9129120de0338931069a29948708a9709ca27449498a73106e0cb44a485bd2246122431a83e908d63eac39b873524da268a41bc34d106e4a4c53984890c6a27442d781270262462439b8735134644a452288c907d211ac782926d0b6a3a62498d46300ce449455b8227153a26545328a730c0212247a98a450b623a5c54b85951262274255bc4f709d62bd2241c48909052ad646b836911952aae6b08cc3029631e2554c08d2772023a4f6c9ed13dd28ae00c8802944f289c5158157029a2c92515cc7702922d6a513cc5d1982054459a49ed8b8e27b2512cb63144a055c0a68b26944b317c0a88b3694434adc0a58155164927b64f89449056227b24f8ca5f13e229b24fcc9f911f928766eb8c9302a22dd24f9c9e3130e29b44e18a6f184229aa4f8c415147d27be4a48943127224ec700893493db23e4474841511c91c8e2a8872293d72a544e78a87151e49dc4a349e586e2029c7678fcb0ad2081c166870093c7261c4e182fb14dd277632d898493a70d5c16294571ac5196e27886012072425432d49b994da26b64d68a5e92632a444988994933713c471a8ff7133526b62788e350c02263a32dc7931c56270432d8938935727444d1c9950fa22a224cfcf4f0775266e300899092db251c1b489ce92cf17e49b64961a09e45aa470c343130911162e083a30e361d6c222933d1d8d135e2dd84ef08c61fac2cb84d70bbd1ede27888e114ae26543db8a6491c313844c188e1148d255e81c87bf134924be2d08a3e90af173415246c3940e282c5048a011366237c4fd892719da18d41f4821b0d851e5e5048a011c0227ea35ec21d25961af47898e650f2d1ce62cc821d025a1ce427783e900fe215a492c3e9226a0ce426a49238586250a485c33911d52426475833926c6270a47fc2b112710b0e1618944911f0ccc8708ede84871664158821b0485197e8c1865e844b0cd4112477b8a2e1dea41fcd17152513562f584d49037338c5b98149192108ae1158f2c90333fd40c847ada10a39823bbc925153a4e045318947214229c230ac5f90c291a0610e8681259514ee3ad83878b6e154429d853903b60e841c344d58be217cc2be84d48bb7449c76089868aab273c7d28a8e89473ea4521449d9c9e1b1c8434469905a29c45478a5508cb0e8c2e0851709120fac3d687370e6a1c6c3ad8725088a10fc2348f37093a128c2ed84650aaa494c7748b070d1e088404a4145998a0512270c4f118e1135e1c5854b22c9127e3d2867b093d0896244812d10361eb2033c22509c2019c98c8375144e2064305930f09ae3b3c7e58f1d0ad2081c8fe82cd2675135e98784d706960ca4859832b04321394093912914f2296c53b8a671472) (q (ReplayFast.packedGroup 6 0xf9c3d487a50e361d6c33d903914aa2a3c772878b1d8e076c52143e79e76393c52743db8a1e2acc52b8a9d152240e43cd871b0eb61e2c79b8ec7148a076e2a581db09f61f24164c261133d032603380c909ea13dc6e2911b14850326064804b26560afe15f82c914b2298c47087b685930b2452a93d714e10b2630090391c6a1e4c77b8a48857f14ec53940c98096019c1f386070a1e0b2455983db0f6e40e40648793057e38ac4ad8a5707462a42287ca6514c62974a0f90388593012c03383e70592032429d865b0a1d14eea3187b715390b26025806707ce04e4164824320721e6c3c9875b1c56256c52b89d11292216454842c9859219743d2867b2072143e52a8555128d0b2652b8a9d152240e41d182c887cf139427a84f71b8a290c9fd83db953a251c8938a0c857f1e6c3c9871b1c5639941ed8949141e0afc168941087b7393c32c85c7126d0b263cd87930e3638ac32e82bf94ae25242e491311e5e2912121c96d15390326539824314e1012e03383e701924c8c4c384eb0096019c1f380c90a1e26144c884b3131e4c8c00d89871d6e385428089808193012c1f3850f00ce173c16482bf09ca0f6c053860b1c8e3b841f785ad19e250dc89480c91cde10da1edc04b00ce143c16482bf09d613943058e470edd0b264e08a6105f617f4164893906ee182c52e8a5f0a764baa164c5fd13820bec3058a5d199e297a15fc04b0a1e0f9c18580670b9e17842fe82bf07b6182c34589e506a2428c36082c905f6361a360d3d325ca4c9c1e98f3f27951a2e02583e707b647cc30582bf00ce143c2f084b306161b04365876f0c6a122434546cba6460f9a360c2c51396247c46b801b067e0ac4365468b8bfa0b3c17d8843161e42d21edc2bf0096143c1f385e10bfa019c1ba835121464c8c1648dc3091a1b0215fc04b0a1e0f9c2f085fd0616019c2d784970db247cc305868b014e4dc4111869527260fe41fd9273057e0b2473a82fb23820f6c325854f0ace368a345c5fd09660c2c99182c9059e0bec42187850ede18d42448b0f0d151dbe4f9893a8db3012c1f384970bfa019c259850f06b20ddc3b7932305920b3c17d88430d821e1400d86d905ea1dd654581df12851dbe305804a8593270c4d9833505911b06259830b05f636722f0c9cd059e1b0447a833f0ede282c10e85e1063a049c0968e3314dd1dbe03386c111ea4c645378489152627946d882c522a61dbc52046c1939a16bc24b8a0b066a17843a8894506ee029c87a937104461a549c9860b07f20fec93982bf14de39d40f5812d23821adc2f1c64b193d17863798efb2646462c537449786ea4c3a1f3c067092e0f9c2f0898487cf139472383e68bc3012c033850f092e26444c984b30c16263489e898e8a7714ec3c645db85f619e46c44497892e2acc1a9850f0af319e46e444978096143c1ba84968a1f181402542c989d60b220a2c4eb028913462fc87fc896312cc239cdbf1c32192c70a43e789ee13ac4d342c989120b221e8cb830c962dfa164c2d1025a24c2120d0a31dbe25e2025c04b0cee0b247c8824087275124536424188e6012c03385e11dc212c423980671dc2012c2f082c907a237f412090a30f2e0b4443e83e714d909060338241072623cc51f89f114da0cfc7d585790d8111ce99182c980ce0f444e98fa908e62424164447394ca134453943d18bc60f4402593bc87a311cc3ba83d10bc6012c033850f0f2a2acc41d8a95141a29c49c086fa88e71dd41e885e30b620fbc02580670876089c7ff8e9708e6143e52c85db14bd11ce38284030cb21e9c3d5874f0cfa37143c484b30a1e1e54239850c8f2b261c4cd899288e7371412185fd105e20b42398a8e8f132a644cd8a6e8eeb3ea42f1c2350096019c1e885e30eea274c2d78ee11d7a0ccc2588ee10f2e37f412282d110fa29b23bacfed13521e222f0ca9b14ca29cc5228eb7152d07c62de81f0848740e43008793228638ac9f9893a8097090c2f0804b07de0f440338a5f14b226142ed88e9067e1dd416485ad1ffe3ad44ff42c994be23a44c2833f14b216e41648a628eeb090c4c283d10096297c2f08a5900ce176c474833f09d60b1449c82b10ede19d41ab8d628bb726141f785b10bb64dc47ff8a6313fe36b42ca88c88bb7261449c89dd14c6231456189fe8487176c03383d10bc2012c48485ad07de268c319824314da263c4a184890b8e19643d487a70eb6181c4e58a8b0fa21e544968a82848716e478487a90d7e1d843ba88d1122a166415885e508be24fc9e48242927f01f421a47759e121e9477987a70f521d8436286bf1ed6207c27584890efe15cc89485b90666140430389570eea24fc465859f12811dd63ba88d71ade271a3bac63306d21f443ba49579f4244bc59c477591de1dd4540481f91d624ec19f8d6f103e254e4968a68921319d43dd8357107629c454a86fb024e2424096832d141924261628dc11ac520ee27b871713711bee2758ee28bb7019c1e885e100961bec46293c907de4dc42ed8909131e250c41d8a08921313ac24486330b723c248f487a712f214048948777140a1f444d94777873a390c12f8ce08df7012c03383d10bc21bec199877714e2264c54a84eb15663b8c1138127065d1dde2d883ef06860cf44c3898f12f2450c78482271ffe17fc3d48e97122a262c3ad898d273a) (ReplayFast.packedGroup 6 0x1d8471e86a10cfa02540ae81a50a250ae65328a4714be298427e8a3509ea165c30e8493071648ac38882459c563c2211fc6110442297c064804b09fa24ac11286771f52006c9c3847d0efa37ea112c4fd270e04e4430422180ce08fc1108245044a261c27581db1e261cfc30289910572263a122c2210c0a091215cc46727210916112822100ce08fc1228a9314de16ec23383eb03b61cdc38d843f07461552122c221044a019c11f84b3048a0ae4275873108ce182c54542b98c1629aa122c3a3048a13ac7df424594de29b42fe8fce844b0884033823f0192012c27e84db0c163ea47be8e292092382c6fa84f51ec90886033823f044a08844ca85c5048a0f6c4c34245844a08844ca823f00ce032402583d112f213f4447898f1256119c78483510f5619f4122898108fa13d42348e36848b263c78487a50d4208d43d484670fc63cbc0ae8127125239540d181a5122a110c745898c844b019c11f80c9044a26544c884b307ce4ef44c042258192107411284fd265a19dc4304225883a08fc1228a73153608945074245883a019c11f85c50cb21e9477981db1ae9088620e80670192012c1108351214644a4824849c84430594033823f083a088415c82451c9e1ea43d2875b1de6076c536860714d64fa44a98ee4848b08d411f816500ce107411082b91dc209145368a090912331499242b9941e29cc41986071522119454b4221883a128c7d484d6812b171416890c1063a15d42bf8221260217942208201057202520aecf2f024e13f474990211f0601f40b1850702b9135e11f80c91c9e1eac33e804b00ce24ac199904909ae144c286814d09ea27ec168865f06be26f226bc0670096032427e847d209208fc23484f50c0e28f49cc8fc88947032420e804b00ce13f43fd823f1f52128a221c3a30b761c6c3ad8761087e110c79b8ec70ae6154c36685e489472a5c2338a4508fa13d4234861d1c0511a625784931fc2458c6f9849b1889107611f80670192012c1e8841d0b8a11a42d685012782393c3d487a50d7e1d6c3b08ef303b6205453688eb103e119c2cc8371045a21742f293a90556152c7d08a6927d229ac2e691111dda163a234cee1209211f470584691c22393c32587a51b763bcc19f878288d33b842e2834d1b76393c4f887a90f4a1eac38a8ef30cfa076c2888a3702aa165c72d441d87a229cc27581db07d61cdc38d841d148a14049e08a97106e16ec2338371045a10fc2208e0b0746024468a8857152110760ed87370ec21c5439a84890c6a3ccc47c89ab09ae2a5a1e8c139223613f445e93c109be4ccc824847d07c60f442e28e4f0f521eac38d867d087e10742868513029a2e5220ec49b22c6311458e815118090f4652288f909ea0f4218cc1390e3108fe06480670096107452484eb063208fc52984b314a2006c75b8a330a020c2c67f8d9a883b019c025831914a612cc11f80c909fa3ea47138a331efa294482484f50036380a18cc605047f012c4c1806714ae08fc52484eb09120c6452985fd09663c443c28cff0c310c66025823f1492295c03380c9091213ac319898314a216e478491e9082a3f643d389fd14660f8c28089bf27821f445268f192042107211fc04b00ce260c06484fd14ae294478487a51c7a24ac199823f09ea28cc79793fb024e27f41688318847f012c52b80671306032423489fd224e0b4427e888f14a23c243d28e3d06a208d411f8f2f024e0c666508318847f294478487ab0cfa1ea43b085b9100e20145199049273e08fc499446989fa04e488d93c11d5e3f1c519904908fa239c1e8c07f07a10326234898508d203244c943b988ce1cc2064c04b094611a429d898d074617040648987279e0fac39b871b087e3f4c4c740c988d20324025806726320d4c4bc833d1b6e09841dd83b91c5236fc02c805d1ebe06cc2bccdbb0a16337a29dc60b0191128e025898308d3012c2348a4700ce298c27b86010686128c53090870f321e4c3698f130a76296476c85f52706270229dc46914c6128c530834301924c641a989c10616176a251c46914c6012c033880d1016291c3088a5f0686180427b85bb0b2a119c9e88bcd16061d041e78201034a068c83f44698a76012c03384a3019215e41a98ab3141a2a54033816508ce15ec30584688af736ec7d4847c8af34c646e28a7103b61cdc38d857915321cc42338a948af34c6453883eb152a16ec233843f0c0e3dd22aac60b151914ee29d83530686032430285788a77128c03386410f263c4c9e780c9263229b432087931e264f3c98c879d0cfa13dc23393910a1f181453744a3809629541a186010096019c27b80c90c821e4c78984a30a1e27f47d487451491143e27b9319149212243bf85730af621344df44a394661c4c524931906a62944374849d88fa36ea064c0c9130a03244c980c90096019c24e84f7132a260c6ef8fa9130d12760258067019213dc4ca89831302393c2d087a90f4a1eac38a867b0cfa396c83c81551cad0f9e27a87d287b713aca1942bf88c250d20edc4eb25510326064804b00ce0b640ed8a4714c6298427b88e10939076e06482d90096019c0ed8a551532393c2fe84b30f4e1d3c42189ce83b713dc30090390f321e4c3a78e2b1c9e294c2598843137d032602580670192181c0ed84f509ee128c6e241db95660d4c15f850f07b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c66a28c8d187102be05893b9015d135e3398bef182e333225cc0e322811196031801a8867035c881442d972634440a48ca6883b15ec848815502962cb21e6cccd02922d82192c325103506c60d88782878b017440b414d829a2cb40ab8c66829b05340a88b3c876b16c423d92d109224c52101c1bb1da60762037d03d026a008a025c04b0c120c2c03741fd879a0f146f840c983fa080c695406f809601bc8b786cb083901be21686cb00960ed4064806f1fd6458c68e8e9301c6183c256805b009e0eb42198d79032e4cec0a3802308a2113c3c482310b1e06fc2d381d88867015402e8f91031a10cc3288487249510ce1918350876b0ed4365804b22de10760b29163023610740768ea3030e183c00e81eb0a310ed602586090d96012c21980c900de11948b183b488cb458c0c94433885a062c064806f0d96012c30483b59f224a6424a8d1d1d2612b402e81051c26183c5b383b51d4a1c4c1c08b651b32367c6c78407097110b6365804b0c12032403791630ede0644039832504b612346e487130c1e2d9c2568351253a4722064c0c9085a10763be841c885b01bc3658feb019241f43fd804b085a4abc8b18491032635e455186b728d110b6365806f20fa1fec2728feb00961824306842c819301bc2d786cb20f610cc03786cb019110ce1ac806f009610cc306837b26e20f8c365804b0c1a01bc30487fb09ca0b646ba8da90a763fea219c46500961b2c03786090ff61394216c7111b510efe1798d36864b0c949bb8c6e864b052c0aa8b3284fb137c4c0425b99aa32140a48b6480df458c03791b3009601bc13e835306ae32f412c825b019a0efc219832506e24cea1dfc3530d96012c998807328ca1cb2192c0cd006a123421984ad0c1e4cac148885d0cbe1e8213ec04b0c121b2c216827d1c8e0efc192427d80961b2c216860d0c1e12342568dc90b7e1eec47d92931fe22d9c281837104fa3bfa216c04b0c121b2c26b842d064a4cc41dfc3bf1c3d135e03786cb091a37242df87bb11f63fc45b3837121c910ce12d8259091a12b4307924f23923e2c24884330b123c1c281442d8d96148a192ccd51b1205646d24243844e3fba037c04b0c12012c306806f0efa090c025835300de45bc365841d02ca06140c383710a32183c0f6424380de1df43e48d6680df012c306806f0d9610b4199835306ae0c9409c85e51d9e36a416c8d7713c6090c3e8442d9ace01bc26b813902621b2c0938da911f637143dd822705b21b2c6bb89e30d9a16e476786590a7a2db470f86d30f521d1c2168e970eb61f2a26bc5bf1acd01be025860d0d961edc199835306ae01bc16c872b044e278c26b8ecf0fa235dc121c8ab04851cae38986cb1e5e449423e8bcf16cd01be365804b092a059466a8c85029205345b28da500de458c2468d9918622d9c3958d9e8fa317944f182d90cba1ea45b68ebf0eb635dc36985b11d2e1f2e54c8a8f2696273a3dbc7b70f9316fc46687ba8f6f1b2c6e445e59b52135e16c84d7077e278c6388a99274217923cbd02101d91e565788afd09e22bb2345d1670d151e2e61a8bdd1b12104469e478983da07bc02d91ee84fb11242ea427984f235b469a827d17ad1a0619c86808f07314c6a88da51afe10445fa477f993a05245c3476f9f222aa23a0c0d30e811d1601480271a451d0621f92c28a8b15140f4472da2c6038c68e81971af212b40a3832523a21c6e2498edd09590efe4f184eb0e250ea61c183bf23aa0ea2389ca7b23362622388c9e30d9a14ee096853b12f115e682e8e9906f501be8d7842900de3e9a132c5791b7d094e12982650b1d1ba68a98a928db3331c72c84548da7247c8d689448d17088c345826a8d9b278c16c896109ad1b2e2328c1b00950e161c292228d83053c5a046339832330c6688cb508222efa30cc6330c32381c1e48de08d7f2dbc2a290cc8c670f2c319468ba0be3aac14f4673821e30a22bdccdb0af6322a32fc021003a48841da4433a62a2074219465b93fa294c33989be8c670f141e68de88c330f1c1e78de48bcb273c4e189bf18e227422f0c989066a280a2edcc0b181d15ee0a48b6a8aeb31842858c8a87a30f44632814b02aa2caa1e8cb69191205241e84553956a23e229dca0b05f626ca289d04920d9137e52082fb1379135e67f8a528947456435b4469955e4152232c60d0095116e11385af197e3e3c2c744439b7e126c6194441822a066221fc0d32922443a20ed1630236522c0cc440f80ae3d221f3d0bb042216a457b43db93ae11844f043d199f6192c66c431396b243d215cc4f709ea2762153c04d290508fe23587ca844b3cec54542218e861cb2064c4fd0ff502567888d388097019c110822514c218140258221012a2964532823f09d6291c52f8467044a298406491290a02382c81082b9069a23a468a8d7d05620a9c49c42b9a2520ccc52c89ff08b6181c52e423f94be13ac2078a34844b019c1108a5f0096032404a861114b2291c23384eb044a006c11f90eb204211f418985010c163f5c8668bfe847f088452f804b0c22291c23389850616270417d8d94844b19dc708815d9f2211f204ac067047e08840648a611256089433680c90096019c4958225066608845238a5f08ce08fc4c2816514ca0ae4797911b024e27fc1a88e55046a24e47458a5d1e761ea43d287ab0e36) (ReplayFast.packedGroup 6 0x270221ac04b04ea16b428085cf07de163c678860523a63fbc21a843708be0e2c1ce89cb139a247c3a489c6862f18e413ac60b108a077450489cb0626250c1ad821f05a62a5454586050c1a2a4c52f85f904ea1da42a5854f1f421fb43aa88f306760c5a3b4c2d30c6e1da49a98489024e38cc53642759396263c6bb82748fdb2a547228a3f00ce16849b7468987de1a223abc0350076331ca1b878883bb18140ee46898b62163a1c3c33d2756233a0eec993070e21a41bb860b0c1a1a244e7891f139a07744e446898cf2183400d860b10d20ddc34489471532298c54781df0aa212cc6a7934d1c351a2633c860d10d20ddc1ac838709ee0b4c3058689151a26b44a046898d12298496089388d13165430582e9128a30ec0ef8991096e1a242a793ea8d13412c9a68d54896f1ba43774387908a0e1c302860b0c1a28344d98a0b096e281c17489fe896f211427b8a0c870f2114501430d908a283213ac33715e508661c38ecb0ee2029c13a8c8104324fb2159c5a9254d09d628b85b70aa20e1c3ab8ecb061a1dc41f18eb883bb15442de85950bf213dc609936d174644f4018827503ba1e6415984b3096e39e43a787ed0d124baa436c0e3268d21161ba88689077117401a8bd4906f1ea4784474d93c638e234dc129108911c634d8c6308e21d3203dc06d00f51f8e41b8ac686bb22841ae8a088e6701c45a546ef858a360a35ecc3302ce337a2ecca030e6629fa2ebd04d0a5114b66358c8f02aa2cc41bcd04d0bad02be05789d3113606b441d81430a5a474c280834f0b5e18341bc45d7a22614a21bcc7e3252205d42948379051a4182296c9d3107622cc0a181ad18d6226c41d89d3028622cc2eb8333015e29ec753852d0a0229e448d8a75138a403c37893970ddd14b653388ed1d4e22cc51c852d0d79175e4cc8c8e8a5b3a9c4768a3914ce29e4290807f09de218439b85d70bb21c543b0852c907702bc4e99313079a413441d43cd879a41f241dc1ad11360b1455f8c2711823dc47dd808b01d2173c41d43cd8cca4b1a057c9dd015e21b478a871306160f34332930e90db02bc32489dd069a274c389830b079a174478e92391cb90f361628abf1aad02be4ee81ad11363e4483e8f270e260c2c4f280af23e618344cb82c5157e3c2c7dd886c815f06b444d8323064218343f18a250c9a41342468529079a02bc61691d112fa296a4f2c60b1cda0b1455f85670a9e3562254c4a9204527764e988b30286226c0d685e113ba4134647864b00e927760d689d302861fec44d866513b341340ba49d39fd619dc44d892b035a13f426d83f909ba05e41a58713061618347858e9317b201547d749b98986006a4d6c5950bf20cf418bc3170c7d2186277886082f313f40bc938693572d6479349a987d2120a4d3cdc11b0500560268053090e00524d1d113064925ae1ac819492bf0b5402547d3803e47aa2facbcb174115fe2858d9c816b02f405a8bbe8aef16f42a8896b269510be09687d31ff217d477d842f0afe15dc9ab46f586be3fe477d842f0afe15dc37a831e922704b427591888e83257c238c36b06ba283a21fc741087e202a203c3c1080e11c4489499f806e3dfa4cdc45d2536114a4c9c60d00cd2636736907111dd262e4908ed6930f335c675498583024b223b1c66d20f9155e930904727e1145628a85570ec5260e2d1863e930319642448e8082b7056c0ac8b4088473a4c4354419884610642c74007817610f4003497d893636424b6c07105452496492807492d33c149fb802292c347ec8d5826c92a7165c2d288f2927f0ac4493493586661942499cfff06fd22460958890926301c491d4443888636da496c89f10fe077c433492981e64fd2492cfc5051124767cc829d2255245694880749213022c14448ff923a2912470c0cf1f5d233628b821f25d9232619e8a0a91870d9c4e84645867a1912455c1df1a7d223e5298723126d222e88b88f291070cf4500487d86da4282430c12d124921761cc81d287fb0ff427148578bea4a7a42ad2e32551213634d84df89be223207ed29901f90f3e1e7947680df456403740fda3f602340478529002e015407e484390ca0d14452483ba4f2230a41bc6ed14291d76854875c905b03cc7858c1885d317e49b687990e9e18c42db855105d2304a40fc415112520768058d028137023c95f80570135206e19e8a0882ef23fc474409ba3f60234047829f0032026a0b5c81b02d631ac0bb8bbe903705ac6734815a5921b42406c8a5068621ca405c25d257d201e1b5891e900b26f449a8f3914791f8e8fd852902024664081423f89ce08fa39cc3390e710ed604283b485ff042417f422b8b9a08aa387c46f0e1d0bfe0fb82fe8fa713ac8e547d189d621523e5c05f2765198606d83dd0cc11f260c1904c8f6f012c0d647a185be09aa35ec3390d791e26029804d090d1dfe4a4893912763f6c4a046c7868a1b1c84c47479f061adc952469b825604a450040a58d360292396c8a3113612cc44b472b87d23fea016c031005a2ecc5e2850b178d0efe63682ed077d1c461768c528da71dfc68246cd804a25a2365ce0d1a02055c5c146b1a2522aa2339cbc11141197e5109206879b0f3463f45e5911612cc44142fb90e6228c17d887e8af73f0c358453d8c26388229dc42708364c5a291ccc905de32c226fc12d1131)) (q (ReplayFast.packedGroup 6 0xb0ca07860d0036293c49b82c511ce0ac400989db216e2782009c2b103be34c2007c013001e203a009c013006a00ec01e84551011004e01e803b006a50e4413800f002a013c029857d002618742654013807a00ec01a803708ce10d42fa401192e633aa007c6090c1a19dc01e803b0022003c009803500721b644cf80632872211a01cc2a7009a00e401e84c0809b00f401a803b08aa356a01cc03d006a00ec0d48455007250e442540398072267c3fc848d067a371a01cc1a9002a013c026803b007200dc02880530c1e15b430680930f821f1444d87c30f7a1ebc8fa859509ee17e429a8c1305e63c0a049c60d0c1e0a9c01e803b006a00dc22a9293257217540d580930af506ae01e804d007600d48d48243221e50e445441a98076194c01b8093891a12b201ec0150f6a00f4027804d03664aba01ec04f009a00ec01a805100a60d640498127035212143c483ef007a012c9d78757248611747d4918f06460b2c0d586751b06149c9208cbf076e370455f903f0725149e00a804d007200d401b857b1cf60b8c6ed878283570134028878900a6024c0278fa9231e0c8c894403d8f1200f404941a98126013c02692da81270a9c2934015802a331c0b2804f009a00d401b81ab0f1214a401ecfa91ee100560268053090a013c0b281ab007600dc00a84ad0aaa06844278841002a0594027804d007600d401b92150bea126c5f28c41035233e200ac0151f520594027804d0022003c01a8037028206a42944015807a013c02984cb0c1a005201ec03d0f12331a01ec165006e00d486b85290c120044007813f002a182c4dc803d10be21443ef8093108d00560b2848d0029155601d803719f230646818f971ec1149e01a80370a4e15522bec0671135155629487b48a4f00dc01a819086df16e41b7410f820e043c62742259e120892286cc490a19114e70c92051bfd00f61b9803c8127024c01d8035227d00f601e91ed1e3d10d63f78df484d3088c134826f051e10fa1fbccd1185a059c64143b7858a515c6c1431991922a6218bcff3067a281204fc31704ea086c280932305860ccc10c809f0c0a2a4c2e783ef0b5a163c6788fef086e0e7430680671412297c5368a831b2e0b4c24489130bf615f218bc2c304ea0c361a5804a8587086c894827484370c5c161830d013e28fc9918605013e086c30680a714da297c549874914f1086e991809f0c1a182c4c98a6d1286297c479895315163eac31a83e904363b0a161c3170586086418c83f909c6049c9918a430d0223da18cc60d0c0a027c18c80a714f229b451f8a5f0e922a4a18cc2c3013e28fc04f8219128634cc47942c3813e173c16190f513f236f479188f285870aac1618377014e149c3e593408587183413a9323013e181454985cf13f22afc1c984e714be3eac25987351e261c9439f90b90a1a0e8422f84530b1a09d4305831900960d2c161431980961994140c2752646457c07580e904fe43dc11081b301963f0213fcec90325027e306809e81eb14146be409f8c1609fc2e7809f06ee029c07a8f3f244903d60538377268247147e0409f81ea006c13f831900ce0a041fb84351bf643dc1db809f22e110d613f82210e86111c3328700850309fc07a801b0b9e0a042494319803609d42e7866b0c9e161403382a917150b0e1ba832881eb09fc07a83f907ee019c13a82c50c0a012c16183190666192c1a584b71b060e4c67688b48633012c2c685850ca21994194915f01d220840c942c3a1ee08841db809f01d606ca154c22121f503d600d827f04ea181410c85cf00ce0a0407a85910c8e169c33582c3055211640c38b6685530b1422f8d8322a60ac42bb88f0850339bc4cd40f584ea4c8c2e7806704fe09d430280f508a6300c2b382c50586153c6c0915302ee0ac4617839281eb457c13f875704ea181410c85cf04420aa47af83d307be1174295809101ea0c640c9835906ea199449a82c30d8616f43a886f10d8a0a0467691528633173c22e9173031a038c325806f268d0aa62439115019e0edc61e881884ff09d4302860d0c16006c13f83ef0a02124c809839d28320b0a13fc21904ea09fc13982c50c1a006c305843505520d6c2aa831913261c8c4788a5d056242da391c72311d223ac25984eb0a0238522aac8df0e46281a21ac273058a182c2d683750cca360c49a8cec8553086413a85cf04fe09cc2d683ef0b1e182c9d8860d0036264c13982c51ad209cc0bb82b1096622ac478427f84fe18142aa427f84ea4f2413a86050b9e33c42d683ef0b1e3fbc299821904fe012c50582a906960b149d889450dd2077c696427f8b9e33c413a85ad07de163c7f786050a66086415489450dd209fa154c2750b5a0fbc30680a71cd239bc2808436843318144e685cf086a0ddc30589cb0eaa18dc154859904322722154c5cf086a18341bb860b0c0a272c13a82a90eaa18dc05388db0432165c07a88d9286e39bc60142a9814e088c34a85af20ba0aa41fd8e7500960d3c8e04755939609d421a860506ee1fb43b4886904461a5424b85af136a4b7c2cb87548fdb1fb44dd486991aa1fb6a10804a8ed3272c2cc8755263226ca3aac435139609d430583770b9e012c98989b7140e18d410c474989663eac27387351e261c9439f930d217110d613a9323139610d430289cd137a270c4e28eb70c1a) (ReplayFast.packedGroup 6 0x81e1038c2a8793476c8d242fd83ee06dc16b87790d660bf21e0cd0f017a2e42003c3c1000d048e06881230db90eb60299304848f0bac12386b903e50b1e26289ca855f0b8c7ee41bb88ba0a043f0869522d102061ef847b009d014615785a9073a45547d0808107be15b47218fa107be16a41ce915508f6013c075915d0376046c08980510a020fbc1f391db0c36174c91b8357058d0c6e6a68bf1189a35ec2088d9c858f1eec1e48d6081030abc24685010b520e748aa8fa11c864c5418d881705ca0b1c8668605073a0abc2468e430b52455498a831b102e03a40e58fa10a020b941638081086a008c1d680d301a2477c33a82e305ca152c2a1915f1b060f2473f86c51b820f441a288cb11e23ce446b43c99e861e2a163d1df07de51647f7921923f20b1c2b1832f2492115c2e7866f1b06005473f8db5157d0c6e02a80eb1456021a157c5a9073a45547d083ef086e3cc406a808707be516400c80eb25410ab60c4904c8043008442e419d9136226427488a482db226c82681ad033a05b20cfc3c9111105b60b6911316e906760d6904d02e6184444d8c37055e12346738025033e06740aa8daf02da374c8f38d8b06360ab40ff81f71ad2350c145924486370f2c1e18dcd184a372a156c02f055a38b2157c2af02ae375a157c1ad19cd05ce0b9889a855b03cc25e427ba09a521413b4173a09a05d488180cb02e5087e53f821b86d627120f8d1391305058609684ef12a60fa40b08339119607c4a2b911906c617c42f585f325a507c60b0833911e6232c2de83151cfe0ccc1f4812d043e26344778abf08d615543e8873717824eec009416183e221840b085bd0e7216dc0bb860f128105860f88861043a01fc1f4895309de100c09688251046250c2e382ad055e172413d945714a20c6c0b0821b0de246444508715033a104c61f8f6883e313bc1f4812d09aa254c47981f11195087e10f85bd07d204b431b87670de21b2446b45158a2a33dc9a242a39f2214041ce88530ced0a867d082110a020e742d381d122ba06ec1a88019003a03b402a8569010e32a421b82a105460dc445d45098d3203cc1d18856884b173c77f406f9dde01ba20ac34b25710f4633a83b6865b0c3431d93c107a20cb47c8861d0ced0cb60d6832c87a306b431d93c1065a06b42d683ef1ffe0dfc0ba8493113621ac2128dfa865b2aa4435419986160bec5548a24809b01345f38509177502b60cc8193019602b2186c3d1061a0cb4886912900964b2419590890c76205416283750c8e19dc30f861b05ce515c32f849122de49421e8c04b0cae0d2c964832b211218ec95c9129221a0cbc16283590c8e139433b86d10c36187c2c682330c121244074860705ce019c18e92510742017c02b916f090e1054380846b07a11c0632f83d10bba201220ac7051daa1ea43ad84151516250c75d89e71c62275236fc7a90cb10dbe235836e8db30d2c33b8e6c8d8b0fbc7ff44159206241c20a88fc8a4304ac27287810a4228d2361c12b0a411aae248930a8d37119c9ed467fa276408c6814661869e012a2fac66d015d17b6080913a89bf17e42598f88893f13a42f64471893e3c220d4c13d03510cd619a89d1118a0cd4238804b06fa06b45078a7f0e8204a40d08c631f52050a238c04b114d0cd6462804b08e2223443f887306be0cd47c681270e32137a238c04b118a0df435585f51dae1e9471e866100960df40d683330bc24c9c0d0814308e119860d6900f1d4e280c4c384eb1f5228022fac97713660cd42edc2d10d35102620485d68143174c050449d8876127201cc03919a115fe232864b203115962c586670651155627383e908d649b229ac3930ddd149e6978cc3017e2d02291c58b0b0e033c4ba45158b8e4fba007c00f12d101be007806e8a0f003c33044c1801e1d1a22ec00f0f5910d6007906687f7003c2b2431f801e4daa041c00f01050c1e00783068583003c160431d801e2f52161c00f1e690a9e00788008507003c7a34281801e42fa121c00f231906ae0078e668353003c91840ef801e4772049c00f22f50246007908e80c3003c7784053801e3bb2028c00f1d3d008e0078022809f003c030404d8a0e14145dc403d807a22b4291403d8bb6304201dcbd31ae500e62bf8d94806f374c2858dcc806b003c24880e92569004e5ac860b002500568b790f70ad9004e00a866d0026012c01b89fd1406282c04f821923a616bc1a78039124e0ddc01a9370807315449a58ecb0ee2140439489fa806f00dc10c89be806f00542db85170cda012c01b8039069e1e8c01e803b009a159c3ae8fb8809b19b431b85b720962a14707859326a6233409683e31c4e29ba01ed1d324ca248a01dc55105a616dc10f81df06b64d2c9aa8f5d0dbe1d7c093814f01de19fc1418091032245bc87b856d23622d4201cc09f111e239a01bc2d300960ddc2e8860d0afa00dc04f88e7148e166419c821d00720c748d186f307c63bec7138913149100e6093812d270e292201bc5af069e417401a8a53148e44a44958a331d6e292201ac22324e61a541fd883c802b19b4009804b002a474c1a784e5006a0ddc3068a4f0d2a0a0201ac9410026281c31b85bd043e293c10c835b14ee2a34894892b147a29ac235859707d20c7c28a86f124da2a0200ac09f149d004e025837526260d2c4c992c722b2))) (q (q (ReplayFast.packedGroup 6 0x152c2dd8bc112a10b6e2318127113213e416d912911260fa42778525114e16e45d5452588c644a444985971146050c78a886710fe226c23585770a490b6e27c88a308c61b7493c8143113218d419991e706960d344398e9310ca17f402d856903a2153c453860d112e21fc17d8489059e0b6c367903b16162c3411c8b088a9f118c0a1834d069649e4749805b03a20174432887309f2228c2a7889710fe183c301856d1da222722a7c657092a173a27cc46301c6050403892790286182444b86070c0a231c453887f09f240341a5834d1d26219402d856903d60a7c4338bc1125a0da49fc44f988c62264894881e88c7118c30284630c1a118c450801b09f2391c44a889b0e5a119c7d4889308fa13d470144f9914213f427d889309ca118c302889b08d6229445188b10a49118e23188a1114e226c45284f70bf5118e2b5889309fa18dc44a88a1270e13e4870846310c913e619988a109f222342a788a68ad713e444688a1114e3cbc2b5912889f313f49e088650c6e225445084f908c7100c03f84632666226c23e84f516fd18de1fc863709b50fc67f983f08c6f228445384e509fa17ee45287fd0e2e17fc1f8d00510860fc488b889c8b9f228c44b889b0cee3e4a2b5c3330a9f049c2aa887e8a4b182c44f44f99f52224a26acc9702a22e0222dc7bb000616fa203c5831b9d048e113832f080e000c0c08122880f000c1179096871b39dc5808a928007000c2468f8f09b6089c22d8ce90a9e19d45b64003844e099c0018e7d065d000e001854f08b6101c113838d1fe213542a78267038233a422d91330a9619d45b38a7d14ea3d9c51c44d5844e51ec19744078cea18ba1c6c003071a101c317854f08b619d2203c5cf04cd0e36001913304ce08441ef856a821b04345ec42bd8936101a086c71d103a1b3458c40038a9e13541138329065e17ec31b800304da164413381c119d2116c89986711b0604340d686711a1d04360ff8235018604343278a95104628fc5418825057a0e3427c85248c9f089c19483590c9e3b5c16c464f8f4a19ec3278a8714762a142fc8f7a8c9f1ea47b582d5124220ac54c882911121564947400388b6099c0b2818b030206342f586711b92360c001864f02aa2c6a001cc1d0212000a327c64f02aa2d4a327c41102aa2c8231bc4d50a9e116c3388da88bf7153c113845b0ce237241978ce90efa3474749805d00aa121c5b388fa8be7369c6c08c551aa610445fb45eba57243522a7cff10cca153a0adcc0d02b62d2a2e7c59d055d153e899860b0c0a159c2a78e228b8f06540b5889a8b0b45645b84037806e339a117c77d01c6486c900806b258e08ba2b8c02f173510de7d0839d0b523c6421b855787be4402026c04d177913262a68a1088af0ccc993845689532fa421b435f86be0b4c2ab446989123c443c986430ae215cc7ec43fb8abe01421f3c3a30eb221621eccc57023238621eac3f307f613247da42a987de3e84721877707ce172c0284221858a269a0b9c285058904ee09d85af0c9d04ee008876f02e6066c09d807283db0f64249413b880605cc0cd8653027600440258e931a3a017402a889b090e339209dc0110ede07b40b981a10022012c7e888ed131229d403f81c30276299c277812b1692501c597413b8022012c7e889d3270e04ec749922100b615ac42d41ed80220d420b9c1ed00fe05cc008876f168907b60f684f511d907b6685817380221eda057c993015d00460b980110ca60d2c0f682210537019c302837c844318240b941ed82e6004432785850ca60d2c7d891d304420df414d86870c1207b214dc5e70b0a11f492b90bd00e6136c8ff8b8b1fea0f548f542218c0a05ce008864f0b0a160c329834b1f6205cc1be82210536173c033429b89b635245c58063155e387a110c687055206140f68e1f08d2018c38d41ed80ce3b8470f41738022193c2c28fb123a6182c30684db02e6173c0d6916f202a0b340c3818502ca43d40f68ee10f0505ce03380ae8023193c2c2865306660d2c7d891d302e617ac1558569058a3cfc5948ea30d9601cc09380111d062dec2478ce514f2271411086810aaa2432110ca191e363a9a008d1d30bd615a475186531f622ca4039812702e60ccc1a5801105362ae455e8555142500468e985eb0ad23a8c3298fb11e7e05cc1a585c719ca088400884a91e821d0444045eb82e6194c1a58fb123a6360c2f58bc9157e376427a937e8bd7193c2c385850b06194c1a58fb123a6026c15285eb035a45bc87b87c90b6e17c608d8e5e8bd701cc91f80e309b6051a110cfb104422e2c5bc85e6844308840d645cf97163e8c2f345c78442179c3298fb10c9e05cc8e9834b1e7e11f4906932317923b846ec4221a3a6193c7d881730ca60d2c8b782cd0442161426d8ee11bb238345e4920d0a2505ce32785830cd503de07b81728b6f05fc0d6417782ee297a009c1650025101e06084068aab0d7c7c641a98bf638ea030c061035101ee91c807a87e3012c406439587e20e5229ec1891f59125e24b88448577099c15d44c18b5a1302291c0330e1d135608e8d1a854f014c15341a7834e2fa2262c4c70992013a25ec60922bd0efe6ec87111b4902c61df80b088bb369429e8e1688af115c19e83391221115e4718345145d0406306810088271134895852323b50f2e44888b71445) (ReplayFast.packedGroup 6 0x11e66f8cc30416085c65a8cd105fa0bbc1758c19031e339a006c0b70a4e012404491a5089a111c1318253046a0f7c5528113183210ec65580691f0a33e466f811d001a330c022804719a23a3c18182ef0c2232d413886a923b5022605b852700d202cc05d8695011102ee02480b70aae149a05bc049016e16c405d91db22d102de02480b70177088c0b840b788fe111c226821507be447421c4049808a33f44ac80b701822d04024827305160a3465a8ce7038a095412c8cab19be02ec66882d7048d02ee4ac80b70522093412c825d04aa0a1c03480b30176470402588ba838b02dc67e80c123be2d02024ccfd01822d044ac82151d89003602480470dc21b8c38386af038a42940da800d196a0e9c29981e882e3085405982ca823b0b5c08e8cd0818b1dd44e540bd8b16160c3d0826c817702ec05e8cfd01822d0205ec0c5017a2e0205dc17112b2084c76240b7816e33f405d8bbe82e305c4062895901762efc1458cb5051a339c0608b41050e0a441398213008e0b540f292a324b208d4126825d195642940db86ad0d6a07cc0f182f30a663064314942b23a212ac71441e583ca05c64ac8cfd016e02f41488b811c221a3410992a304ba469c302843f02e107960628d0e818f0384926409987860f1c6fa83851bc500ee0f28022805b00ec6614005800a162c6fd8b670c9602640168329031a0cba04cc4bd16ce001402581651bf6192c0cb819101c6187c04c92b903a604d417385eb038e07340118381018e3b141bcc4d700720de46bd8bf11a9a104462640999bf62d9c00281970cda1624323809909ce0a141bd40998b120262273c005032e2d9c33684e705320dea273cb67000a187c3b98b6702ca37ec32584d7225215321bcc77309cd00b601680e316ce00146fd864b031a0624495827e805b37ec5b3864b068e00b489491fa805b001425e8190800b00140168e91006d00b66fd8b670c960014016834722260d640b58106800b13e46fd8b670c96041c0d0855b006e00141bc83468ab72d9c0838dfb0c96153c28685d319fa44a4289454f86da230a286c807129113e66fd8b670c961592016cdfb16ce192c4958142800b2d9c0fc861116ce199c1bf8273051e173414e8299005a182430d861f1e16135c08381cf0342230467e80050e390d1e132841d0a1a13e2137c37d097e0c9c07192392242163a0fcc6670ced031e0378c3d16ce19dc037819703220c9c5898b671bf6191c0e9823504de184402582d5062a18e4132849105c6186c30384d70c32031c0aa81cf068e2d3c5c786f70d05031e30c803909ae2e640fc80c7177232cc60a8b3b233a1b9c17f40c79682031c679454d8a262eba0e9c4e503a6049c1ba835925724a4c33b854d0c120c722a6d2b9058a01bc1ccd12925323584661815516b9074e093837506b2012c95c929324d6194c7ca84e503a50c761c994571dea05da0e9c2c5076e360c1c9872b26fd01be0d6804b03a601bc8448181269d074e85981810c7501be0d6806f03020c32037c1ad009645bc8ac92c700de0fc40e9861f05cd01be0d6804b06524b1c2c6915900de45bc32386ab0732494418e861b0a8200522a3c4eb025a178c65245259b56326a291c1a118d51436285814b192d13e613286c118d5139e319850b175d133e2fb9188879f322494c8b6880cb080401280bf079e01921ffce6d20e2074a1fec3fd09c60ffc0114081886e020478c407b8ba601ea231c9491dae250a186c8bd061900860108022881b055468743f183a64a1a010c02124a10fb60388ac9095904360868106865b232c46b88f911ce3e94478431d80420e22118c58d046608c418e420584120814173420d8426083216dcb6700cd0aa61aa8dc882d3268c0b442a38c12181465142a1825614b20cec99514e629fc083812b034206b4199819d054229142a38a9d069a050c63542a194fe041c4ca8333025606842758f9105421e74351815e85432a743208a7e833b0ccc47c835703323e4452241998d861a7c7f3410791420664257846311321ec40ce889b0542225c00d8489114e16e432c89810f4e1e943928ef31e523eac44985011f220a8c33b8627113a13ac26780950a1a38741f681070a9a156c29142a18332067444d84af08c6226403191291126139c9f1860d114d06764528463113213c40cc819d0f2638ac15489b905410aa645281991146134445382458c1a006a0ccc199033a1e4c715824505433c24453419d88c60674452859507e2190a122c2450c0a228a122c1ad0332184433c889b05421e4c122879b0ec222942ca8b670c16117c44f855127490a8645285f90b2a118c44c84f10c79091612288a68333066415085011126182444d84631132225c7d58efb0f563c2430288a68543066416d84631132226c27582a111263e4433688a70c12225c37d93d7109a2254826832c8543118c44c8199113613ac2cb83e9027611ac33688a7106e1c547ef840c83330b6c2318199109a0a84449850108c6226444d81ad09d631a45d6889a8543118c0cc884d11460b6c44c889b1d6e225c5e18ca483330b6c1508f9120fa42240cc889b035a2d9c18582fb28fe096a150c8a305b6118c44c82a11126226c33b8eb70c1a225a0ccd3c10c7606b40cc42a19146140489493c10c76219443982fb0b3217f4424889d0552390c7d088950542)) (q (ReplayFast.packedGroup 6 0x38f43d4871504ba09349b282711e6626f2138c0451e121e9471e824d26464d944df424da6460934138875311cd09c612e824d008a092c78487ab0cfa1e9471e87a90e2a1d4c49588e511ae0ccc2cb938520210976126827104ba13fc99191d311cd09c612e932706660114991925d137d097612c932706660fcc27f804504963c243d487612646119c7978437024e155412e859926020b1c30389c884bb4c9c19980451e5e049c2aa824d0ea6235a12cc0450cae19dc7f5424d80960902125c24100ce011432b8c1b1fd5011612080451326011453f424781ea192c6b040f581ea35ea022cfa904824c8c123851308fa18147f584fd008a183430582c9049628fc5208a35147a006c2598df8849713d470542478482012c9918a57148a118427a84fd0ea623fc999847d16fd090699181071f52091c289847d035a0902123c24714fe4c8c52585c5020e3ea403f898909fa1d4c289847d11da06b49998e4d074a0d2c50142478c0a4c8c7d4847d0a26274c0d681070483068467e40f786fa03da10fc54f0a1906660cc88708417041c10582d884370d744e5421780fe347a0ccc19900fe2652105c36b041301fc4bb420792660df20f2ce6d206907660088fe50696187465141d782b619ca0e3c2c50dd2067633b8d8283330d944bc417b8caa16b423e417593fa24dc1ad89be82771bcc0798129034205ea08fc4fb07a902361a5817480d319b4034407f823e01fc0468a7b05aa012c08381ad03c901fe16a804b020e06b409d81a1033201fc0ce84091a0e07cc93c8ee12782200ca3881d7195506760d0804b035a406a03fc07f0c96139404682d50096041c09d8199034206b466f833f033a071c4758a6d066a16e451b846b2802427a0e3c2d5011a01fc09d81990096041c0d081ad0c96337c19f819d0a02070e08381c3020e28fc83786c2838704ac4b886fb0c1228d20cec04b020e29cc54b88f912e20cd4522419989fa04ec16a804b035a01fc30e84db1efa37ea09dc13b0332182452d419985aa012c0838a670256023453c8a7f0b7226a42418ee326fa28e42b983eb09ca1d2c3b68335149623b4303895714ee167c53a413b811a01fc53c813b14fe0b5402581ad020e13f49c3861d05462714191836b02d904ee53f82d50096041c2f085db140501fe09d8fd109fa01fc09d8fd109ca0b5402581ad020e02340a1884d204e0b540258a671f22085a03fc2d50386066409d819d0096041c533812b20fa23b47e884e50b4e06b47c88609147203f429083e900fe1694598873724f21c5482892a083874e3409d419d9fa239b416a804b011a13f40ce413b85aa012c083808d02762a5c53c81c7038641f48398a09085e13f453641c385aa012c0d6813b14f24644541810711e6070c65581d90c12016c4e585ed14bd071e7d881c683330b540cc413b85aa012c083808d1f22066453f8a390b7204ec27e8a670d863bec3d58e6b1389066602581ad02f33f54083408d8c0a05e4046811f05aa29ec025884d020e06b40a1852282f3023416a804b02f10236302819912be06b408f82d514f64e1c27e808c8333257c083811f040e2a4c53c8a6d0cda1d8c479833f03323e4451f4207823e081c3028a7a840f257c0d68107023e143c30281a109d625c468385011481047e16a804b023d058e24b809e823f184408f89d3040e184433b811f1f220824199889b041604ac10d834d147223b427783e900fe134c39d86a502c5086e08f820b05aa3e4410387fb09ca085e44d8a3914fe280c10f83e90f9d082e0d6861105aa04743a64209823e1844103932d09fa299c308811f040e4cb42729129113604ac51c8a7f07d2086c7fd42078c22047c057413d896605da08fc107023e06840d682d51a0e06840d6861109fa04f40d081ad061607a466889711aed04f6280830b04fa334208fc1a1035a184416a84e509d6102410381e9011b4f0409e8fa91c4e02347be8423023e37ea103c1ad081205e40a141f38286213463541e58cee3f520f1c1e314020794475804b069a01bc08e81e98616278c66841e594d2070c53789e3107229b20f1c3150616278c025811d035a050c4268c5e838f04ec51f41c586a209046e441758096041a0b8c38b095e22ba08ec1070342299a08ac3cd2635044e278812b1f6e462207fc3611365030673f82a8817702c44e540b99d0a343a05bc3df01b2013a05ac7c91eb2115405a81150fa603fa05ac4ab08a902260bb8d8280d300443fd4049a50a071c1738209250d011e0ba8106808b004c528400d8c0a00345a080b5018233f40228293008e181c65a942b0a4e2a2c02485af00d21954044844726e2113474c8bc90af2339a044c47d21ca106c8e740698b5e092c1a791db066a11f2024c6750781011e5a080b50a4e02cc1034045968202d402280c119fa111c68a8526808b149c1628b41018233f405a852704e60a2c1488287239e32d479f8b41016a030467e829319f2149c0068d0d080610642d48cf3070601141ee8d03071e1c0c35d90d1036a06dca2a8caa808b2d0405a80c119fa0a4c67c8383001a149c68686fd0876479438486ff07224ac4655400d801a011466185270172477c5df4045801a0a04024400d809200345df80b90376330a006c23500920f7c02280b3016e149c04491a5236e1134223826304a632ac02382430019) (q (ReplayFast.packedGroup 6 0x2134291403d80b600f402581ad047e023c325886a811f00f402581ad00b6085c65b405b8096011493c803d035a085c0048e9300b615a40e88cc3168232ac11c81e8807b012c02286dd007a00248ef804b035a103c0438017022e01fa01ec23f007a19dc025816b00da01549e1800923be06b403fc529020d01b6004808f010e16b4036403d807a04a40048f1d00fe09020b5c03d047e00248ef804b035a085c0b9866d0ba2199c0b582fb0ce632ea0b9c03d047e00248ef817304260a6410a864b0d61085602581ad042e102482686328427012c1bf407f80fe471a0b9c03d025200248ef804b035a085c022906b02e6084c0f3904d04f618ca109c009232905ce2c5812900960114835803d0012477c8ca87d8807b00248ef804b035a085c1628569015a496495f915b01a62e7c28f85ad002e0fd40368213042a03ec0b985cd1da209dc01e89cb110e3432120c04b035a085c661423f809606b410b8d0e84530114436420b891a2d9a104c0450b5507e60968547191d025624484b3012907ce27584b080df0d2c03741e9801201fc46841c38dea235a0ccc0090cee0eda08ac2c50111037623685590bbd02b600491c48127104c48e400980120d3408a8241008a06640e1810700964b1c1ac809314b2297c532865d2252051451a4093812600240e181070096445c06e8115008a02b44e18a7314da29a478487a90eb649dc3038a6a815b024c00481c3020e012c9638359222e02b406e93c109ca049c08a91891dea1cdc4e88a9715121d6c93b86071521024e00481c3020e012c96383592782139404980ad024e04541208045129224ec77a893883870664004834d00de4f042728093015a049c08a8241008a05940d081c3105a07a44e589491dc624ea0e1c045022a09040cc80dd00120d3452c8a652252070a0f4c045048205940cc81a100120d3403780ad105a270c0cc81a100124f04272834d015a049c08a91891df63c4c3d5873f20c614448948a4508d62a5a0ccc0092782139404980ad024e045412080450afa29fc49e8a6710fa296a004c11501260904056800913fe049c49c8a650f1e2702004c1150126011405681270012066449d8a730f1e270a0ccc009008a2802004c12923a6139405681270912024c08a8bc90012274405681270252474c27284890012462477d87ab01260454231873b1e8a02b409381150d92283a049c0ad01ba09040cc81f303f206040f4834f28c2103c04990c70c3e189434a848505b5024e0f981f9033207a41a7840f28c202b40c08371044609042d78093041609ac14282090ff60b6c20d9104841707cc0fc81e9069e02b402283710d6e06040cc80dd0482083c8bb820905b6188c0ea839d1c9508260cc861f01b907e60cc80ad01ba01140a1861f20f907ce0cc80ad008a07cc0a192c71d1907ce33081e9833203742d7861f0ca1069e963804a833309048af81e9009607a40cc81a7015a011420a80e304fd07a60d381e9033202b4120804502864b1c81b821719a2306467382ed0411069e2d781e90caa04540d3826f015a07a402281a7051e1b7465f41a78b5e03740f4865504d219440cc80ad04820594033818d031607cc1478cbf0532069c30e837883e702b402283710b5e21b20f4c34d069e04a20e6c04b028506660cc834f0f6d066602280ad035a060425185b722de088c8d987d8815b06648d985af033206b4025834f015a46c483040ad8332046c0d980cb0b5e06b4025834f21d246c413682291f1e32fca3e81cd022a090422c837b22be02b20e6c199035a0d3445f83710495066603f8115039a012c10b81f3069a07a40cc8ce683e7011408a8241039a012c10b8c6b19be053c5a091130bae226c43c887710f608fc19a887483d3012c08a917c834f16bc5ce85d3034d07360f492c9069e474c08a82410b5e0dec1be915f044609a4729819104da073414e910f12c107a6120915f03c7064c02341158c0a03760f1804501d203740f9811503d209048af827e81bb07cc08a81e901ba01140f1834f048216bc87b916f03f2046c0748ea3036632fc0659347061d07e68fd9201088203ba0f9c1e324d6199498d4115822a078a0f4c1e3022a01140a181e303d2041c0d6834f0a5907a6022884c83c7012c10b81ad03c60c2c025804503d2334409582fa83c7012c094907d278213940f181f306b2011410b81ad0b5e07a40fc857907c63fec16c41f3842e06b41058ce683c70d3483e86651fe104a602581f281bb011406e9129069e0d3402581ad042e050c094804522520d341a7804b0286085c0d688b318d504a60258045049a078c4bd8879025231aa126c4eb0a02341a0f9c217035a01140f940dd848244a42808e43073a097c06e8492849743a409142418c1a090402586090482085c0d686771a1d09063068609263505c67958a08811b140423e4045808a05c41258241049a023422b85c511e628249b189ca849709040b8808d0496011472787a90e2a23cc7998a3e848309043a9804a849b24141204171811a4c8c528408d84b205c499383f309fe0934022824b1e121ea43b0824102ca4c8c046804b13fa474c46f8599275210dc3038f2a82e309341208165264605c44fe808d117905c6125824d008a3c243d5867d0f521c5412e84f50fd605c49ba425d8482012c30b89fa849b01141258f090f4a) (ReplayFast.packedGroup 6 0x494402f8057090e0012069c0ad009a123402d80450d6e00f400480d303ca0b9a069c05b009a038c2468045015a182430384910ca239b47ca814700e216ac272807b0d6e049c00486231e7a45845b38f3f080e2f241bd831d1aca344c15d8b57243e35aa056c04d091a01ec02d803d0c9a192c8f382e5045218bc3038501092214c46e8800480f7011402681170285016e03d8677007a0044246805b007a01ec33b80110c9a01340048f911a922d9c23e91e705ca08a424885310ba6172c2b38e77038d01ee02d8045009a050c00480af013e01ec32580ad02ba2d9a056c48d00f7016c026803d00221924331822880b744a402d406d801201141c986e902ee0ee4677405b808a01340a1805b015e0824036808f00f5026e23e8009008a3b84289839326fe05dc1e78731129501ee004809f08fa0994289848d074901b6022804d0286002402d809f08fa01b410480130a2633f45c08155093901b6022804d0286002402d809f015e00f40088f9508fa082a02dc04d0412011435b8677265a3724246805b00da067403d8e6d007a00245a6833904760b8ca068691141501ee00491b880db00f47368009015a515418f82e680b719dc6e486510b223e5402d82ab011e00248dc82d90672280c1b789fa80b7011402686b70cee015c1ff820900122d348dc404d80120134162805b00f603dc2e8809b01a601b204dc05b0156140402d804d015a01ec055848d01ee026c05740f78cee19447ca880b064901ee026805b01ee123403d40f7801202ac32a85ad257d01ee026805b00f600240569129257e026e882834680f7182402d804500ce15f4459852c80b7013402d807b0c0a03dc043c60900cd01ee056803d001202bc53d86771f22004495f848d0c9a124417282e10da614c412d861324b610b202dc04d00b6002416285d1007a01ec00886491d4221aa03dc009058a192c246864d16ce352c20d8f3e80b700f4026800900b619dc008848d16ce140479f405b807a0b8402d864b091a18bc0dd8b6680b7002401e80ad058a0044324861d1bf61bf406d886b00f6021a026c04d1b06016c0ce809b0c96187480c804d1b06026c02d819d0c96002451391df0c12019c2eb857c81370134555405b809a360c02d809b0cbe091433680af00124064a3f802c813719b42bf80ae80b7016c047c00900fb282419c88f280b701346c180451b2e29b453c8c7509d6192c63b404d809a282453c804514da0024479833903f1013602d804500fa21340b8804d09ca023c0968a03042a283c2dc809b06b23b540a2812881370024280809a811f002402d807d02e2011442691df1402023c0048045121605ac475404d80fa05c4022884d00b601340ca8a00809b00f4008800900b6477c022807d109a05c40b9866d022e04b446f8a0f0b3201345f4925701aa174c2e6910117fe27f4503839b19ea1a6a026c04500fa213408b800900b6477c0b88173025a237c15b82b50fee1fd427582731a0e184401e80110296068c0e1868f10c6187402641c3807a0b543728685060611b46c982e11b7105c60048045072604b40a6c93f11bd01f60b881c300fa045c2758c9e80fb070c02d81710012477c03e84e528fe329408b864b03d2084c0e8814d0c1a0ce400d857519110746139864b02ca07444b5842e83a32b0400488f9106620d40e8421389ca192c0f481170012237c2cc8215141e16e436f82130e2a17743c38128842b0024302809f0c1a282c4fe83b913fd084e00488df0b3216e44a686df13f61d849d4930313f907a608b8ac102ca00240f488cb124e1f6c3ee81d1856a0ce40e841e9822e002415888df029a145447c41c380b605c40b2800923be01141c988eb102620445338a01121609cc15a82b7032a51fc0e8864b18de2ec40e18c9883a331846448ba90387068c233846d0e7906560048045121623ac8ef803d002205cc336816a82e700f4008808f0ced05c6004804502e205cc485811d18de31843258409020d05ce083800902e623b419c85d90c0a02ba0b9c009034213ac4b88c6f18d2192c63083390a0223920b8c107008a280c5008ea709d625c463481298a0227ea047c3770329016e0b9812900b6002402281711b2e023c479417182e204b46524171864a0ccc00480450a6a23ac0b8816b82d629ca0b0c009008a0e4c0b0937e82e704a4192800911be04a4047817302922e420b9c03d05ca512a0b8c60d06ee4372094c05b0012011408b812911be23ac0a681c311f10536004804511d613ac479866d013e23d447383b90c1a23a2094c05b022e002402281290cda027c0a68a0b141228044fe84eb077218344ff414d8cda0ce40fc804514de29b4306801b14b212cc0a68472825300240228129140229cc536890b02d749c44e1412982d60ce4094416b8cee045c50485990562249c3038a0f14123c240a289fb0f521d843ad8a0702d616e42ef869b0a72117c4fe83a125e105ae2a58fa102e104a60fc8117801201144c988ed140629e45338a7f067204b42aa89c480b70024022805b1d4e047408381a111da0ce408b85f50bb1045e004805b020e06844768045109a023e01e832505ca221202dc045109a00f4591805b011e08e41728c5a811f016c022884d18de192c6348009008a023c27588ea811f0024476405b801201144268b2318c208ec4768107008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1455d409b800a2b6204cc00512dd02560028a628123001454e408f800a2b2a046c005152902260028aa680f700145624079800a16ca03bcb41163e059c598406f800a0d4a036c733027d01a60028674800f126c003406582ca276202fc0050a05016e0028e7e809b001453e4045800a2a62005c1ff03f63462003c0070016029201ec00506ad00e60028a70806f1b747e1402da1321efc46e4021800a0302009c00513fe0cf4531400d800a09d2004d2c909ca0024006932b035a3cbc304810701fa004c0838f2f034228e452d89c511da4134494401380121394006932b035a12fc083822d0662184482682730a5203a460c829707fa32d40da81bf03c20b7c1fb400d8c0e1824964800d06fe453a006cf2f00ce38cc006801314ca291452b894913a22a4423083e50b920f9a009c005002629545318a43057e2a3a009c6c712b5003619688e880134b24004929d001a004600286750441003600286090012019c9648503253a1394006867507a20b1429a8d8302ee11a48a183450bfe239c1fd88ee801b001433a83d1058a14d49eb8088801306b400286751a1e329408e812b020d001601e800506960024844832b061a199425f40098022004c01e800500123f9430481d880130084008803d000a00241a581d306fe001401e834b004200240e9804d0da2004c16a8045005a3c2c015848d01d2124472e8071006e181c01c8cf3001a306402d861f0c36043202dc013008a340c01e800500120d2c02686d1168201c45df8eeb228e016c1dd847d19f22d9c67e843d0579016e2c18071008a2cfc5ef83d323fd00e601e800500120d2c02686d10026041c5a58155163100de008803d000a00241a5804d0da2004c33b8dc9081a2e42016c005007a0d2c02280210012074c94083270022182436c8ebd07e2160c72e820d040a25b2010c03d000a013402290b306960ca49a780110cee186c248861d01d2191c119800922b2187c173802100ae017c2438619252a0b1400986d1162e181c30881cf0c12049c272877f1cba019c8af84d7073200ac01b803928ae0da47544011824e00f40028009069601340098f150c1a0b14008858720061814057805b013e11f4032848d00590196026847d007a0014004834b0da2004c3748513013633f40aa8b8080b70014008804504663972008c009000a00f41a58f15058a013430686d100260ca496b837500b601c400885652472191c0eb8b148023001401e834b008a0ca41ba9281009a004c00480111cda123430280af07e21f2c5b3405b800a01141ba8e5c809b00f448b8004802700f403780058026183402d8677000a004c026916f00120b3498880650c1e00541c64065807a016c33b848d0021016e3048013a2be019402d8005002618148b78009059a2f2403685b700d20a7a036c065000a45bc87b85f1035901a6002801322de011435b860703d5019600280130c0a013487b81ad030e01941bd85d30c0e2ff2032c00522de43dc08d80ef035a0604026803d00ca144c0348c9717020b840a78dba80cb0014009860506f609cc8b790f7023603bc0d6818703020614033804d02ca002416685011f22187430d806d01ea01942828c9b02a22e12032ce1517e631445c480651c3901b626a8e0a80d30014009860506f609cc08d81b3016645bc87b80ef035a061401581870302019c026816500120b3407b85131ae6311c5f58b811b2a12047058025021207fc347848d09222ebc3428e05013240ca02dc04d00b63734289804d000a45bc87b803d023603a407785010982287202dc005002618140d68067009a45bc00482cd21ee011405a93411ad20e4c275831d024e17c2009c00521ee43bc8b78009059a06b403486770026023c5498077000a06b4033916f00120b34022805b048e0e4c0f9817680b700140d68067009a45bc00482cd1c0a04f46b9401380b601a433b8005035a019c026916f00120b34022801308ce35cc03c806d09d60e4a03cc00522de002416681ad00ef17441bb860b26b645c2034c00521ee43bc026916f00120b34034860b002a4c441c6406980b6013470893bd0a25016e00281ad00ce01348b78009059a43dc0cd803d013e067402d80a70ba63c6c9258bfd0b1a08ac074809080b700f433b801109ca002402281c7033214d404a8176809b51f4002c009008a01340a1805b000a01a404f808d009a011402d80050286264c034866d0415001601e8005002201ec02d8611008a01347fa8143024e0b5400480e30b56051c03b8071015a08a42c885a70b5a192406980f700f2117c8c38f3f162a17a408b82a5080e062c74d94150c1215c45a38e9d19462d0c3158da11a0e37ac100819e822f03dc004804526fe0e4c1f484d30e6e1c543c38161287501e602680ad01a60114071814700e201e422c40f7808a3b82069c03d000a004402680ad045219242d680450b5605ec28983a4815b013402280e3028e01c42d5803d000a004403d805b0286059435b861d015a37ec01e85830caa004430e91e7001243ac68a86092032186c303915f1d5a17542f9863304e6034c0ab900081a72e246288e1500ca2fca056c03d000a004402d861d0b6a01ec022804d024e00242e982c50c124064a2b839302ee13ac9a4400580b600f402680d30c3e02b4173861b0c8e08a4022848d00f61adc00491290922) (ReplayFast.packedGroup 6 0xc400b802b014605dc65a40a38062005c0518d3b0066351c2278451015a31cc0a481d5169d028e0188017015a31cc0158177029632d200bc02b01460a5c00b40a3803200340078019014e00ac0c18165087600cc0ba8dcb19ce112c6e680a31ce64d34253840b08ea374a051c3b122bd00763fb8813025e041a007c00f014e0066826802a801f00ac00780170146032c8d04017831e00740548019002e07bc3078102803b015c02a81e7003a03ea051c00f015a00c46398031196a00ac0c791b702922d3a007c1a9015a00ac0188033281605dc0518d47001e32d2051c0ad281606c482d85450146112c4b28824814702b40d4940b036200ac007c44f089611440ea81bf01c241340a480a3001e019c292850b192d075612991de837f112c2288dab170a2e04070904d0a16028c0078066836302b40158033192a05dc67c81b1258e458a0bbc0cb030605da0d8c149035f477c5be41a9815a058c0158813035206bc0c7832a835f0a843d941a98f9200aa0bbd009002e02a2056c1630056062405640e580e203940c49159001e3c2a0b1c02b07f2058a0bac7d702ea1f9c1b187f282eb1f5c1b4835b0ffd058e15684e282a7281c50d8a2310aa287a08aca5f14a229e45458a6d156228fa089d3110203130c00f40f3841e0aba078c0691c21036627b833d06bd02d62fc84f126a102b60388f0c813f1cec3cf849e8137075c09e8535058a360c55f817703d2471a022c1a7013e041c4a2809b139a0d9c0568045016a3b5c3d2867b1aba4bfc4c840b5953602b6016809b928a027c0228a0b0b2a041c04d8a7a813f2514022809f034e04542ca8a0b139a0e1c53d409f8096069c04f93e7222e4b1c1ac82d9008a29bc5168a84813f282c0df8a9b0f22011204dcaad082d02665d3815302b231ba044c90900e900b6306802d0afa0594016860d035a022404c810102063c2c02a80171e3a02a42e340998c0a02240b281ad023a02e2044c0d9005a2714079860b14ee05940d680890c1a19941b9893d03be457c902892518463a246214089815a18140168a7b01b2182c044804d138a29dc7cf902b14721c343c286150352152c7d08a74811300b43058a770c0a00b453d80d90112299c02689c51c8e13941748a78811300b44e28605005a29ec06c80890bf2292c7e78a788113036405680f3005a02d404d80890746026425085d106e608b43938fa9088a0f9404f40ad805a18342be402d822600b4302811d1c3100b6078816311ae0364302860d096602b41a284f7005a1e4c3ce8f130cfa1a8c0ba89e9263217947a881af1f520f6a0d7c605015a0d147238e3309f6049c0d789d682eb12cc05684f703b646244f0812b043217920b1c0f101b218140b184b31399058e0788113022a06b480b887e8227183400d89cb01e3058c06c80f10966183408a811282c7036407884b3036205d431886050c1a13dc0b1931906ea071c08e8535132e122409383d91622377417884ce82c712cc089c1ad020e068433f40f183d60754272817501b2181447a909b0f263c4c078931902c629bc9e78a5281e307ac0ba860511ea0d142d181b101b218340d688a301e206840898d0f14de19948a741eb81b218143068227022a06b445180f10342343c332833083ab05d430284f7023a387a0d8c605023a06c40ba85f90c0a3c9c25b41b182ea17e43028601132217fc88b8a84834f047425b41758c0a04740e3813d022a06b40968d0e822b0dd40d340f1834220b206cc0d90c1a296a06cc0d90c1a1814530860b14ba27040e3893914be03b62a88595269615dc0ef875b18261e34282861481b3183404a40d7823a045201ec03d02e63722068c49501e63c2c62b40c78bf24db49ac93508113077c2e1850880f713dc6854025930a4b1a00fd171091a123c06880d9080a007c247917101a20364246843100d2006c51f401fa2e2016408d84cb091a45c406880d9091e032c06b8057023618943108607018e00943be80ed003e007492a81eb03aa10c46c18b7b036221bc18085dd00f613dc55c4025a2e2035c06c8621018e181c30286250c221234068848f08620b540448b7b146a05d4093802520ea2752012c1270196035c06c927501a210c4059802509ba0582012cb7b1b0610c45c68b5518a638347108da5004a2a2c03d8ac70d3a03c40fe8201029e3c042ae417581ae03640ba8b55147d05d603381611c8e136c130858902ea13dc03d41758196035c06c8c7b030204e4a1c935b02ea1d92044c0d901a210c406581f30df2495422a943916f6022455084f71c3d07ce26e81611c3d07a63009142827b04f437740fb831e03ea0f2c6bd191d078696483491eee000a002c0051acd0776002845a83b3001447d41d7800a0f420e9c0051f4d074600281dc838f00144d541c3800a500a0dfc005063106d600283128347001415c419d800a1e520cdc0050b7d06660028dc4832b00146ed418b800a379a0bdc005136105ce00287ba82e3001445c416b800a3db20b3c0052009058600284ec82bb00149334157800a2b4a0a8c00528b9051e0028fe8828b001480e413d800a3702096c0051e4104a60028f5a823b001433c4117800a19ba086c005150d03f6002835481ef001441740f5800a273a069c005128d03060028acc816b001457740af800a2a3a056c00513ed02960028a0c813f)) (q (ReplayFast.packedGroup 6 0x2942023c047125e0232023c08d0b36008c54140438c0a01a40218165006206b402381271229011e021803113962a5c52f86a714f1010e083804314da04e498c8031223638cc52f8a970a2628fc5288607286a2a2a021ca090062297c0218107011a272c021821b14f204ec3dc4043808200c403386051412023427b89cb06be2a5a020c81b011900c653689cb0c1a00c468b8609152500c653c8a9700d218245498041266200c2020c08d0bf2139427d8a3f0b421f5482b8a5106d644940834033811a13dc82c403194f202340d6919100f500a6046895d09be2552011c0231c863e84108839d0b5200cc01891630082157c08f83fb03920ed42628243009e041408d80e700524c5412a82510106010c30885a90806474473a85290ee618cc18d8477175d010e02586dc805300cc02083fb1c863e8410883b50062013c07382430392047c2af802322c60e742d48029039a0a9c3628425089239d421a945f0c3602ea014c03300820fec7218fa104220ed42628fb3085200c402780e70236041412181c9023e008c8b183ef073a010c77f804b079600a2021c449089a485c21a402982f601bc11a841d190e31846008c7d00520f1c0178249232e31d2020c0331f42390c10880310ada172c1f7802304063bfc0bd860b049e0012018c03300460e747d08e430b5201741ef85630ac22ce498a80511d2600c2019c02300663e842a58e4300823ea402383e107ae15847d984e522c60704021802d022e114c52f40438086023486c81528063097c20f826304a20cbc0bd8005009619a47878030808f0104023803300463e8472182110ada14cc1ce84030c1615048af811700a637fc6f780e70752132c2294047806601040118e431f4208441ce8403072e49ec023856d0a66182c08b8dff1bde0ea48af8c0908a5011e7218fa10422008c1e2404180663e842af90fd023e16040118e430422152c0e0839d011a0104021804700a6038407380e3009e021430280550862139403289f513be13844f34065811a1804167942480ab02dc067819100fd014e72181c9073a020c3cb83ac808f3e842a580330046157c08f804306860232021c0470119010601181451f42047c2af80330a9602340208907121e240402189028083008c7d0811f0abe00cc2a5808d0082011e4d089a5135e2674021c4f110a901060208e431f42008c8ae855f006643f42a5861b005a2a2c04686010b4639046aa8dff0f361e4c29b875b1c563f8c573808d00862b74a408ada80873cdc7278b048083157c01180331f42152c04680410086281c4bf8a1f11c6286c79b860103e1010e08f855f004600cc7d0854b1c86070404686310086168c10e8047134226944d7899d0a2e170479b83eb1cc5011e2d18e430382180416886d680870234469890f1202240c30082d105ba3d5c79b404186820cdc19d88d2807f390c0e58fa1042203a407580530101008e722839d0b5201042c5858d004612a478c40238082008c7228e4300fa0b9401f8e4305ca072c722839d1f4216a4002860b056643341ef8fef0069010672181cb008203a402940419c8616a42c782e51f4214fc7228051086e008c722807d1f4214fc019805121fa123401f80050ba2457c22180d6807f3e8430d8dc88047390c0e58e4500663e841ce803f0abe0fec87e861b072a03a4011823105ca0cbc09a89cb14be0344083403f9f4200fc2a080e90b52390c1ce8fa1039600fc02982310a7e163a01fce4303963e84108839d0ada0f7c1eb80408067390c7d08211073a16a4019803f1c8a072c307860900a215b495d83df008303a411882c305ca0eb4035832e807f18247218fa1042200fc8b1860f263e15b201fce431f42183c65740338c1200cc7d4860d0cee012c0a183cb194900ce3048e451c860b94306807d000900c6032810680570f7c5b34019837238ba007d04d28d6003c00c8046803b109c0494019a2260ccc007946b0032413400e816700ee055465b401da226453402f832f0922161c04983bc801f0064199911300e2038c72e813f09b2003c04588e11592124411691db0712109c011832923c60a5c0ee80030c5a072c03c400f80e2038c09f946b0666007494a800e803b01c4071813f003a00b41bf401da8d6444c8f1833300e2038c09f8003003212340e3818b00d22d9a00cd46b0666444c05586f90af601c40718023027e16148f180030032007430e8665022d00766fd818a803351ac1999113015601c407181411f0e136a00bc071027e022c4708ac9089a4a5441d90ab0c59003e8db8019283a456402b8055019e0334001810700ca3eec01680170e16079c10f800f07662dd46b4823b11ad005e016806500060c24194858b01ca0b8c0078237119623e41b68016803341348db8107001e005c5cb80ff123d005e5ba815519cd003e6198daf02de337a000c019009600ac8af82d50956005c007802b22be00c400e8273007e010402180331a4a000411c8235035d00c63078e74803b005c015800f051600cc6b884ab22bd003e018800f234a00ac0c480170152007405140a98062003c8d2802b031e0624649814916e9028e0198c9502922df2018c02b001e005c0c1803319f2063c673801d8fba434c3f4860b06d220d200bc02b22be00c401580330956351a007c031002e028c0b1800f015a31cc053801c8147) (ReplayFast.packedGroup 6 0x38bc65c810903ee0bfc90986e101be1a5c63780f9027201ee4e881952692270a00cc60500d212f402380250c2200f403d81790316076411a92c71f7a0b541bf89c504e6335460e8109003238bc6c1829725ce253a03dc107025a06840ac818b03b229fc4e291170dd61fc201ec1070e420df49d6816c804b181403e807b023606cc06590f722de03bc0d681650f6e3a8c03484bd00fe010401e8025080e0dea03fc0b1053e09e448f407d80f6046c0d980cb21ee45bc07781ad02ca3a8c079860504ce011c034804100b609e414f803080f743dc08d916f01de06b40b28ea300f603cc13380410c0a011c02d8329257206f203dc6050f6e01a4080862f0a860b9a007c00f051101e62b38e0f1c4501de03191f080eb119433b40519a9218344c9857d006a01444c981ad132600d43068f0b023a0a22038cbdb16cd01be7fe80b880db285c06089db01b22b3a032c169020d018625c857a80bb31ec0a78b5e80a704742bd404f8972000c90c4045820e00d47fe80b90c123c2a00dc01b00d100ee08591cd0786126c25d4035a09a041c0d68035023a01d201ac035035a18141be81e2806b041c0d6802d00d201d2019c069287233bc6c1400380060c2c019811d1b51000e08e8003004a10cc1a4812300070d240068035222e089c19492c900760dc40019113009d00d60228349044e0ca4964820d23c6012494387e504ae013c1b881390596036c01a805e809f041c9568288808b0d24022820d25924a1c3f2857a808b0d240069117044e0ca49648003009200ec1b881070df2444c0308693051100ee016835906fe011409c82d902d6262c53480b5021900764dc811c802f005c00e804102ca3d3414488e100e9007600b902121d60c44302801d002e4084875830908fa013c01d828303da1bf2027c01d002e4084875830906220354a2986090242328c5c58349053500ee2d8803d009e0b7c89b401d802e4084875831106123d5423e842708362e74302803b009e01040b2801c809f00f405e834921e20dea01ec00320c20dea01dc47d084e106c14290e4802f3d540298065007a005c5c580870c0a041c144807507da479c6514017809e014c03286050076041c1448075088e4a6c7258ffd01d20b8c00b403b809e01940b28605001a392c020803b07a601749f3805e80bb0dec01493ae807700340b28e4b00820c143029105090e45d405e80cf0322182402f802903c204cc09b911506f600ec050404f807a014c032860507de11ec23c830700de18140258107051201d41f68ffd194500f602980650c0a049428383dd00da11ec74a8307007a013c1bd805d0389013e029800d00ca181403683dd08f60c1c038803d024a36cc0278e950a0e360c1b8862d035601dc2158079250605c470f407986e20c841e48cbc80ef0dc403b832109860eac04d40779b9216740b9403d86fe1a5401e407180ca0f74036847b060e0fbc302806f884e012c103406d891a014c8ec805707ba45d4a21857a803b00741444065801a0194083804100da42a4853848680db0c2c0e8806d0d2a0dea036c5b108f60fbc1b88e9906924b2487f8449017a0124098808280cb014c0b2828900ea022422680cf00e20a5485484870d123ea401e80e9028101761118e3e80ab02fc0618b4480a7187c08e403b9d0e0ebc01d4043809606b4021405181c64f72023c0691b91010e0cd806f0096010c083916301c601b2021c06f0f6e012c083819b22c60792020c04100a2014c02382c506b201a40eb8d8325b2015401882b111ae3b5c3d2867b09ee0174474935112ce17bc25b80430c0e23c202ec60f0c1223c407681a680ab0b140a68d82808f041c1b88041008d014e028810700a60dc4052405380820042028c041062a011e034802080873b5c3d386db0f521d6c79c81df1d76177417b849b04790106302802d023a0082019c0330e2606840b281ad023a343a019c04b05f500c6016800d129211c406940299efa106c02f40238b261322000c00117c1003653c800d005204ac04684f10046068404f86a502bd008e0118041005a2a5a011c00d13960dac014808d09e24102006c00d0c1a041c0258023001a041c01880330c1e2a2c08b804306664ae406287a31aa9010e549808d210e1e4c7158f3b152d00ce011883e806300a4266819c80471824006c10700521334046806709d200c40068a5f14a24aa477d879d279a2a0c011860b022900c654b8067005202342748a5f228611a42ff804b1506206c1a2888a805329b47d48029020e01440188033011a011c0218a930bf2014c31e879d0cfa1e4c73289cb0f721c7c50f405380a200cc0148047011a010c54985f91396226c3228a2880a300a453c802d020e010c0468047152617e427b863d0f3a19f43c98e2b0062272c834871f15cd00a601880670062297c03287990e9e0144021808d008e29b454985f90062272c3e68029022e015427984df00a601dc518805d1c6501de0218d09152500a6028800d036a00a2032c051008602340238a930bf240bc31f833d13f501762598eb105da0f6202ac04315261f8c4e5405380862a4c4e58add0dda286a014c043011a011c54989cb00aa00a4029838713f5015604680470062272c50f838712c5014e021808d008e2a4c4e5802909be0e1c50d405194da010c5498031011a449452f8a3f09be))) (q (q (ReplayFast.packedGroup 6 0xb400484e500ce183c4e2804d14fe031c53b401380260004005802d0cee05e2009c001001600b433b8003001213940b2804b008244b402f801d001e4a7494a807105ca109c29d85310b9a01e2007c02d0cee000c00881d709a212da005c001023a000402880710016002401481d308522e4465281491a1d002e0008051001e05e4007800100a2005c0c68013003e2d9c6ee800b1791004e00b8009014e0274246853d001e0004028800916ce4904014829308fa004c24284030842473c1ef8d8300aa343c7118def1bfe043c1008830802f008c004800100a2003c00c801f16ce4ab48af8ddd0c1a005c25593d31791008e0048001001e006400f849109b2059402181970082401c01290f500450096004800100a22d9c248804302ca065c0209007002e0dec11186951cd21d0c1e982c11c7e152403c401980121234007802500120004028805f003a010c5b380e9084e4d1c2e6801900f10096004800100a2003c02f801d00860084803802380462f241bd8ddc8047182c03c401f891a002200ec48b08422d9a00cc2b30b5214c42958caf0055002e04581d1126100260058001003e002402880671326000c031818b00090026000801d0032008c004401d803a19da011c5e725663ddc071800324be4b7200fc001003e0064005804b001200040288a7b00ce264c00181390c1e19dc90c80eb00ae4334188819508b90066005800900020064028806702722f0c0ca8e1e8033008c00080190016018c03a806723e201c2011c001003f04745c540198002014a005c0090002041c00580190af6038c8268677005a4f740ad4019820e0024007904d051202e40719466801f000408e400b8012041c0009113001604743e3876b0511002e0049113020e00040058dc900c200dc0019299209a013c92392b307e60e7c02c80571e3205642b78400801700240008677005a12e2004c0350002002408e807280130004004811d01323722004c04b000200241a4811d00a2179c03b8b8a8013059402092cc80031824302802300960064007806705c20024034801f023618bc3038001004e4ba40058161007e0092005ce17001651f470640278046012c007860500d20b8400f86070c5e457c03390fd0236003c30280690046012c170862f0072059400c861100761814034801908ce002c70b84dd02ad002e2828e1e8003008c025800f0c0a002403482e1003e181c317811b1d46457c17280670032184401790fd1b0600e401e846f08da36a469484531c3200040058111004e41fa01ec165007737dc6258c991c12037c01d4039a1d602da017c0230096003c302800900d20b8400f8607023618bc17280191c66017c7218025a19e06ca004d15f0046012c3028019004a00bc01c803d0012008434a837b032500f601c802f001e008c0258067004a181c03882e105ca108421390eb0a6251e4246862e807300bc01180250032017c719848d08fa0b6a017c0250032357a012c60500d1008e00c8034803711540364019801e006401680690646006c01284f709d6024401181070386051a012c00f003200b403486090049006e0078019005a01a430386090666006c012c067035a011200dc02d00361efc0488095024e3b8c11287a50d42057c0968023827200e200dc02d024e1e4c3ce8f131c561a8c0af81a1020e04e47848a65231229ca00cc019001e479c308804305aa0b9407e8235003618140348097179212f43178dd51b1a34843038111269a02c46a281b7153d006e302800f01fa088c8f3804300320b9403486090c5e181c00d80230236060411785b71d465112011c0fd00d2019c5c5804305ca008c0dd82da8047088c02182db248212441d590071ba1006e0d6803c8033003c8f384c31a3a046424682d505ca0064011800f091e1d14261801f08ca184400d8c531a1636946f6803d005e188406480671c4206940cf40238032003c68e82e5091a130c08c848f23ce0c8c30e8621077e37b46938e210a5e14744e34019801e131c261801f0232119400d801900de041a00cc067003204e40ca40199a3a0b94246848f08ca049c19980fd0046006403585ab010a391c60394530e5d008e27b84f5034627ec2aa808e80332edc67086fd0861005e27d847c8027109c23e400f804a0064009802d0046139403480470c12457c02d800f002e019a007c00f020d005e746812722be00b403492b9027200c42de8017258e04f429a8f17076d005e00b807080b70194004804a804718243128ca28027004c30280468027006430f8605002600640128151007a16e40ac814b00b608d402182f90c22182430386250c46019c8af81cf021e412c0d28f0902d61ea43d387a50ec21b6c71e867b062e029407b80f502ba04a4057810d05a60bd401180dd03e9004e02d8019008603cc0128cad0c0a182430386250c4605448af80131a0a412c6888c1d093201ec19e8f2a80f7029407a82d3015e1dec28d810c803300643028069004a343a00cc605008e01ec0a8807d0c0a011c0aa814b003201a40128ca50c12019c7d480711eee2e4203ec159029601f47718609002501f6441803880f70064025860500d212f495c82e721aa3bf430280470c22009425e801900fa052c02592b9006216f407a834511ae18249f3807b138101f602592b9006216f417390d505aa05940348c1d19aa) (ReplayFast.packedGroup 3 0x5fc0098003001e43e48a586d5094a018c95c8032801f00240008013000619dc005800f00ce183c00a931122de0b341c6400f8016004c09c8001000600240bf81810cee4c448b782cd071a00540cc800f0b9a3b32009c013001600240bf818102fa012c0b280010cee43e4089914b00c600848b790e71ef21a2c02480b31792079c5f1401380020144005800902fe05f433b8013287212b4229801a8027000400493110002002c004817f02fa19dc8d981651b060e3435f84b4801706b4004c0010016000c01686770026002401a80170646062c6e440178012041c000800b005a19dc82680b8801300040098a7b0016)) (q (ReplayFast.packedGroup 2 0x246402e860f2911001e00580090022061c00081852622059433b8e1118ae2fe470c85191602001c35f8dfe80230004007800300a2002c0088bc92682196c23380f08023000433b8ddc8007002c0b280010cee0024001929d008243a401884b70022075c8a78d83056216540b885531d61003e00580010012) (q (ReplayFast.packedGroup 1 0x74487a860b290e43a42b68b008007000ca3e8008800700248d9800921ee003c00180010cee0084005804b00220dec111800721f2439c031800504ce) (ReplayFast.packedGroup 0 0x340008009000606b408e90f722de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29717 : (runProg 6 (evenMask 217) (s29717,get4 s29717 0) p29717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s29717 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4421 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R (R Z5513 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z7178,Z1919,Z1919⟩,⟨(R u57 Z2953 57),(R Z7832 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z258,(R Z4954 u91 91),Z258,Z258⟩,⟨Z1153,(R (R Z5638 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2079 u120 120),Z7349,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3341⟩,⟨⟨(R Z544 u91 91),(R Z5144 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1419 u32 32),Z5855,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2391 106),(R Z7478 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3637⟩,⟨⟨Z734,(R (R Z5340 u32 32) u96 96),Z734,Z734⟩,⟨Z1659,(R (R Z6871 u47 47) u111 111),Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R (R Z7685 u47 47) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4451 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z5559 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,(R (R Z7224 u47 47) u111 111),Z1961,Z1961⟩,⟨(R u123 Z3086 123),(R Z7851 u64 64),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z317,(R (R (R Z4987 u32 32) u96 96) u120 120),Z317,Z317⟩,⟨Z1177,(R Z5656 u112 112),Z1177,Z1177⟩,⟨(R (R Z2214 u47 47) u59 59),(R Z7394 u64 64),(R (R Z2214 u47 47) u59 59),(R (R Z2214 u47 47) u59 59)⟩,Z3452⟩,⟨⟨(R u68 Z589 68),(R Z5210 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R Z6763 u64 64),Z1475,Z1475⟩,⟨Z2582,(R Z7538 u64 64),Z2582,Z2582⟩,Z3692⟩,⟨⟨(R u14 Z762 14),(R Z5386 u120 120),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1765,(R (R Z6914 u47 47) u111 111),Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R (R Z7727 u47 47) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4528 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R (R Z5595 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2001 u47 47),(R (R Z7275 u47 47) u111 111),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z347 4),Z5044,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,Z5695,Z1211,Z1211⟩,⟨(R u106 Z2270 106),Z7430,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3534⟩,⟨⟨(R Z647 u78 78),(R (R Z5242 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1518,(R (R Z6790 u47 47) u111 111),Z1518,Z1518⟩,⟨(R u123 Z2647 123),Z7601,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3759⟩,⟨⟨Z864,(R (R (R Z5434 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6944,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),(R Z7762 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4719 u120 120),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1120,(R (R Z5622 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2032,Z7297,Z2032,Z2032⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5108 u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1326 74),(R Z5797 u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7451,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3581⟩,⟨⟨(R u14 Z676 14),(R Z5278 u112 112),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1567,Z6834,Z1567,Z1567⟩,⟨Z2695,(R (R Z7649 u47 47) u111 111),Z2695,Z2695⟩,Z3799⟩,⟨⟨Z938,(R Z5461 u91 91),Z938,Z938⟩,⟨(R u68 Z1864 68),(R (R Z7006 u47 47) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2881 u64 64),Z7803,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4428 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,(R Z7187 u64 64),Z1939,Z1939⟩,⟨(R u123 (R u121 Z3028 121) 123),(R Z7836 u64 64),(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4961 u91 91),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1160,(R (R Z5642 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z7356,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u4 Z554 4),(R (R Z5174 u112 112) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5985,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2469,Z7484,Z2469,Z2469⟩,Z3644⟩,⟨⟨Z742,(R (R (R Z5345 u32 32) u96 96) u112 112),Z742,Z742⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z6878 u47 47) u111 111),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u117 Z2744 117),(R Z7696 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4457 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z7243,Z1965,Z1965⟩,Z3096⟩,⟨⟨Z328,Z4991,Z328,Z328⟩,⟨Z1181,(R Z5673 u112 112),Z1181,Z1181⟩,⟨(R u123 Z2225 123),Z7403,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3471⟩,⟨⟨(R u14 Z602 14),Z5223,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6769,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2599,(R (R (R Z7565 u47 47) u64 64) u111 111),Z2599,Z2599⟩,Z3722⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5397 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1789,Z6922,Z1789,Z1789⟩,⟨(R u117 Z2785 117),(R (R (R Z7731 u47 47) u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4544,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z5600 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2009,Z7281,Z2009,Z2009⟩,Z3199⟩,⟨⟨(R u68 Z361 68),Z5059,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5705,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2284 106),Z7435,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3545⟩,⟨⟨(R u14 Z654 14),(R (R Z5246 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1531,Z6802,Z1531,Z1531⟩,⟨(R u123 Z2659 123),(R (R Z7620 u47 47) u111 111),(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3763⟩,⟨⟨Z897,(R (R (R Z5438 u32 32) u91 91) u96 96),Z897,Z897⟩,⟨(R u4 Z1834 4),Z6967,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4930 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5626 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2040,Z7303,Z2040,Z2040⟩,(R u123 Z3255 123)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z5118 u32 32) u96 96),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1343,(R Z5817 u112 112),Z1343,Z1343⟩,⟨Z2351,Z7459,Z2351,Z2351⟩,Z3586⟩,⟨⟨Z707,Z5289,Z707,Z707⟩,⟨Z1571,Z6842,Z1571,Z1571⟩,⟨(R Z2714 u120 120),(R (R Z7657 u47 47) u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3809⟩,⟨⟨Z966,(R Z5485 u91 91),Z966,Z966⟩,⟨(R u53 Z1879 53),Z7023,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2885 u64 64),Z7810,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4437 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5521,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1947,Z7193,Z1947,Z1947⟩,⟨Z3052,(R (R (R Z7841 u47 47) u64 64) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z281,(R Z4975 u120 120),Z281,Z281⟩,⟨Z1165,(R (R Z5646 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z7361 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z3386⟩,⟨⟨(R u4 Z566 4),(R Z5188 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z6705 u47 47) u64 64) u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7488 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3671⟩,⟨⟨(R Z753 u111 111),(R (R Z5349 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1735,(R (R (R Z6882 u47 47) u64 64) u111 111),Z1735,Z1735⟩,⟨Z2753,(R (R Z7715 u47 47) u111 111),Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4464 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5583 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z7247 u64 64),Z1972,Z1972⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z333,(R Z5022 u112 112),Z333,Z333⟩,⟨Z1186,Z5684,Z1186,Z1186⟩,⟨Z2247,Z7414,Z2247,Z2247⟩,Z3491⟩,⟨⟨Z637,Z5229,Z637,Z637⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z6776 u47 47) u111 111),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7575 u47 47) u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3733⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5413 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1808,(R Z6931 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2789 117),Z7739,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4608 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1108,Z1108⟩,⟨Z2022,(R (R Z7287 u47 47) u111 111),Z2022,Z2022⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u68 Z371 68),(R (R Z5075 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z5725 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u47 47),(R (R Z7441 u47 47) u111 111),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3564⟩,⟨⟨(R u14 Z661 14),Z5252,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6816,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2671,(R Z7629 u64 64),Z2671,Z2671⟩,Z3780⟩,⟨⟨(R Z911 u66 66),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1848 68),Z6978,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),(R Z7786 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4938,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R (R Z5630 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2052,(R Z7319 u64 64),Z2052,Z2052⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z503,(R (R Z5122 u32 32) u96 96),Z503,Z503⟩,⟨Z1353,(R Z5833 u120 120),Z1353,Z1353⟩,⟨(R u14 Z2358 14),Z7464,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3594⟩,⟨⟨Z713,(R Z5303 u120 120),Z713,Z713⟩,⟨Z1593,Z6846,Z1593,Z1593⟩,⟨(R u53 Z2721 53),(R (R Z7670 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3828⟩,⟨⟨Z970,(R (R Z5492 u91 91) u112 112),Z970,Z970⟩,⟨(R u117 Z1903 117),(R (R Z7028 u47 47) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),(R Z7817 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4355 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5535 u112 112),Z1023,Z1023⟩,⟨Z1951,(R (R Z7199 u47 47) u111 111),Z1951,Z1951⟩,⟨(R (R Z3075 u59 59) u64 64),(R (R (R Z7847 u47 47) u64 64) u111 111),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨Z306,(R (R Z4983 u32 32) u96 96),Z306,Z306⟩,⟨Z1173,(R (R Z5650 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2193,(R Z7387 u64 64),Z2193,Z2193⟩,Z3425⟩,⟨⟨(R u68 Z581 68),Z5200,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R (R Z6728 u47 47) u111 111),Z1470,Z1470⟩,⟨Z2560,(R (R Z7519 u47 47) u111 111),Z2560,Z2560⟩,Z3683⟩,⟨⟨(R Z757 u111 111),(R Z5356 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u106 Z1746 106),Z6904,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2757 53),(R Z7722 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4472,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1088,Z1088⟩,⟨Z1976,(R Z7264 u64 64),Z1976,Z1976⟩,Z3158⟩,⟨⟨(R u4 Z340 4),(R Z5036 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R (R Z5689 u112 112) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2264 u42 42),(R Z7422 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3503⟩,⟨⟨Z641,(R (R Z5238 u32 32) u96 96),Z641,Z641⟩,⟨(R u14 Z1508 14),Z6783,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2634 u59 59),Z7593,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R (R Z5424 u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z6940,Z1816,Z1816⟩,⟨(R u53 Z2808 53),Z7755,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4679 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R (R Z5617 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2027 u111 111),(R Z7292 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z5090 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R Z5736 u112 112),Z1310,Z1310⟩,⟨Z2330,Z7447,Z2330,Z2330⟩,Z3572⟩,⟨⟨(R u14 Z668 14),Z5262,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1553,Z6823,Z1553,Z1553⟩,⟨Z2678,Z7641,Z2678,Z2678⟩,Z3787⟩,⟨⟨(R Z916 u66 66),(R Z5452 u91 91),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1857 68),(R (R Z6989 u47 47) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2869,(R Z7793 u64 64),Z2869,Z2869⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4944,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1137,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1137,Z1137⟩,⟨Z2057,(R (R Z7340 u47 47) u111 111),Z2057,Z2057⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z518,(R (R Z5126 u32 32) u96 96),Z518,Z518⟩,⟨Z1394,(R (R Z5843 u112 112) u120 120),Z1394,Z1394⟩,⟨(R u14 Z2368 14),(R (R Z7471 u47 47) u111 111),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3610⟩,⟨⟨Z722,(R (R Z5327 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6860 u47 47) u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z7678,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3833⟩,⟨⟨(R u4 Z980 4),(R Z5508 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),(R (R Z7824 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4423 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z7179,Z1924,Z1924⟩,⟨(R u57 Z2955 57),Z7833,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z264,(R Z4957 u91 91),Z264,Z264⟩,⟨Z1155,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1155,Z1155⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7350 u47 47) u111 111),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3352⟩,⟨⟨(R Z545 u91 91),(R Z5161 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1420 u32 32),Z5860,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z7480 u47 47) u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3639⟩,⟨⟨Z736,(R (R Z5341 u32 32) u96 96),Z736,Z736⟩,⟨(R u1 Z1663 1),(R Z6873 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),(R (R (R Z7686 u47 47) u64 64) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z4453 u32 32) u96 96) u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u117 Z1053 117),(R Z5562 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,(R Z7226 u64 64),Z1962,Z1962⟩,⟨(R u123 Z3087 123),(R (R (R Z7852 u47 47) u64 64) u111 111),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z322,(R (R Z4988 u32 32) u96 96),Z322,Z322⟩,⟨Z1178,Z5657,Z1178,Z1178⟩,⟨(R (R Z2215 u47 47) u59 59),(R (R Z7395 u47 47) u111 111),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,Z3456⟩,⟨⟨(R u68 Z590 68),(R (R Z5215 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z6764,Z1476,Z1476⟩,⟨Z2583,Z7542,Z2583,Z2583⟩,Z3716⟩,⟨⟨(R u14 Z771 14),(R Z5390 u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1782,(R Z6916 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2762 53),Z7728,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4532,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,(R (R Z5596 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2002 u47 47),(R Z7277 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z351 4),Z5045,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),Z5699,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2271 106),(R (R Z7431 u47 47) u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3538⟩,⟨⟨(R Z648 u78 78),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u14 Z1519 14),Z6791,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u123 Z2648 123),(R (R Z7602 u47 47) u111 111),(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3760⟩,⟨⟨Z882,(R (R (R Z5435 u32 32) u91 91) u96 96),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z6945 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R (R Z7763 u47 47) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4112⟩⟩,⟨⟨⟨Z175,Z4732,Z175,Z175⟩,⟨Z1121,(R (R Z5623 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2033,Z7298,Z2033,Z2033⟩,(R u123 Z3242 123)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5111 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1328 74),(R (R Z5798 u112 112) u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7452 u64 64),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3582⟩,⟨⟨(R u14 (R Z677 u10 10) 14),(R Z5281 u120 120),(R u14 (R Z677 u10 10) 14),(R u14 (R Z677 u10 10) 14)⟩,⟨Z1568,Z6835,Z1568,Z1568⟩,⟨Z2706,(R Z7651 u64 64),Z2706,Z2706⟩,Z3801⟩,⟨⟨Z940,(R (R Z5474 u91 91) u112 112),Z940,Z940⟩,⟨Z1871,(R Z7008 u64 64),Z1871,Z1871⟩,⟨Z2882,(R (R Z7805 u47 47) u111 111),Z2882,Z2882⟩,(R (R Z4261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4433 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z7189,Z1942,Z1942⟩,⟨(R u123 (R u121 Z3036 121) 123),(R (R Z7837 u47 47) u111 111),(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R Z277 u66 66),(R Z4963 u91 91),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1161,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1161,Z1161⟩,⟨(R u106 Z2173 106),Z7357,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3359⟩,⟨⟨(R u4 Z555 4),(R Z5176 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6357,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2472,(R Z7485 u64 64),Z2472,Z2472⟩,Z3645⟩,⟨⟨Z743,(R (R Z5346 u32 32) u96 96),Z743,Z743⟩,⟨Z1712,Z6879,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R (R Z7702 u47 47) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4459 u32 32) u96 96),Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5570 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z7244,Z1966,Z1966⟩,Z3097⟩,⟨⟨Z329,(R Z4995 u112 112),Z329,Z329⟩,⟨Z1182,(R Z5680 u112 112),Z1182,Z1182⟩,⟨(R u123 Z2235 123),(R (R Z7408 u47 47) u111 111),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3472⟩,⟨⟨(R u14 Z603 14),Z5226,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6773,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7566 u64 64),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3725⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5399 u112 112) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1799,Z6923,Z1799,Z1799⟩,⟨(R u117 Z2786 117),(R Z7732 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4548,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1104,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1104,Z1104⟩,⟨Z2010,(R Z7282 u64 64),Z2010,Z2010⟩,Z3200⟩,⟨⟨(R u68 Z365 68),(R (R Z5060 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5707,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2293 u112 112),Z7438,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3547⟩,⟨⟨(R u14 Z655 14),Z5247,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1533,(R (R Z6803 u47 47) u111 111),Z1533,Z1533⟩,⟨Z2666,(R Z7622 u64 64),Z2666,Z2666⟩,Z3775⟩,⟨⟨Z899,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z899,Z899⟩,⟨(R u4 Z1836 4),(R (R Z6968 u47 47) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2844 117),(R (R Z7779 u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4932,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R (R Z5627 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2044,(R (R Z7304 u47 47) u111 111),Z2044,Z2044⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z5119 u32 32) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1346,(R Z5818 u112 112),Z1346,Z1346⟩,⟨(R u14 Z2352 14),(R Z7460 u64 64),(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3589⟩,⟨⟨Z708,(R Z5293 u112 112),Z708,Z708⟩,⟨Z1572,Z6843,Z1572,Z1572⟩,⟨(R Z2715 u120 120),Z7658,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3823⟩,⟨⟨(R Z967 u91 91),(R (R Z5488 u91 91) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z7024 u47 47) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),(R (R Z7812 u47 47) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4439 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5525 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,Z7195,Z1948,Z1948⟩,⟨Z3072,(R Z7842 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z301,(R (R Z4979 u32 32) u96 96),Z301,Z301⟩,⟨Z1167,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1167,Z1167⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R Z7367 u47 47) u111 111),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,Z3388⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z5194,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1446 u96 96),Z6716,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7503,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3672⟩,⟨⟨(R Z754 u111 111),(R (R Z5350 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1736 u42 42),(R Z6883 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2754 53),Z7719,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5587 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R (R Z7254 u47 47) u111 111),Z1973,Z1973⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z334,(R Z5029 u112 112),Z334,Z334⟩,⟨Z1192,Z5685,Z1192,Z1192⟩,⟨Z2248,Z7417,Z2248,Z2248⟩,Z3493⟩,⟨⟨Z638,Z5230,Z638,Z638⟩,⟨Z1500,(R Z6778 u64 64),Z1500,Z1500⟩,⟨Z2613,Z7576,Z2613,Z2613⟩,Z3735⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1813,Z6933,Z1813,Z1813⟩,⟨(R Z2805 u120 120),Z7744,(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4624 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R Z5605 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R Z7289 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u68 Z372 68),(R Z5084 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u47 47),Z7442,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3566⟩,⟨⟨(R u14 Z662 14),Z5253,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6817 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2672,(R (R Z7630 u47 47) u111 111),Z2672,Z2672⟩,Z3782⟩,⟨⟨(R Z913 u66 66),(R (R Z5447 u91 91) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1851 68),(R (R Z6979 u47 47) u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2848 117),(R (R Z7788 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4179⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4939 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R (R Z5631 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2053,(R (R Z7329 u47 47) u111 111),Z2053,Z2053⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z512,(R (R (R Z5123 u32 32) u96 96) u120 120),Z512,Z512⟩,⟨Z1358,Z5835,Z1358,Z1358⟩,⟨Z2362,(R (R Z7465 u47 47) u111 111),Z2362,Z2362⟩,Z3595⟩,⟨⟨Z716,Z5304,Z716,Z716⟩,⟨Z1594,(R Z6847 u64 64),Z1594,Z1594⟩,⟨(R u53 Z2724 53),(R (R Z7675 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3829⟩,⟨⟨(R u4 Z973 4),(R (R Z5493 u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R (R Z7031 u47 47) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),Z7819,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4445 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5538 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z7200,Z1952,Z1952⟩,⟨(R u123 Z3083 123),(R Z7848 u64 64),(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨Z310,(R (R (R Z4984 u32 32) u96 96) u112 112),Z310,Z310⟩,⟨Z1174,(R (R Z5651 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2198,(R (R Z7389 u47 47) u111 111),Z2198,Z2198⟩,Z3427⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z5202,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1471,(R Z6730 u64 64),Z1471,Z1471⟩,⟨Z2575,Z7522,Z2575,Z2575⟩,Z3684⟩,⟨⟨Z758,(R Z5366 u112 112),Z758,Z758⟩,⟨Z1750,Z6905,Z1750,Z1750⟩,⟨(R u53 Z2758 53),Z7723,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4499 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R Z5592 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1977,(R (R Z7269 u47 47) u111 111),Z1977,Z1977⟩,Z3175⟩,⟨⟨(R u4 Z341 4),(R Z5037 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),(R Z5691 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2266 u42 42),Z7423,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3505⟩,⟨⟨Z644,(R (R Z5239 u32 32) u96 96),Z644,Z644⟩,⟨Z1509,Z6787,Z1509,Z1509⟩,⟨(R Z2635 u59 59),(R (R Z7594 u47 47) u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3741⟩,⟨⟨(R u65 Z843 65),(R Z5428 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z6941,Z1817,Z1817⟩,⟨(R u53 Z2809 53),(R (R Z7756 u47 47) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4692,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1117,Z1117⟩,⟨(R Z2028 u111 111),Z7293,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z5097 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u10 10),(R Z5743 u120 120),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7448,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3575⟩,⟨⟨(R u14 Z672 14),Z5263,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1564,Z6825,Z1564,Z1564⟩,⟨Z2679,Z7643,Z2679,Z2679⟩,Z3789⟩,⟨⟨Z917,(R Z5455 u91 91),Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R Z6998 u47 47) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2871,(R (R Z7794 u47 47) u111 111),Z2871,Z2871⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R Z4948 u120 120),Z225,Z225⟩,⟨Z1138,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1138,Z1138⟩,⟨Z2060,(R Z7342 u64 64),Z2060,Z2060⟩,Z3331⟩,⟨⟨(R Z540 u91 91),(R Z5131 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1398,(R Z5845 u112 112),Z1398,Z1398⟩,⟨(R u106 Z2379 106),Z7475,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3613⟩,⟨⟨(R Z728 u47 47),Z5332,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6862 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R (R Z7679 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3835⟩,⟨⟨(R u4 Z982 4),(R (R Z5509 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R Z7036 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2948 57),(R (R Z7827 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4396 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4425 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z5515 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z7182,Z1935,Z1935⟩,⟨(R u123 (R u121 Z3026 121) 123),(R (R Z7834 u47 47) u111 111),(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨Z270,(R (R Z4959 u91 91) u112 112),Z270,Z270⟩,⟨Z1157,(R (R Z5640 u32 32) u96 96),Z1157,Z1157⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7352 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3353⟩,⟨⟨Z546,(R Z5165 u112 112),Z546,Z546⟩,⟨Z1435,(R Z5865 u120 120),Z1435,Z1435⟩,⟨Z2465,(R Z7482 u64 64),Z2465,Z2465⟩,Z3641⟩,⟨⟨Z737,(R (R Z5343 u32 32) u96 96),Z737,Z737⟩,⟨(R u65 Z1689 65),(R (R Z6875 u47 47) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R Z7687 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z5564,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z7229,Z1963,Z1963⟩,(R u123 Z3088 123)⟩,⟨⟨Z323,(R (R Z4989 u32 32) u96 96),Z323,Z323⟩,⟨Z1179,Z5660,Z1179,Z1179⟩,⟨(R u123 Z2223 123),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3458⟩,⟨⟨(R u68 Z592 68),(R Z5220 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,Z6767,Z1481,Z1481⟩,⟨Z2585,(R (R Z7549 u47 47) u111 111),Z2585,Z2585⟩,Z3719⟩,⟨⟨(R u14 Z773 14),(R Z5393 u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1787,Z6917,Z1787,Z1787⟩,⟨(R u53 Z2763 53),(R Z7729 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4539 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R (R Z5597 u32 32) u96 96),Z1101,Z1101⟩,⟨(R Z2003 u47 47),Z7279,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3183⟩,⟨⟨(R u4 Z352 4),Z5048,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5703 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2272 106),Z7432,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3540⟩,⟨⟨(R Z649 u78 78),(R (R Z5244 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u14 Z1520 14),(R Z6792 u64 64),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2649,(R Z7604 u64 64),Z2649,Z2649⟩,Z3761⟩,⟨⟨Z885,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z885,Z885⟩,⟨(R u4 Z1831 4),Z6965,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),Z7764,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4908 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,(R (R Z5624 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2036,Z7301,Z2036,Z2036⟩,(R u123 Z3244 123)⟩,⟨⟨(R u65 Z424 65),(R (R Z5115 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1331 74),(R Z5800 u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2348,Z7457,Z2348,Z2348⟩,Z3583⟩,⟨⟨Z705,Z5282,Z705,Z705⟩,⟨Z1569,(R Z6838 u64 64),Z1569,Z1569⟩,⟨Z2707,Z7652,Z2707,Z2707⟩,Z3803⟩,⟨⟨Z956,(R (R Z5481 u91 91) u112 112),Z956,Z956⟩,⟨(R u53 Z1874 53),(R (R Z7019 u47 47) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2883 u64 64),Z7806,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4435 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z7190,Z1945,Z1945⟩,⟨(R u123 (R u121 Z3037 121) 123),(R Z7839 u64 64),(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4966 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1163,(R (R Z5644 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7358,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,Z3382⟩,⟨⟨(R u4 Z563 4),(R Z5177 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6449,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7486 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3647⟩,⟨⟨Z745,(R (R Z5347 u32 32) u96 96),Z745,Z745⟩,⟨Z1724,(R Z6880 u64 64),Z1724,Z1724⟩,⟨(R u117 Z2751 117),(R Z7704 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5571 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,(R (R Z7245 u47 47) u111 111),Z1970,Z1970⟩,Z3098⟩,⟨⟨Z330,Z4996,Z330,Z330⟩,⟨Z1183,Z5682,Z1183,Z1183⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7410 u64 64),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3488⟩,⟨⟨(R u14 Z609 14),Z5227,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1497 u125 125),Z6774,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7568,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3727⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5401 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1802,(R (R Z6929 u47 47) u111 111),Z1802,Z1802⟩,⟨(R u117 Z2787 117),Z7733,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4552,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R (R Z5602 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2013,(R (R Z7284 u47 47) u111 111),Z2013,Z2013⟩,Z3204⟩,⟨⟨(R u68 Z366 68),Z5061,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5723,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2295,Z7439,Z2295,Z2295⟩,Z3550⟩,⟨⟨(R u14 Z656 14),Z5249,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1535,(R Z6805 u64 64),Z1535,Z1535⟩,⟨Z2667,(R (R Z7624 u47 47) u111 111),Z2667,Z2667⟩,Z3776⟩,⟨⟨Z901,(R (R (R Z5440 u32 32) u91 91) u96 96),Z901,Z901⟩,⟨(R u4 Z1837 4),(R Z6970 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),(R (R Z7784 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4934,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1126,Z1126⟩,⟨Z2047,Z7305,Z2047,Z2047⟩,Z3291⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1347,(R (R Z5819 u112 112) u120 120),Z1347,Z1347⟩,⟨Z2356,Z7461,Z2356,Z2356⟩,Z3591⟩,⟨⟨Z710,(R (R Z5294 u112 112) u120 120),Z710,Z710⟩,⟨Z1573,Z6844,Z1573,Z1573⟩,⟨(R Z2717 u120 120),(R Z7659 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3826⟩,⟨⟨(R Z968 u91 91),(R (R Z5489 u91 91) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1888 53),(R Z7026 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2917 57),(R Z7814 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4333 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4440 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5528 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z7196,Z1949,Z1949⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z7843 u47 47) u111 111),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨Z302,(R (R Z4980 u32 32) u96 96),Z302,Z302⟩,⟨Z1169,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1169,Z1169⟩,⟨Z2189,(R (R Z7380 u47 47) u111 111),Z2189,Z2189⟩,Z3390⟩,⟨⟨(R u68 Z577 68),(R (R Z5195 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z6719,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7509 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3675⟩,⟨⟨(R Z755 u111 111),(R (R Z5351 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u106 Z1743 106),Z6901,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2755 53),(R (R Z7720 u47 47) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4467 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R Z5589 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1974,(R Z7256 u64 64),Z1974,Z1974⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z335 4),Z5030,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,(R Z5687 u112 112),Z1195,Z1195⟩,⟨Z2249,(R (R Z7420 u47 47) u111 111),Z2249,Z2249⟩,Z3498⟩,⟨⟨Z639,(R (R Z5235 u32 32) u96 96),Z639,Z639⟩,⟨(R u14 Z1506 14),Z6781,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2623,(R Z7577 u64 64),Z2623,Z2623⟩,Z3737⟩,⟨⟨Z811,(R Z5419 u91 91),Z811,Z811⟩,⟨Z1814,Z6934,Z1814,Z1814⟩,⟨Z2806,Z7750,Z2806,Z2806⟩,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4648,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R (R Z5606 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2025 u111 111),(R (R Z7290 u47 47) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u68 Z373 68),(R Z5088 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5733 u112 112),Z1288,Z1288⟩,⟨Z2320,(R Z7443 u64 64),Z2320,Z2320⟩,Z3568⟩,⟨⟨(R u14 Z666 14),(R Z5254 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6819,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2673,(R (R (R Z7631 u47 47) u64 64) u111 111),Z2673,Z2673⟩,Z3784⟩,⟨⟨(R Z914 u66 66),(R (R Z5450 u91 91) u120 120),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1853 68),Z6980,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2857 u120 120),(R Z7790 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4940,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨Z2055,Z7333,Z2055,Z2055⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z514,(R (R Z5124 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1363 u59 59),Z5837,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u14 Z2363 14),Z7468,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3596⟩,⟨⟨Z717,Z5312,Z717,Z717⟩,⟨Z1595,(R (R Z6853 u47 47) u111 111),Z1595,Z1595⟩,⟨(R u53 Z2725 53),Z7676,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩,⟨⟨(R u4 Z976 4),(R (R Z5505 u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z7033 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R (R Z7820 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4447 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5552 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z7201 u64 64),Z1954,Z1954⟩,⟨(R u123 Z3084 123),(R (R Z7849 u47 47) u111 111),(R u123 Z3084 123),(R u123 Z3084 123)⟩⟩,⟨⟨Z315,(R (R Z4985 u32 32) u96 96),Z315,Z315⟩,⟨Z1175,(R (R Z5652 u32 32) u96 96),Z1175,Z1175⟩,⟨(R (R Z2210 u47 47) u59 59),(R Z7391 u64 64),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,Z3428⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z5208 u91 91),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1472,Z6758,Z1472,Z1472⟩,⟨Z2576,(R (R Z7528 u47 47) u111 111),Z2576,Z2576⟩,Z3686⟩,⟨⟨(R u14 Z759 14),(R Z5369 u120 120),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u106 Z1755 106),Z6908,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2759 53),(R (R Z7724 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4512,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,(R (R Z5593 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1984,Z7272,Z1984,Z1984⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z5041 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),(R Z5692 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2267,Z7424,Z2267,Z2267⟩,Z3527⟩,⟨⟨Z645,(R (R (R Z5240 u32 32) u96 96) u112 112),Z645,Z645⟩,⟨(R u14 Z1510 14),Z6788,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2639 u59 59),(R Z7596 u64 64),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6942,Z1818,Z1818⟩,⟨(R u53 Z2810 53),(R Z7758 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4695 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R (R Z5620 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z2029 u111 111),Z7295,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z387,(R (R Z5098 u91 91) u120 120),Z387,Z387⟩,⟨(R Z1313 u10 10),(R Z5749 u120 120),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7449,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3577⟩,⟨⟨(R u14 (R Z673 u10 10) 14),(R Z5264 u120 120),(R u14 (R Z673 u10 10) 14),(R u14 (R Z673 u10 10) 14)⟩,⟨Z1565,(R (R Z6826 u47 47) u111 111),Z1565,Z1565⟩,⟨Z2692,Z7647,Z2692,Z2692⟩,Z3791⟩,⟨⟨Z924,(R (R Z5457 u91 91) u112 112),Z924,Z924⟩,⟨(R u68 Z1862 68),(R Z7000 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2878,(R (R (R Z7795 u47 47) u64 64) u111 111),Z2878,Z2878⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,Z4951,Z228,Z228⟩,⟨Z1146,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1146,Z1146⟩,⟨(R (R Z2077 u112 112) u120 120),Z7343,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3337⟩,⟨⟨Z541,(R Z5134 u120 120),Z541,Z541⟩,⟨(R Z1415 u32 32),(R (R Z5848 u112 112) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2380 106),(R (R Z7476 u47 47) u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3620⟩,⟨⟨Z732,(R Z5333 u112 112),Z732,Z732⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6866 u47 47) u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7682 u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3837⟩,⟨⟨(R u4 Z984 4),(R (R Z5510 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z7173,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2950 57),(R Z7829 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4407 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4427 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R (R Z7185 u47 47) u111 111),Z1937,Z1937⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7835,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4960 u91 91),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1158,(R (R Z5641 u32 32) u96 96),Z1158,Z1158⟩,⟨(R (R Z2082 u112 112) u120 120),Z7354,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3355⟩,⟨⟨(R u4 Z551 4),(R Z5168 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1436,Z5866,Z1436,Z1436⟩,⟨Z2467,(R (R Z7483 u47 47) u111 111),Z2467,Z2467⟩,Z3642⟩,⟨⟨Z739,(R (R Z5344 u32 32) u96 96),Z739,Z739⟩,⟨(R u65 Z1698 65),(R Z6877 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R (R Z7694 u47 47) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5566 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1964,(R (R Z7235 u47 47) u111 111),Z1964,Z1964⟩,Z3095⟩,⟨⟨Z327,(R (R Z4990 u32 32) u96 96),Z327,Z327⟩,⟨Z1180,Z5661,Z1180,Z1180⟩,⟨Z2224,(R Z7397 u64 64),Z2224,Z2224⟩,Z3465⟩,⟨⟨Z599,(R (R Z5222 u32 32) u96 96),Z599,Z599⟩,⟨Z1487,Z6768,Z1487,Z1487⟩,⟨Z2598,(R Z7563 u64 64),Z2598,Z2598⟩,Z3721⟩,⟨⟨(R Z783 u32 32),Z5395,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,⟨(R u117 Z2784 117),(R (R Z7730 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4540 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1102,(R (R Z5599 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2007,(R (R Z7280 u47 47) u111 111),Z2007,Z2007⟩,Z3198⟩,⟨⟨(R u4 Z353 4),Z5050,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),(R Z5704 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2282 106),(R Z7433 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3543⟩,⟨⟨(R Z650 u78 78),(R (R Z5245 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1522 u32 32),Z6798,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2658,(R (R Z7615 u47 47) u111 111),Z2658,Z2658⟩,Z3762⟩,⟨⟨Z895,(R (R (R Z5437 u32 32) u91 91) u96 96),Z895,Z895⟩,⟨(R u4 Z1833 4),Z6966,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z7765 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4924 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1123,Z1123⟩,⟨Z2038,Z7302,Z2038,Z2038⟩,Z3246⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z5116 u32 32) u96 96),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5813 u120 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2350,(R (R Z7458 u47 47) u111 111),Z2350,Z2350⟩,Z3585⟩,⟨⟨Z706,(R Z5285 u112 112),Z706,Z706⟩,⟨Z1570,Z6839,Z1570,Z1570⟩,⟨(R Z2713 u120 120),Z7656,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3806⟩,⟨⟨(R Z964 u91 91),(R (R Z5484 u91 91) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1877 53),Z7022,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2884 u64 64),(R Z7807 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4436 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1946,Z7191,Z1946,Z1946⟩,⟨(R u123 (R u121 Z3039 121) 123),(R (R Z7840 u47 47) u111 111),(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4972 u112 112),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1164,(R (R Z5645 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z7359 u47 47) u111 111),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3385⟩,⟨⟨(R u4 Z564 4),(R Z5183 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1444 u91 91),(R (R Z6521 u47 47) u111 111),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R (R Z7487 u47 47) u64 64) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3651⟩,⟨⟨Z748,(R (R (R Z5348 u32 32) u96 96) u120 120),Z748,Z748⟩,⟨(R Z1734 u42 42),(R (R Z6881 u47 47) u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7711 u64 64),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4463 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5582 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z7246,Z1971,Z1971⟩,(R Z3104 u122 122)⟩,⟨⟨Z332,(R Z5005 u112 112),Z332,Z332⟩,⟨Z1185,(R Z5683 u120 120),Z1185,Z1185⟩,⟨Z2242,Z7412,Z2242,Z2242⟩,Z3489⟩,⟨⟨Z615,(R Z5228 u112 112),Z615,Z615⟩,⟨(R (R Z1498 u89 89) u125 125),Z6775,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7574,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3729⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5408 u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1803,Z6930,Z1803,Z1803⟩,⟨(R u117 Z2788 117),(R (R Z7738 u47 47) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4596 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1107,(R (R Z5603 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2016,(R Z7286 u64 64),Z2016,Z2016⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u68 Z367 68),Z5067,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z5724,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u47 47),Z7440,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3563⟩,⟨⟨(R u14 Z660 14),(R Z5251 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1544,(R (R Z6815 u47 47) u111 111),Z1544,Z1544⟩,⟨Z2668,(R Z7626 u64 64),Z2668,Z2668⟩,Z3778⟩,⟨⟨Z908,(R (R (R Z5441 u32 32) u91 91) u96 96),Z908,Z908⟩,⟨(R u4 Z1838 4),Z6976,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),Z7785,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4935,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R (R Z5629 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2050,(R Z7306 u64 64),Z2050,Z2050⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z493,(R (R Z5121 u32 32) u96 96),Z493,Z493⟩,⟨Z1349,(R Z5821 u112 112),Z1349,Z1349⟩,⟨(R u14 Z2357 14),Z7462,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3593⟩,⟨⟨Z711,(R Z5296 u112 112),Z711,Z711⟩,⟨(R Z1578 u32 32),(R (R Z6845 u47 47) u111 111),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2718 u120 120),Z7661,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3827⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),Z7027,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2918 57),(R (R (R Z7816 u47 47) u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5533,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1950,Z7197,Z1950,Z1950⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z7845 u64 64),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨Z303,(R (R Z4982 u32 32) u96 96),Z303,Z303⟩,⟨Z1172,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1172,Z1172⟩,⟨Z2191,(R (R Z7385 u47 47) u111 111),Z2191,Z2191⟩,Z3422⟩,⟨⟨(R u68 Z580 68),Z5196,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z6725,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3677⟩,⟨⟨(R Z756 u111 111),Z5352,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1744,Z6902,Z1744,Z1744⟩,⟨(R u53 Z2756 53),Z7721,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4468 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R Z5590 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1975,(R (R Z7262 u47 47) u111 111),Z1975,Z1975⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z339 4),(R Z5032 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,(R Z5688 u112 112),Z1198,Z1198⟩,⟨Z2259,Z7421,Z2259,Z2259⟩,Z3501⟩,⟨⟨Z640,(R (R Z5236 u32 32) u96 96),Z640,Z640⟩,⟨Z1507,Z6782,Z1507,Z1507⟩,⟨Z2632,(R Z7587 u64 64),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u1 Z814 1),(R Z5423 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6937,Z1815,Z1815⟩,⟨(R u53 Z2807 53),(R (R Z7751 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4076⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4672 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R (R Z5607 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2026,(R (R (R Z7291 u47 47) u64 64) u111 111),Z2026,Z2026⟩,Z3211⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,(R (R Z5734 u112 112) u120 120),Z1299,Z1299⟩,⟨(R Z2321 u47 47),Z7444,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3570⟩,⟨⟨(R u14 Z667 14),(R Z5261 u112 112),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6820,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2677,(R (R Z7640 u47 47) u111 111),Z2677,Z2677⟩,Z3786⟩,⟨⟨(R Z915 u66 66),(R Z5451 u91 91),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1854 68),(R Z6981 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2866,(R (R Z7791 u47 47) u111 111),Z2866,Z2866⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4943,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨Z2056,Z7339,Z2056,Z2056⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z515,(R (R Z5125 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1367 u59 59),(R Z5838 u112 112),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u14 Z2364 14),Z7470,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3599⟩,⟨⟨Z719,(R (R (R Z5314 u32 32) u91 91) u96 96),Z719,Z719⟩,⟨Z1599,Z6859,Z1599,Z1599⟩,⟨(R u53 Z2728 53),(R Z7677 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3831⟩,⟨⟨(R u4 Z978 4),(R Z5506 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),(R (R Z7034 u47 47) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7822 u64 64),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4449 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5555 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R (R Z7212 u47 47) u111 111),Z1959,Z1959⟩,⟨(R u123 Z3085 123),(R (R (R Z7850 u47 47) u64 64) u111 111),(R u123 Z3085 123),(R u123 Z3085 123)⟩⟩,⟨⟨Z316,(R (R Z4986 u32 32) u96 96),Z316,Z316⟩,⟨Z1176,Z5655,Z1176,Z1176⟩,⟨(R (R Z2212 u47 47) u59 59),(R (R Z7392 u47 47) u111 111),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3451⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1473,(R (R Z6761 u47 47) u111 111),Z1473,Z1473⟩,⟨Z2581,(R Z7530 u64 64),Z2581,Z2581⟩,Z3691⟩,⟨⟨(R u14 Z760 14),(R Z5383 u112 112),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R Z1761 u66 66),Z6913,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2760 53),(R Z7726 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4520,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1097,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1097,Z1097⟩,⟨(R Z1998 u47 47),Z7274,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z346 4),Z5042,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1209,Z5693,Z1209,Z1209⟩,⟨(R Z2268 u42 42),Z7428,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3531⟩,⟨⟨(R Z646 u78 78),(R (R Z5241 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u14 Z1517 14),Z6789,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u123 Z2644 123),Z7600,(R u123 Z2644 123),(R u123 Z2644 123)⟩,Z3758⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1822 4),(R (R Z6943 u47 47) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),(R (R Z7760 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4696 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1119,Z1119⟩,⟨Z2030,Z7296,Z2030,Z2030⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5102 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5789 u112 112),Z1325,Z1325⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7450 u47 47) u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3579⟩,⟨⟨(R u14 (R Z675 u10 10) 14),Z5265,(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,⟨Z1566,(R Z6828 u64 64),Z1566,Z1566⟩,⟨Z2694,Z7648,Z2694,Z2694⟩,Z3792⟩,⟨⟨Z935,(R (R Z5460 u91 91) u120 120),Z935,Z935⟩,⟨(R u68 Z1863 68),Z7005,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2880 u64 64),(R Z7796 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1151,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨(R Z2078 u112 112),Z7348,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3339⟩,⟨⟨(R Z543 u91 91),(R Z5141 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,(R (R Z5849 u112 112) u120 120),Z1418,Z1418⟩,⟨Z2382,Z7477,Z2382,Z2382⟩,Z3633⟩,⟨⟨Z733,(R Z5336 u120 120),Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),Z6870,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7684 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3839⟩,⟨⟨(R u4 Z987 4),(R (R Z5512 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z7176,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2951 57),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4419⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29717 ok29717)
