import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 123154228609120) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 102261292744758) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 6789122473134578204686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646745) (lf 3252619) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 139650057355316) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 1144027563506221134) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911023) (lf 7010456384819777716246) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 954857687928700972) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 126458870415456) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 1022420479572934678) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 101165807632416) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813711) (lf 139646903238710) (lf 2214813711) (lf 2214813711)) (node (lf 139100906021037) (lf 954858784151748654) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 14496325720) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 107763951239216) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1135033558995271782) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 123151745499190) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 6936804512115580141582) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 9372081013107238862932) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 6936723451720333836310) (lf 974947) (lf 974947))) (node (node (lf 7822230218758660702340) (lf 954858787574546478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 6862972516317008347180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 1022435873004388378) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 7231871364596804927524) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375530511) (lf 954875280114745420) (lf 6375530511) (lf 6375530511)) (node (lf 8523341871) (lf 7822347324439237607470) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579599) (lf 6051252709085342334988) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195157) (lf 7969849227131725791292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 123156845821996) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 963872581550260282) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 6125039689778361270292) (lf 1859787) (lf 1859787))) (node (node (lf 113811198713999) (lf 1105974) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 138552156323916) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530389) (lf 1135030259721994336) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056419) (lf 10066984982) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 98964972716084) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280873) (lf 963864884029079596) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622493337) (lf 1022425978204897318) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024123) (lf 107763145932836) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 113258758176846) (lf 11476967587) (lf 11476967587)) (node (lf 855787295642878112) (lf 837768490630168628) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179297) (lf 103363488743436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 108864805060676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 126455514972206) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 112156897656908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 6936804515414115024916) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 15436128358) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 124804099866638) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 8191183115727181119514) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 117656670355510) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107603021) (lf 124807321092158) (lf 6107603021) (lf 6107603021)) (node (lf 2089087) (lf 8191201136722760400934) (lf 2089087) (lf 2089087))) (node (node (lf 774711505958748292) (lf 117656670388310) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926090784102505085681668) (lf 954862083760619572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 6051207674188580175886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473717)))) (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1135030260326170720) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 112156226453558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 8191075022739054264334) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 14227767350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770998050958) (lf 9298276019115222040654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040927409) (lf 6493974572352735019030) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161240211) (lf 94566926286892) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 15435874404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 999881587292880918) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 855771895499833376) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128791) (lf 954865384510095418) (lf 4228128791) (lf 4228128791)) (node (lf 139100905971885) (lf 1135002771930923054) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 6124958620587021942796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 122057602613296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1144050653250650119) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1135030259721961526) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8191210130727875624974) (lf 811051) (lf 811051))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 1144031961552732246) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 91269531746326) (lf 811059) (lf 811059))) (node (node (lf 1677910035) (lf 1116988374160179246) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 9150368781461153497132) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 1130507970812559392) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775325369) (lf 6789194542823244169252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10551960982613844508686) (lf 112159112331340) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 140200551866543) (lf 954858784554647598) (lf 140200551866543) (lf 140200551866543)) (node (lf 139653010940110) (lf 7231862344203410636812) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326229) (lf 8191237177614407335996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1135009369000984634) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 6125057704176870785044) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 13691314252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450153) (lf 13825163342) (lf 1450153) (lf 1450153)) (node (lf 134704738771093) (lf 1022407284762116108) (lf 134704738771093) (lf 134704738771093)) (node (lf 1859763) (lf 6789122479731647971354) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 98965107015732) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 7527109346167288709164) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 16845684774) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072827) (lf 122056797306916) (lf 2072827) (lf 2072827))) (node (node (lf 12013887651) (lf 116557158760532) (lf 12013887651) (lf 12013887651)) (node (lf 104465954111648) (lf 7527109350565335220276) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101313184) (lf 108861046964236) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 122059079008326) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 12080037940) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1135019264605716556) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7010609506107596963860) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 16912449541) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 123159664394326) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 16845488142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114357) (lf 103364428267546) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822190145161576596) (lf 123151745204229) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 9298167914032467279916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402709) (lf 16845930564) (lf 8389402709) (lf 8389402709)) (node (lf 14093884496544365527102) (lf 104464745218086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 117654455762951) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1135006070466101300) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 7231799294908138962958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567)))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 136348368306276) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 113255738097718) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 6936714440123032567822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 819254) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 1008922871206723668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857723297968) (lf 7231844335302459260950) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10182981044251920580612) (lf 1135001673023848492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 136354877866086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1130491477735243802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 107762877497376) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858209) (lf 102263507681338) (lf 6375858209) (lf 6375858209)) (node (lf 4228341815) (lf 7896044228741662457902) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 81373255860236) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 7969840217733447778360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 3154468899) (lf 98967589650476) (lf 3154468899) (lf 3154468899)) (node (lf 1044953874296258756) (lf 918836584605384762) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941731) (lf 9530114062) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 11543830572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369121227842846736) (lf 113263388508236) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972369429) (lf 123152013983834) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056437) (lf 101165136543766) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 98964972421172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279119913) (lf 7600869300864496861228) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441764505) (lf 1022408385884373028) (lf 119311441764505) (lf 119311441764505)) (node (lf 136904835801273) (lf 7010591500505180471332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6509830169) (lf 1144026464464650316) (lf 6509830169) (lf 6509830169)) (node (lf 12819341473) (lf 963865983809404974) (lf 12819341473) (lf 12819341473)) (node (lf 6510338137) (lf 7010510422517748121612) (lf 6510338137) (lf 6510338137)) (node (lf 3522847) (lf 8191327249606954909756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 102266258800686) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436448837) (lf 9372080998813587701818) (lf 5436448837) (lf 5436448837)) (node (lf 7315693645) (lf 90169885884436) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 14362402902) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 136353267253326) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 16845471756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389599349) (lf 8191075029336124031002) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 1135006071070359604) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 8264979109117012951084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187708924056) (lf 846777891659677752) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389500989) (lf 8560081975002093977638) (lf 8389500989) (lf 8389500989))) (node (node (lf 55528357437477) (lf 1035944471454072916) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 837768492777685044) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 5682263785514463297550) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 15570108496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 116560312827956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 9298113889528636407886) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 104463537258516) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1022408384810631188) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982617780) (lf 122056126218266) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6107389979) (lf 8926298166) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 6862999539014284247086) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 16845946950) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 127554489745446) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88858040197222780681601030) (lf 1135024762768031830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954875284410613892) (lf 1135006070466183220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 6789095451536813932558) (lf 131407277777063) (lf 131407277777063)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 139646903238756) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1135023662652096566) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129196200) (lf 8191102044336818536462) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 17046683702) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 1008922871475208276) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 6493992586751244533782) (lf 974965) (lf 974965))) (node (node (lf 117110136283283) (lf 837765197128482862) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 139654620758136) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1130507970409906202) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 122056528871456) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228079631) (lf 1135009369605242938) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 9150422825756193669166) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 8191029985643268849676) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 12348686392) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 113261241024556) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 9298086856935755857978) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 6124994653782087483412) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 12080685108) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 123158993305676) (lf 11879702697) (lf 11879702697)) (node (lf 5973385237) (lf 138546787418202) (lf 5973385237) (lf 5973385237)) (node (lf 2056439) (lf 7969849206241004863510) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 927840488345157684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 9371756731943835041836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 124805576261668) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 7231970443788607258660) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123156108083344) (lf 113258758094926) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685090993) (lf 9298167915131978907694) (lf 12685090993) (lf 12685090993)) (node (lf 6510288977) (lf 96766418878476) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 972881979022901310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3457381) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 954875277900152908) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 91269397528596) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 1106010) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 14227816532) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022407284896333838) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 91269800181786) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 112159112134710) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 9150503889449974857772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 16845832248) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703804) (lf 8560118003799113007142) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274378863047984037892) (lf 1135023663256404052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 9371783757939645825076) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 8191020979543525720078) (lf 1859747) (lf 1859747)) (lf 3260721))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 12080414772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 9371909873022863589454) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958095) (lf 5903651740395191353366) (lf 1958095) (lf 1958095))) (node (node (lf 10134659219) (lf 94566925910060) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 16643981402) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 124804502519828) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 91270202834976) (lf 8121147479) (lf 8121147479))) (node (node (lf 12483518602) (lf 138546787041285) (lf 12483518602) (lf 12483518602)) (node (lf 12685107373) (lf 810743596478529582) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 1859664) (lf 6510338139) (lf 6510338139)) (node (lf 3162371) (lf 8191201142220318539824) (lf 3162371) (lf 3162371))) (node (node (lf 8486285992611741450374) (lf 9060515930) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 918836583665713206) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8191048001141289992206) (lf 135805189808295) (lf 135805189808295)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 123152013983751) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1135009369000722486) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 6936696425724523053070) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3375481) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 12482723894) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491791) (lf 9298167932724164952142) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 7231817313704694988822) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 963864887183458348) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 136354475212896) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 7010609512704666730528) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128795) (lf 139647037456438) (lf 4228128795) (lf 4228128795)) (node (lf 12685058221) (lf 963865983540707374) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 16846094424) (lf 6510338127) (lf 6510338127)) (node (lf 3514795) (lf 108863462883376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1144040758115811430) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 126450683035702) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 101164599672846) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 12482986042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586579) (lf 1008923970718351446) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7010510428015306260502) (lf 974931) (lf 974931))) (node (node (lf 954862087049461892) (lf 95666437914670) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 7600842279266732589100) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 1130525562596212762) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 7305658340891777351716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375858199) (lf 963882479369502796) (lf 6375858199) (lf 6375858199)) (node (lf 12819325103) (lf 927837186790375470) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621446862) (lf 8191075021639542636556) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227925) (lf 8191210156016643063868) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 11543543852) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 9298122885732774887482) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 6789122476433113088020) (lf 1859755) (lf 1859755))) (node (node (lf 113811198697611) (lf 12483338298) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 9298194964217533874272) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 122055857782806) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1008905281503756340) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280857) (lf 94564040228908) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762026697) (lf 124805710479398) (lf 136903762026697) (lf 136903762026697)) (node (lf 1040507) (lf 108862657576996) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1117005965339246599) (lf 12013838499) (lf 12013838499)) (node (lf 104466222612656) (lf 98962086740020) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101313240) (lf 8191210129628363997196) (lf 15101313240) (lf 15101313240)) (node (lf 3375405) (lf 13153992772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 136351119769646) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049612) (lf 1135019264605634636) (lf 129756131049612) (lf 129756131049612)) (node (lf 16980484269) (lf 7010591491709087449108) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834789) (lf 138552693194836) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641470487) (lf 1022435872199081998) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852433461) (lf 101165404979226) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 117656804573238) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 9298113870836938735660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353557) (lf 1130525565012131902) (lf 8389353557) (lf 8389353557)) (node (lf 14093884496544902529118) (lf 103365233573926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810740302977712260) (lf 1008923973201428566) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115941660810297348) (lf 9298113875234985246772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 6789077437138304417806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1008918473160097846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 87970459942926) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 14362001462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998018190) (lf 9372081009808703979598) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15906709681) (lf 6789122477532624715798) (lf 15906709681) (lf 15906709681))) (node (node (lf 7748434236364146507923) (lf 1035922481221517356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 16643981412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 7969849211738563002400) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612439) (lf 963872583764852794) (lf 6375612439) (lf 6375612439)) (node (lf 1135011022429913260) (lf 1144009971319881774) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087639) (lf 6936615359831718608908) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 127555160834096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144052852743716988) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1144037459110920246) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 104463134605326) (lf 614443) (lf 614443))) (node (node (lf 112709673787531) (lf 8925921287) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 9298167937122211463254) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191147084731138834454) (lf 679987) (lf 679987))) (node (node (lf 3691175955) (lf 1135002772535476270) (lf 3691175955) (lf 3691175955)) (node (lf 31339772813353) (lf 9297942734051098345516) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 1130525562998865952) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641238745) (lf 6936768495413189017636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613844475918) (lf 1035940073407561804) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 139650796044462) (lf 8265096203806836424750) (lf 139650796044462) (lf 139650796044462)) (node (lf 1144037465621446862) (lf 8191093036038052151308) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277079) (lf 107764756545596) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 9298167921729048674362) (lf 5167996997) (lf 5167996997)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927837190414786694) (lf 13825531982) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1450129) (lf 123159127523406) (lf 1450129) (lf 1450129)) (node (lf 134704470204565) (lf 1022418279878557708) (lf 134704470204565) (lf 134704470204565)) (node (lf 1728691) (lf 6936696432321592819738) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 8265118743802991411352) (lf 124806381568048) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089211) (lf 6789194543922755797030) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 1008922873689800788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103366442483872) (lf 7600896326860307644468) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709958062240) (lf 9395896332) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359023) (lf 127556637229126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 102266661453876) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 9372081008709192351820) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 8191201126827155750932) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 16912523388) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 14362116182) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1022399588717477908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549845) (lf 8191210137324945391642) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 123154228576310) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1135001672419672108) (lf 1548349) (lf 1548349)) (node (lf 8389402701) (lf 124807857963078) (lf 8389402701) (lf 8389402701)) (node (lf 115457101795695841518534718) (lf 108862791794726) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628003282983) (lf 117656804687958) (lf 56628003282983) (lf 56628003282983)) (node (lf 7822338331541218279556) (lf 8486511179185817124916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 8191029986742780477454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473719)))) (node (node (node (node (lf 548883) (lf 3260741) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 136347495727111) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1008919572671742006) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 7231862345302922264590) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 15435874358) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632502259728) (lf 116554944168020) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973843120) (lf 8191075027137100775446) (lf 15973843120) (lf 15973843120))) (node (node (lf 83418980840614172431630340) (lf 1144008872278605868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 138553901154406) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1022407285701640218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 108862389141536) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127759) (lf 102263641899066) (lf 1812127759) (lf 1812127759)) (node (lf 69823216705591) (lf 837765194242801710) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 5682272791614206427148) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 103366441533496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 11543167020) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 118756785979406) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 11678031918) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227708629008) (lf 116561923440716) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5704933445) (lf 1135030259721961562) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 7010609507207108591638) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 837768495663366196) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119897) (lf 810742496966901804) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 1022418281489170468) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933528) (lf 7231952429390097743908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297089471455625232) (lf 954876379760590926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819308721) (lf 1008901980485795886) (lf 12819308721) (lf 12819308721)) (node (lf 6510338081) (lf 7231871351402665394188) (lf 6510338081) (lf 6510338081)) (node (lf 3211553) (lf 118759872987196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 59927477755949) (lf 112161863598126) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388872717) (lf 927853679464792140) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 6789149498030877360148) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 737285) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 138552290541646) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1022398488803180558) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131109) (lf 87971265249306) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 1144013270325116980) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 9150422824656682041388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 1022420481854636088) (lf 6376087635) (lf 6376087635)) (node (lf 14020088513050675347516) (lf 96768163708966) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 1035944471588290644) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 5903624714399380570126) (lf 811075) (lf 811075)) (node (lf 3522863) (lf 122060286967896) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 963883575995449422) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 7305793440084505690132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 15033172058) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 1022418280415428628) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 6125057710773940551712) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 126452763508790) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 7600869301964008489006) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034775) (lf 124809065988176) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555360443547838) (lf 6936804530807277813808) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88859811084653856798556166) (lf 1135024762902249558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284611965060) (lf 9298194940028278063156) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 135805324288199) (lf 7010456380421731205134) (lf 135805324288199) (lf 135805324288199)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 139647037456484) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 117653784674358) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 91268994875406) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 112162668904506) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 9298167936022699835476) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 6936714444521079078934) (lf 958563) (lf 958563))) (node (node (lf 117110136316053) (lf 837765197262700590) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680279) (lf 139654889193596) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 1022425977399590938) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 127554087092256) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563279) (lf 1135009369739460666) (lf 6375563279) (lf 6375563279)) (node (lf 4228309039) (lf 9297996778346138517550) (lf 4228309039) (lf 4228309039)) (node (lf 123710025162959) (lf 82472767504396) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326221) (lf 118759604551736) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 116559775957036) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 954865381624414266) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 82473304375316) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 12080021511) (lf 5301985295) (lf 5301985295)) (node (lf 1450159) (lf 13691027532) (lf 1450159) (lf 1450159)) (node (lf 48933972254741) (lf 1135033558256894042) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 117657945956486) (lf 954862085975212084) (lf 117657945956486) (lf 117657945956486)) (node (lf 12416622761) (lf 837764092583657516) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 1044959919126413348) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 103365099356196) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1335331) (lf 1008919575154917454) (lf 1335331) (lf 1335331)) (node (lf 12685090977) (lf 9371954891426951331886) (lf 12685090977) (lf 12685090977)) (node (lf 6510288929) (lf 6936804511016068513804) (lf 6510288929) (lf 6510288929)) (node (lf 3260709) (lf 12751339582) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598023) (lf 3539301) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651596) (lf 11677679662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 9298113888429124780108) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072813) (lf 6789194534027151147028) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 15033475168) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 1022408384407977998) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 8191147086930162090010) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 113258623778870) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 7896134299634698403884) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305365) (lf 124807186874428) (lf 6510305365) (lf 6510305365)) (node (lf 139105000128700) (lf 101166210285606) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 99517413499043) (lf 1135023662652096519) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 8486430114392524308532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 81373390077966) (lf 57731139018789) (lf 57731139018789)) (lf 3309873))) (node (node (node (lf 1384593) (lf 3473779) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 1008919572671840334) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958063) (lf 6493947550754970746902) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 16912449626) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 16845537300) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 8191147090228696973344) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 138547391594550) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091067) (lf 8486313017503677579310) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001999) (lf 2056272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 103365904662576) (lf 3260675) (lf 3260675))) (node (node (lf 1035920284480454790) (lf 136348368306266) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 954865381221548086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 84671925010446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 1035951068523839584) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1144016568389681206) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 7010483402019495477262) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 13690830902) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770998051014) (lf 9371954909019137376334) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718383) (lf 8191048005539336503318) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 94566926204972) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 124804636737558) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 8191201133424225517600) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612443) (lf 918836587491065914) (lf 6375612443) (lf 6375612443)) (node (lf 16980091061) (lf 95663551856686) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 16846143582) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 11811815472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 1135043454465704056) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 138546787336246) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 8191201123528620867598) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1035945568885227606) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7969741119849947774998) (lf 974899) (lf 974899))) (node (node (lf 954862087250813060) (lf 1035923580733145134) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 7822203208151649861676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103971162662587912732344344) (lf 1044959918455324698) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456473) (lf 8560036937906308562980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375858191) (lf 112159112249420) (lf 6375858191) (lf 6375858191)) (node (lf 17114325179) (lf 9298086850338686091310) (lf 17114325179) (lf 17114325179)) (node (lf 123160269340878) (lf 87970325725196) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277077) (lf 8560145037491505184828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 126455380754476) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1008908577555562554) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 8191075026037589147668) (lf 2056395) (lf 2056395))) (node (node (lf 783705509597364358) (lf 12483354682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450157) (lf 116562057658446) (lf 1450157) (lf 1450157)) (node (lf 134704738771141) (lf 9372081019704308629600) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056371) (lf 6125039693076896153626) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 98964972798004) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 1008900880973873196) (lf 16711622825) (lf 16711622825)) (node (lf 136903762026649) (lf 1022435873809694758) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007707) (lf 11006509092) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1135020364855738446) (lf 11476983971) (lf 11476983971)) (node (lf 104466222612640) (lf 1008905279020384308) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709958062240) (lf 104463000387596) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440941) (lf 13288210502) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869320014184452) (lf 3506535) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 138550143057966) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1008918473428697164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 7231952420594004721684) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 16644087928) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 139652204838996) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 1044959917650018318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 7010609509406131847194) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563942553) (lf 8926216246) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1008900880974168108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389353549) (lf 16845881406) (lf 8389353549) (lf 8389353549)) (node (lf 14093884496544902529086) (lf 7231979452087373643814) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810742502000967812) (lf 1008923973335646294) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904068) (lf 1008905279020679220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 6936651389728249266190) (lf 1892455) (lf 1892455)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 126452763508836) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1135019264605519926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 6125057700878335901710) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 737334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 963886874530332756) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973843176) (lf 6936696430122569564182) (lf 15973843176) (lf 15973843176))) (node (node (lf 1220629) (lf 1035922481355735084) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 16912449636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 10067140630) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 8191210140623480274976) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128783) (lf 102263507599418) (lf 4228128783) (lf 4228128783)) (node (lf 1564735) (lf 7600896323561772761134) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 78074720927756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 7010609525898806263864) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1144052852877934716) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1135033558256894006) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 107761669537806) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 136348368306183) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9371954913417183887446) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 96767089967126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 1135002772669693998) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 810742494550982700) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 15235022880) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641238713) (lf 96768029491236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613441822734) (lf 1117004866700378188) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12819341497) (lf 954858785225736238) (lf 12819341497) (lf 12819341497)) (node (lf 139652943757518) (lf 90169349013516) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408159) (lf 108864268189756) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 98967723868206) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 9371954898024021098554) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 927837190347636870) (lf 14228168788) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 13825245262) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 124803965648908) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056518695862450) (lf 7010483408616565243930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 1116991672560844852) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 7896044227642150830124) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150562459341049888920) (lf 1022435874480783408) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2056379) (lf 7010555472807673069606) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 116557158842452) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 7822257255745224917044) (lf 4765294659) (lf 4765294659)) (node (lf 15101264032) (lf 118756651761676) (lf 15101264032) (lf 15101264032)) (node (lf 3408175) (lf 14496235600) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 112162266251316) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 7896161339924160348238) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 103364025614356) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 16912449543) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 1022401787740766228) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 104463939911706) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644179) (lf 123151745204231) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 9298194935630231552044) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389304397) (lf 1022435875957178438) (lf 8389304397) (lf 8389304397)) (node (lf 140204310257855) (lf 118758396592166) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 30239724199971) (lf 1035945570965700694) (lf 30239724199971) (lf 30239724199971)) (node (lf 918844288368394372) (lf 9298167918430513791028) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 82472901722126) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 138547391594596) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1135020364117164086) (lf 5436416071) (lf 5436416071)) (node (lf 16712016073) (lf 7305649321597894688782) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 16643981366) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632368042000) (lf 1035944469373599828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15973810352) (lf 87970996813846) (lf 15973810352) (lf 15973810352))) (node (node (lf 10182981059645284720644) (lf 810743599364210734) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930775) (lf 139653412798566) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 1022408385213284378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050661371723990) (lf 10738073632) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4228079639) (lf 1035930177802911802) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 8264979110216524578862) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 5903633720499123699724) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 8191210153817619808312) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 3154468875) (lf 102266124582956) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 7822347331036307374138) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 122055320911886) (lf 1941707) (lf 1941707))) (node (node (lf 918828891447050372) (lf 11678048302) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 117661435084876) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1144037459110920282) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8191201127926667378710) (lf 2007251) (lf 2007251))) (node (node (lf 83573018345606) (lf 918833288956182580) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511025036863824265240) (lf 8264952087519248678956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 1022420480512458788) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 101166076067876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100813465) (lf 963883579015348302) (lf 15100813465) (lf 15100813465)) (node (lf 12819308705) (lf 1035923578652672046) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018385) (lf 8560036924712169029644) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 122058407919676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 113261375242286) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448781) (lf 954875277229064268) (lf 5436448781) (lf 5436448781)) (node (lf 8389501005) (lf 7010510426915794632724) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 1089626) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 139651802185806) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 1022399588314824718) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 8191093043734633545754) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 102263507337270) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 9297996777246626889772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 124806918438968) (lf 6376087579) (lf 6376087579)) (node (lf 139104664527037) (lf 6936804525309719674918) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894341157) (lf 1117009264746889300) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 837768493448773684) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 6051198666989325418510) (lf 1892579) (lf 1892579)) (lf 3211569))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 12080332852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958119) (lf 8560172037099036901396) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 819290) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 1022420479438716948) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 6789140497428692369440) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403070090) (lf 126452897726518) (lf 10403070090) (lf 10403070090)) (node (lf 1423171021246464044) (lf 7822230230848925761582) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690034767) (lf 124809468690512) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148555359906676926) (lf 8560118009296671146032) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005338427555) (lf 123154228576346) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 9371981916323250487348) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7231817309306648477710) (lf 128108608413863) (lf 128108608413863)) (lf 3227961)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1117019160485757030) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1008923970718318646) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 8191147080333092323342) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 113262180548666) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 1135023662652227668) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8191093041535610290198) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 918829990421299246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 6641611587432091074604) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 124804905173018) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 6936723459416915230756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858203) (lf 1144016568860000314) (lf 6375858203) (lf 6375858203)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 5903651734897633214476) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244303) (lf 122058139484216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 9298113878533520130106) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 5903651739295679725588) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 12080701492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 126457528238156) (lf 11879702673) (lf 11879702673)) (node (lf 5704818709) (lf 1135043453861691482) (lf 5704818709) (lf 5704818709)) (node (lf 2023635) (lf 104463671476246) (lf 2023635) (lf 2023635))) (node (node (lf 117657878806662) (lf 954862082686615559) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622745) (lf 918828887084285996) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 16845668388) (lf 123709622493385) (lf 123709622493385)) (node (lf 1121530463204868280) (lf 8191210142822503530532) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2617548835) (lf 1008919575289135182) (lf 2617548835) (lf 2617548835)) (node (lf 12685025441) (lf 9298194936729743179822) (lf 12685025441) (lf 12685025441)) (node (lf 6510223393) (lf 8191183108030599725068) (lf 6510223393) (lf 6510223393)) (node (lf 3309861) (lf 8191327250706466537534) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 123156980039726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756131049668) (lf 963882476483821644) (lf 129756131049668) (lf 129756131049668)) (node (lf 1941709) (lf 6936768486617095995412) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 1089636) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 14227898452) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1022418280012775438) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 96767358402586) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 113258757996598) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 9150512896649229615148) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305357) (lf 12617277500) (lf 6510305357) (lf 6510305357)) (node (lf 139105000063164) (lf 7010609516003201613862) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 99517413531813) (lf 1135023663390621780) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9298086853637220974644) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 5682272792713718054926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375413))) (node (node (node (lf 1646737) (lf 3506547) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 1035941170838716494) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 6789095455934860443670) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 918828890909671468) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 17046683738) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1022401787874983958) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 96767761055776) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 138546787041287) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 837765192095285294) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 1022439175700070488) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 8191210149419573297200) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487942) (lf 138547391594586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 102260621656118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 6051252710184853962766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1117015861816655968) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 927853678659469366) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 7231844330904412749838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 13825065014) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071970524325265550) (lf 9298194954321929224270) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 84672461881366) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 1008900883457245228) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1022435872735952918) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 103364830920736) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780943) (lf 927843786745823290) (lf 2214780943) (lf 2214780943)) (node (lf 16980091053) (lf 1008901980485500974) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938767) (lf 6051171644292049518604) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 118759067680816) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1144050653720461432) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 123152013983798) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 103363622961166) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 12483067962) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916739) (lf 1135024762163773526) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8191102048734865047574) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1116988374025961518) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 7895990184446622285868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 10335576090) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456441) (lf 91270471270436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960982613844508694) (lf 1008918475643289676) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 17114325167) (lf 7896161322331974303790) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 6125057699778824273932) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293461) (lf 104466221613116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3473755) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 136350985551916) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 1116994970223067194) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056363) (lf 87970862596116) (lf 2056363) (lf 2056363))) (node (node (lf 927820697673220230) (lf 13691297868) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 117661569302606) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 9372081023002843512934) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 6493974574551758274586) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 98962757812231) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 1135001672419295276) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1044959919260631078) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007675) (lf 118758262374436) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 963886877416013908) (lf 12013854883) (lf 12013854883)) (node (lf 104466222547104) (lf 1135006070465806388) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709958062240) (lf 107761535320076) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457325) (lf 118760544075846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 139649654702126) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 9298167931624653324364) (lf 129756131000460) (lf 129756131000460)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 16644104312) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 14362034262) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 15234875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 8191201130125690634266) (lf 16712114389) (lf 16712114389))) (node (node (lf 14564139161) (lf 9060433974) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1135001672419590188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510256205) (lf 15235317828) (lf 6510256205) (lf 6510256205)) (node (lf 14093884496544902398014) (lf 8191210143922015158310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810742502202318980) (lf 117656670470230) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289283) (lf 1035926877187555380) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 7010438366023221690382) (lf 57731273252903) (lf 57731273252903)) (lf 3408183)))) (node (node (node (node (lf 286731) (lf 3195205) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 126452897726564) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 954876376337989686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 6789140487533087719438) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 15033172022) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 9298122900026426048596) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723297968) (lf 7010483406417541988374) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10182836929063844724740) (lf 1116987274514333740) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 17046683748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 16845553686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 104464342564896) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612431) (lf 1008908580038639674) (lf 6375612431) (lf 6375612431)) (node (lf 34638576148527) (lf 7822257252446690033710) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087631) (lf 8191020978444014092300) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7231970454783723536440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 95669054717996) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1135043453861691446) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 108861181181966) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 11543814188) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 9372081014206750490710) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 6936804516513626652694) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 1144009971790233646) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 6862999537914772619308) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043093) (lf 16845635616) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641107641) (lf 6936804524210208047140) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 12819341489) (lf 9298113871936450363438) (lf 12819341489) (lf 12819341489)) (node (lf 1843297) (lf 6936723446222775697420) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 12617121852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 11677384750) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 1135009369001066554) (lf 5167996941) (lf 5167996941)) (node (lf 8389501029) (lf 7010501419716539875348) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 126457662455886) (lf 3691421747) (lf 3691421747)) (node (lf 972894631594852500) (lf 1022435872064864268) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007157) (lf 7231844337501482516506) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1116991671687872519) (lf 3825475609) (lf 3825475609)) (node (lf 33539064422427) (lf 837764094731173932) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187843141784) (lf 16845766704) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 8191147093527231856678) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338083) (lf 116554944118791) (lf 29140078338083) (lf 29140078338083)) (node (lf 5570601027) (lf 7896044232040197341236) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 122055186694156) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 14898937936) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3539307) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 113261777895476) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784527) (lf 954876376740692046) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 8191210134026410508308) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 138552827412566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1022407285298987028) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443416757) (lf 118757591285786) (lf 16443416757) (lf 16443416757))) (node (node (lf 3959644171) (lf 123154362794038) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860085) (lf 9372080991117006307372) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567305452923551820) (lf 1044959921408114758) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1148555360443678942) (lf 122056931524646) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 56628540203047) (lf 1117010364258517078) (lf 56628540203047) (lf 56628540203047)) (node (lf 954873085387358340) (lf 1035926877187637300) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777095) (lf 5903651735997144842254) (lf 131407277777095) (lf 131407277777095)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 138547525812324) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 116554273030198) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 90169483231246) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 16912449590) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1135023662652145748) (lf 1728595) (lf 1728595)) (node (lf 15839592624) (lf 6125057705276382412822) (lf 15839592624) (lf 15839592624))) (node (node (lf 117108257235091) (lf 95666437537838) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1022418280818081818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 118757993938976) (lf 2039929) (lf 2039929))) (node (node (lf 6375563287) (lf 1116994971095728186) (lf 6375563287) (lf 6375563287)) (node (lf 69823216705583) (lf 837765194913890350) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 6124994649384040972300) (lf 8523604055) (lf 8523604055)) (node (lf 3260685) (lf 104465953177656) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3539287) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 9150512904345811009594) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 127552879132686) (lf 1941675) (lf 1941675))) (node (node (lf 918828891648401540) (lf 12080021509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 13690945612) (lf 11879702701) (lf 11879702701)) (node (lf 5973385285) (lf 126450683117658) (lf 5973385285) (lf 5973385285)) (node (lf 2007219) (lf 103364159832086) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 927840488210939956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 810742497637990444) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 1022425978070679588) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521802424) (lf 7010609514903689986084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813457) (lf 113258623877198) (lf 15100813457) (lf 15100813457)) (node (lf 12819243169) (lf 1135002771931217966) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 91268860657676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 127555966140476) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3424613) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 116559910174766) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167947789) (lf 8265096220299510841420) (lf 5167947789) (lf 5167947789)) (node (lf 8389500973) (lf 7231871355800711905300) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 737287) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070629994644) (lf 1022401787338113038) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 102263641554998) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 9371783753541599313964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107521051) (lf 12348842040) (lf 6107521051) (lf 6107521051)) (node (lf 139105000128748) (lf 7010591501604692099110) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88253503491431971867082756) (lf 1117009263874179079) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 9297996781644673400884) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 6124985643284297842702) (lf 1859779) (lf 1859779)) (lf 3244337))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 9298122896727891165262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089199) (lf 122055723565076) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 15435874394) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1022425976996937748) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 90170691190816) (lf 8121147495) (lf 8121147495))) (node (node (lf 12483518610) (lf 136348368306230) (lf 12483518610) (lf 12483518610)) (node (lf 12685107381) (lf 7896017207143898185774) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 127558583386192) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 101166881374256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 783718705347707014) (lf 8926298202) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687899719) (lf 9372080995515052818484) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7305604285601620901902) (lf 131407143297191) (lf 131407143297191)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1135033558861054054) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1135024762163740726) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 96766553096206) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 116560715481146) (lf 105015105904807) (lf 105015105904807)) (node (lf 5839151171) (lf 9298194957620464107604) (lf 5839151171) (lf 5839151171)) (node (lf 958515) (lf 90170020102166) (lf 958515) (lf 958515))) (node (node (lf 954846693886673028) (lf 954858787440328750) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 783720896786710572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 972862188551864346) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 7010510435711887654948) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 927853682350473292) (lf 4228046863) (lf 4228046863)) (node (lf 8523341879) (lf 918829987535618094) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862863) (lf 8191048000041778364428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 855787288662622268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3293529) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 11543461932) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 963872580879171642) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 8191048004439824875540) (lf 1958059) (lf 1958059))) (node (node (lf 96216999387275) (lf 1089590) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 136353133035596) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 1144052852273938522) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 108861718052886) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 927836086473244716) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 1130507971215212582) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056315) (lf 104464611000356) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 113258623959118) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 9372080992216517935150) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 101164465455116) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 122058542137406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3408231) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 11677761582) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 1008918473160212556) (lf 112713499443340) (lf 112713499443340)) (node (lf 1941677) (lf 96766955749396) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 1106020) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 126458065109076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564565) (lf 6936804518712649908250) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 116557158711350) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 954857685043019820) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402715) (lf 16845865020) (lf 8389402715) (lf 8389402715)) (node (lf 1139548161054703804) (lf 7231970444888118886438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6641602578041397330052) (lf 1144030862511161428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 9371873829932193398836) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565))) (node (node (node (lf 1384601) (lf 3539315) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 138550545711156) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 1135020364117262414) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040911055) (lf 6936669408524805292054) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 927836090164428844) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 15033204832) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1022407285433204758) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 6936804522011184791584) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813719) (lf 138547525812278) (lf 2214813719) (lf 2214813719)) (node (lf 139100906021045) (lf 927837185984872494) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338135) (lf 1044959922616074328) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 104465416306736) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 138547525812314) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 1008908577555300406) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 6125039686479826386958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p30234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c3a68d5f059625224c9c63b0d25252619f8949202626441b789449293264c1b78948941f27ac4e086b90d621cd430a8a0e942f285450b90e0941f357c5ea8b3706da0dbc5078b6a97ab18ec3a690f70d252cde362863b0d6229e41858041166e285c87c4b3786e2290c507c63b058a1a4a4f5c9c10d8a1ae43a686b11abe0d1c39b8d5902ca05841858cfb05d22fc45ea83cb06e20b1459b49c18d721ac4879873713d627040b28d2e938327ac35886b921e61cd430a86171a5e191431d86931af643a407780852062013c6b8848719d211b44e049eb8d621ae487987350c16185430b8737161a18ec87d86931af643f487f89eb0a6a32624f5d0e90c8a18ec62c80852062013c50789eb1ae2121c1fc89c098b303b46688d7b0c8a118c22a8c610ac6316287fc6b90d621cdc29f8afea1fb16f46bd50fb8d621ae48798737161a15242a28d7b193316f46588563193143e6870869293f327e44fb8084a1ef264c4c890e08f731ee43c450f59fda1f9a879c63b07721a4a878c56315e91e36032878d107943ae875878aa1df107c0a885bf0a521254876c83b21d7220441250e99af61914022803f08c235a46688453135140f6323863b207a021402782aa9437286450d8084a1cf158464e50e5914a434c861417982ce02120bbc179004e05da871c5350a21438616582c90109437e117837106a9135e1aa90dd0ab1133e26786b509ad0f661ec83d10999421e3a58685210d4376402880d1095436e3a5870f0cfa1dc286cc74707264272862c707218941963a49064a16342c43b84831911220c2410c8511041435e4068804a1ab1fac869c87310c541ae316906b100141a63a3839320d143463a382d307220d42867c4050bf5433644e87fb0ecb1d0c3b286a506a1432e80488908eb31d343ac475b86f61d6a837c5d120dd432637e86690ec5431e07480c6a18b04bc19350c387f217a2860c6b705b613341f38032a17f02540ba47598eb20d8285ec43d08b9400621680848eb71d343ad875d0d6e400285dc78d00c942e63da87f591021fd241fc83f0ff3213c3fc50b7893a139a85ac5f50c3142ce32e868ca1631afc1b050af8cf61a4a436c86d0c5942b633b876ea15719ec15250a98e221dba449c3f91f911dfe3bf88928f0f1e1c4488752a14f1d3412083a306c942468488830a14b1adc36584d0a14719c480847698e861da2850c07d010206e284fc6770ee942763808766a13704040ba5099820204f284bc51b09cd425625384a900653a8e1cd81ef1d4514563a68711074a1dca287c5150d7a143a849c6710e861c041ce8764a12322244514445888a110c019508f8ffa42363a186fd0cd21d92845c5d10bd942262ea867f080a1c4c300508787521dc2842c5d50bb207e2434c78710d218b2424c62d1122227c43447838f062122841c89510854206220843f006541fe0178174a0fb0e043318272a0f7218445150798bae176401950778dfe164c3b150758cc21d72820c665208141ce3a187648ffb418c44e47d38ba218b4435877f0f9a217c450828f0bda11cc3b547818ba21ff4400877f0f021f3442f886d051e17b4238862c8f0b1e143e950718f9e218644488609fbf3f7c316506f87f217b2836c86310e620ca82fc76b20be0a22835c87310d941a61698350a0cf08cc16983588ec71d0c3b150658dd61d5a831c89f1121418643987d0a0bf1f4443988a4826f0334065802700f204da82ec1f70d0207ea82dc05303ee1a048105059807e03fc08e4337866e01943fb878d90e21e3282bc3d108110a6602985f1053207e2188c043042e06fc0f14307860e1adc188505580a6086414a81f6816300fc13480b0a0a7223c3d940ff81fe03f4366505185aa0d82827c6bf0d961432276c4ed09ea1b32826c04102be0212825c5f5085240d2824c1bf03c1411e02a83d7087a101a23cc47907ae101a821d043208a102c1e8845ca08b109422e504388f23f52820c74d0476192a81fc43d0c9500060088001097a0f8281ac053206940f6029821b010940ee07d811ca07303ec0af811ca06f223c3ea503583f600c420550338a0a13fc366503180aa10a4042502f87663bf2816c5d50e961c3c366502b84da4092814c0fb05fe0472813d025016619941395025807e02c2811c3b5077e3dfa3dcc88f0f714076029901ca043085c02981bf03f5407e14a901aa03b07ec00d8084a037014c10c81fc902f223440b50198e961c2480b41ad86b206b43fe88950f59405e34283a70ee140561ca80bb0351404e1a28347010940463a18701073e1daa807c87911121ffa806c0f90245402e03c854aa013227c3fd50078e860b4c38083591fde1d923acc6b70eb140163a6823b06f20d92801c743072e19c411987691fde0d527f3c5cf0dc2194c7f350018c6e0d827ffc2d5061d3ff615682589ff70cfc1854ff982e20d627fbc6e51feb1d243ad4ff3825e069a7f8c6dd0cae0dcc3a94feb8e863fc27f2c7431fd61e1c4488fe50ffa1dfc4508ff18ece1da434c861b0ea53f961a9869f1fc93fbe4508fed912a1ff27f5c7430ff622741a986a50ecd3fa616883508ebf1d243af4fe783aa178a7f2c3550c3e1d4a7f1c6030e3d3f863a18671045a1d9431688a11fbf22544354fdd87a2109437383ee9fb71d140b883549fb3227c44e4fd78dd61d7a7eac3d7081d) (ReplayFast.packedGroup 6 0x439678e8e971c1a0ec40c38ef2a19b0b1411d8274a0db1c244ec50638b9e214c3e185df04b2414e30182ad0d1d40f67978e9b062e3c723e3c8730f8d40de79d8e6d05d63e4a807c53f099d3fa601f804508cd37de4a589330032005c033801d00ee16742cf894102fa102c49f893702e202ec1fc8df6891719e42454e7584663fa241dc60b0e1620ea739cd8303d2395e15682889bfb075479d4da18cf21a4a6c1c60b1af719d43474d718ea6418c866481f90e6207a6b4c5890ec5356632785cf0dba1d0401f8045133a3564497823305a20d4421987fb113e214c2ee844b08ca26c23c3c7870ff513be27786cc9ab32674497823305a20d44336906a9293010402189489a8f0b7c3664d3f8e8e08cc1c783509a5f22a48464d0f85de216443987e099f700fc02182b7046e09d2668c1ef1e4d1f1612c885711121f12663c5eb145a0d42661c63f0d2532be8308800966f107c59b4ca1a01e1ab23e5c89f0f9531ce1018d46966f31cc0324a0f8cf21a324c1c983007e010c6c380d91bf9260e01f80431305276633b8770936b01040228e571ce6179c73a4993807e010c347863f04e9260e06980d11b4111c6116865303aa11c24bfc1d51e3920ee33a85fc8fa719ec15d868e88e31bf43378743073a07bc7068f2308e21f4a26ec4dd007e011432284651075252619f830c9077010402286c30d6220ec4a489fd12fe1e2c2b089d892ff157450449758a5e14324a4c041008a1b0c358856d1291257643988589077010402289af134a157c4d3878b0ac620ea4a4c4d5107726842b289c88f1714fc269473f8cd217a2323c8810f1601922bdc49321d6019226ec57b0d621ae44c98a0f0c2e18ec349894912fe25744b1860b0c061cfc36286c10c8e1c5c6bd8d2f01c2137439882cb010a14ec0ad816119f600e44ba8d71082a260c16282bb03ce20ec80d81ca8f7301943dc81d693071b6432785cf061a0c2c0e6836b0bbe1d4c42b8889112d25d667d803901c2102c01883d11ad2106c15d883b9a1e01246ac814f03f2352418b8207066d13766bd86b10d72258c69780e10e2e1cdc6c1841f02a216fc2498825110220ec2948527095e136426e840b005e0f446b484bb19f6057c08f44dd89b21d2c322863b1ae2138426e8d0f1b0a056404280e9090e16b24b7c159010915ee2348949141e25fc4ae863b0d26264c3a586b90d620b2c87090130e6e14ec2a4857a92c72dac4b1873692cf1524042496382c62cda4aec63b0c16180c2e78645009e0154243895d0e62258c4b7896690ef225443b86ac92df35ec6b8846d19d1259e361805100aa1ae428989b51b0613846b8496380a2343a4aec645009e18ec02a848700a21d2c35c86b10e6e25746878963062e35624b1c0531a91257628c898312ce25d44ae86690b1a25bc29a8963093a0fe4645496f8abe25ba64dc8390f43223c3d047938f2640dc1594b578faa0aca5a8c36f16a12ce659c836f16ad31d620e852898e731643c44c6b90762204633c7b50365315e2af8c5698bf32442b68c5e98af15942b18c568af7168c6c2874b0af6319c2b985750aee31e2633cc67190a161c6564c678b12163463a457b8e9615ec65a8c7b0b26328a2bdc74b18ce32a42bd8c8098cf15f42c08c7292ff18ec4bf869297ab2f546358c670ac2326a635c55b0aba316a5eaccb318c6159c64b47f582b604d23ebc7f50fad2efe8298792942f22243f44a0b8dc2277644488790d592706440883a92ff283c4a489930d721ac44ee8737068e25fa4cdc6fd0cd2144c288857107ea1dac83d85e892ff185c30586b90d621cdc50b86030b9e1cfc36186450c7625fc15e903d010a40c41c6829b00a2288428984870cd21bf45058cd113e525fe30586b90d621cdc50b874d0766438480d899b144224b44bf8397138128b68698800942f1d2c516834721c12776507860b0c2e180c4a485cf13261d2c322863b0a32277465f8a2d198e285c6628bd50ae231ac2978545195e168c042849d01d20af42438bbf07ea19b46454c6b93ba285c6354c8b8e06139483685e898d71d2c65f8ca10ab633125eac74b197e191431d8d850aea15cc6458caf090a122429d80e92061285e4c98a0f0c2e1d2c4ee8a2d0a9214fc0428ca101da1d2c65f864508c6158463549dd941e182c30b86031292173c4c986450c7627742d785490a6a14fc5058bd519861bfc39f86450c761d3402780551336288450b84870cd233463b590e51389330e04280cf01da03a423183f31af633446748d69006e1154044841b092a029464cc82318b3223c3c94bd593e64382505c571141616242c689f318ee02140748488941715c44ff8ca7010a164c074848918fd277650786171326191431d89dd196627fc5ea85710b0215f463f8ca7091214ec074808493bb283c305899313ba330c505853b1956162437e86690e9a312c156873f058a0aec5b48bb9045e0e5c62c905e9417282c8704c5983de30a24eeca0f0c161d342bb863b0c8a1cfc4a485cf0c0627745ea4bf18ab630f25eac9931b0a1d2c2d3853b21c12dae0b28b3781de021250bc393072e0aec5c449dd8aee013c02a899b1442121c33486fd12fe27141c9876b114a21cc43190c313e614bc2ad89dc941f18ec34649eb86e20dbc47b49c183de34fa4a4c949132718ec30a868c9293283c4f589c11326)) (q (ReplayFast.packedGroup 6 0x2834259c5d109651d4e2e788bf11c212ce33687050fd1119632b8741007e01144c8891912aa26542e786d9045a07bc33687050bd6217442f889f112a214c43584650bb911c648588f911ea23ec2e8866d0e0a07bc1198cc68193137447581eb1ab203248368471122a251449989530c9e1b6411985ec88e31374064906d11d607ac6ac86dd08e2195c25989231322286411685ed872e27b2259c8eb09ba07ac6ac80c908e241b40ea84b30ea6246449783930bd91d4e3c087528967137447581eb1ab20324238891709ba41b4259875288cb18b4219844b08ca26123a9c04303aa3cfa238d06d03d61d0423889231322242450c82c513260e5c3388d830c0639d450688010ba21bf443988630bd607bc4b844718dba41b40f5803f00ce006c02180750c9e11c40fb883b0ea623d448c892f124a0b1413a83930cd208ac4e8475383d61d4c3c0c38f073a26723a9c1eb007e010c47f4471922e41b40f58471096725541cb898088e3193c36e906d03d600fc02184b310b219c41628275045627440f58954819323ac26e81eb1ab21d04033801b00ea0e3445f81f71076032448a89451266252c2e7864f04660b4c1a881ef0e0a19b4400878110e611c449b40c980ce01d400d84dd11d607ac6ac88bf03ee20ec1c687410ea6195c0648923132228341168e750ba207bc382866d10021e0443989bf08e31f4443186790512414c2f542f58c061a3a064c8eb09ba07ac6ac88bf0ea60b3c36e806700ea006c0fb883b071a1d0402080450b9e07540648919124a08bc1a887050ff61ffc44f888905ea21e448f86ad0dce125c26a40c989ba23ac0f58d59117e1d4c0ea85cf0036005c32b86dd00ce01d40fb883b071a1d04038803f003a010c0228077045a240c73a87fb113e214c3e190630bc6097431e86770cf2115c064840908ca26ac4cf84711361240e0ea883b008633444ca475380ce01d400d81f710760e340f587410ea6248c4c88909141a39d416285d103de1c143368801132621cc30188630bd51d4e459838d03d600fc021875311ff12cc42c82c504ea08ac338864f0dba274446147e983de17aa3a9c06700ea006c0fb883b03d61c24856864f059e0e343a088c3046639d43ff88890fd21d4c48581ef0e0a19b43c090c511fe16844814753807e010c02282c504ea192423287529ab300fc021836b144627ac499837311f5288e162827a93db19c44e8c7411ae122760208045201d216636e874111ea23ec4848e750c9e1e1a3f0c6b509e21cda3a9c8c70aca2352259ca1912260b144c98d830c06356451141eb83d61ba416a894883d7019c03a801b03ee20ec021803f219a07ac836875309661f841b9891512a6252c1ce81ef1e3e095c6d847e18082010c47a891311ee242c1ce81ef1e3e0bb472a44b380ce01d400d81f7007e010c02288af113a1c042598915128a252c338822d073a173c0f78f651e3e36c42ed824f0bd641c414444b380ce01d400d81f7008200fc02184b3124628341ce81ef1e3e3d746d88e55049e0bac7a683b91ead12ce32b81d5059e1b74380806700ea006c0fb80430bda0e7425982ef06263c9a259c5cf0e82010402287e10fc621cc406885910fe178c35684970966247c37384d4913b010c49789531432288c0ea81ef07363c7a3a9c043007e43344b88931122e23e432781d5045a0dcc3a98259122e019c03a801b03ee010c2f6827f1e4d1d4e3a087c9101a226c7f845ed80863cfa0f5c06700ea006c03981f71076010c01f90cd0e8201c400c80170e2e0e341d280c5026a43a40f587010bda1d4c1b98915129619c411681ef113a3a5c7068da70342094482f489d845a19c4126825720be365c0d08d888ea7005c0388067018a010402188f511ee242c0f78f2705ce0bb47298dd71c720ed40c38e408bdb01d400d8067008600fc86681f710760e94874838d0e8217b449189451212283411682cf03de3fc433887011132225c44888731112227c3e887e9113a0a3c87983268bdb01d400d806700e6010c01f90cd03ee20ec1d290e90e02006409a801700e203141c687410c9e1b642f689d1122a252c33881ef21ca27b443988990ea527b611685cf007e01143e88863051217ac12785db1b652746380801700e2019c062838d00860b3c0ea90e51c1e249433889d10e1a27b40978e9b1bc20ebc1408e9893a31b6432785cf0e8227444da889f10ea2274356876b092e15c42cb8e1293a31b642e787410d6a1b9c4e882f5113e21d444e86ad0ed612642b88e138b0a27b48718a049c1f07bc45949b58b9e214c3ee85df05de180c194873485eb1b6432785cf10a61f742f184bd05e917b636c864f0e02005c0388067018a0e3441d8741008623d447b890b0ce207bc8728753059e173c44c889710e6222443187e90bda17ac18f83f50c06176c17589b49bab1b644c1c64f11571d043a941eb808600fc86683a521d200640398067026a005c03880c500ea006c0fb8741008200d400e804500ee25c44558931122e23e44b9864f0db219c41b9822d03aa1bf487281eb21d619e44ad8409017638447098de11c2a37541d883ad0282104c4c183371c1d43ce0d0876aa1d70e34831889f113a1dac2c88964a1d300640398067026a005c03880c500ea006c0fb8043125e254c50c89811226288c1b981d503de439241dc5d51075) (ReplayFast.packedGroup 6 0x146439d50a98d0a403284fc3a70d0a1dd2777c1711ddd42763888e40a1331a0c806508f8cc21d5a842c37b1fe941f6341859f0edd41de70581891bd941d60d783c8866f084419b506d843e079a833c2c320c70afc042505f820604d282ec1010269416e36a85230e3941663c487db0565415e3728756a0a70f7c2ee50518a3e1c72825c23306b1410e384902f8d061dba814c0e90195409e1168856a00f0f442054ff98a3a1c72271c6ff09c526d637089b488e31e04238499b8e86266a73ac2dd2181135e3a384d69b631d0c82f41ad8e8e06b2697c04f1b61322e2e88c8a9447057482c49bf807e409a47fc0e121dd227e38190c2912b1d2c858488f80aa410a446c7471ff122261c99006910f174469748818e8626fa43fc13311fd1f8635e87e090fb1d1c73a473f8ba21cfa43dc65f144521d632f90cc90b31c3442c48738e8e437a09bc051026d21c61c7906690db1d0c84e4125807e049242ec15f205121561da902e8bbb173c2ee410f8072043a2f4c5d10bd1076601d81d883af00ec0eb43e1807a0f821f1c03d07c5029e01b80a6815300dc05440a3806e028a052c037014904c60248130822700e408940bd808e02f20f9c04b03e507c602581f0822b00e408a43e5807a0f92088c03902210fee02683fa87fb01341fe47678e861d9a2f5c5d10bd5214644a88548f1f227c3c7482d913e2172413c89f105900564388014902721c440947bb90e21eea3cbc8710f2d1f6643887d8903721c4413481990e2206a408c88110211e8e44087a2901b220440c47ef901a1fba3f1c80d0fc51f2640687c88f6320343d8483590a220d23d7c8510f5d215e439886c909f222444347df91121f7a426c88910ad202e405884c902b202c40a484190162102415c80b10552076405881c9013213c40447db909e1f6a3e0c84f0f811ef642787bc901f223c4074779911a1de23dfc88d0f7d1ab643f86ac90df21f4356479190f61ab23c7c8750d5918b6437862c80cb1e4403247898f1e01923bdc78900c900563bd80148efb1df400a4805900a2034454876a86ab16441cc817106a61aac3a183550c561a94312876b1142210e44a88430ab10d463a3835086b31d1c1ac43538e8e0d4a1abc74706ad1dae3a1876a8ab31d142ac45df8b9e177a2f0c5cf0bc1178e2e785e28fcb01543f247dd809e1f724cfc65f133d1fd602887f4a0931d2c83649d98e9627624a4c6e9129140ee02790c6a07319746d04fe98cba3fa226ec74909b9405e3a5909ea01f1d2c856500d8e9642a214cc21905313fc610b905a9fbb014c82e40b181da02c27ebc7491fad3f5602a90569ecb08ec83e4f5780a242627a6c74920e93b3e33790769d371d34828447980aa11e274cc21720913a4602090389cab08748254e53808240ea720c74b202d07de02981f683f3014c0fc41fb80a607ea0ffc05303fd102e02a840a881f0154207440980aa1022203c055080d103602a840c9c7301547ea47738e961dca3b8c74b0ee11dd63a587748edf1d2c3b747778e961dda0fec05303f9078602181e086d31d341b440b5807e02d2059c03f0165072e2ec81ca87b7175c1ed41238082048a08fc041023d0476020811c819b013c06646018baa180270ac041201904e60288138827b014409e413b80a204ea065c04f0195031602780c4818f013c06340b7807e02da090c041024104d602881349c27010409245ff8baa17fa2fec5d50bf917ee2ea85fa83bf010c0ef41e78086079a0f1c04303c5079602181e487db01141f643eb808a0faa1f8c04507e10fbe02283ee87e701141f943618e9a0d821b1c74d06c50d963a6836486cf1d341b34e0f8e823fc23aec7490eb91d5e3a48756998f1d0466340238086008a67dc65f19f5383602990849c0f01147ee4de184a209346d647798ef200526ebccaf051d36ce21e84629b63031404b80990c95365e76c8ef90302386a6c4c643048e091436684ab895612b40194d719e0e35667d785bf1f6534be33485ea8fcb0f5c20447dd8132031a271c2cf0e861b840ea82ef0fc61f74406889f115221fc3f2876b0d5a138c1904cd18ca6075412c4cc78e8a1d0c65f4a198e1a19e42ea860b219d27b602a850e937f19b437e876a936310d424684748a8b1b9c2a28736933f0b1c6d049939c560a047b449838e1a144435a873692cf1c34373852f0e6d1e2e25284d28e7b1b9c3c5473b8e761abc39e490390f2173247fc4ad10b121e62a3896690d70324560486382b6056439b48598a76144a3fdc6790fd310f4244402380da008c0f147879c0e3a440c98ece83d7007c010817481932b8c2b08afa80cf01dc03a8043008201c403988eb00ce1f4c30580c903d60dac6ac8753867e0c1a0f5c07700ea01c403980670fa6182c064901919f623ac0f58753132225c45068a19045e0e4c8348805101a34ba3a9c65720321d4c11788f10f0e41a445f47878db21d043c3475380ee01d403880730192230a0f5c90b11f6242448988f90db207aa232cfd910a507ae1c9908f13062422064c2bb0cf609041d1901d0549019e475804100ce006c021807509ba07ac06486e9067e252418382cd0d7e07dc1b583830e6a20ec3018753071a41b43c084650fa2245c1c9892e8fa30e5c1c789808f0323e447a838f11f51d4e3a0847108ca08bc1a8880110e6218c459875312e2))) (q (q (ReplayFast.packedGroup 6 0x1f7c42789dd05e212c439052698cb61d5a806c6772019499e37b8a610df21bd452c8a670b3a1dba932c8570f21498e1c2837b149a0b4452852618b3e1dba92fc59f2085497611181e687e710b41f952598d9e297c36c86e114ca4964526525b885a0fb2273c69f0d321a743678a1710620c8427383290a321cda645c3f9191549661c28ff4a4af08bc1a852558cc2465a929c6eb1fe949461398279058602ca927c5cf14bd4496365923d224a0d9a7f9c39f1fe543ee45288a312ba213c2ef871f039a43ea926c6bf0611492e16a8fff0612057c08f5249894a153a923c8511109471613d827703b608f401951098dba0dbc4554ba98abe296a5b0c55f17511fbe25981ef10ce1fbc19346138c2644243004b5f96c247145af855f16c547162ad856916cd2d865b08b650ac62da2255c72b0e4a1b32099c02d004e04cc25541d785d6075a823c40b080e411c8e2472982b21cbc3948139248b041408186cca32302340729025016647ec062843d0d0e4642921c02d227549060b99169018948fe079811288cf119c31a845ea47b0b6c1228366a477043c19a87f90f4d487e20983cd0222487c1f0523982ba047a91bc0e1104a124423491fa8f7f056410d834883e31efc0f8827d018917ce2f984f9081548d606c8037009203cc919c77b0f420442918c6370c92118a917c02d005205ea916c16301ce4002915cc59014e092c0f35229885a19741f6503f885217d432e903f08113f4e2df8fd2902b0f8440a879aa44f01e42a7522588521032911c6af0d7a1342910c62f0c7a118a8c8c6652321487e40a87a8a43b04043fa521b8cc6467290cc20d007601240a290ba898b153c2a586e70e161b3225fc4bf098a1b3290bd0d30f21041e08386cca42b03cc08852138386078a17ec2fd0239484610b81f680c3131c08f405f80c2017c03181d70f7a1e9c3cc920f821e0034051520d89f604e2905c0fb023d48263de8798a40f46f4088520581ea0442901c08f0165480604d8174a3ff1ef43d351fd87a20fba05ec089017947ee04680e5018d1d967ec90090ec947e635086a923ef41cc8facfef06a147ce10f81e2a3e308840f051ef8aca2ae2800c045200147b685d80650f562074098801307f515ee20f85bf01c215ea8f5c49d0932325a8f4cca110f9479e390878f110547963528350a3c7107c6bb4d459ada35142f38d7ea3c312e408851df8cae1b6c45544ab895614428eec6bf0d9614428edc2330515401e2129006a3b306f40eb51d784ca07828eac045007e11828e9c1611c25474611d8364a39f05942a5807d0371473607580b6a397055c09d51c9876a3e4a8e3c0e70195471633f864aa387023c0ba51c18ce21daa8dfc1931c09421e1d48241210e1afc1b45179893245e28c6c651231946f63cb87a4a37709041b451b98dea1d9a1c0c66307021d7a8dbc101027146d61678320a36704bc19051b18dde1b328d7c663235b0e1c3af4db18ce236c28d5c67f0e2610142fd51a983aa1b842ef51a7873e21b28d2c62b06b1468e1d08766a33f0e848cf51a186de21f28cfc6710ed144be1bc912ea33b1bb43af519b8c06177a8a4c3a506f6451c8a4875e8efb20243be519981de06e28cbc6ed070a1d7a8cac395046622328c9c237054d464611b864aa31f14fc399518d87be178a23bc4390ce611da8c5c1ef218946263f786aca30f1e1431651858ffa1d9a82fc52f0dce129438689670a221b341a3905ea30736241b351818a6a45f28a2c7730eea1afc8a2511f887a19fc88f517f8e121dca89cc685227145a61d19168a2fb1c348bb517b8e1245da8bcc12f0a3a139a8bbc6e9067e1cda8bac155026922064409173a0f612ca8b8c70503de12cc86ad0d5063d45be16a8362a04f19cc813516d848e0d928b5c2ad22c945a6120911ca2cf08bc1b890d0a2cb02ec339828aa2c70ca44b3516185a643128afc3d109a545760f78f68936302ec33989b0a2b721bc2735097825e1c1c24c9096a2b304bc85b4ffb8dd23fea8abc64904ed45560978707216d11d621c80bb0ce611d28a9c2d306a545460ad813aa29f05c4776514d843607f28a5c07b00fe06e28a4c62f0c6e22528a3c6af0d6e1dc48a2c63f06c1450e0dc807b0691450625284d0a27f0f9c266513d85aa0c2a89dc157026944e61d38776a26f1e843bd513580f21542899c37f0ebd44c6343864aa25f08ec1b0512d85aa1b32895c097019944a611d911ca24f0914892c2472129448e0489024a243076c139511f880a121288ec3771d351dbe387867d0edd43961d190e4a2370cfc39a5091a122139a272c3f509c9446630185190e39445e3fe88aaa22b0f4420351139156432c1a9486f906a21ba888c4a50999090e0bf8ebc817f090c05f82a6a21f04d401380cca21b0e9c86d510b843a07da884c1c703ed441e07f82f9023944161f0881500c9440e36985dca20343ac44f50ff9a5e121a87ec82d110543ee1948308a1f3025406245438dce150c39b50f7820243ce0ac8134a1df1b4c302871ea1d710e424e885f10ca420c41088350ab211dc0c984ea847f0a9c154823f03f543a60af811ca1cb09041b050e3873220141aa50df812a0332867c0ff023943363c487db0561414e3289052a18f06d42e650c3812a031a860c43d090942c629f873aa15b1c0c45288a321a620c439f84e50c06) (ReplayFast.packedGroup 6 0xc1400486ef0a16491409a804b1c36339c674804d1c5e0c1437780090a06071c27d807f138607ea004c04b1c360134717800907c605640ad90351c4638cc2fa871b1c6d002618282e1095e002402b83e30236016c6ed88390f42044a1f1c3e3060a1bbc0258e1b009a38bc6748ce72515016e18284af00ae016c0ab815b1c1638cc93b852887c70f8c0268e2f084e109404083050dde134c25284a902710f8e04083050dde01347178ce919ce03e41f18e2305f228a21f1c305009a38bc2138083010201f437788ac860b013471789cf060a47f47164305860a376c0268e2f0bee13ec71985071c6a13644f4804b1c3612ec4ed893d14060f8c1888e170bb60bac71b8e230e5a1efa501c5b51c61276e25d84d90016002402b805b05c21bb408989db0f4a1ea4409884107c215ac2924305939e013471785f709f638cc4f4804b1c36385418283030dd2385c71191fd1c5a275c71b821d2169275e38d85db1425273e0268e2f0bee13ec71985071c6a13640258e1b0106100c2148425204207ec71b8e311c5a385c01685b50bb60f8c25d8ddb2472172c50143e38016015c02d852507c61cbe409883c8bef17dc040813a8bef1cbc719804d1c5e012c70d8e551c6e17dc09c815502b2376c711873b0e3612e44eb45f793d20134717802f005a03e42058ddb0bee44041f78e2d0976275c4e7871b0bb6388c1808e16a203012c70d87bf1c461c6c4eb84bb07de38b22fbc04d1c5e012c70d85f70d5e1ba470391011c5a385c25d85db139d1cbe0268e2f0096386c72a8e3713d2056c21381390a9a03e43748e070e5e376c7168e230622385c4a3c2eb0bb6251a4f4c04b1c3601347178ce919ce27a40ad84fb084e4a2e09c802f248a17e420548ad8096386c0268e2f19d2339c45681fb005a071c514c503027122b6719804b1c360134717805119d2339c2fa85f9251638dc922871b027222b420180848a07140c28586cc93d3012c70d804d1c5e33a467389e90a06142c3669245038e270c0fd807f0269270e0268e2f0a0e38d46738ce90a164914719804b1c3610142fa928b0ede38dc4e1871b21e6388a4e1ca290b32270a4f4c04b1c36013471789e90bf2339c6749297a48a04f24f4ce330096386c0268e2f200e38b494b90211caa385c71b85db139e27a428e8a12a06b020403f9034a52f395494b81590e754a5e09c8e55005a4a5639d821b03f54a3e07c815502714a2e2fa85f90e6549de2df8e30a4eb05540ac8ddb05d6388a939c1bf03bd45f6375908ea26703b4812510183c60c4411185fca1f70b6c1228360a10b180488585faa067199413c4c8b8e1249ca5d6c0ed08c12dd632e80eb08c52c965928bad03aa2dd2352c0e721f10e061c086a514b22ea45338c8b0b12296a645d29914ca1a9452c8381210a296c45988b5093a157c2b28a5d14a619742e185c90a3214f42a081b721c202143498da10d2a40cc33a8a550c06322c5305085a53249d2819c6670cd21a343078a609b1312742ac4ba9874a405a52fc695077e1cea352cba914ba0e0493b8a570a56170a1c0c3811b121a94532865b22651a969458a5f0c9e4a5453386a514c6440452c83811b121bd416a92590e9a421494b90fb14c2180c2ea87130cea40ca6c4c6ed0dde49d2352c74d220229641c082d50dd222d4459870d1b121a92842c37707011a9637482d506ee45f419f83670a5e14ec905830a8703293494a8a67220229649478a6314be0e0451786a5210a2992352c65303aa1c342b892591c1e0dcc44c8897112225743ef8fd90bbe43243018a610cea28642fd8a5509e619bc39d929106521a941774381a51e298c32f8381253a29821c0d28f14c60e04532864f04764a54533857124b219a486486fd25222294450836b12ba1dfc94d43818dca0e0294ec6750c161a3293ad27514c94a3e94a8a67220229642b886f52532299494588a5114225743bf8e0f145e08ec5d48a5d0b362954337928f14be4a6e7078a2f0cbe496432782c504e6466e34a81cd23352ea694c8ba8a5174a54533857125154a6632d837b0eb940ce81985faa52f193c30290faa363175438991b0a52b440452c8711252719dc939519d8cb60dfc8ce51b1894a46c25d4cba914c94a4688b8762a51f0dac3b188a10efe375452f52838e76151c2a48697a1c21a5634b862f0d29227e2e8889ea2034a0c12c8a6509b222d452d856514a6197488085ad087a40e4507856305920b2c52b845d2002431e2a090c6a20319dc2cf83a50d1a29544ec90db0c061bcc530866b22014a0e26c8a5d14b64a0c2d3528d8abe2992945d1a7149d44062e885710b3e29541fc9100a513157c52e52838abe4a0a943c405235649ec28b86010fea0874942c02d03ed4a0e8a48a64a5030e9486d527f82b204ea93ec3a522fd49ee20287130a1949e62c890c89ad31bfc6b44c678c8e319a93bd26714b549d652b856314b542163729084a4e70e943b8527182e23a1a937d0d7115241ca936d2470bbd499e2b1855b14ba1f5612c8a64855f036c15780a318b21f52931d2470e3943f638e90fd0bd1096612c87558cb61d7212cd26914be173c3728a630dda29343758a5724b20dac3aa9267070e0dec9318a2f14a2194c11781d524da214c3e185df04b2180c30282ad1af62982936c74724b21e3c24d8a5aa4d741cc31283508963)) (q (ReplayFast.packedGroup 6 0x1860b08060913f19ac44f51fd82061fd22f9c42f0be502f606880bca3af087c8eb48878dfa221a43fc70d10fd1cfe37e873e90e31d1c438412582ba049242ec04110b929461c08a50800b03940025101811a4402023c15d241500260238008a22b10948fe4633884a445226ec63309b93fc60df8ff09fab10947ea4e9980863a62937c39324de41a2999c22f07260d42998c70f21094c5e16c9316a65f108c64dc14d193511d62c78474a65b1c24807532ba0120d42994c23b06f222561d288948c37186c30f91f6a64f10bc2a84179844a05e28f6c21f03bd1eae43b87e7063d04c62168618800b02348fd86870189000e8f6800500061eac09853258c6a12228f0c0f5029a4782958c65f0d21077608f8e13004e4ac40ee9024a64700f440886470017002c1f0532181da4bc298fc0e921f14c7662c92e0977f2efc0d9531b804a0fba98cc62f0c7e09ca04ec09d0136192a055c0ab00654c5e16b8032a62b00c40f05211837e4842989c679087a197432550f585a60c9c87a83508e5f1cbc1f053118e222762896c74d22594c3e32e843d0ff64c36149930b81d234ba640c6e5211d1f8635a86bd0e6d1436287870d0fc2143263ccc8118f2163c6544c818b2a162c6405227899e13343778e52a0cb196c83242a980fa489a151c2a90c7e0a8a614cc150b3e30a2984ce9b0dda18dc3af530791521da23d8c7b11fe54c1616a83771ff51ec63d888a920214c0e305873aa5d74bac22e52f9a5f24bfa980c3711549117e8fe845ea5ff4b9457952f9a5ca4ba497c52fd8bae0fba97bd2f703514bee07390c2a5f34b9456c52f78f5e229a97ad2e5192d4bce07592f1811e4092972d2e50ab6157c57152ef8cba089c800845ca5231b4494852ed815a027e11e809e911308cc44452eb8cca409423352e98ad22bea973c39315114b9658292b58ac62b6a90ac14124294aae283813887d74aac23592b487a742ec41e852682130fac96683d30909041e0848106a5c71154970c08901a20292131c2630c954b7e2138084a5bb039c95852db890247ea13dc42f25b109c6138863704f54b660b290988be317c433d81f8a5af17940fd472f8e5e149296ac42908154b4e0b38731085e1532968c0eb01654b3e0759024a59b0f4421283eaa597037422980a4a593022c0524c5f8e22168462f52b5904a208c4068c59256a4b1e20a83faa58b01142158084a5871ecc0d952c188a20f8295fc08d01ca02ca95ec22320614ade62c880f256d4aee07c8138a5731a0c3ba52b788ae0f8495ac01101494ace04789bea56300640108084a55f070c16f52ad802e007c042430181fe047a17bc30105ee1b32955c41508d61242674cc5919d14aa622b80a4a54f0f4c1f652a590ee217c84552a38e1a1c2c20552a1809a0f348824cc185ee078a632cc6519621594660430382420be418186cca53f052490240918122024c325521b89ee486a41fc529107e0ce294dc42d07dd49ce10b9272a46700e4919521f8072053420f923280c303ec03042c78cbe0b1a90dc15b236d44060729024a13300fc075808498bf1a0c3bb4c57891610f424292210d0e440262ac5a121312f561c4921a90d721ac5ea8c5f0ad215ac62a486b98ae2f5214ec86b053a487c2b68ab6a43f2b6414ec5630aca2aca149c293053a192a904c0f523b312f490f40a9815248248ec528b82b613dc09c52778f121fe419a527581ea053425c8c9b8222326c292520f8902101a805c07d201546b624090c29033129429786e709a5001640c90bb000a0fea6a9c42509024452699c6630d6646b2685c4e11a1533d667a8d331aa60bb46794d3b81a633825edc5e717b534c6174814b021d31ce6988c731a7548360729101811a031285ac043007e09e282cd0bb0e361fdc19c503581b2395604580a29a6b055407c811e99eb34d467a82e719dd34d617482eb1a6934c610782091a611ee60de87b89c6f191c3bd879519d31e849074ce7957a181455d4a29803e01a405949db85fe276a509c15d1c25280e07d812293d3394c03583e280af055402b49db8bb2132a4ebc5d51602273e3028afe9387009c059494f9a2e344c1758cec928f01340248d02927b037c82c48ad885e18623c6c5d50bb207ea394c5bd0b7635ca2fcc22303c50b1e16386928bef22e445e808485830b04114868e87c701041f1450b83f60a92281c3110549132e11081e287c703ec0479078801301240048dec860b1e34292405b8c5e18dc153400999d2339c026804b1c5e386c02d85f50bf20c1400487330e6a13ec39440098012012c70d87bf1c46339c674804d1c5e016c2fc8305248a17d471b83111c2e0f8c719871b129e49d4175811d1bb50f8e0258e1b19ce33a40268e2f00b617e4182924507c50c160268e2f0096386c02d85f51c6e17e4004830519d2339c35b86e70f7e0c447118e17099638cc25f84c91c5a251c6ed405b8096386c0268e2f19d2339c02d81fb005a071c2858503206a04e2285c04d1c5e012c70d805b03f600b41f18e332042385c00483050dce1efc71184cb1c6e10a430c44cb8dce275c38d8e2d129e132c1758dda87c7056c906405b8096386c8108e17009a38bc041807f00b638cc27d840b005e04e202dc04b1c36086c711821d1c6e01fc00485190e361cec4a782eb1bb6015e07c811c801301347178ce719d2) (ReplayFast.packedGroup 6 0x1d66112904c85832c1c97f91f90e2e0ccc1bd90fb095e196c1608ff50eb21adc0f2824704820d8c5018381073a3e9c79f8e7105da2cd4926824d22663dfa8fcc33326124bfa613c16303712f161ce93ca89630cb41c982d30dea1d1c93591f909610cce97f865b06662764357875692db08bc93742c18cb6465c1c382c5078e0f0c0b1834904424c64160496983de1ffc50b831e86672c1c97f8aa50daa4ffc610849b0cb6465c5e2896912da1d541b58387184e0ccc5a2540f8936126465153ff954a1bd436a93fea81b00b40b9540387260b4c2c69402a7ff4ffc579540b8d5e49a2a04c59722f1501e4388a2d096550163e982a3043a08fa9c4c373222d477e117837123be432c1a844358e8e08bc21a9388a807126c337876b11424eb4a00c36b0eb94ffe2c8862aa0e341c414753fd843a07f2315c39105a61d1c24d817127f215643158627194222329fdc32d1f2d4fe61c882d302e24e3a9fbc2bb20714b461629038a3ef023c96850cd874241ca3f1c2bb215d1e46450876a8d5b0b4437a8607872e19c411991f686670b4411786f50e86173c32981d50f221ab44ae87c70fc6435c8d48cd104ba0bbc1a886090c0e036c199839721994fd68048852a72b05c43a39195271e1ffc9ca8558a7e70ab434953a588724e929f8c63f04ed09d632f8274a7df19bc2cc8762a23346ac88c927aa7db197c13b53eb856a09dc8fd9192a7d318148d445ed86e208bc32b85eca3bf0dc48ef4b6586e22d929f3c65723414f9607380c6a7c7228c4365355846e4d529f0cfb31f6e1c6c7c953dfa6fa1a4a9eec7110d994f6e17d86cca7b3010c020830ea7af1014389867f21094f562029084a7a719c488b51838e26460a9e8c59719450fce1f9868ca79f126c2e78ca0a11707bc84553cd8cf21a429e4c74327914eb63a38fed27594f2e3389072a76b4ed49de526b8ffe49aa9e4d1f90d5a277486b926b914649aa8fcc62923f1321664285990b2231ea642ccb50b1e32129e3c439204d4f167d98fab097639b2053c08901a2029a97fc4af25fd4e762e8843927394c3e9879038a7873ed471393c183423ada9dfc0bb1c4d4eb69d68876a77b19746d953bb887a1182083c09d020d4ee633e85faa76f1c7425b85dca76710f433c865d090a1fec88a93b308c14ed68808486a76702b405780c4a7631e8c41253af80f618621e9c42307a54eb631486a906a14eae2108646a753158c57e51b3859e1c1c8d953a78e1617ea9d2c67310ad4e8e02980550c0112c637d82cf0961326664c8490a187430c15353a181ea043a9c2c17127094d962e893649a8f00bc0188d46a73f194c2ee539d8cd621a27fcc6d51ff14dbe36a936e8def1b5437b417b811e05ea9cdc3ef08cd4e66013811ea72f1a1c2424ff98df23fe29cac62713b94d9638189dc8def174437b93648bfb19f438785fca7271a0c3f45391995e45929c7c747108a212c4ee90d70c520d62258c6d509614e360b884d6a46f191c91b50eb87f243ac44f538b808600fc1384efb82e22bea763c02b005e05f2083c10702f93a2677d8ec7032e3a229c4c65910ad380e7018e8d03423c126f2d3891d6a063c6f253898316061c712538784760b541be8366a70b126c2c784390ab14e0e1208364a703116422d864aa3770ea48dd47ab8ba21c140f787aaa6ff02440594279a4a2023c13c537d81da02da9bdc62f26f318f422e537788560fba9bac3dd08b941fe015907e824700bc0915373812244ca9b8c065105612429b7c6f90a3a1c829b6c0830a994dae15282a30d0e430a87fc63f0c86192487f503b854a40ec155504fa09e1fd428b53698056031a9b3c2db26820da21f5c45507d54d963a2849b10ed4d8e32e8679087a1fec2429101222a1182925c43d0cba1fec8808462a3e30b5492580fb1ffe47c4185524b85aa492c0f0807f0442047c1855361858a4d7e32f86928fd708cc16981ef063e0a2483087eaa49b3cfc12b8dc4a2431abc9264239847244829aec2411d354d6e86f80cd012e0d9a9acc1811c4d4d5e93f813b02aa0c2a8a9c2d302e212746509152a153167485453558cf60adc32f868f04e6180c0e6864f0db2177a9a9d351039a177c30192b0a1a322ac86590d0a30f10e48c39164a6a3197c9a7c23b04e54d369a0923ca6971c243b850d583de43549a4c60509654cae4488625265539ce739883aa68f16440b887690ece189431186a309ad4d1645587fd234d4d0e70787fd233d4bde338859901764bdc3b551f38cca40cc8f98276a68300a40168174a67f1abc3b85117a22e41ca8d0d1092196468292bc2d106da495a99ec32d0df61c7a271c5cf09c54a962e892a4907f054c41f44c58baa1312001c0490005460e3a69182933717444cd4e758d9639d2397c41d0e5d0fae06e83eaa543104c95040a9840602a2181c15f060548ee0a5923a8c271afc309457b82a215ea875c58f21d549be380926ea67701e490552918dea4a4295bc0d9256d1ec62cb87b09fe7165c7f9413380e604ca91ac143246945d607c91748fdf1c143f751f98c4247e28bcc70722f1438e2c890e2a6670b4c99953318cfa4cc22f8c21d0be10b0632f82c0a6730524088522d845248b20ebc20d03ad4cde2c291a6a3df157c8f750ef8dee43ba4d8c58313614cd61118130a6130dfc98452ed88824bb2660c2211981)))) (q (q (q (ReplayFast.packedGroup 6 0x197433b8f4d211e1a4c1d7933e887f118c2339221087e4a6c8594357908a212c4ee90d70c520d5a2fdc42b0a99139611993911a7d0cce8c48320858345e4199874705a61bec16085fb09ca0cb4536856114e9139628e84990daa12bc38b84e48bf70ccc16085fb15de15b455a45fb858245e453985fb28124ee45bcd40b1c8117ee1b5836d0eba198c51e4333a2f20b0436a84af0df61c5c1698747283a126428e8333065a13969b7888510ee355c6c0816726da0d22199c5fb22f229fca0e851d09320ccc8bc86d50df60b4c3a38f4d211e0dac3578e4116f20e3c69f93ad0ffe20bc442936513ba3fe42e7860309ca2fba5bcd26716f150762fd82c115de0ccc7a6908f06d61abc72093b985821b5437d8aeb0b9e4ee4169874713ba1ffc69f8a58a8130b040de8af096df0db45b75179a2f212bc9ff829ca2f350242fdc563058206f49d48ae722f20b0457384990daa1bec16987470ede427c57b85fb14b55026160925515de50248bcc57122f15026160925515de50243b7909f09321b5437d82d30e8e2c4c53285fb8bf6180c89a5409837a495458d51798a3a126416086d50df60b4c3a3812f22f220bc43b8d8122a234329dcc49909360b045735309838a07fa8a7c67726c144e610f83caa26b19dc85944e58e1e1dbc9dc857109c9416e1c883589a4f0b4c1c8817f06b11f2e03e913485830ccc3888d270cee40344ec838d074e31542578a5b04664be45648a5b017619cc16086fb0cb61f2a693cd270ab60b02693c5630666167438886d50df60d2c89c8c550ee605dc1c68d27229e2b4a693c2d30df6126c36a874704b208cc0b8888d1a4e3282199c1bd15fa158c0de856116362b0c3308f4d232e50841c38a81161e499c525838f06651f2e34686930c060ab482d828b0f96220a838c1ef20e24d2269fc2d31a7d49ae2cd85c4a01b167480651a584660d428a7c49b2611145e38985169fc70f441f648899fda420c4444bc58cf2121a5d2c55d158128be32a864f15751ef62af8a748f231bbc26684d107d21e420decba50f7a06f2444d1a50ab11ef62b287bd1112197c3f1834b02ee0e4c3b083ab229d222651b865d0fc628bc0b88888837b06f45d245f9837e17e20dec7bd037a507c51f41bd8f7a1b440de8761069628fc162941d06521bec52d8bc511461a544278fe2974b49aca128a49283e197c1628da124d606f41c987610df60b4c1a5941d174a0ca483988a3142e213c18f8a650df607bc5898b0d0cea1b4ca045425a84a0e4c169822f284e22847f6888ca84f164486c5425a4d62bea9e4cc9f26922eba9bcc2c5268f197c6d047bd86e21ef2199c6d305a60cb40ea925706da0ccc3ff533d8dae4cf2935c1bd0ea92f8632e842f08564de48594b7b825e329a592c2290d291e4608d808489634cd422e43538a560bc62cd85c283b34c649b041bd86d60d4c3de879116f606f45f08577164a43620dec36b07260b4c37d926b109e285c3ef860709620cb436b933d05e20bbc190831f041206f43d39214837b06f40ec44dba68e0d521a9c36b0f7a136c3c88b7b17c205c43c884db06d61ef45bd8be105a60e4c1a99347a1ae22a49a34be197d20e0c5b34b7b86d61ef43c883932666435c454934715f52c964508fed164a29fa5bbd0d71152200c3c1849d0b121dac3118558964b0dac999838314912c7628887131fa91f0629585c68f7b1bec36892fe89b71b5c26d41f38cb636820ecc7c10f7a07cc87781d88f2312c41c287910da61b5c8328be08f2341942588791070a0e1c1b5839305a61bec935884f0fbe181c258832d267a0bbc3018b731649136e1b586fb07260b4c9e4926b109e285c3ef84b1065a4cf41788721064203cc21184db19351e46832838514e1145e2028516896312c43c84acd8cf242ca3e9c65f0fa512c656682c10df61b54291836b07260b4c935884f0e3a180c9e484990962181c1c38385163a2dce32d87d2963b2c745bb822f24de19a43378b7b23562dca566cacd0f230dac36a942707261bec16987470f222bec524849b26661ffc4ee85cf16191e461b582c50cbe2bec6d0849b15a64eb4337858d0f21500e337858d0ed52b361c2836b07261bec32d8acd1b42283c3f182ad077a180c12c8671046641a440087ff21ae2574830884f1152476c3b580b90ae21fec2e5851928492b3632d8385070e1b541b586fb05a650a499987ff0fbe50ac19682ef03aa2b34a018af4a85729bca018a74a85328fca018a38a84f1bec97f54258daa1bec391832d14da414c53c45938cde164c3b54ba58ce22e9297fc2d30726186c45592ff279d508e03d80790691508632e87e284cf097c133864a974b19bc5d2541f8cbe1f8aa0ec3ab0785485e1e59055078917ee2e892170965100e30687130cea100c2fd541b85760eaa444c671111150662b18aaca82f158c551541585822a3aa09c0bb08ed46d619691b4a79f186c88b52ff91221894804906885830b0497f93cf074a2c1a9e7c2c10daa1bec97f8b07074e4f3a9ffc3850dda3fd29e7caa515e62bfc52e874705a64f3c8ca52ffa5fe4a649ff54118cf24c3a9eac71327a9502617a871e8243008409053e3820604f2984d3f9270918ae2c5862aa4cb173c93251f98cc61d72501d4090b2e20c49f143338fbe0bba160c2c1151d0486035812085830ccc160914925fd) (ReplayFast.packedGroup 6 0x1bb40648ba3163530ee324845c984707dc19d9216974703249d4472f8df21274169939488cb181439f40c98192164423280c90ae2510c87886ed0d6a1abc3978c25176e165c2cc9093194e31fc452928721a64d2465d472f88ca1cbc064857128861bd487886cf0d6a1abc3278c3b174645ac2cb8599191a306c60888a511464a1c4ae884f184618149db4bb58c064b9a5d1d0f10c9e119439780c90ae2510c37a86cf0d6a1abc2cb8599073e314c5d88ba3250e2ed430290b92119314ea21872f019216642cb90f10c9e15c437a86ef0d9e424c45288a312ba434c42793490ada4edc57b860318a644648348c5c98a74b9c6294465a8861bb48b4846522d209f43978c3b0ada467a61dd443182f06f45464bbd8ac62b9a5b6c60521f91cbe06486ef0e5e15dc56c472fa886032437a90f10dde30ec5b68bbd1922305c849872f18c52ef62c880c88e5f229445190d3109e4d243978bbc987730ec3778a56991b19c48664c3ba88603243778c3b037a164460b4c3b81921bbc8b485911875318e2c8859918dd2ef62c88c9496db16442cb8c8c8dd319e4242461da5ca3242258c5631519119662481bd18490d56291941483b3194c81340c98dda46140ec86ef0191076637686ef053a07648c286ed152e0d54a2184650936461437a874321e21bb436791a7114a228c450895d109e420c30e86030c0a12c44ae90f10b9e1bb4367916921fe4b9c9cf8c87177a4f1c5b6461d89364edc258c61d0ca615640b5938714910d568c283550dda2ab20ecd18506aa1bb462491850dda076463190f10ca64614a2184650dea1bb43678c25234e2294451895d109e4edc301860525ce32ea0ecc6ed28861194a249415230a2d9c11d93870dd20ddc32f81d9058a06dc9a88277011e02cc99f86950c7a19d42585185a886119487886cf230a193c37a8605217243228c2d4430dea11942b191850d9e43c43278767114a228c4278af712ba4edc301856d156e4b9e33a90b2a33f2e4ca108c30a30b11942b1835507420e7c8b5cbfd22d22e1285cc8a51146257442793b68e5f166c88c43558e5e510c37a90f107320d548c28dd486ab0e641aa91b928850d5639788a11fda0d54a2181bd0dda309262dc14f036642e419a472fa8861bb43978b6297f719d49b04b63837a2a5a397c39928861bd43b388a512ba1b3c878864f273e11941b885e18ac628fa232d44308ca06f43778a8888cb11942f086ef16c60dac3978b4b288643c432786f50d9e197c1628da1186a467c9f74b63a1e2193c37786cf16c51cbe23286ef0e5e2a7a5b1d34517f51cbea2185e121e21bd437783711baa22447ec92e70ecd178637686ef2886119461e81bd18311196232944316c644a41c694490dea1d9c62d94430dea44a41c687671142420c451884f114a257432f938702d60df437786ed21e21b3c22482c526a207348b5861d26a61a4464b86030ab21c7438f85e1093a12840a9872ea6a718f433a845d193e0f7430285e0a2d74d440e6865f26a618f49ba85e298b722944ae8b630dde1bb423290f106fa316c32890f10d9e466a5b1d0f10dde1bb42328b630ca6510c37a87430b9e45a45d7867123460e841168c19114a215c83090d3279219d49d286ed0dde43fc99f916b18e14e9662d8437192d1196a2190f10c9e1bd4367837708ca44a41c68767233f22944ae919a9fc31bb4377829c88cb1bbc51d86ed0dde0a743778ad922d2510c878864f06961bd43a185cf0dde19748cf88a514a20e841168fe1274a10cc562846508b9467e377919f234e2e0297ac6ed0dde4bd2a26c51f09d1512e8b48380a89316bc37686ef25f1511e570855b15f151162c2919ea5a31bfc57650ffa5a243fa9b9c37125fd43fea10865d0dde1acc3588679262640e416590ff222a4dcc82953b382ee480c11d827683b31ad435986b10d5e0b141e582f703b13f7e1168fdea73f0e0c8cdc2c5233607628f2c7690ece18948f2538f84664e929b1d38f0ab141a69d993628c571c1c3154465887a19e432e90f10dde1b3c35986b107ba4454243930b0d22180c8cf8465273d32863a182d3194241a2a21d4430dd22be2a21c6e90dde2b842b186e90dda2c5a28dc4990a36456a868c22f06e243428adc74705a604bc383915a835b04bc0d650eb8e0643aaa20c70125fd43c687886ef15b950fe3578e40a2331b3c35a9118a87b15a4a0a52878cfe4a1aa1dc68b0c9550e61d2911d0c7e1ddaa1bc37706c550d61d28377228d50c63428770a1e343c4a1854338cde16343b154318dda2c32a17d3f90ab150b655182c1151950ae29f86e70e6d50a624284270815509e1ee84cca84b0b149f6541da37a4852a05ce35030e3b0aa04c6f50ec54fa616786e310ed4eee252852f0a214ee610c81c5052207da221c48908864b523dcc2030f714eb61349320a73b04ec09a870d24894e462158045009e03a40bc536f9f0e397c25d8f80a6db0574729536785ba0da29b2c7a5022536d630281ef1b6944c61209130a67f1974349526781e648ca916c43710ad136e1cc84daa353194c9f4518d8e8a4e728c4c24526cd04ce03581328b271bfc2c9506b8dbe4632829c65d2775360636f90529aaf194c8d44d0f809e48b2660c1c319812fbe32991a903aa343a4b4c65d0d1d212e16989691a7d2116119906b1a7d20de3c288368c53)) (q (ReplayFast.packedGroup 6 0x274438b946b00a203e40559000937b08041118d071a7120a620b804d12c605442eb8d67085a0fb4224929b095e175424a88ff104a1c5c4e08619266a149410084d909c2191c947803b19fd1f6e2eb8d67085a0fb4a2989630e5206bc4de83e31a4220a43ed8d6c9a0f00ec633482992c606bc6b385d51faa401c9358af302fe155468385071af91f6e6b3945312c606bc394842d0bae0fb44de83e31a4235cc2248641082a125441487db0302338c072910120024bbc1258201056635324decd73009e01548b08ce31ada11b42e689bca8d723fc68e817f1a0951a60a881431a0d519e01d8037199135fe0c089629a77038469d4d6f807200ec6774d0b9afe342c6b74d179a42349438d8d16a8cb2a2c0de8aa0977b2ef45774d2d88920fc24b1c9631a59518e114904ca8c303aca2b49639ace18c431c89630d190abe102825105020abaa2fca69037a29aa473c8c511ce06f4460545d8f2e028a933c14124cd515636385d70d660fc4a2a83eca8b72ac405b85651a662b4aa2cc6390ee1258e02286390c62175c216929b12c61a4a8dbc157236d201602881011009515e0b281b8a70b03ac0dc496381de1aec3598227270a258c03581b9077e50aaa2ac42b09a1514e36385d70d66134494d545182ba06e2a27d2fd0102047aa24c6bb0d8e014402a8512a88703e483c4ce78baa339aa1fc5bd15714e669cc9024974b47bc5d28b04a87b009c91c4ab795f615ac55b543981ce06e2a1bc52506aa149a402c5d90bae00fc4024e0d84320a5c70654358116036c0515427853643e2a04c0f50292043a9e7c18719ad31460bf818119a92fde31886b30ead2dbe10e81fa96732ce46288b6f17ed1fae382866d071e1faa2f3c5e71ad5478e8f18423084235ca8f1d1e31afd179e6bb85e71a854f265728b1b0ad22c1a9e3c3bf0b994ede5258aaf06e22c6a9d2c7c904b94e7e6ab93f524ad4e3e9569024a71310bc9c2c22713a12ce659c837306e22f629bac6390c621a4a0fcc21d03f14d4e20a9232a65717542ec82c9057607e2992c38307954bde2ea85d709f6102a97ac4c725c932fe2ae8cbea5d3509c2ee52e588564bf296fc21f03c14af62ce8772a3f33d247c4824f1b9d47d6a0a8b02a3ab18bc992519fa82a272a8c2c3730bed3f362de85bb1f9945e61aa8720a2db14bc399516b8c2a185c04244739c6211cc7e24fc99f9e3f242368e349d4f04bc75351618cf20154027843d090d44663379408a1ff19f438793a2a1fb19e431a868ca1eb182c9d34fdf8cae3f7a878c043257943460178406a09f1afc82750cd89662aa285ec665217942e61498d2e887710ec2ac507187424bda837c0b3016e197c048506980aa4b7a828c6490c6e4752817c0e7202b508c1e04fe185aa50da0d6c2d303593f6e1bd9252851b27042944287851a18941434ba38cda2e8a657c371045e0e5c64fc6710d31325e32b938899230e448b04c8d818a43e48b64b77830238a21acc589093a2ddc4448359114218943b54887a11a41ec4434c6f8dfe165c3b54c3f8d3e22aa61ac12f21e92256381889498531bf43b54c1b8cae4342425c70510952ec61199165195e3f6a424c5cf0c9e21246ea49d18baa186234cc9d10d321a7c8fa4699a0e61a644e84ba786e24cca5d1c38f1a7e07bc6578288974308a41a44b8f819248440fb821b06112e2611181e097030b6c122836896db024405849799d6e061c713493d9c42061c75748958cd641ba423c6771129201604780328f730e1c8fc46a38d561a8c1cb880520951bb630d93cf265622aa28ec0c900860104186448fa1964692064c48f108e158ca21848f0f72147442386f90d9e24f438e8883104e162c8ac88852106032437686af1746300c9c2855b182a30a4817493d8c06032489a8fe0908f211ca21848f282a1bb49744847908e0324357907d1591211e24790f10d9e510c3dc851d16da2bdca21848f0192436c1d28aa322f22a323dcd443091e25e4a1e90f12886123c3dc884701921bb4357893c92f3211c80680c8908f2e8ca21848f12f21bb4a21848f1746211a4bece231d62061c780497992f20b042b18c1a92f3158c61f493d98aa4034a0a9293155a0b044be8979184a06c460a4847908e307a3dcc7b9091e0324a2186ed0d5e39045c482c1286a2e6a423c2c118851ee63dc9443091e50f424780c928861abc7208bb1170a1674160943917251ee62b1848e8e5f012c3dc46ef8e8e24f2247c6ef091e1cbc56d855f15b11cbe5d180c928861bbc36786af1c8241f44ec900d201e0e342b88847186a2e846378c6d0e5e303a423c6ef15b210e406486af201e15c48068e4121e2123c32787411746510c2e786ef0d9e2e044238a9e97032e3c5d38b8102e21be424e942e98bb432c6ea493d8b1e211e0b88439271e2004423847588ea4652247c6ed0dde306437686ef174630f41698c8d175e0e3ca2186fb04664bd406490f10d9e1abc83e8c710ce602ec8388c9f0ede15c42ce8c97191e47ac9ca41b18b060e540b8843918c606c4400884718b911d63558558836306c405d867308720e54119874720c2207c0ec9165051e11d4102848f12793236a1f80c898c705c421c90150f5a420c7f68c5d8ab21aac8254b6d8df20fe43358b6c974750d4064c6ef01922e8c5724c538df241422f4c66d0bd107662e781d89747) (ReplayFast.packedGroup 6 0x29ac36783e3153a19bc9f785990aab2294948895d06d60dcc8cd8a3487c71bac55686b30d62166c33c8aa3261e159454d4259954e12bc38b80c914d61bc43dc8a3507c6194c33c867b0cea2a7412c8aa9154608b48d4918d10a50feea108a5087c7196c3498aa70f7228d432980c914d6075432d875d06d61bac54f86b30d620ab45b682bb087e096454d822d0f8a41aa134c70105a60d62101c3cd07f5017602e93748157037c0d9405d9ace02ac97a94550c8218c402e84628163036494f808da37a4b2202ec05d0bce258a02ec05d275a359c05592f528aa112497284af12c6011436386c90162038469d8cf91a3a013c046929f20f21ea4085880b02b615bc2aa82691ae902c602e93ad1ace02ac97a8963016233b4101818119a5080e2ec91d71ace02ac97a80b119de33e402e93ad1ade5154224842b12c6011436386c9009e0234706939120f233c4679810b0096080c0a792f719ee105491b40b180ba4eb40768d67015610ac97a80450c72190436386c90162013c04690790216056c97b80c7090a09a627b813a816301749d680ed0bb2475c6b380ab0856258c022826902f20f8c058818119fa17648eb8d6701564bd40768045085605e402e93ad129e347436486b3061a18e432085d502b64bdc0428487044e086468a8d1b1a4a11b45ed40b192c605246b380ab25ca12bc2158cdd19ae338466c8cd5041a4bdc66f804d082a02c21f1c963024e0f8a134c96300a209a41f1cc51279d09a64b18cd5030233f202ec0ed0bb2475c6b380ab08564bd44b180450c72190436486b3061e09a402e939102f234ec0288055090e190c39483e31a06335467f8d0108da0bb449c43e392c605246b380ab25ca12bc1f192148e531ca44b1464380a2258c321872999c2061c68246438b7a258a02ec96300ba179e2de8d788823105485d4115883242ea02ecd6701564b94257826912c605242ec91d725ea33d408a87a70ff203b4208805d01c234ec6aa808d1c1a0cd46a18313018a0a6c6b044119ace02ac97284af04d2258c0a485d923ae4bd467a83f1822a0f8e3d092c284d3359c05592f50bb2475c6b780ed0856258c0228cf90b7a0384134805102b64bdc0bc808519ee33cc100804d082a053c633426992c6359c05592f519f203842de85d923ae33bc675826919ea33cc995820d19e20c5c62d426992c6359c05592f52722061c669411781d2509a058c0f5246502ae0558963035e190431884630162045c66784550b9a50fa08bc9630162359c2eb86310156190423183ed08220fc4257872902a2045c29289c10f6a03840d9411792c602c46b385d70c6202ac320846307da10942168411010602041f884af28aa136408b928f1a15045e318864108c61aec3598117042a083c13483e30e7211546738abe87c717542ec89db03f631ca134ccc913b6332a08bc4d904d21ca42ec8117006e519c4ed81e319960b8438d883e84d34aec4a3411782a2038439490bb107a14a439481af0b9a275a058cd670bae18c4055864108c60fb4212842d08220fc4257945512c61ca46b98ccd1aee35ac0a8803701b2013408b80b10609045e10a820f1aaa276c69c40b189b213849478d048157258c6b380450d8e1b242ec86b30156033c07080df1a7635cc6a5804f011a475c83c80b11a72356c134811709a233e418784b905da29c208bd1011a66013c022808d20f238342ea8117222a179c1f14117822e190a134c5d72536514c1138117200102ae36386b3015613444b181af0b9a09a21f1cb1315be158c57b42698c621acc3ab92f8815727a4055896304d2482c40283e3095e28a4224944900aa014c2ea88e311be23446a285e71a16181447f426993d2359c0558d070c6209a44ed86c70c82359c05591e312c61ca402286390d22089407689e50f1a0544a348d7300a234d43ed904d0f2202342128ce3090e35b4236945b15911e3631c86310d2203b44ed89631afe1e3463989bd19b7023488082b7856e03124deccd9137a336a3c6c2250f19279611285d50bb234946908d1302a2083c4de81fb1a291f6e028944284d302ac68b89631ace18e436486310bb21acc34891d7061202c41348027011a4df4a278449095e1f6c4f28ce49a2f02ac4f48d671a0f384c08e8643804e011431c86430c6217643488d070162475c89983e924a1341e01380210c7218c4348913301da418a4f4cd670156011436385d90bae1acc040807f00d601e497e83ed0f2212bc2688117089243a44f48033011a27946928ce59afe33924f2c9630fb635fc6708ce319ba1c6c47f47db9a42347468b88fe8157359c35d85d7085a4a6ca2980ab00fe057c2a289d08157175c6b3842d07da112494d84af28a6258c39481af0baa1f6c0a880ab00aa3f5480383e308d249ac26c88291a3a05fc5798d050aaa141c6ba4829883e124487685248157258c3ed81510bae359c21683ed08924a6c2578729015635ac20f8829040208741118d411a6e26f60258d0681571f6c2eb8d67085a0fb4224929b095e514c4b18729035e1aec36380ab137a20a468e880507c6144c68284e10b9a27924dec417009a0544036820104460f8c689803b060a1364270928f19f902ae3ed89631ace514c39480aa9053274438b88fe815705ac20b804d12c605442eb8d67085a0fb4224929b095e01142ec8829137a))) (q (q (ReplayFast.packedGroup 6 0x23ac18c837b214e006400b81748633230c45f831b07521d8c18c8ff712210c66310883f0dbe173c46d83190e020104021822f128225441b681d51942231c25a8e4c92833fdc18d483f86363fdc50a476386320e4c1d4831b06d620fc99990d711521d8c50a89e5211a28323b1c36b06324ccc400895d0ffe0b4c1c987010c420c6c3a185cf0dbe277424c849b0ec627c438680670cba26bc1ef8d81118e180c47fc0c922351d8e18d8763128223fc5b948db863601040218752918f24444a8933327ea3f9a1d4c3a911d522763809372907f0c6c67d89110f1b196c82b47638082010c4ed4621863601cc038807500ee231c46d89710c4227e48be89a90aba2274500473d83d220ea310c8c7142a0c6438088c70c4224244e5878d070626441b589450dba4bfa310c31b11b601140208819118e0c644f488a10c42436444e89e08c430c643b186210e02011418d804110321d0c4dd8e0f059e1b7444b89dd092e1cf44f1476386321c04022831b0082206441f876293d30c647f6877f174e383c4dd49d58092499a46dc9cd118f231c46d88cc92d71c2c305873291b7227418d48c793aa2334463896b12ca15744ac917d0abe25ea463c8db06321c0418d86e70e8627a445089ef11d645f446a855d118d27be2e78041008a1b646ea855f06d6135424b86cb10ee4f64167894093d3011418d80411032278a4f2c60b16e5275618d88cd113a275418d8045008220644488fd913c70c644f489e193ca278c2bb89e093d3469c18c49e58afa16244fa49d586360114020881911223f6418c803f12c23b3c4ad905312b2275433489730e16182c4f2896b0aba25924f2c6e7231d27566b48964931320ec485431b93121d3c18d9421053926ee4a29169132126264c488ea931b1c046504989931226324c7cf4d126926364c68f4d118d2636472831906f6230c0de88be931323ac46e88e5075226241ef80730082010c0228075131a23e416088fb22d20dec1a488f7065a399479982ed1f1d263645f93ff13120b041ef807300ea0d244c7898d1265263e0218045065a07547994989863627544af8319037a26244c6c37b21ca241e35b8ff48637241c18d88d4920f4194475431b8aca0c6c413cfe913590c6e18d8fe913510c6e4838fe90da6173c18c86f513ce1464295831b11062244390832919f6419447e89af1c1e269c49a431b93460c643a18fd9104e269441e849d216e1d9c3c7831b12b1241e7f488c7131a180c5b9898f120e15ac4fe498d99f6241c4f288dd063224144b281bd131a45a44a08d57248e4cf24c7c9f5120f237432889e50da60c6437a85cf1fd21d0c00b801d086e15744f38519120e1f6c22389bb0cde44642b288a51146282433d865b10ae213c3a4822b0e3a192c30285d51409241e039807711ba27942ae89e70a9e129428c86510da60c6437a89e90e3a222c441895d1fb2177c2b28a090dd627bc50285d50e2625ac67d81bd120e263c0ea912d128527be93c831893d3180c30291ab1409279e0208045099d27967f48b03135a27942b58a2493cb1bac4e449dfa2fa2c0c512855f13f527260398041008a01dc267924909a90c6618c89c911e1276e1c2875293af173c505486f893a21bc8aa44d380e6010402280770d5e134a4e5c3790f1927264c58e4089a71af4388854f09a5271e0cd81931d2526f670481971bbd26de02080431c863bd41768efe934f010402280c90a3a265636584d49317010402286af0d7a13524c3c6cb09a5258e76691bf1d1d0c6618c901911e123fe301939e8e5318ac09784e687530e1c3944319875223fc1d483190032005c0b9431987520c644c48963139601cc03b855112be0e444c3909d138d261e0398019026a257c4ea851f025e0e9c75c496392be01cc00c90a90272271c097927113910c6618c86f7132e25dc58190a913de28444fd86df0c551bde46182c1117d0c66039801d00ee16bc2a8896306321bdc26c8407130e0b044ad898b221a25ca4c5c5231315261e03b801d09b2101c2918987074e436c4ca898b87f23f1a37bc9a7213a262a18cc96318aa0c644b082c113150c664b18523134e26342b989550df201cc00c8c55027201c403a8077074e436c80e899522b204bc4178eb91d4a0c6437b49a78a460b04777896492c7156c4fd43a9875223c24a7c64f0cae24221d4c3a9210d24e64b28941065a27ea1d4c0750d0a0ea4120801b12720aac86d81fa928f25ec4a8832d144924e600c90be91ff26044ef8a2705822672468c5350b8d20fe4f3858913ed20f64d185891349202e2e788690f8633423edc7db13ea16044db4805934e15dc4d247db8aee16344dd478d856a4e2a394c2370cc642d2358d2e108da3262321c4251fc5179e1278e9c8603474c06483008bb3130426486cc8adf47d456d4555954a0cce2af8aa284b32a8c12c8aa506661bac2af8aac86670964552855b153d096612c8aaf06662ab43758a9f154618a41fdc56115350cce55387410d5e096455780c914d61b3c2e79417153e1b9c5558aa3201a27645418aa1071a0b3c19686fb025e1274199425984b22aac3728aad0dce0f8ea0b8a9e84b30f8c5508259153e2a9c3758aad0c9e032453586cf0b2e0fec54e866f0aaa3b3a1fdc5970cf22a8c9b08565146a2a6c9a183fa87c7096454f8aa70dd62ab432786f50192) (ReplayFast.packedGroup 6 0xd2449888f707122544039807100ea01dc8c280750632006c0fb807300323e4c7b18317026a3ada01ac03f008621ec1c4831900e6006400d80750dae073c0fb834906aa0f3c2699293006a04d44c8899911f625541b981d520790f3e03a8073039e0d2401f804310f60e2400c8017201a3fa409c8175079e12d44a3832d127215944ac44b5802e0c6403880c51d5e38840c98ede86ab01d403981cf069200fc021887b0082011403b8355201a15341e788bf065a3e3c7308f91097623321e7c38911d60dcc457435580ea01cc1a484b500ea01cc1a480770aa23e4c196895f06aa3eca0e7c03f008621ec12a891307120954515837300e601c4021807500ee26041a4832d1e5e075450d40358632006c01f804310f627641c68073003204d403a81f7071200d44bd891727ce23e201ac017063201c40628389065a1bec1608035122223d41b7893d1eaa38844db8281076e3dca01ac2d10e8e0e34020803f006a010c022836d24ae40f46dd8f8f1cc235447aa8e211d5e1ffc0e7824f13ba012c04480f31ee60f3c3bc83b70f3e4ce477f44b589c612d234ccf7b0c5b36e412b8f2c8c0f467c50345ed84662e8a227c319046608bc47a43898f1a23941c4906511990e261c483f784aa23c21c4d1490ded0dfe32d86770d1d007618c801b003a01dc930867d0e1e1dbc2ce840721090bbe0648ffe84ab0bbc475838906fe209c020803f27fe0fdc12a824f1b8236441bd844f03aa0bac4c88dbf072e0eb46e2444f904e19c43b1893284ab0dfc1c483f727fe209c116803f008636b412a88b900863cec1bd88270ce22374461844f072e0b443b2844d0dca1bcc4da444f904e230c35688e487ef00fc0218de087130e24227836b07ee3fdc9ff807300ea138c1a484b489c7010402182e705d2394225ac04100863cd41768e66889f0e241b583f71fee4ffc413837f045a19c418c801b128a25347fa86eb127624c4849839d114a4184869828b269202ec4a58a03126e19d49ea893e87ef0bbc475438985de0fdc1c48a14889b0b44303438985de0fdc1c48951104e0dfc02181d5089a3cb41d783a11e7d11360218f3a87ef0e241bf8041008601141fb8ff71fea357479d8e6d1f561b3c375844d03aa24ec1ef898e889b1d0c4a28a11139a0bac17286f5097612d48f343f7904e19c41bf822d07120dec1fb894513220e5c92b82d11002181c83086f50dfa0a24508873d14190fde3a188270ce20dfc116838906f600fc02180450ca6113c1fb88b903aa202c6d6844d1e81113e1bf8743104e19c411683890cb622e4329803f008a202c219846087ef209c1168671126a261466883970eca1f0a1c4d3ff104e0dfc116867105de236c4bd926f13310dfe01f804306fe21ec227890f0dea0bbc48485cf06fe0e249ff88f70e863fd41fb88a10dd62404482849b27d223e21c4c03f00860e22227c37f05de00fc0218ff7071321ec488437f85de0dfc488865f0712019c512438985de00fc021838910ea26621c4c6f506d6209c177860705a20e0c4a8437f870e0dfc32d836b104e19c447b837b11f60e5c11982d110fa181c40086f50dfa41844878e7312150dfe1b588270ce20e241bf88fb046649bc47c444b86de0c6a1fbc31907ee23d218dc3970fa109761b986550b9e075412e8fe70896115c9d2862c84bb0dcc32a885310b621a43e4844f04b90bbe18c88b306360bbc45743f7a12623e2177c3f705de251470788911fb2424c4b842ef80e601c403a8077230a08b433882ef0e8601cc038807500ee3754424889912ba138c2268fe70bed138e6ea88911fb2424c44c87c705de08b432a825d03aa24c21fbc31b0632236c1fb84e311e90fde18d82ef11b6195433883f71212264411683710d310fde46d83f70db217b4461431b84960fdc01f804306360dac43d431b86361e044138671100a0bbc32a91170dea1bfc380896112ee0104022881912bd1e0636c86dd12890bbe18c803f00860bbc3c08fe9123a24d447e883f072e20f241fc9a90c9e0c6448e803f0086468441ec875130920164138397100a230a413c3191165201601f804310e91f6e33a90f48f030bbc1fbc31911b60fdc1b58383118e253c47a87810fa308cc64f43f7808200fc021887b060e23e419f883e85df0fdc1774699872e1a621fbc31911b60fdc271c9231232245c36c889c87ef195c3b08671045a230c3e8832b86e21a62177c31b0fb601d418c801b03ee1d3c0398041007e006400e8043008a01dc177883b00ce19744d0891d126a26a44d58819073a19c41b981d503de04e44d1840b1b4e3a5c78f8e491e3a138c79183b106560fdc91a8ef285df0c644d28827135e383c167832d06e6225c44887df1fb20bbc84981d512451f6e4a0831b135e257c1b9865706321f6c7f489ad123a279c338852b107a4a423edc3730cae0c643ed89ad123a19c440292908fb7383c4488fd9007e011482989df12b61f6c88c49af9fd224d24d2c6d10dba25324a0c74f00ce19744ac47538082010c1b5875313d5236e020804301920ddc7ff48d59076283241fc0c9008200fc021883f037a231c7ff887b11f5231e1c1837711f520fe01f8043121e18861c1887a8637158c46a431986360c621d4c2cf13ad0c6618c86210ac60c64310856d13490c6e18c874f07520c6a3b1c96d12610ea632e80668633)) (q (ReplayFast.packedGroup 6 0x21c8db84af05c203540548763056628e46f0862c8ec73b047cc8fc31b963e140a2821108ae1d8a159c41508da37b47118e1f1c2e363470d814504a21cba054cfc11b923e0c7a18f6b1f8a114c12880a8847b00a407d823d056623965c4869485670c2416a8176847b09dc11e823b02e503567bd80d51f26084438b82e111ca45d48fb8eb71b82051406d83390fee1f6415882b304fa093c3528f3b1c4e0a049088f6291cb3e4c108871701920b847368ffb060e052c35f82d706721cd43fb82230fb2078412582b323ee036c6e040d5802e3e4c7bd80c905c2197481c92fb1c4e03547fd883f060e1afc16b82d902e63b1c39a801f011e47145c440d581aa084438b91751d6e051419c87f70fb20ac4159828104963d8c9798e9911c337041278f3a91bb1d2c9ee4895912a41ec2c946e18b9e1b84167887691b71b1c35e86c30d6a4a5a46ad077033e063474a48cd828e13842368828835b0e440d648c781d240ba28dc57f0a351bde07d86f68823013420848c38736462a2ecc5d92421113e0b2844e80e30364038425d8e820972180c161060122fe3a08fde86b31bfc1ac48b9872a2ec2459c6cb209d22be1ca8c628e5f00ec397487ba7522c6a3e4c6790f9121d63a6913090d3055c0dc46a38ce21a8a431c66b21d5216e2c5915490970e3c425410f8282043a424c0f51a61080e209820280e70b5403944a18e224af221dc4a1087520fe064913c907b0324896430981920c22187c0c9061d0c2e064830a8de303243784621894a1882419c2c506f24d42413c74722a520663a2918690170e549ca4805846e4faa3e9c0c923e11f4604e8174887f197421f47c9887a4ed23e1c70521a91e0606493568ef31c4c94347658dc22fba3b1c03d25411d4e00b842f044e2daa087c0f3021d001e22993230f2a0294003801100351cf607d90be8def0574729916902e50c4606483108823038420843fb95460fec54f46e58dca3c3c78c81a51c151b963728fbf031a38d2372c191031e38aa30fc373150113ae3bf8fed05a2442430f835088ef12742758477103e20ca0e7c4a50a5e073a356c62f0c6a121a331c6af0d6a144a310c05500a214bc38685128c0f430424580052441175656690390cba10f433c85d70baa017496a83dd090e414c5d68cda8bb7005c5669039044e19e421e87fb090a4c3c074842920621acc36386bb13a214ec43185108bb3408430587d31d310c36064830c8a3b13dc8a844e382b204d409d85092489134e8148483261512d632e929c8953183c6bd447184a250d2230c0172025113e850854e87ef05842ec830087132c5c1aacabf0aca2be218cc4a50e1a25d212ac74d05aa46c20e7c6e709a1070e254817482f305e465f8cc482f315ac58340778e1a1b9c8b64075856a464c1518ff1263101ce064837d061101c65df903480cf090415240458cc609c413b81c103c5010e00b808502f2089c39a4041802e01444b7403f81920ecc183830b043e070c0f0401d8c1a1a3200dc03d08a6106c882401784aa01cc00e8017039e267200bc017003a0b3428e80c927b20ee41d680750632006c0fb83f706aa01cc01f804300ee436c30c88bf05a624644cb88c7155218140f78db51e4a093c7a8401d8712019c00e836b0082158c25a896480830114020801701924f6436584d5119900761c4844f06520d5403382551baa225c448884f2012118423890ef09a601c400e898080e30e241aa80671baa22448048471112e213c227832900ea0c6400d81f70db234fc37d80710e3d134e18c89251a7e25ca238c3f70632249c69f897688c3005c1fb806701920c644e486070ad2257c69f891e889f0e2400b804300820c1c1c1836b00ce0d54227847108c112d61fb82c111c911c600b851d0d7e0c6412a838d072a2764497446198ba0d421fbc319116601d418c801b002e07dc064833f12921afc39a883b0086005c020833f060e0dac1c4860311c222fc1e7c4b3145a34fa1c4c07311850d5603988c3002e00fc0218621115e0d5400b83cf067e2524166801700ce0e244b8838f23be269c4e643cf80ce0dc41c489711a7e435c44d88ab0da228421c4c31912450d564a78066839f0b4c4c0407391b6005a033c38911d500d6324846080330e3c8d0401784aa23c401a806725261afc1d28019002e05d41b4905107120a72033c3f713164a4a01ac0350712019c1fb407184aa0c6449786030c0a17f44924067a29e0e2a01ac38904aa0c640388017003601d401a80670c5e1974039895312a2245449a932d191607dc41d80c51bee15ac4a140738712019c317803f008621ec12a8073039e28ac4888c8b06da26620e7c2550ea60dcc47d8c8b122501ce1c480670cba00fc021887b0632006c03a81f7107601cc4bd891711f225c44ac89730e8208b4336825c80e701d418c801b03ee20ec01f804310f60e24039892b1222285450f81ef12fd01ce16780750632006c0fb883b0712019c3178045007e010c43d82550e8201cc48988f51312242464581ef08e23c742ed8f5e80e701d418c801b03ee0e24033862f04aa01cc038803f008601dc0e78a1b11aa248c64581ef132236bc78e824f0bd9073e0218dfc806b00fc021887b07120c640398019003601d401a894d121e28941b981f7069225dc50881d5026a40f201ac03f008621ec0398075006a) (q (ReplayFast.packedGroup 6 0x3f2a112c21f044a0c1a513ced31c16064c74a4a259c62061c7604a1f809e039404243f182920fc2413c707104d286e217854e942b16f47c24a11832e3e22407c055084a02123fbc34b06e904560268114801700f419c87f30fee203c00590ba941b0a849084a0b88464162504c58b164d281e2af8afc926b0cec49a4a0588a24822501c41b079a2052104ca030412084c1028f588413280c7a582091ee9280e103821504223d42500cf5b040a3dda4ffc1bf20a927f617482ed1e61236e28088da93f708549d549f5843207da48bc6ff122921d61d190e510ea43ec48b49bd886e4e324d4ce811d9a061c6f94991932206640c181951bbd26464b1818102fe379a483c8e1135205fc0c28dea91c323844d489bc91c337bc73c81a11da12316a0e80a288af115c22a84511b8d115e7e184571b9511b670f846d1f051f6e7e4846f08d638ba3c7c20d04223cb2003c41b000d1a6634c8de111c11b1656784b314a90bee17d890687c72a6c2ae8aa2870b0b541f18aad0d6e423c55183851535154e3ed8aa8870b0e142b0899087c70b542a983e28aab34344ee455385aa2a9c16a89fb13ea2aac36882d9118a0b5c44a8a830aaa2abc3a089e1059a173c327855310a6197422e83dd07ce1b1448145538e023f643c7886d0aa62a8a362c6c90d8a17743028aa90cba19d4048846293eb0b544fa8aa50d961afc35b853f09a20be4a1549fb85aa2a6c16a89f98aca2a8a4fbc3e7006527964e38aa88aab279416a855493cb0b5435f89e520fa2a724f2c9e513ee0e9c52849f785ae0b5435f900f04fa2a0c2b8859d15462a8405d8707025e11dc1fa83f926622aa24f2c9e514a20b5454189e105ae27dc33e8aa903fe45724fbc6bf0ee127d616a833293e7156c54649f18ad62a124f7c9e7152d27ae54b8a8f13cf157c54649e193c2279c1cc89e987222a624f3c9e113c60e344f2c6bf2861278e1ca8391149d278616a86bf15060e6c1cf8a511c822aba4efc59f2571276e1b8822f0cae30fc1a849d7912a4102134c17104d127462b28aba865708bc19549cd81924f6a4e5c657195d2726117837124dd271e8b99092938b03ec8e14113828a03cc17481128003114420d80dd09222094411881118b2000495449bb8d6e1b2c26649b7879a4b024dac0391c6d26be98a925a8533039c907848126d1099e0df829900a610b474c8267112a4a9a4d6c1650a9526ae908821d127d26a60c089c6934f00b4013824883931b340e4864a931b173c4c642df80520b7a4d2c1c703f5179e2f38eaa93473b8471f82eb1da926862d385a50d064d2a4cecef11f7e060c78c4989954a05c4579497592ea2624656858b196926666c78dbd05d636aa0e4c1c904920b7e01382de932f014c10e80849323494c54f434583ce49741a2873a931f03a41e3498b85ba05d24c4c59127a126162c889818b322b222c4c5890b1a2b1a4bfcfd31f9d25ee1ce8a5092e70e644b944bb9f5239ac25d8fb092ef1c349dd40d581aa38441278d8a92e725cc61549758b0a15fc2bc8ca892e70e44626438f92e63134615838f177525ce4b98b95073a2ffa4b9c39707262e1a4b8c39b072a0e84602496f973a0e7c5be49658e020c7a273c4e71015258660081ef172d257e5fc82cf1791176e5e882cf17f917562ed85d52821256e36e836f2881256679b8f8d05d639a24aac2d703c1254e0db81b512a6005c2a3869692a706dc0da801714bd25460f7866d073608cc1698dd71119253e36684cd07ba01724a6c1e1067644e24a5c66d2115252636a9178909b1b4c426884f0bbe1c7c0e6832906111c8619686fb0e410aae81d80950555251e111822906190af615e80c1128b1ab434942e596660dc45e842e385c60b9473549438a5e14ac58143d5885a0f541f74941844a0884138493f86120b5c0fb493d81e634c249dc0e7235924e606e92c889d70dbc2754815a596114c40a4937872e470249ac3c3043e0c22499c7010e1a14bc4b384a500ee0ca43018321024e266a498c24107460a9a3b4c55f114e15dc3b48937126624d445385770cde1d9c43686ff126124de49a8577114e24ac4368c2c926724d42bb88a72372157c4998c2e926b196c3ab80c90eba1e342bb88a72372200c3dc837b125d24ce2bb88a710d924c660f8a19182924be5238a7d24ae2aaa495c6691851249e1bd8f4c8ff71fec90693bc8e471b4c9368722924b1d149164923874a412248fc3a306d1247638487369233366c6e684e11b91245e16e8444922b165c0979091122908f61ce823c922b165c80849138b2a38d2488c0fb02e5243e102831712170ba491d4017802e45aa484c01720d11a5e00b86968f23005c3c84905802e460a481c017262d240600b928291fb005c89348fb802e449247cc01720cd23de00b890290f3005c43c48f5802e2daa478c01721c123ae00b8e74888b005c2224895802e42023b1c017212918b600b90308067005c0194085802e0212159c9ff13e627144318a20815303241d883b7076a02a47fd883f060e1afc16b82d922ee1cd40b282230c2a2e2432f82b3255a05ca159c01700d203ac76391c4815303ec0548174847b07bc44a40a9876a0edc1d880a881ab09441268d868153005c04a8029011e08f432f88e5224245dc06487350c1600ac023896725aa1ab40ae801f22d6033c30b81fb00c2) (ReplayFast.packedGroup 6 0x15c0ba9201012a47cc5a88ce285c7133c85283dd21ca2c145748af3070229dc57f86ff093a1b7432791a30b9e2294451895d13ba0b8c2f14bff938a023c5d6934d25f22adc2d384cf07ce00cc080874d232232825a8cb5116092fb611d9424975b25d40bb85a71a8e2eb44c48ee6975b351c5d68b691a662fb22edccf30bb52fb668c8b0296d32c149808a4092e725cc626839f17fd2d4653b837314812cd659a8b6906e62d4259acbed17a60dc459a4b6996d20db46254d478b4e25fa132c2651995148e291851f15ad35164f0830a9a8706f45274d419da206547494d3b8d7a133269ccaad14fe0db45244d25873e0e6454145b18b623492698c9e31a6134dea328aec9a6329441d08d3694531bfc3808a8a8c3f2c6c30f8a4a8b6734c42dc85bb1e1116c62d885b31e1525be514896e9417054c5054d3787362a62699c2c519691f7632b87dc9a633ee42de8f0a9a570dc46684d2986e20dcc5354b63955a2d8c58b4d259e1a16ec7de43439fda1dfc4ed434186860d02399c0170e6507060e092de84c34c4c9de863f04c24d7a691cfcd1e2e16e478a497f9a4625fc78c44478c2a111a691c5b10b663c5a690ce6f1f2a0bac79e4d139a262c6267ec6350c7a1a4a4fbc67919fa40e2056c0ad13ed3476536855d14e9346e55f855d15f12d8e5b18b1a9a332c1c68bca8f037a2a9268acddb05023962689cd1315c92e960858b81174a0da2689caaf05822a62688c67726bd02769178ec702020272685c67b2809341e73e8df1030e3b22682c66f2521340e6f682811d5134060b0842b098e154267fc42f0d2933f6986848699f7435c9834cf9809e01542454cf795ba28ec0ea8a7099eb19749e6434186820212679c2d305a22f0a4a8c0bb12a133c654f8a57139628ea677cfef126d1f763278a42888f4c6c00b42938fba0a4a16fc2df088d0c5618a8e6699db066c7024ceb87220e744b74993932609fc1418e1a99cf339c6758195033237b2675cdfb033e3a1a673ce2b1d7a064c7764cd595aa2b4454e81bd150d27364e692ae987711149cb429f853e30ea657ccd51a5634440ce8d2899433284657940a99cb04048e145798af22c1c2c88af28af315e42c28afc800f0374003403f875e00fa358c4150d61338e6f28e02999b45346664269872609a2670c58f28250af633d82bc915f163c4574cdf828248fa4e1c0eb138533762cf939299b705749c249af844626ba40cc6731031006e06e801a8d6303743584cd99efe3b740ce8f8899af0d6c1e44cd599aa06140c88d1899ab358c0c18d2299a73be475481871c3531e61d0839912dd2eae3c6852f25f12d8663c8bab16c22eba668ca47146a06f45194c858e0229a2479ce7711e63e722c0c467156d15d664285750b0a2b522bac5750b022bf263ccc790ab615a45db4c799766158c5dc49818dce1cd2479c2eb1e91023606e808c91cf239c479458998f216244c0462fa57e42f488042a58c5e18dc1524ccf951a06f455142fb860e0bec1854ccda42207fc16b83089997087c664c95503cd071601481c5137d3316802912306c932fe6ce8d95032e368a483ccbf120e05fc0c28ec2997f3b4c74a81971e31270e4e192389223023c4884cb5867e0f2a657c18f031637b23edc1ef254911ce3ed84731f9132b606b80e31c3d32a60bb8a2699433a5478c81a11c15327e06d80dd1f0932663628a86991708341038f2697a305240a78e66920f3a1c0c58ef091c3241c5e888e0959f2b3c7444bbf907a05da4bcc9791e0d09be5df826e98e7369422a8f1498c714fc14e4c5d81a603646c64a25944a3c52628cc1301762e1a61fcf011d2a0c5c77c45fb898e17ea4b1d28f12c508fe86d823e987707140fb4c2f8282052c7584c2d8f1a4be25dfcbbf1cb60b9c72542778cca09da615c143029e3ac2614c31d062e3e5a189cebd1d520c4c7584c23867e0c2260fc1931dd1301634280ca980312744054bef853640a2021c0ed0085090e1218ed31d2a0654787424384863bb40c48e868487060c1214bdb88fa42e25e4c1811c552646318905705391e1e3c38991030205fc6f444bd9cbe12f47c04a27944e2f245e8cdfb030e3a1a5e4c18102fe37b24d2c78d156d243e079890e806b18dc01a430da04226941864097812e031a320c6310c8211724aac955061527de44a89f707b52e96123803292ab25541834ab7974a2adc579490392060c2a5dfc26f05da0ba47944bbb82c2482a567cacf031605fc76d4bb182ce0d225d6ca77160a0dbc5524ba3811e070a17ec02903c509ae130826b0c9503fe0b080ff05fa0fda5ced2eb01652e5e31a9156971718bc9f84b8988560fb2285c161219d09be7958f7305d6397204bc029012e142a131c26f04c50f6e019876307b5082610081fd04112df60b38221069126a6279860092c726a44b149958d6e2652124d40d04912dae2eb8408966718dc61d45d78bae351a4c8cdf5030e3a0a11fc685047d258e4b189911bde067c73c4acf9cf6061475547f182fe06240c58eea813b027401941f183e21fc255dce1f1dba064c7564a5f9dfa387c0c38eac945b48445168c2291ab23547158f0f030e3af2505c215141528b616b830e8ee339043b987710c5e134a40ac41b102928ae0c98dd2935326444d4818d03123772514c391171510665148fd108323f12514c421082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17407f487580ba21d24ebc05d13ad099e02e826689c7017427144d380ba134a46ec05d11b90fde02e83f6860301741804dfd80ba41ba5b6c05d16d937ee02e939c820f01740834df780ba4c4a41ec05d1079024602e8090860701741814df580ba49126f8c05d232137be02e9046895701742554de980ba40fa25fc05d097d34be02e8d2e9447017451144ed80ba13b23e8c05d0fa1192e02e864a8d9b01743664de580ba1d3482f4de38b1e3bc263ccc7915c137860f78cd2982f305c57c4ddf950a06f455f497b872625ea6ebc6f50e022a5223ec05d0cf218dc324847c9b9b28cc0978a3c890f18dc31f868c88fb11f42434dc980ba1c344b384e30c86144a6e3c12f03de3a826dec377107d357632b8655146d34a66948a3506de28c268ccf5711a9345e41982c506f208ec6ae83ca8237046c0b44cfb80ba057c883872697872f0c0f78be699f333b4578858b15f933b62c8859715cd0a4e814805d01d20a4a63cca89037a2a7a631c7611a4a45a46984c4d812a490261dc76118f102d605b937d00f602d25bbca2717de090a3f8cb77030a062c73f46e18aae1b8462687f11d01305660a8bdd065a322205fc6f525a102d695f80b5016e0a8c01480be97ef0644626472d97ee1cb40ce8191034a37ba396cbf70e5a3b440cc8e0897ef2fdc61d8ced1d9930ee0c2818f1be52fde3968f0c93d327a45574bed8d6e34620c6c38d031912a64fa84a8932319c467d440d9c721032281c16b0a05253e67c8c3a929b4f8c3c046138c264e9a370c1850dc12336050894e90df0b4c82d48278afe425a12fc37917d9070612f81c08d831c1c4374587929a079223bc58708ed1ace06b88cc8c730e44413432b8cae0caa318cd17160511c606d847080bb36f431c86310d66017434646b397ee1aca02ec05d0c7218c49c486928d671b04359829c8c832aa4522837116250176631805d07ba190436086b31321318e318905700ba0f743208ab70c62415c02e83dd0c82318a6dec05d07ba190259ac33f166936ee11183089b6b0084035811e9a1705dc9008e9a80b7016c685424f9b8a3cfc1278f7e9b5f33f45e2447d88fa19e498686929b571a24a1d4da7828a053c74a47d784220ac43eb8334975b009c09e4a01975a28022f1ce2305023d6a0c6c5e3031a060c6fd4d9da39a02dc9be9423079136560f182709a0f341c6ca8e0103263a2a6cac18102fe378a614cf6918523af26c8cfb30b723eba6c7c08101060d226c5c6190d291f2e3e594569b0f00a40ef4d818d2a35fe33a86189afb03bca2849f7a0a610f480389f69af303ac6134d778e22516446e42fd84e208dc17e80c4838b07140fb4511921214425d5c535175535d611d912298bb31744a78da49ae7129427c915f0a1d0a2e338828a850b264c7bf8f53050a387a6b7cc291ed135b61de8754895312a40fb4cc38c6e330a6b5c67923aa1a4a5b5c5b51f0d12a625481fe89ff141427f8b6a83f317d40fc450b89ea142a6b4c4f92281359e263929a821712b416e810a8fd3119c9bd862f0fd113e635786b50a2113be27c84ee9ac700a48124d51883e12448768d509ac314ec29c808493fb27f472782e71cc535766608366838b06fc0e24d5b883e0c126aac52b2149354620f852696d710a45b54d4d82ba433a67dc39719f646922a9c3f507f2154a390c6d70e411ce628c87389a97174433689249a8300c420543a98e0e0ea2340c657204d118e32e8462854f1a0415342c3858640525acc5cf1a812cf65ac81bd167918469108467200e4302200c67f080218449d346bb8d763fe26a3c6d10e3935063a382d10dc647a2699c6f527951036822840c8ba7447447e883c893f174c24f89dc9a331afc39b47c58ca6075456690390c060ab43e28d5689bf3ecc75b84df1f690d66168835886af1d1c1ab46bb8c062b32359c6bb0d65342636c885125d1024e05b902527021974049845c97632ec41e24cef8e0e0b4c4ee487d872e33bc43e46c79ec6484479d46458d961b1a141c283050a3d3a05fcfdd017d18f631a863d0d1918ee31d8645091133ce02d90ae99c743f45e24cc7858a2da25bbcecb032e3a322abcb770aae3c32626c6e11d9a068c73c42af81120aba5ffc039226e21225d6c20704223d4a4a7cc5d01a2382a364c2c525611b1e47e836885ef332417b81e68d671acc36486c7129d092611081de8137026c1244503975a24540ca8dea846f08dc28147939de21e4c7c44bad833224523c9cdcf1cee3ed45d68f9c88e309443c98470975b21248de847096ef155c6a049159c523bac0c98eba917f3de471282811ec11cb6396818316ed1cb6775818d1bf1155e2ab872c8ebf0aec98f472d8fe23a140c88e808e4f1cb439386cc8dc3065c0ce8e8e8bc73b4c70581991e1d155e0c1817f1d750b8e7df81891d8501c603886b30c621b0436486c70d761d7c4a792f880e31d544ba8bad0b4e351c1718cc7160e2ba45828af3214e0e043388a8f073a1bfc3b588a1093a1d3497c88fb0bc64a3c470812f122a46447428e931b3234242ab8151117e01c22f1d223107a2bfc3708a7685c72eb42d38ab705c603249a692f90bc603ec3b180951eae32823b1c763227e00ca2f1c0c9099e20fc17784d107d20cec19e88fd0ec6078447c808f04ed0b8e55b8bad0b4e351c663934d160e4be45ff82e301f6) (ReplayFast.packedGroup 6 0xe941db8545201a00fc5c8812f0bca38248a885c68bcb0e9c1d28b910bca0edc3b6859f12362e345bb83f91d8e103c75f403f8a8a179480f85d1058a238c1d983af074e0e941db82ad071a07bc494859f205200fc40c4545874a2aac49685e5203e0b1447183b3075e0e9c1d283b7124207bc3368ef91eb60cb4497822d10961f3c43084b30e363db48a88cd31d52045c2a2492f969a2cbc097894d1d5124b62e882c511c60e9c1d282ad071a31548148819039200fe2f2901f058a0ecc1db81ef1eb6386c669832d017645d401f8bca90332e645a98c37188e08b432b881892533be47b78185031e3b6471c8e1a92432e542af8b9292371d2c2ce813d04b237d2486c219127d238e1bf83a515591fae81480e9018a120401490848a8b05fc76c4121874e0e941db8051009e014c87f81211552246c6f0895682430ecc1d783a7076e0e342a288c121fe0ab409087eb06e207241628053009e01446f0890c8fd7238c3f5892d12520b04929892091c7287451082c124a6274a3f5c23305a61c140f7866d10961f3c3e68a171fda0c9c8258053009e1faa090c2d321fe014c027878d02422884496870503de19b4119884b0f9e1f3450b8fed064e412c3f5cd27032637fa090c1c906de1c2438b82d3009e08cc47187050fd607bc336884b0f9e1f3450b88611fda0c9c2f5904b028a180c10a83390e6a26043f980c90f4204849d0817f1455238e87f88e28a8b01441db83af009e25e22a1c5450a8623c2172c92f05ca0dcc1b78b4e925f31245b3836d17d11a063a0868090cf0de49a7484b878a0f2c1c68e56908b01444f648359b46367c0c18dc28fdb37d409e47858e8e21123b2c3a5134249f239cc39d0e024f4a04cd12b01320332381d065267e10fc9bd86950cea4a6c216802b0c3201ec8124573953e15cc56e46c1a0ca196c3a48f4d267e2db421f466b91e21a4a314c5611519184e55f856115f1175e54a898d161513a60de8a6887f71bbc57943e390ce1fbc3c28193051d0dfe83283e327fe196c8a4878d07f613a438790db1c820e3416f82330f72184c2eb860306fe0ebc3ae4613961629f4523892f06da4e7c32981d51002180c3e38ffd06fd175e2eb8a9105822b722ebc573058229a49cf8a328ae729c49cf8a3a87f70f8c9ff865b0cee45243c6825915562a0c5358aa9235e3fd4167832d21b628d41b583af154e389434743e3a29241943148b7907f61e34832914907c615bc8068ad70c52196c16f89e3280210d45448a8d0ac22a1221ac2330e0607bc61a43e3a7fe196c8a4843522fa3f5c28d836b05be0f8c2b9878d1a3515ce2b98a8d0aba2a122b9c84b065a347221ad149086a096493444358f1a511c21a89f3151110d6160843515b1148e30186c8886b4ffc1608a710dae17448a4878d086a2b1462a852315ae12742b9915a886b0b4c9ff843514e20cb43aa87b906d628ec56e86050ec910d633585d127fe196c375917d1fae46bc1b5851b05be212c69f832d100228c421a8a6c8a37196c3f144e996222a4c1608ade85bf29440e48a6705be0e0652d87d525110b7e532878d1a8507263ea8a5d14b60724531878d25190726274838114b61f5452e8c550e223844252928d0cee1d2c375917d235e4ffc32d86cd0bae0b7c0e444e994a2293c16987d514ba1d1c92c8a590afe04bc2748a630a3e146c8a88d0d0d82296a28dc4e914c61f5452e8a590a3e293c3ea8a5d0afe294416987470702496452d817702e2347c36044e9949e296452889e30a361b9c2748a610ba2184c24e8a5a8c2704bc38387d514ba15fc52882d30e8e496443b915b0fce146430944e9a4b229445278a590faa29742bf851b249e1b9c274883a8c270c84194891c89d319f4384812f0e0e0b4c3a381e919221f9c3f68877106a125c81681c70c2607dc0fc83f504361ce4274451b949e1f5452e8a5124b2295c927851a8fab296c5268a590b1629440b8849d0faa496452785650e0e4fe452985591ba610e452a4a4d94a2296c0b8838102ee2934533871120fa16746f18a54949b294452d84db14a21f541b78a4d2302350e6a18a62927f484449f4e05867e381271fc9931efd38f632b88aa817f02fc57886f9163118462cf92610c21376621e8463087a197433c91611b4242cc07690c725dd374e6e98a671ba6296c1a58171073205dc1d58eec9ba710f466e920d08c534e6064870d067e45dc39a853b002d34a66948d389ba337447228dd3033638f26e8cdd11bb2060471f4dd1831e06146e84e4b8a6614dc4784e498aae443c3964e4384364daa71cc3c5022e0f2a704ce09120d38de67f8d8a97ef30ec370496f9f7e3c3c0c58ebc8dc325c44b745578aae2fdc370494f83d220ec65d41f5895a07d44a74e318b16163c6364ddf8df646d204cc0990c952d266ef8a9a967b2cf45a44e258c061d92710c07b043e4eca1d4c4990751384652b8a510582293a56bcaed15162b5c1608aa09c1b508c66b4e09a1f23282702c2c52649380e01390f29b570ecc1dc836099af335c1e5405d80ba36aa4fbc05d13ed072602e81c889df0174277450b80ba142a6a6c05d1a99024e02e80928ba701742e942f780ba0bda393c05d0e4d098602e826084d70174135409d80ba02724e6c05d1399380602e937e977f01745df4bdb80ba2f6a3b8c05d0ee1098e02e826281ff)) (q (ReplayFast.packedGroup 6 0x13942cd83d526f62ccc99f82c501250f567ea844707aa055c42c44e584c2010c422895284c3197425a80430b86223c26e84e504c21f22272c0430b860b942d642b384b61374373942b19f61342021c31f04b6185c30a85490e5614d417282b325b2010c81c85ad0b910ace1728c81063e096c30b86150a92287c29f85350c0612d48b082b30b5a13944dc85631365139602a8472863f118c67e831f087f1c2404d89d88753173c36c8638863f10fc29f85c30cba36cc18f86210b590c7e21f853f12a61732172c7090cee276404d933e850f2a5c58d8aef15a608f4589425b84b6254c34a863d0cba1174037802507de14fc0e4425b8c7a197422e85cd0a7e096c012937684b71a542e685490a8e23e431e84630cba117429f83ef005644ca0e4d3c70e75048625c8524813b386c18b8dec813704841d9809d0e12150c04e878d0e1200fc12d82d302420ecc1d783a7074a0edc156838d01360a1c0e48233232a20043ff906122ca0b9495a925f0582158c6368e310e0e04bc24e84e685cb20c438482e515b6320c62a9043195615c439442e5a4be31c417285190a6a216c63b42e5a4be1c2439b86cf058218ac63b41c9874e0722143c38d076e0e941d383af0766048401f825b013a026c1438bb309ca1732160c53505c90a1e01f8233071a0e941d383af0766048412d809d01361e3416982ad050e32cc92f85d118fd0a1e1c683b7074a0e9c1d783b3024200fc12d809d01360a1c1608519063e0ea4272c5490a8e23c21d4c5a526590c7e92f904315b6328c2b886db281e456c2e78cb085830e341db8121007e096c04e83a5074e0ebc1d9809b050e45ec160925f15b6328c5f28cb1281e1c1c1b78b58858302748bd825b007e0edc156838d0b9a0b02143c2ad18aa0a1c8bd82c105cb16742e342c198f62f941b784e4850f0ab429a85390a7631ec47c8b6509c905f62de8a24813716bc3c682d3055a0b1416582c90a8a026c5b08233232a200483091650abe21ac2ad8b5f18e232745f1836d0f89026e2d7878d16c21e3416282cb05921514172932d0b5e1d1c15685ed1a7e13943ff817d18aa026c5f38c95194a0ea465b417d8b4a31f46b09302813b0dfc1d3809d071a0edc1d283af076600fc12d859f03920ab462a85fd0e220b4c119919510021ffc8308a1722ca32241608c710cfa320c18f828703de321c0be8d22850f0b4c15685fd232a1ffc50b8233100241848b2831f19121bec0b88327050e061c0bb8ec4863f322437d81e9121a305418f467d8b3a1f022fec2d3176e31fc11985d1a2ca19f43e6459f813a00fc12d82d3074e174434185fd0b3e2edc6538cbd16f61c143838efb10e21ffc50b88c30e3232ec1fa876f24c215c4a268cb28e330b4c64888c303d232ec38786008b3f17f42e88683013a00fc12d83a7076e1d2c1c6859f0e3232ac2ae8ab51a460aa4162865d277a0244812471982e20b4c383812f0b16127444487ad0fce20bc0d3832110b61c642dd8b028e3312742c587190a3e202c5dc459f876e167a382c25b0bfa027401f82d3071a20bc33ecfed1df6412a2fec3af0ea917461bf83a502ee0edc1d3809d04b600fc1d782ad071a3bec2fe81c905a608cc2e8904a8bfb25345bb45d190021ffc8308a1722ca31dc6448bdd0aab04bc6ef45418a8214f4478409d807e02742aa8371058a28fa2aac3af074e0e941db855518aa40a47838e27030217422aac3af074e0edc7838555022e3ba40bf8eb701d22eb406245559e0e4d642fe409d8abe00fc0b8874f04b60b4c09083b3075e0e941db874b071a19dc2aa8b030da2331c7748e3901391556162803f02e2096c1698747075e0e9c1db82ad071a40342cf90290bfa0dbc1b8867d0466412c40087ff20c245945988b5b16ba2534383812f093a1b442aa467d82e22c8c5048b27165210e4383849d0da250ba2fecee91eae25e204ed1131dd225e4326809c8ba305dc774425b8ba2279c2e8803f02420ebc1d383b7055a0e3433b82c504b640342cf90290cfa15c42fe8b8517062dfc58f8171093a10e4117837109ad17f63828b430bfa3042382c23302e21f1c1b88b3f0e0a2d023e3c8b90ac615946078c070cba17345f085410cd5096e6108b87168a05c411983710cae21cc45c880118261f1c12d80a10aca4ef4605476d9bea1fd2382c49d0bc919f62e49029183a304c62889128bfb0dc49df45e5a2ca10e442187cc8ba30dfc54b447582e2163c21c8474807f0e9401f8a828a8b1c242a2459f8b3e17220bec76f0cfa26a201fc03f0e1204841d983af076e0b1416582c911ee05f42a2c0c922f6255439a8161002d05f61628121007e41b41d283b7074e0ebc1d9817d1552407c384854305920b2c2a2803f07661c2439b83a504b115163c68d6122a215145b88bd3179e2cbc5e681ef0cda08b44138837109515162a285d106e62e6c6278c4303de07540978e968ba30b3c38285d116422d545a68b4b11861d0424c93e90fcd151681e854503aa2c846e38b4c8a8b2584620812f1d4105f638485430f1a182c480809b896a21aa01fc3b3075e0e9c1d283b70e9619dc162803f15521dbc38787eb02fa17f4300860d0a8a11e402e809b144e269c09e45458e1e19dc300876f0fd6141c654417d8e1e19dc3b787eb0e96485c0e38029005a05f451388db04b21b3201fc2cb074e) (ReplayFast.packedGroup 6 0x25cc5b58f8882733dfc1a682588213387c234846f08da3e24955850721a1029e1388b8b046d00460688037166e4b8a002c00500223e1c0a682631cbd004600280111d5a353c0848efd029e05247bb8e5f01f2029c00281091dfa004475681491cbe03e409f813882130a342e08cd9035e00140088ead23fa0424947927f1cbe052c7bb4109800a00447568d4f0a5613f427886cd0192385472f814b10aa3dda053c52b09fa13c41814005853e05cc7c380111d5a001490e8edc800b004475681731f0e029c27d8f8309e214cc27e852b09b217047c48f850b5e353c0cd91fd1c3e1b3407380c91c2a397c5028f8107d636e48fd800518ae0422131c01104c505ce0088ead09ca05cc8f08edd051b0a7c008803d1d5909b63da8331051905ce14f80111d5a055c2d787a910823e1420f812109b204ea08ac2150229029e00891cb1d5900f6080913a80230a7c7c28d4f002232b464f8172802316bc00880a71f0e170c01e8e5f04da3e1420f8edd063212bc182831f06a636e4188c08b06210d4e257815d01d604949cc8bd517790c7e2248455138636e218cc147024e353c55d831908aa05ca18cc41f0a4a20e462c882908d247ec9f28db9010e0292136cf85083e3b741368db9193e022c22a8311814a1e6c415849484db13847c1812725b62aea07bc02b07ae2e7201ec0111dba03dc25c803d1f0d078625e84af222903de0088edd028203dc7c285af02221e943cb80a71f0e170c20f8c9b09b213847c181e11f02114449c8db901d64b6c656826d063107866a981931c3d029e0088edd007b170450840119f0a049c01e80a71c3e004472f814101e607446dc826d063e0f52008c1e1014e387c01e80111f023e142d7804700c2130c7c385c3138a36e422a86b31f0618cc28282f683c33e140538cad1c3e00f40088f81009216bc23481e11cbe01847c389c503d6051c20f8db9006e115435993711f060804212825a83c33e140538e1f007a00447c081271a9e050407981d11b7247dc136845908b60c7c244848b0b8618fc21283d11bde14ac88a40a7807a3e142d78d4f1be21a9497d80951b7211a437b8c9f1cbe050407980a71f0610540e9c45509224ec408840a79a9e37c497d80111f02120423d8f89014e190c1a9861119f1029e0088f81084a117c966403d80223e046a784af008e397c25c8f870b8210ac01e8df10d4a4bec3438109087a117c303403d895e011c72f84b91f0e17042048f8880230f7405384bd014e397c07981411f0a049c2d78d4f03c200446f880011b7100460938f85014e397c0a080f303c20c4420d803d009216bc656849126e2209441182010f46204466f83e507c20b840e980111e5a48ac0f18db9005a470a0f0c46925f6387c2378f8903a236e4136831e83a3481c97140a79f0a0c441ee80490b5e057402380fb26da12bc06484b51f1217049138f87222227140bb9341094e051c85f8db91c3e32b43598f83014e11a420792810b59029e20d803d09224dc441288230402204462c83e5014e074412581e11e5912d639e84098342387a188c44908a647dc6dc40c38342065c70f8edd0d4a4bec06186f6860b12bc13180811dfa011c76e8127032e2aec7c4859b287a4f9217bcbbf26d90a7e0408efc84c745d4756410799a2292a040c1af0102297c756818b1f123e14083853b09ce285413181b31b721edc22a840884c702040d784b514bd05ce6f88db8820f107c20a841b1f0e3e0c7c080c7890213cc319408181023e240c781851c3e3b7408090f3012a06bc66b8172810314e47c380810b7e3e12040c5391f0e031c26c85071f0645d472f80390a76105c02684e7010212e41824081818e140428485431dba45d40408d4f040215147bb8a01042a1e3c0df8f8b06221b342f8907506be0a7c08389cd0c6a0bdc13193ec8a8b020487945438a72031c2838f8309b213947c384170b7649d2063c13d010314e47c384e7005e009c07880f902023b740c081831c3e3dfc29d80c709023e147c185bf009a150c93f813b1cbe3e1c0408079018a0a84500921f095e0fbc9b745439f0e107c23480f91cbe03c401784d90b36326ca0a84af26de34b46a840c782023b740c08e1f01f2397c01385391f0e031c03c8f850b7e107c09d84d924e914e628e85388a7703847c2453982b63e240c2905d1db9139e0a181491d5a13968ba8e5e896b353c6f84447888e324c2b68cb8888f1594873426d84da3e121eac1a11f1109b603f85af02ae05940ae8163027e03ac7c38e5f0972107c6568f771d5a0f54796826d088e11249018aba84db337c08982e11ef640ac1368d86888f107c3d28409903612521eac0f324320bac9b2431f9c3e271472f91f7089203ac7568cad037216bc2e08f870972107c3598f830633050407989d5022208043d287a90c5a203c40988411f163e041f2860918e909ae16787ee84b706dc0da80848393096c34a85350392096e3c6826b04b5048e091840884d71c3429a804309ba1b9ca1584a504d6190c6e4831884d71294373870d0a6a33ec3c542618f1a096e14e804385ca0c7c12d84dd00861c34392809104c216b42e5426184c2254a048c65d087a19e481c809104d644ca159cd311c7d098612d82e500861c3439291610b5a170a021c26100860f5425282b287ab010c2e68261063e096c25a84dd01d6))) (q (q (ReplayFast.packedGroup 6 0xad403a8df1014d123e1b6887c85df08ec9c382ef138a40ca242c1f900ed11fe169835088f7026c34941f9894a1b9c4b38cfb039d00d66fb809103f200d2237c09b21b50046008854084b7004412d446d802234e2230c0111c95117e008866a88b700446b044598022174a228c0110c8911160088758887b00443b140ad802202b2212c0110e650d06008834080e30044038441380222e92207c01112050f6e00883da8813004443a43fd8022275a1f7c01112a50fae00892d887cb00443a943e18022518a00bc011002d0f7e008869687af004448243d58022426213dc01104f50e0600888fc86f7004447d4353802240021a6c01111f10cc600888f6863f004443c431d802223d218cc01111e10c1600888ea85f7004422242af80222252019c01100650216008808483d7004423040d59aea48c2037c09113ed01b60cf8e8480d70fdc18540698e2a20f2029c70d175645da028c6770c95013e37a86ec808b420c6c440258502000a011c22d1a95007e327910280230044477837f0f1a007c1bd88e6803f007c00888ef004a013c028806f24a63d3446788df07de23241ef81eb0f0d007e00888ef060a01ac0348053003e0094027806d00de0ec41db83b524a63d344678db511be0fbc05988c907be0bec02285f7004622c413780d503aa36a479c82af1e410c16027805103d6339a008c8d90022232c8b083048023013c2b288c90cba00443f180bb07010c162b288c886071c9c5d0415b9e1e3bb40c28fbe81831c4c33f908923564e8c10e842f018214dc042848b090a03a467e40c1a35610bc844821d0e2619fc9d183030a2e056c042848b01821de2181c4a50d6a19fc242911f0c6a1d5c435429f895e15a42b7428d951a159454242638ce231ba11bcb2d06e22f1a0fcd11508f9078640088a523c9074e28784f9094a2c74888417b833a065c759412d81ce03bc33c807b00fa362c202894482533c0477181851f3904567878bc91dd90436073945082131e341bf8b070c621e347ed856e820b3ad40bf8f0481bf0e7c54740c391c245d46e840bd8eda13f48a840a1891e22aa040c37705aa308a030c6271b1101560ab9175026a0b6418540218b9a172427692d280271abc69d40118022388c0098e2707760284705401380d60084009811d117a02f46ed401380d601bc036806900c24e3c12580111c46014c70d80511bda008417088c1063a38ac1d983b50006382c06f81430026376c08787a7144e20243fb817a80270b84035806f00da01a4030938f0496004471180551c5e014c70d8db505fe004c3978e1680c30184705806b0042020408e8ddb117a028471380bd85da008c70b40a18022388c0288ded075a0624715408180c20044711805101020eb446a40818022388c17080511bda018470581431b1a23340298e1b1c4e230418e8e2b0766000c1028251116209c417f8ddb19d22d5a030c0111c46014c1df83b500060a8c4c988b48027104c20b8e2d098e38ca008c05300a20274460400d883e054c3c44005930a2bf42c78ad48007020477e81051d5a00140018abb1dba06547bf83b51eee051407380491a9e0ec4a2894571be23dec72f8f871b723e1464f82e90072282c20f8f8b17fe28043c782a1037e442a001c0811dfa041475680031f12068470f80c31cbe03cc0d18f7f076a3ddc35282a11ea60c5c50083b1021248ea001c0811dfa04147568d4f001a3e0c0018011095e004c70f804f01ce37c497d80950d4a36e42348f85193e1bdc20a84551cbe05040e991d913aa16e47c082011f0e05949624013802212bc0068f8301023bf400280131cbe336c6dc8f85082a115497186b10f2a16e44088f87136e01847c0401381023bf40828ead033e408c7bb81451efe0ec400884af000600347c1800502221e9400991f701d6515c2248f851f0e16e435940138f2e00e40408efd020a3ab40a28db90112034497088c525520454224824b0d323e044d78f8a8023020477e80471cbe00148a592f90f1a4ffc3dc87cb03ce3e1c79684b919ed000e0068f8301023bf40828ead000a004c09480f3025604b472f8cdb28a236e406780e71f0a387c2368415258e067c001880d204628043ce8f77017a07e43c7400d81023bf40828ead000a24ec70f80a1001a004c0798e5f19b6514499d8db91f0a12bc00888151f0102860408efd020a3ab449d8e1f033e3dfc02a8005014236e40758cdb23ee4bcc1da945722960ec472f87b91eee3e1c7bd82e925f22e8c3c88f850b7229da050c0811dfa0414756893b1c3e067c7bf800501420ec40868e5f28a24cec9298581002300dc0408efd020a3ab4024819f000a408c7bb81451f0a0344971879513f63e2c22a80a11a9e131c1e88f870b72004455c8a01246248846f4410d821a07840408efd020a3ab40a081d11f0907e613e921082e717bc23f9224827f10a40fc85f51a8104160828f8482731c3439b8e070a1904261748f7a820b055c00281b9020a0ec47bf803d1dba039c0cc8e1e820b00f476e91751cbe055c0d780051ef6041442a8f77029621243cf8817026a472c01684d90272141c27b8f831f0e013420b914b0372428406780e702122ffc1fe92d7140104e60ab803d1dba00147c4819b2872387a082c3c31efe3dec01e8edd02ae00146a781352396040c082836302721b346bb84e309fa) (ReplayFast.packedGroup 6 0x54426c81208a2f107c7d7426781c23eba0dfcf931abe081c10882151ec63dec7db8267005e06fa207c04d0012354c7d642d985b20c220dfc5f92536099c16c8119061503e607c81bf077e3e4a07cc21f01f203ec9428297052a339a0dfc329004e00bc0df821f081e078a046c08d240912f610f831c87f7131c02343238a961c342a840ab8f6e02aa090cc6b02410bce1138352839b00bc907412ba29642840ab92dd2275042648a80df81be066c0cb8de681bf37cc0d08e80810301e4724405f80be04ac16f405f81be2a940408b070212017c80c909d283e2da41ab412b81022c1c54780df154a0b4c02f812b16021dbc2b88aff0db20734574870718022bca0e6c05f01022c1c57f864f0b9e037c5528c5507f62b2a095c0df154a02045838a8f021204ac5748c5515962544579412b85a60e4433b812f086a1fbc2918b6881bf02045838a8f25260e9435f870f0e222c04574812f01be0ddc8b48781199a3a8c16f40df80be0204583892316061b44949871115d21c3c5808a8f0e8229dc167832d01be0b7c1cd87ab093a2bca06fc081160e2a3c4918b0314ee0cb4167867726524a4c3888ae9025e017c52086570ade1c3c37986bd0d5e0e9412082bb215607a434a832315fe180c10e88ad1a121f9a040c08101be47d45818517154a1d8425e8a77025615e48dc412b80be1b4445188a10fbe285c427877f1c1e29044198a8f039a0b3c1968ddf267a1c84179812b025e4cba25ec56f0a2e2a943b0805f05aa0ddc8b482df151e147c12a8ae90f02165c0978af30b4e12f48f787fb1595147e5478b0103de14d2040c517154a1d840404517869618c428f871707320d2c3b0805f0a2e2ba42cb86ff0ece2294450895d1fda1dfc27589db14ee290419f8383058a2bfc1e19355075514d658189cf110d14be30580768a2f2c0c38684dd0dce12944a1896700ee25ac1a38603160237ec4cd4081960e2a3c02f8af30af2147c0408a77059e145c16f87e30cba47ba28bc39f0e02145c8d188a3142e43144b2916315d102062bc851f151e0cfc040930522d2259c908917505be2ba42d385171d4d147e08492f88a2f07a40f7883b16010cae4f0832b0709043e2b58b1280bf0424582400f8092083417589b5021e017c3d2800f28b9144e6cd8d8d030e3692225c7350e6e088c2a4825b069a0f2a1abc0a10896144c37c86d10a2e2a3c1698af31312162c24e863906ae018228bc6d10df219dc36486030a3e157c38e88850efe375457a444b8896144e581855f15f1112e368844b1c7a2904282c55f147d112e448900908962a3c8b38a40889722448048897109e1b4433b8c530c06112c16f8d3f0a0a026c86d8a930c0a2a42282c96913e1112e15d86948143144c577844b15e22a8428b850501422bb228bc44b15e219dc2898aef15420dc49b08a3c81431b44545839105a6145c16f80a10cae453c51e4517a84214ba282c2e50a5d112e282844b1a6e010c28b444b95de2a8457586d9089628f444e8a8a88972ad42258533a83e0b7a225c6551542272c2258a3d14e651945768e0507de15ac574452f956a1594573451795ce2ba42af8aee8a270dfc2894515872a10e42c781710dde1a9c34d86a10d524d8a289caf10a0b51943c68aec8a03010c6c0933e89e34a6427844ff8f1a29f2278cae510f61e3468944e58cea1b2223bc59b018249ea13cc23b04f24d3471081e2807f11dc92f803e88ef406423b8c33008600fe625803f189111de16f84e508ee300a272d32d0e121d2c2ce845f09c911de61c80bb18861c1c0978c490aa611da01fd32d0e1227643a5803f09e230e481c855d186513c62d7846908be2fc2273c12f1505139662585671879130e1f785cc88bf1b9c2d284a50a5e01dc4b3896b09c6144c8bb84fe873b169c2d485071789007600e867508bd007633a801c863f0fbc34a85cd05960b2418f42f58cf20bd2147d273049d0a2686990610cf21bf4334822d073a07bc4a584b3051e0a241fa860301720ab43568690897b11a405d85ad26b637aa253d4150c39123e0ea84a7097a123c43d859d0a29123e24785370a660c6437a81d50daa12f4295851907be180c38e888b1106434c7ec829d00061bd4a10933f0faa199c33a90931a6609fc2f58a92897b4a6425340c18b360302253c1d50a5614d4806848f094e5084689942d0ac22d22253c5370a660f7c3ea848f201a07542958535094e0dac26184bd1a25130e247942d03a912f637a86710ac2438c12c8a9b211e5062253c5370a660c6425383c3078e08a412d44a7a01a0eaa247c535091e14d429b85330632075457c8563162e1ee4381448f8c26075629581d5201a2b920eac5350a562b8437a8519094e075457186d1091e28ec261871d0c0612f2261c88511063fb43bf8fd91c1e276c6998a7128962a7a25ec5370a660f7a247c5350a562b840ea8ae30da2129c37a85370a6614641a6865f1b422b1433790731146213c38e81f38c061a520eac52b03aa1ee451d41d58a56129c9ff824b03aa0b7c5b98603253215ca0eac4a70a6a14ac57085370a6629c437a851903e62a7c4938a8915662b7419682cf0cb207543e1872315be0c6432d86031af507ce37a848f0b3207cc56244b58dae1bd464b44a78a560e7c54441f3863207ca060c405018112561b48363077a330a248c3a322d2)) (q (ReplayFast.packedGroup 6 0x6c774808b00ca3ebc0038eb7001639b407981410092064c0ca8e271f4e48348e383b7076a370424080031f2603747d6821126a5022e0038eb70116059406b8ee90326029206bc08b02ca4e146e080071d6e002c73680f30282019408887a510263ebc06e81650092074471380e712763eb420a89b724663eac100842b01090296a1c8e26811701947d7800712f2001c75b800b1cda3c1c070827d01e6050408887a503121f647d3829b0542000c7b182050561019603284af185a1f2a032cfaf1e0e16f402f401b82fe3c1a005cfaf0242001c75b800b1dd20194073801a80cb0194090815d011617040dc408b9f6a002c07a8ee880cb3ecc20f800b1dd236440328dc108aa0374188405997de0a8402c800280cb002c77480071d6e357c6f8801b8326389a005c12126da011c07d80c900ca002ca2885c10036370404791f725e6244421e81db05dd006e00580fb024201949b68c4d1c4e035ca2885c11f66107c0038eb7028e16bc02384af01920b8400d815d009200dc22a86b31f5a0f6404584291f6e342c50591c881170214203820108d24dc2005c12100ca011c257936d01920b8400d80071d6e01f406780ef01ce03ac0018e271b8200dc22a808b098e17047d5844f08361c5c19f8f93028a0844005408b895e001c75b80491f6636440a3841f0d663eb41ec840b080e11a40a1937080cb04847da80fb26da001c75b81a11c4e039c626401b8242019400d808b26da03e4023408b9dd201947d5801b1f6610740038eb7028e13640a785af096e14940a688391b823164045401b80ca3eac0a984f31f5a0f3405284c91abe13b427a852b095e001c75b850b01fe0be479d8f93028a083409080071d6e012466d8faf003637020a9c0a50a5604840a980f11c4d054e7da8007278103d600381971d6d02966af83010242011c77480071d6e13d407a40658242001c75b806507f63ba405285c101eb065c7da40a59abe048403284c70856057407a4065814a001c03284f91f6a048475b8ff519b6065c774804703a64ef455b40a58b8601960038eb71f66051c26c8121009205346e08037014a01942d78faf083e03746ad8525037e20e41df8c590006022c1058ee910ba3cea032c0a5029a370426c8fb3000e3adc6c881531dd206540328fa682a700dc0038eb7028e0484024936d1f5e35f406e8d5b000606fc10582ff1e75029625780a50b5e0484023814f9dd204840038eb7032651440738e26814b048425780471dd205346e08037000e3adc7d9814709b201240c981951c4e3e9c28b80650b36022c7d791c717de1e5406e82a10006016432340658242145c01b80071d6e051c0249437076e0ed44208c9f037e0192045c08b1f5e115406e80a4829b001c75b8d5f1be2389c4e28c1e8287084c1028fb70bea3d8a090cf07024216f47d7412180be053425780071d6e3c1c0a185af04ce04846e085cd098e3eac7d7841b256e4b0a090cf07000e3adc4e28120829b05347d98f07029e16ec02f414f8b9a053678380071d6e2eec090c17f1dd103d61918300809b12e47364007800e3ed40268f0701ea3ecc2db805f009a001c2e380f5a43a013478380071f6a0614774404da2ea001c7da803d1dd2357c0268dc11be2066c713404d809a472c26c8fb31f5e107c0038fb50b6a39b401e8ee901ea326c9e284af01ba05349648449259a3eb42358121104a124a0a6c795024301347d98faf083e472c26c80071f6a16d4736814d1382149c01e8ee90f464e8407a8c9b278a00e40ab819d03363e9c71383b501ce3e4c81b93e1065a0d4c7c98fb3042e087c1118f6300063edc9f0804b01b6108c19b40f98192444202cc2051ec501360038fb522a213ec7d68faf08d6105401e804d09fa13646af87f522ea00bc0818e6d007203e41db800301c604847d58203103a0ed47c9805902960192090c4bf26ed03e67da8ee9033a3e9a078c0e728ad001e28e800680b33e4c1038211041a3d8c7bd80f91e75001e0038059011b370406e8fae80b3001c6af8df10013389c06b8fae800f3ecc0468dc122ea39b425c814f1dd239b407a80591f26054c0038fad009a105c9198211041a3dec1328f3a800f053c77480f5000e03ac02c8f9302a6055c96d8517001248cc10082150c5a3eda046c0591f263ecc0a9814f1dd2001c0ab81211f5a141c28b92ab251e03c47368faf033202342298fab081e06fc9194199806e3e4c7d98153095e4f142078d53037e4b34713877b08924c72090c14f1dd200dc02c8f931f66054c0268417024242ec3d2917523c239b2090c14f1dd2022c02c9175037e04847d7414f807a001a02cc0591c4e001c1da8fa7033200f47744059800e357c0738df110d245d46e085c11cda3ebc7d98455029a12e402c808d0b3646dc77441219f564f145014059800e380c9f240079e0e001c28e8d58800f048493f84f71f5a048478382671f26053c0e68fb30a2e147c2408d5323f64a3c7d593c51f5e37041368059000d147e0e68fb30a2e3c1c090826700124a3c13641cd89ee3eb490d8ee9084e048478381812516073471344f78a3a04849478fb3082e3c1c026812104ce49fc13641bf9f2608340df426d9f6639b425c8f07007205446338f931e0e05440d9826d07e106fe0df8f3a824345d427b8fb30a0e3eb478382670b7639b47d984171e0e) (q (ReplayFast.packedGroup 6 0x4cc30e8e151a5e013432484890aea2d4425d404d80ba072c17d87e4806b0b24165845b0e761a2c00b868909ba00d443f87d105960b2422d873b002e1f8401a885928361a2c26e8689057634bc1d78bed03920d9c324839c806b0b24165845b0e76137400b93030c2a259c23681c90f1a003c2838169024600d4435401380261d3c068837306de2cea009cb4718060db45e3400f80b20ef4000800f06fe004c54b806514d20dcc1628a328027016400983b7077e03bc0dc815728a20ef4000800f06fe01340458d451f2e035c1748e7081af03bc7cb8ebd1ed2051410383350fe61e8449e94511ce1034611b8bc080cb0ef41df83b721f644a416a92df0611016602c800f002627aa02cd299001e2a6402c82bb1875016600783bd077e0edc16293ff00b241b40328a68814b2a0c54b83711465022e5418a6906de2a5a02cd3ff24a6284a007c00f02ba004c8cc404d84320efc1db90db06fe406c18682b51a51003e02683bd077e0edc052808b1b7a43ec01e80011f2e30bc75e8c29277227d414b805906ca0ad47158f3f25e6371492680d1001d00f601e80d681170aec6b680a5077e0edc7cb83bd00020b7c052804d00260ef41df83b701ee03d41748bd317ae0ba40458bd921b6406c8ae8aa881170ba40d78701266e161445387af01f23da4045831703de472c0d58aa9211202ec5e540f9855a07a490889f51b623cfc01681bb045a44ec2b481d71d7a47fc08940f7809a0ba40a582df014a004c07783b701ee03e407f921113ea3cfc01681bb041a44ec75e893d0f4a1e9c3dd87f903ae0ce412581bd167103fe174814b1ed2022c10381ef007a472c89d8eed004e212406287a71c561fe419c81bd17ea422405d8bde81f3436c80d8f6903de2fcc5f5855f178503de05283bd077e0edc07ac90d00aa022a078cceb0dc1029615d839b05bd0136026801301de21a202cd211056a49ca026c3b71ce238ec1df831480270aec16f83b7077e03bc1de8059002643ec4fa804d007a02941db805900261d6c54b84b1151101363ad836501aa0a72009c04d00260ef43aa82c51a51024e8918092818f0f942e1408b81163af202cc3b7002601649b681b5023a03bc15d8027018a015c673405980b20ef49298013058a018a02cc05904b614f40da80ef018e0bcc26740dd8d6e261a063c3b7077a016412d853d090e42941b04059877a494c00981b5076e0afc063806300b21b2c1c08360818f4db408e80fd06c6018a02cc3bf044e42c410f82bf077a494c00980ef076e018c063800100b24bcc66240d786c60b7489d40c7a28a451c2e084d080cb27f44ac40639a520002009c013036a0ef41df8065018e0edc7f08063077e0ef400982bb036a03bc02a8bf702120314013811f0616089406b86cb0d7e144445940d781ae33e47df40c7876e405c031c3bf077a015400981b500c60196905883f02ed018e06485c100260aec1df83b7055a3f8403180650e6e1cec35c868b09a6339a032c0d705be15c40d78d131bae468c3388ce7114a229c05c91c720c21ebc2cd91db0356139c050406385760edc4ef902919cd004e06482bb077a0efc1db8065018e04648ba80630b8244444dd84cd0026342c49a86c304b603743b88ce681bb16b467384d309021a2c2184063877e0ef403280c722ea494c0da83b70b8614f418e84c10a7e0d3425e893522420b541c2877305ee023403140d785be278c1cd8a82818f26541854065858a0192052c313073635ba045c3171ed1019607781b505e60efc03284c70e760ef492983b701164484184845913b20e14000808d96c634ac9db408b857603bc1db81c125be4474014922f22ea03146734065877a0efc18382251991018e0318eb51dce06547d1406382f63b940d18e7e80b3187c02c8063146628c4523839f27f5018e1b9924d073e29a202cca49152e0e7c926404d877a000201cc135027612b408188dc80370f4407b400b82c217ea004c5c12851001e2178996800300040048d5f1be20234000c0011b2200047d9800b1cda006c25c80011f66001c75b800b1cda03cc28b8c9a803700047d980071d6e002c73680f30092006c01c921f1f5d00e60038eb7001639b40798141003604443d4884100023ecc2708fad09be13646af80630a5200e4783804d1f264f84108820708523dec7b18479027e0a4402e404d840201347db8213077e3dea026c163000e3adc0058e6d01e605042148faf05320f5406b4039835e00047d980071d6e13847d684df12f205fc0c484811dd23e9c02c90de803700047d9800b0099000600d80011e0e099c2d780071d6e002c7368141007201244bc817f03123ba47d381170006019463380011e0e001c75b8faf03163ed44bc841508363eb40638faa80cb08141058f63141a3cea000c01b0b5e001c75b800b1cda050401c80491abe05942e08faf1f6a4f0c0cb81a301ce3ba47d386a51be24bec08b82a11b8211a40018f6301ba1154000820526e23eac20a84211f5a3edc68790f11f263cec34c800e8037006c7da80071d6e01940c58f0680cb03c400d80072785006e0328faf000e3adc0058e6d01e60504045801b014a0594352938501af389c0e88dc0814b006c04580651f5e001c75b800b1cda03cc0a080391e0e25e498f90df000612040888fad0f4a1044102820b0d8d006e0038eb71dd2) (ReplayFast.packedGroup 6 0x29fc53a855f00be159453680e1150202dc537858d087205ac0218a7d2232229445090830ab21a9c08c868106f228c208cca75016e29bc21c80e1150216340b5929914fe1594536855f00be0d2c0218a7d22322284841855909461a9c21d88a50cde1d0c45b88bb00021d4453c81d910ae0dd411a82310ef9044e94c8a7e822303846428a80821f159453a40f789d229f205bc0f70e9229fc53a80b701f3157c02f40b78cf24d8405b40f7a6f203dc02f80b78cf202dc07c8a7e816f196c3c686c120ca02dc1f9845714d903e653a856314e215946ec8a6c81ef29d43de8a7f01ea29b42b0906514e103d604893bc81e70384a2f8a8081c329d4079874b01c229bc07a806f14da0dfc2b28a7e80df197403740f581c229bc930805f06fe157c53f40e181e629cc2c58677007e29f407a8a7b0e1e436c7209293071a0b7c0708a6a81eb218c3028a7881e7403402f837f01df1ef453f40e18a2a19341198171093a4fcc2f240b7a6fa02dc9ef869500fa01ec6bf40638716018a054c0cb0cf234ba02ec33f013a01741e5804d015200fc13e83ab05aa035e661836680bb027434a838306ee0dac301860b007e1e3402e897101ae03bc3ee831a81af2abc54c83cf162901ae7b38f7d050238a202ec06b00ba26948a5827d007e017c04e90390cba471c6c181fd01ae2a6456a8b150b0602ec0f785a91c31035e8a5827d013a19746c181fd2072471c01f8d3100be161406b83b50762000ca228a010002229445390d30f5e038405d81f3193103860d781a91c36388c0d58471121e363466d8d1481af09f4159405d807e01ac02f805d013a035c5578a830ce203e445290d301ea1a5206bc27d007e34c404e80ff01ae2a645408ac3059e19740708d830c062c542598b0f22e2217c194885119ae355c68b8a4a81af03fc13e803f1a62017c04e878d0b0a035c079892b1146285c0878ac1150a07bc53682cf2686259451b832901ed043e01f805f0b0a09f4698892b114a434c37e809d09ba1e3481c80e10c0612cc2f48c99152e0fe42b48a8b15121c340fc40f381fe035c2c2809d0f1a2c4c55e8a7b268629141bc825f079602bc1a38017802e1a5206bc585013a1e34305867512d213945608a6d268628da035c05d007e0fbc0e48043156a2b0c54d85970dfe0e8433880ff0ed62a1453688a3025e0b3c50b8327118607a441d8abc80bb027434a803f089213743c686030c1601ac079805f01ae0174087866d096621944308821114626c407c8a4b15aa097c33c899f1bf903e62c2901081e7182c13e809d07de03e40798111148903e61f7803f013a0eac1e48731098503ce0e483ef0c0609f401f8d31013a03fc07980f9146604461bc83cb0e62173207cc2cf04d645c40978329147a03de1bc83ca81e728c41bc865f04f2345a035c603007e1e34116806b07de072407b867101e603e45418a97152203fc12e8a6881e7182c04e878d16122c4c12e8a7b01e62aa207fc09d01e503e633884b310c2228c67c901081ef08b4305803f013a1e3458a8aaf16362c3c336825d150203ce1bb8cb480d7182c301827d007e34c43c6805f01ae15e403540d78ad62a5a035c78d0ad62c6c4408b1280bb2794557403f89ba1e3438490192092248c1c6803f076a0ec41f780e10c06182c02e80d701e60b7c5538259150628d448e80f714d60e1403540f381e615ac02f40f385be03be54b80ef1625017602e86771246027499f8a9a80bb19dc04e933f00b903be169823301e5017607782d300ba08cc824838d01c2180c3058abd01e719b40f784b307c6501a077c2e51509038604e869480bb406416f403f85ca248c3c6805d007e03bc0708c3101e615b456c40f392461e3401f8709285603ca07ac6030c164332070c0e105ca017407a40f78c06182c6ab8aa910a620b425940f592462a6a079c56b188903be19f83291246406402e82df05ca41241c6809d0d2a180c3058aa901de03842ed917117f903be4af917117f10386491878d00ba159401f405d924602743c6805d06d632d469480d7813a344202ec2e520321e3407080d701de21ac56c82c10db615b46048b9f18c22ad469f85cf093201743ff40d781c20b94491878d0ac6157c2b28ab301ae034455a8c650752302a070c2e50e12403c2b89049071a40643c680e101de21ac16080f323d603d46348c0d1566173c36f863881eb111c2b08437137a173c3288c19175e18943c240f3956a158464740ef8f1a0b940688ab681c30b9449190190f1a2edc65c8c251a7e1ffc50b80e101ae329c02c894f192103862e7886b15b20b0436f8ca723d6017206bc709201e13742d0859d08bd034629f85cc813b10fc009406581e6242a02ec74719dd01661cd84348077120c01d404d8786003c1e2403b81d22f6a01ac09d1c45004e007801305960b24198803522a20aec2d38e08806b003c69182cb05920cc402f40138e1a0b2c164845b006a0d1c21286b7057607ac201901b0c2a0ecc1dc82c508da0d140e484d90f1a003c2438361007616cc6b88b3912f6004a01dc717071e2cd47cf8f031f423cdc7ae8fa502a2038401d820f00960f4a01ac03505920b2c22d81c90576003c02f8d310b6500d616582c908b61cec00b930305764ff430a868b0d122fb43868967058a11b41a281c909ba1e3400783af006a25fc4c1850d0272))))) (q (q (q (ReplayFast.packedGroup 6 0x4c549144021822233fc07f82d50d2a03243a6815f0616059c010932682bf058499381610a9a13b42e441118222058c16a8309059645a40e0836721f2047c2e681208287348c03891110add0446165816305aa11140af8dab076618dc31f848722de044421480fb0286482a0b1c2d506160c3c0e08daa82ab0cf419d8084828f0a0c70c827f1c39051616a836721ee055441f4033848e00ca0a1c649048e09141ed413f845236ea07ec717027e058c07e93ff228504fe07e914b0e2e03f41dd800102c6003c00183b500be1bd43b0832906920b8406481b91af2161463180cf01ce1d9c6b28fbf1b8a38ac45184e304a202244278ebd014625243cc88c5101239c41ba82ff069609c404640fd8ec201d2009c013158501d600783bb036e0ed403a8d3102f606341da83bb001e058c9c1824102d2050c09f834880eb0eec00083b5036e003c6b2814521f6063407080fd1ce20bb479f8249044201d40a3418da1f64d7416a82df191a2e3c1424145877600040078003076a06dc0b1818d067e051408382511b8a4b3c9799101004e43cc673414582c6003c1dd81b7076a063419d8d65028a01d66f8807505be0714142418d9aca06340cb8df100ea0b7c142821b0389065e05382711716250416f921105fa0a120c6c0e100c606343c68f4d24a608846ce8d13049e33420c6c00100c6494c70981e7031339c41768f3e82f734944f44169a70609049b5415385460a1416f4115831a04520a8c091149215ac51b414f869a4d7a0a6d1752281052e592850081bf037c0d181a5033a37720a3d0fb1b2905161dd8b8b26c1050e03d8e42828307dc7ee8930827f003c1da90fb03ee07ec12090a7054e4bec073840101090376091823b00e603740a080eb256604fc87d91290996013209fc123047601cc06e814101d64acc1da873b04460d7c4e28ffb027d05061b28367076a2fb206ec073024603ac11d874d02824e1c1b386b70d7e4a646a68143016600ac0a2808304760d9c1f680dc828b05049c3923d03c64d4206ec0dd0539050e0398141270e48f4332886703c6170c8a54141824603ac11d92b30282088c34a4141824603ac11d92b3028227146de8143005a078a0a1d1c3024505060b183b5044244a41a44073824603ac11d814100e60ed48e8912916fa4aca039c165024603ac11d8143269e01cc4df8f6525661994015802706ce2e2408e89950539050e0918695044609ea0a0c165024608ec0a0836723ee010c9c24141824603ac11d8141076a474466092b282831afc35b878d028214fc2a3844b269e199414e4141a8c2048a09fd34d03c504e603d8d94826739dc7618f9d121e3dba091c23b27d90486691805e81fb3a4487480fd06c5047e0b08319085e0b241658909001e047c0908119251e338c09185ab01362352091c2cb0242046494782bb001e3822090c161001e482c69a8a26823f00445dd81610632003c16485c908c20b2c484842f19c6258c04d85ac80a31d2c02841198a6214b418c4113894e2c0a088c2c905960cf41a9868c820302741e440f796922b0a068c26107de0342071c3ef03920c7c96985cc81b7038c06d8dca8123024452580f70cee1d2c233933f01da024a07bc091149619dc1f480f700864cfc89a822708de186207bc0f7002503ce2af80128123290c00980f301221e3402180f9149103ce2b8858d249628e2048ccd1012228e43a680f48123291c32e809120ca117452483dd0fba4464452895d2206180c30292e714890246009809100be157c524929919a1024632480910cde004c21c8a470da61bd42e7874520ca29243ee929122320dac45288a31142215c84180f3147a12746c489dd069e0b341b38a3481e70dac2208649095e0754668830506cd0246009843908d2291c257816b01221104079805f20ca292488c88a5114225748418d890ab228f424b81d502ea1f7408080fb099e13441ee83e90cc6440c5da87e481e703cc00940918026024407bc05f01e7157c8be8a4881231974231845d26424bc41f4807b0a0101de8b480e08027004c9de80f315fa01dc57c84dd012103ce079801280ef004c57a87c907ea492c2b88077080a2bdc864907b08c901de0098dd90ec2169c92540138026419457d4013947e195c56480f715fa19bc257801301c20dcc70788911fb23b3c573807715f24a442b8857503aa170a03bc4a50dce073c386807712ce137467d401381ee2b2432e811115f2004c021833f1b0615d44b38af7081a2b9c2d1889282232b2407b8afd0cde28fc19586570e86197437a811115ce16247679291114a228c1b5837115461d348b4934d05be2a345c7823d15ee19d457a884d03b2180c21985ff0c9618cc599411195fa044455189c9151904468b4825505be2a3457b89c70c0a2bd207bca3f0cee03dc02f933f021f004400785cc81ef00fc57c837f15f616bc07b86d1151a169460d8ba9154503de1bf8afb007e2be43688a8d0e224a4c60d8aa281e71d2c62a903908de01ba070c0ef01e629b40568a6b01c22a0402180f681e703cc0878a7e81df017c07780f389fe02de07980ad816e02b4a1082de816f29b453a8565022502b608c929914fe29d4088856314e2159453680b714de10e40708a810e8650cc452881f015a28c40ec8a78815b08ec1bc934d06ce0b7467083fd07ea02b49104119a532) (ReplayFast.packedGroup 6 0xb149bd8695154e0f74301801e843706a43a081d9154d08660d48aa30cf250849b08dd90ac633c20b3c05f0cba059c017421393f22a6a107c4eb11420dbc0ffd1e521963faa0eeca3f038a158c2b28090834f200c3d787ff1062216c2dd812f0afe069a0cfc0c90179031e03e8002812f031c949407d813600be01782bb033e00bc34290db13be01f40418097047d067e01786852696436c3498d8b0d2a0874152402f8942277c4ec802f026e437c8e38242805f12840a1802f02ed063687b936721e5031e1d2802e80d3346408a402f80d20ca4037804d018e063400789df06ba00bc86f870f231207fc0a9418d80de277c0638069065201341ae802f21be1c4468c402f80de277c3878685005d01a6063806f13be1c3c0c68685048200be017918900d1063635f806f13be1c447ab90df11aa003c0c6836107763e5c711819f1d61063603789df21be1c3c9848152818f01bc4ef87110d7e46ec0638143822a472c673406f80be1afc0a1806f01e703cc0f4414f8ad6383c2b4809080df1c445d485a50e1e1d2c03781910aba072a0a3c329065a01341bb80ee82870e9489741258cbe0b1c6978146818f083c86f836880d307ec155402f80f60ae4861402180ba512a00dc21300bd002e0c680208013172403485cc800f001c03e815d001206dc2a74009800e002429f84c701d60842004c007036e402a003c15d28a2001c29f8547001204949cc923903ba0d041c182d880135144003853f247200bc2a3939b03a1001e00594510036115c233800f0b82057467f86951986001c042822319f247e413a8a36800f057400794510d2a001c2e080c719fe427c3b782df029e403c80b8ba91c6e19dc0a1822307620284890811d040200bc0138009018a22fc2c585951591006ea28928f001617044e2801b043247ec2398ac71592162c0c9cef11d86064c71a401b884e006c20584070fd218bc31d91d50cfe380210cc62f0915053e33b814e8427281c0c1421188ce07a2107c2412255059e33b847a81e7017c079818a82a310bc0b38084820b1fc40828ee6816f02dc0a84063816e018a106c0b7276d023605b808c814b02dc052408b816e022a105c0b713dd081605b8286840702dc5b14201816e34a20fcc0b70c8107d605b861e83d702dc5b441e9816e2ada0f3c0b7071105e605b817883b702dc9e441d7816e29920e9c0b71df5074605b829c839f02dc47441cd816e2c5a0e5c0b715f5071605b8a48838302dc54b41bf816e2bba0d4c0b71559069605b8ae2834702dc589419d816e2b4a0c8c0b71581061605b88ec830702dc58d415b816e2caa0a4c0b7161903fe05b86f0819732fc065818501fd032e6cc817f1b3d029e0ad899d03220674769408181961cb42ab80a7010203244a680390e22317c03c8c050eed0206657872d1be2020441a80cb014e45bc06482e10aae45d40bd8f0d1dd639bc06c940902921e843d981b3017a16c2040c0cb014e03246578557010202f42e285788197060c0658191033a3b2a065cf03030a3b92040c72d25721dd434280810195029e05b8caf0e5a37c42ab80a7034a45fc4638c8d0196068c69441a5995e1cb46f881a5014f02dc8538d29056a029a0d2c72d131e1cb42ab8d31018a009c3fa85c70b62017a0c1cfa31dce060c78241a398be253409e927f0586009c15b83c08337057466d919927d906660b28006832f0ddc00e418d88ee4224202859b03e9062e05b92f882e715f40b040238cb2008a0b4cd57152102460488a3682c72b5458a83f915e100ce5c0803306d105563a58acd1bee40e42ea847d0596026c2148155009905861c993331fde21b20afc6d724c6355a0a3ca0f0886122a0a2c0e719cd031e2e48cfd018e18f20a1c2291c6d046e43890dd1b11044e0b8835880c30b3c36b87450df604bc24e8ddf0fce420c0308876821304241718f188213068c0c88e9480d7051c035406d8a0604240368df88183059c3988a1a816f030408d86610226465c05b41138a360b7c06081130dea1d541b5844d0286046e94c811a8123024451d411b8226046c3c68b4882874a6412c908e823703040899269253209640de86eb0f1a18a463c4113a0ca0dfc27840ff8316364a060c0c10cc21d7406092990f1a495453e917d06d60e1c1bf8ae1148e2aac57c8b190dc6126c11785d681834194060878d15f103063c68ae10f1a158455f40698a5616b2010c59b080a03049eb850f2486171200ec01d00420444661814500d20cf408d4069803a03fc8ce80688043007407f919d004201a62e68d230225008600e85cd00d20b5408886950042050c12a8070828700742e680ff02221a540648619085a050a034c11119860e9474d4021810601ec0af8946803b03fc088869505aa032467f8021003a0584260815f00f601a48168d8a80d30b54088801d19860d9c07d90bf05aa044400e8cc306ce487465082d519860d9c3a683f7019213b4034415f810a0f846dd40698d2a16b483f85f31b5d00760888cff01fe0b5466183670d2a33f4064874d0616251c0b390f7010a007415484ed09de1ba48b490df194100762e482d502221a5400e80210a560c3c0b99361269a161a00ed169145a04446618847004214ac16a8695128e33fc185816701fe172400e86bd0b5a19e43008d8a803b0b544a3830f019201a426a801d17f6)) (q (ReplayFast.packedGroup 6 0x36f4077805b037242848a591cf019e039c075915100fa0e8c1d882df006205046ca81df04de1a646e68d0280630b7c00a874d0dce4544257803100520b6c91e81c309561b342628209254607f420c80031a06275468a407d80b601640b281b901ce452c007801513421d9467c9189028201ae151806a80b7113c02cc059091e005202cc48f011601f41d88007001e016c02c81b70b8200bc050835d19f21a540cc936b0d4a01ae03582de8143472c6de80e100b2003c5c08cf903ba079469089a3133206542f3408b80fa0ec4007805b0e9a06dc9788df1028501f60078007005e170402c8dbd239633fc12d80e119f2000400188f3042e04ca017c07d076a00bc03a407d82ca466434a822902a20594398842f01820f941da812d262233f45ba83d51986039c6798003077600049f68349223a08340f580a501e23eec6e282511472123459e4073907e0ed48b7405d8312000202dc37900e501661d2802e80a704244b7401b812a426a00ac0150141006600a80530141005600a805b0306006c58c86d109b202fc00c801f058a4d1c56a805905be2bf424e843915322b54339823303061d1c169805d0cea4cfc5878a2f24c9017656a8673162a058c3ed401b802a016c068801a80b701740e5801f00b6017637f8015003e02e402e80e101160b4436e817b0dd9017602e807c817301f400f895b01c2017600c805d0a6501f605c8019003e016416f83970dfe19c483988a1002a080c27580e1070601f41d5809881730b1400c4099809a01d41e3407d80be007c071855f182d0166a0f8019803e026405c811300b2272c1b8865705be508400c88a10efe22ac36881e68033026400c80b9002a3b3c66a4059817200540834019822601f425780c7003201f46ec811300c60b8404c86ff003e272c1b882df057601640018695037a1b443018e3d112e213c6a3871f0a3214842e687d7239a036a089c0b901c7005410140c78122159451f407d8132007c05c81d128420b7c03e8cf11396178203ed42105be1bfc1cb93cb1146213c0e681a50d7601f205cc0d10031026600a820d030602646ea8b0e813300541068a4b1122402454c801f045e026423f40ab80be14140e24019803202ac0e286d9148502ae00c869d00be005426c801f01560dac106808d014a08042be803f013a0e4c436833f000632d435f870b04a23fec0fc8055000e42b466d83f5123102ae00a801f01561b640c18173038102ae587817315210066055805f002a007c06382df0226046c07180b90cae2c6400c8a9882370b7c0898015003e02341b88204822702ac00a801f038a28cc523811300ba0802063c05f018e02dc0c540c78576017c00a801f018e0dac106808d014a08041b8857d007e436465a80030d7e05244528253049a3fec4ae85df02ba428430183de818f007c02f8015002602e62be81610382059c3fe8e3c8157017c00a801f0e2e080c00d81bd13cd026600a89e88027017c0c1855f02f2004c0ed407da8420b7c1cb819d0b2622848418fed08ea072a02dc269038101669fb82bb0d2a0d5401f83ef0e4a1732012c3830121005600f801503820b4c1c8802505be08cc0e581d30b16046c44681ad086e10e40d380b90322067466e805e804b07041d382bb283e427c86d81c50ae2016c11780b903a606b200ac4d9003e005416f8059072204bc0124059802a0b7c26c83a7005e406400f8357283e0292012c3a7005e406400f8357026e3af200ac09900be01f433b933f051a19dc13e874b09b2007c00a85710b2a162c3b78ac9024a2bdc51f837100b1005602f807d0cee084c00f802502e205bc0b688d311ae2be436880c7002a459c9b08a3e802b04bc38382d3072a1d1c3ff8803142e127c3d78c91064207b4140832f002a02ac0d54025846621bc0d687ff142e00946484099803e16bc26c809904260d5c1b5836f01c205540f4413786d60dbc4a680e0813304dc00f85af04fa1d2c26c82130cee0d5c543836b06de0dc451c812f01c20b1432f894d0472000c04c84a91a0504de05d84690afe16bc13e84d902ee169471a8137238e241a109c709007d044e69f90d7113622a46ea9093161d038e0c181c5038219c44b6403f81a2038c102941f01a2038c102801f0226028402980e1029200fc0c181c1072602740e281f3273d044e01f818303820e4c04e805f0afa044c070917711fe507c301860b038a068c49588a51142434c7f6889f0e7e4ccc0ce83f506d60af4a2b8cb4822700fc0c181c10726044c0e54205807e060c0e08701013a017c00f82df00ba038410980a10afa21f449b8201114a197c8698d830346081417a84b2842700fc0c181c107261c0416981cb0aee156c49b81a5114614bc50b89330345038e01f80d100be137400f80e30142084c16f8bf700ba038427585691142121457290931511084e07180a100a6507c03140e3807e038c0d4c0d1140e017a00cc05d00320382071c4d901a2017c00f857d01c6279a0b3c6ff07321d9a071c05f013a43644ad88a101c23fb402e9177174e0b7c67f867b01c612bc9b0856b0121038e02f89ad1c0a15a451d4043898614fc071401f8352010c02f8167155e2a8c2b2801f1535059e0d4804302ce084a021c3330351007e0218aab0dea2a8c10c8a9d286622944ae8aa3087206a40218aab28420b7c10d8a3526c2) (ReplayFast.packedGroup 6 0x8ec74d800d05c20d2c12580ad107e00ec07d89c50d4a05d404380010006036c16f8375100e1e5c0518db705023632056c23b06fa3a6c1da8196814b197c33d83a30812201202ec38306f200c2027c59905be02ec1da8e3521be03347018906806b2a1c56a800d05be013c07082d500420ddc0cb935b15a21a5466180fd00aa03741b389ab061628e400080031a06271401a82510342373a027c2df15aa2a1c0ce800d0dba013c0548a3906e60172027ca87059e2b5400682df071a0ed405688a51146434c50b804f014902b65438ad51a6601948518ad1158e23442ba40a986f2037401d40a595aa1c041c68329076a0c840938ca0809f0b7c338874d1be2097c34a804f0c06182c362404f833a28e425a8ad08063007c07082d1007e00c405286dd06de013c05480f8809f2be40278afc8153007c07080a506de00c400a856303aa02a416f856509b62b0c04485cd15aa06bc45740a9803e0384052836f0062159426d80a7a8422b0a052c09d0063007c00a8711201a017c62a8e4105be00c40e7818503960674050c1b1029100c600a8711003e403402f8e4105be00c41c680e12342157c3278af4813b00fc101404f8732013a01fc0150e1a00fa04dcda10b5102360b48a32811700448558bab16de4a52044c011207101f636886dd14f901be19681cc803304ec09e80790031014e3a6805280d316bc07940658742098a031c0110d29017632b8738807700ec1e5405386f21242025c5970e0e468c4518a17114a434c338839f025e07bc25988c3064a1aac38d8916808b165c7f987b10f5a188c0224049851a070201bc1bf025e0702008c011057600340078053091e1732018c09726220052008c18b001e00c40088012806300c400682c9059600dc020804c806f00dc006800f048500ee006804c806300c404e800d1b1e013201bc00d006e4c4400783c500620b1415d80e105be3a44000806303ea43ec8f683a100b900de0078015012e00dc2e68070806f0034018809d0592003c5d84031801e04440188119002900c6087800f0241004600885cc804b36f41d5400d80620034162821f075e0ecc034400d858a00c415d8037001e003474a804b1b3603640128da7007631643d9817d036500ee006804b1b36003c6f692e3144900de07480c500524b7a006c2bb00624844012800d040e003c6698025001a081c15d82151ee23524074868b0151003601d800f004a00c474c800d062e05fc66981171db1003600780251b4e00c483682e1066a1fe496f802907660ebc665803b00920aec025818700ca031408f8c5d0a2638cc01b800d1449019600780cf01d205f462d403b8576012c00780251b4e00c41d9803b00ca01bc074800f20da3a6496f82e11df200a40dd81f1066901be1038e991df101960078031004a019410392111df101960078da518ba3c540248031004a0ebc00080651c8e01bc78d807d083e105420d8f171e263c441e88d6680fb00dc93b82e124b901be0078f151b4a382c62e8037004a27ec3ca8c7325c1012e01880ed1ac64b7a01dc9ff187d00c61d7800f00620ecc01d8309060e0b5c90b804b22ea30fa025c3af076600ec18482d500020b14052403b804a003c0188ef7075e000417380e0806300941d7800100620b9c07082c5075e000404d83b306120b5404e808d003d00c615d80311e4e0094645809b07560b2c01d8e1700fa003c0cb8025075e00048ba80888077012c08b90290076031476b84691b5a3d14013817f006e3a7c2bd87f51e8d00c61d7829513ea00c491e81171c2e003c03781c7005a0094000809d1a7a061c0c78e9f1e9245d43fa813d11b614247288f470d9a0ba407f8f45095e16fc1f84031852a00c2037c0d300de00ec70b40899ca20ba4056407d830e3a7a037cef701b236b2018c09b075500961d980251b7e003c780803b1c4606040188ee280770a6c90640318766003c01d802519ca36fa012c3b3001e3c04018803b004a14742dd8f9a804b3c047ce8129031e0092018c3b3001e00c401dceb11e0225f40bf81171dc500c61d983af0002003c78080d9007606cc3d98c590062095c79a821f049601a68ba8cc880772f448ba8c2a806339540518ee30112009608b8e228037013400983c88033009c0624013803200c400d83790025006e00d801900622abc1628b1903062a6452586d11835006e00c803100360ee40ed89670b4d00660128019003d00961dc83af06ee0de404e82bb01c2017c16f83a1288a3e5c450877f029e07340a381c08033006c00c836b055a15c41d7800f07323c3c03491b911421dfc6b280250d3e01bc7f288ab02d6193408a803b052501be15d81d680d30e640f090610466400c0c0828a804b46e44508fed0dea0dac4c8861b06a218941179291058a0aec0ad4019803207341dc83af001e040200cc0690732006c2b8820f00322c0c53e829f0ad6009200cc01b0ae20e64107834b003203ba034c399003615c41b58343114207fa018c3af00624c440294031875e4274018943080a70b2c00780690ebe03145d68242806301bc00a401b801e0ebc05383af001e00c400d86e480630ebc0078052805f001c02c800f02ca0ec45d581b922961f2c07380eb005e33cc02f815305be07f433a9361016e3a6400983a1049d00be84e90db03fa054a003c00700b2003c0178165002a))) (q (q (ReplayFast.packedGroup 6 0x160008027265a060c32f801100ba029405480dd078e3684027819c800300040188761000a169c00380151eae03cc008823b0152017405294251af2028a000c005002a0004013805d106600841f7934d099600ea001c16b0019000600183ef001e005c002836b006233b40004003800a005400b83770022002416f867b0746019c1e480430f7e000c0168242801300c43b08005002a005c1bb80e1002219c41d0801b0792010c00784b515f2159455f856301120024570401b806219c40028015002e0dac676876106b600342d680891aba4a4406881e6802f00140188ced002a1d8405d838d07460b7c51486712346228c50b8017032e00ec07083290086003c25a8aed23662a5200bc031000a00543b080bb14520e8c16f8011035e005c006816b0d4a41c46b58034802f0fbc00781b700621d840028015269a00443a685ad0cf2239404986988003004432b824b000a0054018800106ee038403e802b268a22644ae81f30119003e0028015004e0772002c01701f2003c00f803f002e00c43b0801b000a05c41cc801d05be1a8c66a823302e210e428a875109ad0076018803f0ec250842b280f6801f005c0078027039203e2007c017006216441a580110ec203e42b2802f03ba123c178801d05be4d0c07080c9070a0ddc019800f22221a5409f8130803b195c0189169284203840f38ab106e6341200bc031002e017c0e48af9199e00c400b805f03922be40138a3f151a0e7c00e82df0ce2424c25a88a501c2434c0098af726922bd200ec0110cf650848b483a300ce02d41474017951a00e400f801700d1003e1bb916900220074661800f008e44741da8024802f1d340188585234e228c50b839f0b5e004432f80270476097c419805300424a746f885d905be038405682cf06520d1c2b5896503de2af40578016807300c41a581bd007e2be2018c0310032017c01c803f003e03e457c8a8d0ad61b44a168c1b229e024201cc097006100ce1a580c9070a0ddc12a934d0fa60f5a009c011032e1a540da81b7002500c60188b150cea2bf40088565267e2b0a018c1a916321b4457e80110aca2b0c0538063267e0b7c301937b07ba2c3c32785dd10a620b49a48a98805f034407c401b8b36006a016c2ad0d2a180c2e68cff002a009c00c80bf0a32335c0cb80e10296079c0ee815f15ea27440a4402b80fa22aa014c55b0349006e0bb800c8033025c80680148027183c3068084801f0da41d88366801b003400380590b8500362e48007800e003c0094007801a00c40648007003202f2006c00f000e00348a8801392fe017a006c18b1bca00341bb805d012e003c02f857901c2004c39683ad01e6082c03781288027062c257800f000e00648ba8df11de23c646e78e77002602c2006c18b06f6003c040800d000e00648ba801b21e605640818029107a067c911402986ce18fc31b837b06061a3a00dc03b001f001c8ba914b001e42840ab812b07aa00a404b802b003648f409181df026a00f408183b506ce18fc32484890aea23cc070401b8052001c0c5802f07760ec400d814d0d6e1252015c37700e500a600380190316055c095914b006200a4007813b026a00b408191b103f601ac1da83b100a900a601480c922ea25d40cf91408053032401c40199b0a1d2c2bc4013889207a2003c907002600640078cc319fa001c014865d03d100a63f1805107550066483802b009a039c6134013920e001c0c5802f076200ac0868d690029001e48380070026062c4bb914b21420ec491e801928ae0fac014810b03d20abc5ba40299a02084200cc00700260ec400691dd01ad004e0c585570056039c0869457021635cc8ee8032800f1d3400390a70026003400c88e1159e04146f880cb024609440554019812e001c8538013001a25d41da81930e9a37c408687928027020401580291919001e020818b0026155c0158007021a4294267841307ce07a2009c377002601741d183b1075a0062020c18b06f611441d1800d07620eb402e83770033241c0018129027a006409d802d018601fc0fb81df1b2e038416f82eb0502385a00dd1cb003500ae06f806c805301e409d8144804f097c0138095001a017411d8057012a00a4013800d00ba021c11d934d005619940f18272805702cc8fb8e0c8053009c04a800d00a60174020808704760d9c91e80290056016c03a80b32846012203ac05d010e08ec332921304e5016e02e805780f626fc11180628057017411d836705ba48f4043874d04ee365403f811d013e0742014c0870e9a37c409c80c4804f0254006805d0082021c11d874d005600a4013808f06ce015c6f882771b2a020c03f83ed023a26540e8405780ba023c013800d012e4bb404c804900ea43cc513404980ba08ec1b380870e9a1afc35b80e1009207440f3832d00ae355485287ed00b6341a02bc0571446341a04fc6bf0d6e355485287ed00b6289a04ccb97013d023e047825e812b0174020823b200a44bc4c58095012e0264026800f016d02ee00880988083010411d874d017337dc0f440b7831a2352020c05305be017404380e104761d344199425242237c402080ad8022017400080030076066c68a82e90bc501063a6805d047650946f88833012e021ca118d8f044235e402085a91941028e7048ca101ca048a043d16905aa0df49a68b8f270e) (ReplayFast.packedGroup 4 0x72c2c880090e9a002c8dc88a5017200243a68001000e060c00281c50456090416f86710292173c3298925001f03d40c8400b801605ac00680010396002400381830b3606fc007801304820b7c3388065114a05240008005038a173c329892501120642009c001000e060c37a81cb0b221d9c0008005038a00243a68df7032219640e5800b02d600342cd800f037e127400381830dea1d0c45288a10292173c369892510ee19c4166891f05bd003e00081bf000e060c37a8591001200140e28625045a1dac16f88a3142e07042aa807680171c5c004874d000a003c008800b002607a43e48df701aa33d41ff8405275d004e008848f0b36173400686a51ad5002e00780110cf200243a682410746019c6fb918903d2002c5b78694801f003c0708001000e060c0e58591037e01840e0400f8002072c00480070306003c0df849d22d20ddc0e082df008a19c402581af122e068c28c801300e1003e00080070306072c2c88009000a07148b4803303820b7c0d190a305122292004c001013a001e00380970029001e000800718aa0672003c007012e007a003c0010396006402f81cf030a427400440058002073c0c28005003e00540e580070032315484e805f033a002605082de800f000404e8005804e197c00280970022368404d81c90b59)) (q (ReplayFast.packedGroup 3 0xe00081cb00be001c0c1800d05be0e843b48783000a169c001855d24960642006c0010012001c0c180130b4e00340e080371eae0e7c1d18ebc80270024120800100160734009819d14320e8c8c4808a8027017c000800b039a072c004800708d216a4008cde50051002e00081cb0016067421c800703061bd43a18005038a004ca0188a500220b7c0ec81488023002c00080070306072c0ce86f50026500c452895d0021000e00081cb033a10e400381830b2206fc2d680031b1100460048001000a0714008916901c205240f98d568027000400380130305002e00080070306002c009c39f0381002e00080070306) (q (ReplayFast.packedGroup 1 0x400581cd000e060c0e5859100121d3400281c5001a0b7c1d08003002216a450c81a312562294011800e8023000c000805f001607340e580110011) (ReplayFast.packedGroup 0 0x400581cd01a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30234 : (runProg 6 (evenMask 217) (s30234,get4 s30234 0) p30234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h104 h109 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z4650 u114 114),Z970,Z970⟩,⟨Z1797,(R (R Z5425 u91 91) u114 114),Z1797,Z1797⟩,⟨Z2665,Z6935,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z172 68),Z3854,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z4798 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2021,(R Z5731 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2845 117),Z7179,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4150,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,(R (R Z4884 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2228,Z6194,Z2228,Z2228⟩,⟨(R u57 Z3012 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4366 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1535,(R Z5212 u91 91),Z1535,Z1535⟩,⟨Z2409,(R (R Z6685 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3335,(R (R Z7666 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4704,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R (R Z5481 u91 91) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z6982,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1172,(R (R Z4817 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u57 Z2100 57),Z5788,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z7217,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z490,Z4216,Z490,Z490⟩,⟨Z1364,Z5059,Z1364,Z1364⟩,⟨Z2252,Z6274,Z2252,Z2252⟩,⟨(R Z3075 u64 64),Z7493,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4474,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1573 15),Z5258,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2444,Z6779,Z2444,Z2444⟩,⟨Z3413,Z7736,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4761 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5553 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7069,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z317,(R (R (R Z3992 u14 14) u78 78) u91 91),Z317,Z317⟩,⟨(R u120 Z1221 120),(R (R Z4847 u14 14) u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2166,(R Z5841 u114 114),Z2166,Z2166⟩,⟨(R u121 Z2939 121),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4282 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1435,(R Z5093 u91 91),Z1435,Z1435⟩,⟨Z2281,Z6422,Z2281,Z2281⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7545 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4532 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1653 96),(R Z5313 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2487,(R (R Z6847 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3505,(R (R Z7802 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R Z4779 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R (R Z5681 u109 109) u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2787 117),Z7118,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4030 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z4865 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2198,(R Z6078 u104 104),Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z7350,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4334 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,Z5150,Z1495,Z1495⟩,⟨(R u46 Z2353 46),(R Z6578 u104 104),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3211,Z7594,Z3211,Z3211⟩⟩,⟨⟨(R Z913 u114 114),(R Z4590 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1734,(R Z5376 u114 114),Z1734,Z1734⟩,⟨Z2584,Z6903,Z2584,Z2584⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4666,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R (R Z5446 u91 91) u109 109),Z1814,Z1814⟩,⟨Z2681,Z6943,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨(R Z2027 u104 104),Z5750,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 Z2892 120),Z7190,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4166 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1336,Z1336⟩,⟨Z2234,Z6221,Z2234,Z2234⟩,⟨(R u121 Z3026 121),(R Z7455 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4382,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1544,(R Z5220 u91 91),Z1544,Z1544⟩,⟨Z2413,Z6718,Z2413,Z2413⟩,⟨Z3352,(R (R Z7686 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4727,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z5492 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7006,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3886,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1180,(R (R Z4821 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u121 Z2119 121),(R Z5795 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z494 15),Z4244,(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2268,Z6316,Z2268,Z2268⟩,⟨Z3088,Z7501,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z729 15),(R Z4490 u114 114),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1594,(R Z5269 u109 109),Z1594,Z1594⟩,⟨(R (R Z2451 u79 79) u109 109),Z6798,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3420,Z7745,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R (R Z4766 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1924,(R Z5564 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z7082,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,(R (R Z4004 u14 14) u78 78),Z330,Z330⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u121 Z2943 121),Z7296,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4292 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),Z5103,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R (R Z6448 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7565 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4558 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5328,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6868 u64 64) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3534,(R (R Z7831 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨Z1977,(R Z5696 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7128,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4041 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R Z4869 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2214,(R (R Z6100 u64 64) u128 128),Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z595,(R Z4341 u91 91),Z595,Z595⟩,⟨Z1499,Z5176,Z1499,Z1499⟩,⟨(R u46 Z2360 46),(R (R Z6628 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3235 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z917,(R Z4599 u114 114),Z917,Z917⟩,⟨Z1749,(R Z5395 u109 109),Z1749,Z1749⟩,⟨Z2634,Z6909,Z2634,Z2634⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z4682 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R (R Z5456 u91 91) u109 109),Z1818,Z1818⟩,⟨Z2700,Z6949,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1156,Z1156⟩,⟨Z2052,(R Z5761 u109 109),Z2052,Z2052⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7194,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R Z462 u14 14),Z4182,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,(R (R Z4895 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2238,Z6236,Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R (R Z7467 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4398 u114 114),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1565 15),Z5226,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),(R (R Z6747 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3359,Z7692,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R (R Z4752 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1865 u104 104),(R Z5524 u109 109),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2738 117),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3980 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4838 u14 14) u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2140,(R (R Z5817 u109 109) u114 114),Z2140,Z2140⟩,⟨(R u121 Z2931 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z517,(R Z4254 u91 91),Z517,Z517⟩,⟨Z1409,Z5077,Z1409,Z1409⟩,⟨Z2272,Z6350,Z2272,Z2272⟩,⟨Z3098,Z7513,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z765 15),Z4510,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1635 96),(R Z5277 u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2455 46),Z6809,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3467,Z7760,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R (R Z4770 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u46 Z1935 46),Z5586,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2759 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4016 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R Z4856 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),(R (R Z6028 u64 64) u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2947 57),Z7304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4306,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,Z5108,Z1469,Z1469⟩,⟨Z2294,Z6493,Z2294,Z2294⟩,⟨(R u46 Z3178 46),Z7576,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z877,Z4570,Z877,Z877⟩,⟨(R u65 Z1689 65),(R Z5332 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6885,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R (R Z4789 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1990,Z5715,Z1990,Z1990⟩,⟨(R u53 Z2821 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R (R Z4046 u14 14) u78 78),Z387,Z387⟩,⟨Z1311,(R (R Z4875 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2219,Z6118,Z2219,Z2219⟩,⟨(R Z2998 u114 114),(R (R Z7396 u64 64) u128 128),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4346 u91 91) u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1509,Z5194,Z1509,Z1509⟩,⟨Z2401,(R (R Z6652 u64 64) u128 128),Z2401,Z2401⟩,⟨(R Z3259 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z938,Z4614,Z938,Z938⟩,⟨(R Z1763 u114 114),(R Z5406 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6921,Z2646,Z2646⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z4690 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R Z5471 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u114 114),Z6968,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R Z5768 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z7203,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z476,Z4198,Z476,Z476⟩,⟨Z1352,(R (R Z4902 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨Z3068,(R (R Z7487 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z719 15),Z4414,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),Z5232,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2421 15),Z6761,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3378,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4757 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5540,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z7040,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R (R Z3986 u14 14) u78 78),Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R Z4842 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u46 Z2149 46),(R (R Z5826 u109 109) u114 114),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2935 121),Z7260,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4272,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1420 u32 32),Z5087,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R Z6378 u104 104),Z2276,Z2276⟩,⟨Z3102,Z7523,Z3102,Z3102⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4524 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1643 96),Z5296,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 Z2465 46),(R (R Z6828 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3489,(R Z7782 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3780,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1098,(R (R Z4775 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1957,(R Z5666 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2763 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4322 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z5135,Z1473,Z1473⟩,⟨Z2321,(R (R Z6532 u64 64) u128 128),Z2321,Z2321⟩,⟨(R Z3206 u128 128),Z7586,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z887,Z4582,Z887,Z887⟩,⟨(R u65 Z1700 65),Z5339,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6898,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1127,Z1127⟩,⟨Z2014,Z5724,Z2014,Z2014⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7173,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4130 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1317,Z1317⟩,⟨Z2223,(R Z6146 u104 104),Z2223,Z2223⟩,⟨(R u57 Z3002 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4361 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1528 96),(R Z5200 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2405 15),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3317,Z7649,Z3317,Z3317⟩⟩,⟨⟨Z966,(R (R Z4628 u109 109) u114 114),Z966,Z966⟩,⟨Z1782,(R Z5419 u91 91),Z1782,Z1782⟩,⟨Z2659,Z6929,Z2659,Z2659⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4651 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5429 u91 91),Z1799,Z1799⟩,⟨Z2666,Z6936,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3858,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1137,Z1137⟩,⟨Z2023,Z5736,Z2023,Z2023⟩,⟨(R u117 Z2846 117),Z7180,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4154,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R (R Z4886 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨(R u57 Z3013 57),Z7444,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4368 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1537 96),(R Z5213 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2410 15),(R (R Z6688 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3337,(R (R Z7672 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4706,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1176,Z1176⟩,⟨(R u57 Z2102 57),(R Z5789 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z7218,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4230 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1365,Z5062,Z1365,Z1365⟩,⟨Z2254,Z6284,Z2254,Z2254⟩,⟨Z3076,Z7494,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z724 15),Z4478,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1581 96),(R Z5260 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2448 u109 109),Z6790,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3415,Z7738,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5557,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7071,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z323,(R (R Z3994 u14 14) u78 78),Z323,Z323⟩,⟨(R u96 Z1222 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R u121 Z2940 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4286,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1436,(R (R Z5094 u91 91) u109 109),Z1436,Z1436⟩,⟨Z2282,(R Z6426 u104 104),Z2282,Z2282⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7551 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4543,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5319 u91 91) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6853,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3527,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R (R Z4781 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5685 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2788 117),Z7119,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4032 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1293,(R (R Z4866 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2202,Z6082,Z2202,Z2202⟩,⟨(R u57 Z2956 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4336 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,Z5155,Z1496,Z1496⟩,⟨(R u46 Z2354 46),Z6592,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3232 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4594,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1736,Z5380,Z1736,Z1736⟩,⟨Z2585,Z6906,Z2585,Z2585⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5447 u91 91),Z1815,Z1815⟩,⟨(R u120 Z2697 120),(R (R Z6945 u64 64) u128 128),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨(R Z2028 u104 104),Z5752,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u120 Z2898 120),Z7191,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z436,Z4170,Z436,Z436⟩,⟨Z1337,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1337,Z1337⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z7456,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4386,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1551 u78 78),(R Z5221 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2414 15),Z6721,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3353,(R (R Z7687 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4730,Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5493 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z258,(R Z3915 u91 91),Z258,Z258⟩,⟨Z1181,(R (R Z4823 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7235,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4246,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1396,Z5071,Z1396,Z1396⟩,⟨Z2269,Z6340,Z2269,Z2269⟩,⟨Z3092,Z7502,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z730 15),Z4494,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5270,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2452 u79 79),Z6803,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3427,(R (R Z7747 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z4767 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u46 Z1929 46),Z5570,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4008 u14 14) u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4852 u14 14) u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨(R u121 Z2944 121),Z7297,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5105,Z1447,Z1447⟩,⟨Z2290,(R Z6470 u104 104),Z2290,Z2290⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7567,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,Z4562,Z859,Z859⟩,⟨(R (R u96 Z1658 96) u128 128),Z5329,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R (R Z6873 u64 64) u104 104) u128 128),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3536,(R (R Z7832 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z4785 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1982,Z5707,Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z7134,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4042 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1302,Z1302⟩,⟨Z2215,Z6102,Z2215,Z2215⟩,⟨(R u121 Z2978 121),Z7367,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z599,(R Z4342 u91 91),Z599,Z599⟩,⟨Z1500,(R Z5181 u114 114),Z1500,Z1500⟩,⟨(R u46 Z2362 46),(R Z6630 u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3237,(R (R Z7617 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z924,(R Z4600 u114 114),Z924,Z924⟩,⟨Z1760,Z5398,Z1760,Z1760⟩,⟨Z2635,Z6914,Z2635,Z2635⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z4683 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5457 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,Z6951,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1158,Z1158⟩,⟨(R Z2055 u56 56),(R (R Z5762 u109 109) u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7199,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z464,Z4186,Z464,Z464⟩,⟨Z1346,(R (R Z4896 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4400 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1566,(R Z5227 u109 109),Z1566,Z1566⟩,⟨Z2418,Z6748,Z2418,Z2418⟩,⟨Z3373,(R (R Z7696 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z3982 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4839 u14 14) u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u46 Z2141 46),(R Z5821 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2932 121),Z7248,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z523,Z4258,Z523,Z523⟩,⟨Z1410,(R Z5080 u109 109),Z1410,Z1410⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨(R Z3099 u128 128),Z7514,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4516,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1637 96),(R Z5285 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2458 46),Z6810,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3470,(R (R Z7762 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1091,(R (R Z4772 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1937,(R Z5655 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z7096,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R (R Z4857 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R u57 Z2948 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4310,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,Z5112,Z1470,Z1470⟩,⟨(R u46 Z2296 46),Z6494,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3180 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z879,Z4572,Z879,Z879⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6886,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3543,(R (R Z7847 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R (R Z4790 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1995,(R Z5717 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2822 53),Z7145,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4048 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1312,Z1312⟩,⟨Z2220,Z6126,Z2220,Z2220⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4350 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,Z5197,Z1518,Z1518⟩,⟨Z2402,(R Z6654 u104 104),Z2402,Z2402⟩,⟨(R Z3260 u128 128),Z7633,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z940,Z4616,Z940,Z940⟩,⟨(R Z1764 u114 114),Z5410,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2647,Z6923,Z2647,Z2647⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z4692 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R (R Z4814 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z7205,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z482,Z4200,Z482,Z482⟩,⟨Z1353,(R (R Z4903 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2243,Z6266,Z2243,Z2243⟩,⟨Z3072,(R (R Z7488 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z720 15),Z4416,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1570 15),Z5233,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2432,(R (R Z6763 u64 64) u128 128),Z2432,Z2432⟩,⟨Z3380,(R (R Z7726 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4758 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z5543 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z3987 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2151,(R Z5830 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z7262,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4274,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),(R Z5088 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,Z6394,Z2278,Z2278⟩,⟨(R Z3103 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z811,Z4526,Z811,Z811⟩,⟨(R u96 Z1644 96),Z5297,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2467 46),Z6829,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3493,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3783,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1100,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1100,Z1100⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7107,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4022 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z4861 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6050,Z2193,Z2193⟩,⟨(R u57 Z2952 57),Z7340,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4326 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,Z5139,Z1476,Z1476⟩,⟨(R u46 Z2349 46),(R Z6546 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z895,Z4583,Z895,Z895⟩,⟨Z1706,Z5368,Z1706,Z1706⟩,⟨Z2576,(R (R Z6900 u64 64) u128 128),Z2576,Z2576⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R (R Z4794 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2016,(R Z5725 u109 109),Z2016,Z2016⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7176,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1319,Z1319⟩,⟨Z2224,(R (R Z6168 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3003 57),Z7431,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4362 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1530 96),Z5203,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2406,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2406,Z2406⟩,⟨Z3323,(R (R Z7651 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z967 u91 91),(R Z4638 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R Z5421 u91 91),Z1787,Z1787⟩,⟨Z2660,(R (R Z6931 u64 64) u128 128),Z2660,Z2660⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4654,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R Z5430 u91 91),Z1808,Z1808⟩,⟨Z2668,Z6937,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1146,Z1146⟩,⟨(R Z2024 u104 104),Z5737,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2847 117),Z7185,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4158 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R (R Z4887 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2232,(R Z6210 u104 104),Z2232,Z2232⟩,⟨(R u57 Z3014 57),Z7450,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4374,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1539 96),(R (R Z5214 u91 91) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2411 15),(R (R Z6708 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3339,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4722,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6998,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1177,(R (R Z4819 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R Z5791 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z7222,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4234,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1366,Z5063,Z1366,Z1366⟩,⟨Z2264,Z6286,Z2264,Z2264⟩,⟨Z3086,Z7499,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z725 15),(R Z4482 u109 109),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1583 96),Z5266,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6792 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3417,Z7739,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4763 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5559 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z7079,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3996 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z4849 u14 14) u78 78),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2176,Z5852,Z2176,Z2176⟩,⟨(R u121 Z2941 121),Z7294,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4290 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R Z5095 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2284,Z6430,Z2284,Z2284⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4548,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5320 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6855 u64 64) u128 128),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3530,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3791,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R (R Z4782 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z5687 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2789 117),Z7120,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4038 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R (R Z4867 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨(R u121 Z2973 121),Z7353,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4338 u91 91) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z5165 u109 109),Z1497,Z1497⟩,⟨(R u46 Z2356 46),(R (R Z6600 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3233 u64 64),Z7597,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z915 u114 114),Z4596,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1738,(R Z5390 u109 109),Z1738,Z1738⟩,⟨Z2613,Z6907,Z2613,Z2613⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4674 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z5452 u91 91),Z1816,Z1816⟩,⟨(R u120 Z2698 120),Z6946,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1154,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1154,Z1154⟩,⟨Z2032,(R Z5753 u109 109),Z2032,Z2032⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7192,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z440,Z4172,Z440,Z440⟩,⟨Z1338,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1338,Z1338⟩,⟨Z2236,(R (R Z6229 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z3028 121),Z7458,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4390 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2415,(R (R Z6730 u64 64) u128 128),Z2415,Z2415⟩,⟨Z3355,Z7688,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z4732,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R Z5501 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,Z3963,Z264,Z264⟩,⟨Z1182,(R (R Z4824 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4248,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1398,(R Z5073 u91 91),Z1398,Z1398⟩,⟨Z2270,(R (R Z6346 u64 64) u128 128),Z2270,Z2270⟩,⟨Z3093,(R (R Z7511 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1633 96),(R Z5271 u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6805 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3462,(R (R Z7753 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3749,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R (R Z4768 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1931,Z5571,Z1931,Z1931⟩,⟨Z2753,Z7085,Z2753,Z2753⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4010 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1235,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1235,Z1235⟩,⟨(R Z2183 u110 110),(R Z6006 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2945 121),Z7298,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4302,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,Z5106,Z1450,Z1450⟩,⟨Z2292,Z6474,Z2292,Z2292⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7569,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R Z4566 u114 114),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z6877 u64 64) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3538,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R (R Z4787 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1984,Z5708,Z1984,Z1984⟩,⟨(R u53 Z2819 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4043 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4873 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2216,Z6106,Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4343 u91 91),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1505,Z5185,Z1505,Z1505⟩,⟨(R u46 Z2365 46),Z6634,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3256,(R (R Z7626 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z928,Z4602,Z928,Z928⟩,⟨(R Z1761 u114 114),Z5401,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2639,(R (R Z6916 u64 64) u128 128),Z2639,Z2639⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4686 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z5462 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2709 120),Z6952,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1160,Z1160⟩,⟨(R Z2056 u56 56),(R Z5763 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R Z7201 u64 64) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z4190,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1347,(R (R Z4897 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨(R Z3050 u91 91),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z717 15),Z4402,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),Z5228,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2419 15),Z6749,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3375,Z7702,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R u53 Z1039 53),(R (R Z4754 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1874 53),Z5532,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3984 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z4840 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2145,(R Z5822 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2933 121),Z7254,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4266,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z5081,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,Z6362,Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4520,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1638 96),(R Z5287 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2459,Z6816,Z2459,Z2459⟩,⟨Z3471,(R (R Z7767 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1092,(R (R Z4773 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u46 Z1939 46),(R Z5664 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2761 53),Z7098,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z4858 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u110 110),Z6034,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2949 57),Z7317,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4314 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,Z5113,Z1471,Z1471⟩,⟨(R u46 Z2299 46),(R Z6510 u104 104),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3202,Z7578,Z3202,Z3202⟩⟩,⟨⟨Z882,Z4578,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5334 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6887,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1125,Z1125⟩,⟨Z2001,Z5718,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7150,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4122,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1313,Z1313⟩,⟨Z2221,Z6130,Z2221,Z2221⟩,⟨(R u57 Z3000 57),Z7400,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4352 u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5198,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2403,(R Z6662 u104 104),Z2403,Z2403⟩,⟨(R Z3261 u128 128),Z7641,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z956,(R Z4622 u109 109),Z956,Z956⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨Z2649,Z6924,Z2649,Z2649⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4700,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R Z5474 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6979,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z4815 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z5777 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7212,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4206,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z5057,Z1358,Z1358⟩,⟨Z2245,(R Z6270 u104 104),Z2245,Z2245⟩,⟨(R Z3073 u64 64),Z7491,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4418,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1571,Z5234,Z1571,Z1571⟩,⟨Z2433,Z6764,Z2433,Z2433⟩,⟨Z3385,(R (R Z7731 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z5549,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7053,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,(R (R Z3988 u14 14) u78 78),Z304,Z304⟩,⟨(R u120 Z1218 120),(R (R Z4844 u14 14) u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u46 Z2154 46),(R Z5835 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2937 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4275,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),(R Z5090 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2279,(R (R Z6400 u64 64) u128 128),Z2279,Z2279⟩,⟨(R Z3104 u128 128),Z7536,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4528,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1646 96),Z5305,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2469 46),Z6836,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z4777 u14 14) u78 78),Z1101,Z1101⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5672 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7108,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6058,Z2194,Z2194⟩,⟨(R u57 Z2953 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4328 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z5145,Z1481,Z1481⟩,⟨(R u46 Z2350 46),(R (R Z6565 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7588,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z901,Z4584,Z901,Z901⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R (R Z4796 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2018,(R Z5727 u109 109),Z2018,Z2018⟩,⟨(R u117 Z2843 117),Z7177,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4142,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1322,Z1322⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨(R u57 Z3010 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4363 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1531,(R Z5208 u91 91),Z1531,Z1531⟩,⟨Z2407,Z6678,Z2407,Z2407⟩,⟨Z3325,Z7657,Z3325,Z3325⟩⟩,⟨⟨(R Z968 u91 91),(R Z4642 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,(R (R Z5423 u91 91) u109 109),Z1790,Z1790⟩,⟨Z2661,Z6932,Z2661,Z2661⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4662,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R Z5443 u91 91),Z1813,Z1813⟩,⟨Z2680,Z6938,Z2680,Z2680⟩⟩,⟨⟨Z175,Z3860,Z175,Z175⟩,⟨Z1150,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1150,Z1150⟩,⟨(R Z2026 u104 104),Z5745,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2848 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4162,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R (R Z4888 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨(R u57 Z3015 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4378,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1541 96),(R Z5215 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2412,Z6717,Z2412,Z2412⟩,⟨Z3341,(R (R Z7681 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4726,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R Z5488 u91 91) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3885,Z251,Z251⟩,⟨Z1179,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1179,Z1179⟩,⟨(R u121 Z2117 121),(R Z5794 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z7224,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4242,Z493,Z493⟩,⟨Z1367,Z5064,Z1367,Z1367⟩,⟨Z2267,(R (R Z6289 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3087,(R (R Z7500 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z728 15),Z4486,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1588 96),Z5268,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6793,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3418,(R (R Z7740 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4765 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),(R Z5563 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2750 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4002 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u120 Z1224 120),(R (R Z4850 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨(R u121 Z2942 121),Z7295,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4291 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R Z5100 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,Z6442,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7560 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4554,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5325 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6862 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3531,(R (R Z7826 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3792,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,(R (R Z4783 u14 14) u78 78),Z1115,Z1115⟩,⟨(R (R Z1976 u104 104) u110 110),Z5691,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2806,(R (R Z7127 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4040 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1299,Z1299⟩,⟨Z2212,(R (R Z6098 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2975 121),Z7359,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4340 u91 91) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5170 u109 109),Z1498,Z1498⟩,⟨(R u46 Z2359 46),(R (R Z6626 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3234 u64 64),Z7602,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4598 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1743,(R Z5392 u109 109),Z1743,Z1743⟩,⟨Z2623,Z6908,Z2623,Z2623⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z4676 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R Z5454 u91 91),Z1817,Z1817⟩,⟨(R u120 Z2699 120),Z6948,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1155,Z1155⟩,⟨Z2035,Z5759,Z2035,Z2035⟩,⟨(R (R u120 Z2907 120) u128 128),Z7193,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4178,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1339,Z1339⟩,⟨Z2237,(R (R Z6232 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R (R Z7460 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4394,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1564,Z5225,Z1564,Z1564⟩,⟨(R u15 Z2416 15),Z6745,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3357,Z7689,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z4751 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5506 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z270,(R (R Z3978 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1203 u32 32),(R (R Z4825 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨(R u121 Z2930 121),Z7238,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4250,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1404,Z5074,Z1404,Z1404⟩,⟨Z2271,(R (R Z6348 u64 64) u128 128),Z2271,Z2271⟩,⟨Z3094,Z7512,Z3094,Z3094⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R u96 Z1634 96),Z5275,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2454,Z6808,Z2454,Z2454⟩,⟨Z3465,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1088,Z1088⟩,⟨(R u46 Z1933 46),(R Z5575 u114 114),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2758 53),Z7086,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R (R Z4012 u14 14) u78 78),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z4854 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2184 u110 110),Z6010,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2946,Z7299,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4303,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1455,(R Z5107 u109 109),Z1455,Z1455⟩,⟨Z2293,(R (R Z6492 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3158,Z7575,Z3158,Z3158⟩⟩,⟨⟨Z869,(R Z4567 u114 114),Z869,Z869⟩,⟨(R u1 Z1668 1),Z5331,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6882 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R (R Z4788 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1986,(R Z5709 u109 109),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z7142,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4044 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z4874 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R u121 Z2982 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4344 u91 91),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1507,Z5192,Z1507,Z1507⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6646,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R Z3258 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z935,Z4610,Z935,Z935⟩,⟨(R Z1762 u114 114),(R Z5403 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2645,Z6917,Z2645,Z2645⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z4688 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z5465 u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2710 120),(R (R Z6958 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1161,Z1161⟩,⟨Z2083,(R Z5766 u109 109),Z2083,Z2083⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z7202,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z470,(R Z4194 u91 91),Z470,Z470⟩,⟨Z1349,(R (R Z4901 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,⟨Z3052,(R (R Z7482 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z718 15),Z4410,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1568,(R Z5229 u114 114),Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z6751,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3376,(R (R Z7704 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3724,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4756 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z5539,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3985 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u46 Z2147 46),(R (R Z5823 u109 109) u114 114),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2934 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4270,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1419 u32 32),(R Z5082 u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,Z6374,Z2275,Z2275⟩,⟨(R Z3101 u128 128),Z7522,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4522 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1640 96),(R Z5290 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,(R (R Z6817 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3472,(R (R Z7768 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R (R Z4774 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u46 Z1942 46),Z5665,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2762 53),Z7099,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z4859 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u110 110),Z6038,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2950 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4316 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,Z5114,Z1472,Z1472⟩,⟨(R u46 Z2304 46),(R (R Z6529 u64 64) u128 128),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7579,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z885,Z4579,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5338,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6888,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R (R Z4792 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2003,Z5723,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7171 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1316,Z1316⟩,⟨Z2222,Z6142,Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4358 u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1527 96),Z5199,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,(R Z6666 u104 104),Z2404,Z2404⟩,⟨Z3263,(R (R Z7642 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4626 u109 109) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1773,Z5417,Z1773,Z1773⟩,⟨Z2658,Z6925,Z2658,Z2658⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z4702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5479 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨Z1166,(R (R Z4816 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u57 Z2097 57),Z5781,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2918 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4214,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1363,(R Z5058 u91 91),Z1363,Z1363⟩,⟨Z2248,Z6273,Z2248,Z2248⟩,⟨(R Z3074 u64 64),Z7492,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4470,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1572 15),(R Z5250 u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,⟨Z3412,(R Z7735 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5551 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7065,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z310,(R (R (R Z3990 u14 14) u78 78) u91 91),Z310,Z310⟩,⟨(R u96 Z1219 96),(R (R Z4846 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2164,(R Z5837 u109 109),Z2164,Z2164⟩,⟨(R u121 Z2938 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u96 Z1433 96),(R Z5091 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2280,Z6416,Z2280,Z2280⟩,⟨Z3105,(R (R Z7538 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z840 65),(R Z4530 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),Z5312,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,(R (R Z6838 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3498,(R (R Z7795 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1103,Z1103⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5680 u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7117 u64 64) u128 128),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),(R (R Z4863 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R u57 Z2954 57),Z7343,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z5149 u109 109),Z1485,Z1485⟩,⟨(R u46 Z2351 46),(R (R Z6568 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3209 u110 110),Z7589,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z911,Z4586,Z911,Z911⟩,⟨Z1729,Z5372,Z1729,Z1729⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z4797 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2020,(R Z5730 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2844 117),Z7178,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4146,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1328,Z1328⟩,⟨Z2226,Z6178,Z2226,Z2226⟩,⟨(R u57 Z3011 57),Z7434,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4364 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1533,(R Z5211 u91 91),Z1533,Z1533⟩,⟨(R u15 Z2408 15),Z6682,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3331,(R (R Z7659 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z969 u91 91),(R Z4644 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1796,(R Z5424 u91 91),Z1796,Z1796⟩,⟨Z2662,Z6933,Z2662,Z2662⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30234 ok30234)
