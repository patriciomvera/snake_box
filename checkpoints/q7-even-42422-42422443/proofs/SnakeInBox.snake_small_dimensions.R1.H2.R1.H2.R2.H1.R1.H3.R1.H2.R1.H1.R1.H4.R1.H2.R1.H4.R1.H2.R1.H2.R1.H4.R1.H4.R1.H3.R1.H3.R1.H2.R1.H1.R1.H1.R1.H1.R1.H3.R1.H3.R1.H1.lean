import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28963 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 1035927981128999046) (lf 1135024766324490298) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575462789254) (lf 7674566187574735667212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 8560118009296671146032) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 1026943867054456910) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 7969840194643703595022) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007735) (lf 14899789894) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1026943867054456839) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1022413882368851988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 7010483406417541988374) (lf 136904298930391) (lf 136904298930391)) (lf 13872496543863466033208)) (node (node (lf 12684894349) (lf 126450682937390) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276699) (lf 1044959919931719728) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 7231952427191074488352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 14362001492) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 101164465455116) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 7010609525898806263864) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 16912523310) (lf 11611021453) (lf 11611021453)) (node (lf 131953275011240) (lf 138553766740052) (lf 131953275011240) (lf 131953275011240)) (node (lf 46734814781461) (lf 127552879132686) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 84023517546404981246148614) (lf 138550008201260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 1044959918186889238) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388194831515674) (lf 101165136543766) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007707)) (node (node (lf 4228079631) (lf 117659824472116) (lf 4228079631) (lf 4228079631)) (node (lf 139100905971885) (lf 15235252284) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777063) (lf 114359947362336) (lf 131407277777063) (lf 131407277777063)) (lf 3309863))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 125358956118106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13624713357) (lf 6493929531958414721038) (lf 13624713357) (lf 13624713357)) (node (lf 1941677) (lf 14899675192) (lf 1941677) (lf 1941677))) (node (node (lf 3288473615) (lf 138550948454458) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 1135032465456136288) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 7674584206371291693076) (lf 119311441748119) (lf 119311441748119)) (lf 16712114405)) (node (node (lf 3825475609) (lf 981879282807193644) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 1022424878290599968) (lf 66524279119913) (lf 66524279119913)) (node (lf 123160269373654) (lf 6051252716781923729434) (lf 123160269373654) (lf 123160269373654)) (lf 14093884496544902529086)) (node (node (lf 11208532131) (lf 8855446060660679245876) (lf 11208532131) (lf 11208532131)) (node (lf 12819316918) (lf 16845946950) (lf 12819316918) (lf 12819316918)) (node (lf 62129454227497) (lf 7010591500505180471332) (lf 62129454227497) (lf 62129454227497)) (lf 3522869))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 7674566188674247294990) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722499121) (lf 114361960628286) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14027071633) (lf 16643981317) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 1022413881966198798) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 104463537258516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986667575)) (node (node (lf 12550627475) (lf 12214255662) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628641944) (lf 124805576359972) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709958062288) (lf 122056126201882) (lf 123709958062288) (lf 123709958062288)) (lf 3260681)) (node (node (lf 125906229469349) (lf 16912924726) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 15571116136) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 14899511332) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1135039059975864378) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 7969732107153134878732) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 103365904662576) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 138553766740046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 999903580410855438) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 14899871824) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 138553498591328) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1022435872601735188) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 7969714098252183502870) (lf 136904298930329) (lf 136904298930329)) (lf 136905641238745)) (node (node (lf 103364831690900) (lf 138552827101230) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150619963546) (lf 1022435875017654328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 8560118000500578123808) (lf 134705812644005) (lf 134705812644005)) (lf 3408159))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 15435874388) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 855760901188861964) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 8560136028093227171896) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154255887) (lf 98961281417223) (lf 3154255887) (lf 3154255887)) (node (lf 1080961228892078224) (lf 1117024657037197396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51132995510293) (lf 82473304375316) (lf 51132995510293) (lf 51132995510293)) (lf 1859795)) (node (node (lf 963853893275631750) (lf 8855274919476792344620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642742935) (lf 1022413882771505178) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 7969849206241004863510) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2056411)) (node (node (lf 1288063580436086798) (lf 131953475846196) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1564735) (lf 12751495230) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 122056528855072) (lf 135805189808295) (lf 135805189808295)) (lf 3440943))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 16913219674) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906414733) (lf 675618015605342222) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 107764756545596) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 1089620) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1135039062794436708) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 6936768486617095995412) (lf 135804250415303) (lf 135804250415303)) (lf 16443547829)) (node (node (lf 10805780631) (lf 138550008512556) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 124805307924512) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 999887088541499418) (lf 1843297) (lf 1843297)) (lf 1148555360443678910)) (node (node (lf 8338730055520019054755) (lf 9150666023434607001652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17047216310) (lf 15235416144) (lf 17047216310) (lf 17047216310)) (node (lf 66528037642281) (lf 101166076067876) (lf 66528037642281) (lf 66528037642281)) (lf 3227961))) (node (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 6789140487533087719438) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 122058542121022) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812111379) (lf 2064389) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 972855591482097678) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 118757188632596) (lf 66526426882133) (lf 66526426882133)) (lf 16712130743)) (node (node (lf 14698373275) (lf 138550947823662) (lf 14698373275) (lf 14698373275)) (node (lf 33539064422427) (lf 1022418281623388198) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859683) (lf 6125057710773940551712) (lf 1859683) (lf 1859683)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 12482887738) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910847266820) (lf 6493893502061884063756) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9150666052579048063176) (lf 96768163708966) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 14630469710) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 7010555458514021908492) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 999913478297354288) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 1089543) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 138552827101268) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 114358739402766) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 14899937368) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 138553901244518) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 1022405086409916438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 6789140491931134230550) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1121531563521933528)) (node (node (lf 2214813719) (lf 138553766740014) (lf 2214813719) (lf 2214813719)) (node (lf 33539064504365) (lf 15235219512) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 7969849211738563002400) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 17046683732) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 118756651761676) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 104465953177656) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370723237347941498886) (lf 1026919677798285319) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 1135039061854912598) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7231844334202947633172) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 124804905271322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 114359276273686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105000128700)) (node (node (lf 6509830161) (lf 981883680853704756) (lf 6509830161) (lf 6509830161)) (node (lf 4228341807) (lf 124807723843652) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 127554087092256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211569))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 131956428636256) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756332376204) (lf 6789095451536813932558) (lf 129756332376204) (lf 129756332376204)) (node (lf 7449927727) (lf 999917877149237308) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 14630821978) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 1022420478901846028) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 828743701471100948) (lf 122609976631447) (lf 122609976631447)) (lf 8121147495)) (node (node (lf 12416393365) (lf 8855464070661142249516) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297257) (lf 16845635616) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332287299617) (lf 96767358402586) (lf 53332287299617) (lf 53332287299617)) (lf 3293443)) (node (node (lf 88255274378863047984037892) (lf 12214452278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 14496325720) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803303) (lf 846766896073637924) (lf 136905372803303) (lf 136905372803303)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 7010555459613533536270) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506789224625) (lf 891820484533469252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422740499) (lf 126452897726542) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 1044959917650018318) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 127553281785876) (lf 66526426865689) (lf 66526426865689)) (lf 16577781975)) (node (node (lf 10805797013) (lf 14630469678) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 1044959919260631078) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 7231871362397781671968) (lf 1892579) (lf 1892579)) (lf 3162383)) (node (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 78074720927756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579047833768) (lf 103365233573926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 16107044942) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 7231952416195958210572) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 122057602596912) (lf 1958059) (lf 1958059))) (node (node (lf 1206988890464952324) (lf 1089582) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11216124826914660876304) (lf 1144037459110920276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 981902380672499858) (lf 122055320895502) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 15571075176) (lf 2007219) (lf 2007219))) (node (node (lf 3691192343) (lf 1144050653250650119) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 1022420479572934678) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191374922) (lf 7010555464011580047382) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1121531562716496056)) (node (node (lf 4228128791) (lf 100067638165556) (lf 4228128791) (lf 4228128791)) (node (lf 12685107381) (lf 124807186972732) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 8560172043696106668064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 81373390077966) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 118759604551736) (lf 1941733) (lf 1941733))) (node (node (lf 9597698182) (lf 1008906381149601846) (lf 9597698182) (lf 9597698182)) (node (lf 12148170915) (lf 1135039062123348058) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 87970862596116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7852564565)) (node (node (lf 5972893719) (lf 131952938975276) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1022408385615937568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 10067083286) (lf 140202833862875) (lf 140202833862875)) (lf 1720444884832141422)) (node (node (lf 123156108083344) (lf 1116991671688134708) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672815) (lf 1022435875957178438) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498665) (lf 7969786163542802956324) (lf 57731273498665) (lf 57731273498665)) (lf 3309875))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 126459138850916) (lf 103915728511147) (lf 103915728511147)) (node (lf 43435743043599) (lf 6125039686479826386958) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 14899707964) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1022399588314824718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 7674692292762348781588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800663)) (node (node (lf 14564139161) (lf 1135039059036340268) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 1130506871569350692) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025179345) (lf 7969849208440028119066) (lf 123710025179345) (lf 123710025179345)) (lf 3383707)) (node (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 2056284) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915945) (lf 108862657576996) (lf 136904835915945) (lf 136904835915945)) (lf 3522875))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 138552827101262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079633) (lf 96766553096206) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919390896) (lf 14899773508) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 16912539732) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1022401787740766228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048106303450790821912) (lf 693636812161368086) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 66528440295481)) (node (node (lf 12684845205) (lf 16107044910) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559963) (lf 1022425978875985968) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 7010555469509138186272) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 82472767504396) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 14899527718) (lf 892971) (lf 892971)) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 8855419042361449857082) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 87970325725196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 101166881374256) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1035951066443415630) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080987069898621072) (lf 103363622961166) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 127556637229126) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1035951066443415559) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1022418280415428628) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 7231844335302459260950) (lf 136903762043081) (lf 136903762043081)) (lf 13872496542763149099064)) (node (node (lf 12684796045) (lf 131948912164910) (lf 12684796045) (lf 12684796045)) (node (lf 105015911211163) (lf 15235153968) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 7674674284960909033504) (lf 130307766132933) (lf 130307766132933)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 14630469716) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 7010609501709550452748) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 7674692312553558081592) (lf 1663147) (lf 1663147))) (node (node (lf 1187981) (lf 16912539694) (lf 1187981) (lf 1187981)) (node (lf 1080961228892078224) (lf 1080990361923141716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076869) (lf 5903633724897170210836) (lf 51133264076869) (lf 51133264076869)) (lf 2056419)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 10067140630) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 7010609507207108591638) (lf 122610245066955) (lf 122610245066955)) (lf 1007675)) (node (node (lf 4228046863) (lf 119858847760436) (lf 4228046863) (lf 4228046863)) (node (lf 16980091061) (lf 12617474108) (lf 16980091061) (lf 16980091061)) (node (lf 135805324288167) (lf 972865486616985632) (lf 135805324288167) (lf 135805324288167)) (lf 3440941))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 6789077437138304417806) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 1089614) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8855473106447699329120) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 8560027921910960783380) (lf 122610110881991) (lf 122610110881991)) (lf 16712114357)) (node (node (lf 5972959257) (lf 1080958476085739564) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1022425977802244128) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139653010940122) (lf 6789122479731647971354) (lf 139653010940122) (lf 139653010940122)) (lf 140204310257855)) (node (node (lf 11476967587) (lf 9150611980239078457396) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044470) (lf 1022435876628267088) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738633) (lf 7674674287159932289060) (lf 66527500738633) (lf 66527500738633)) (lf 3359031))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 131956831289446) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 720654011879129102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129454063665) (lf 972881979291402302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 16644087928) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 1022420479036063758) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114800375)) (node (node (lf 14698111123) (lf 138550679355438) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424494424216) (lf 1044959919126413348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709958062240) (lf 10335518746) (lf 123709958062240) (lf 123709958062240)) (lf 3293449)) (node (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 16846225512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835899561) (lf 127554355527716) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 9372026955618059157562) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 90169349013516) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 104465416306736) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 138553900974158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 104463134605326) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 127557308317776) (lf 811059) (lf 811059))) (node (node (lf 10182836929063844724740) (lf 1035953267681312868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 124804502618132) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 720658409925640214) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641238713)) (node (node (lf 103364831690892) (lf 1080983764853276718) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224218816401005428890) (lf 101161714286648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 101165807632416) (lf 128108474179749) (lf 128108474179749)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 16107044948) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 104463000387596) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 103366441533496) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 98965106835508) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 138555109081172) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 84672327663636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 11543363628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 1022420479841370138) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868826) (lf 999903580947726358) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056379)) (node (node (lf 1288063580033433614) (lf 136351522422836) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 34638576148527) (lf 15235268670) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 10738171936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 139652607492186) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376260) (lf 999881590177972238) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210991) (lf 999907981544439868) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 688135) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 1135039062928654438) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 96766955749396) (lf 119311441649815) (lf 119311441649815)) (lf 1135043461982748852)) (node (node (lf 12416393367) (lf 1135026964408254508) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974313) (lf 124809469231136) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555800657) (lf 87971265249306) (lf 53332555800657) (lf 53332555800657)) (lf 1148555360443547838)) (node (node (lf 1351717) (lf 9372026952319524274228) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 16846028880) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 7010609514903689986084) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 16913399920) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 90169483231246) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 12751437886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 2064517) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 1022435872199081998) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 122055723548692) (lf 66526963769431) (lf 66526963769431)) (lf 17114783975)) (node (node (lf 120409073868947) (lf 639022) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 1130507971215212582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 8560027928508030550048) (lf 827491) (lf 827491)) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 12482936890) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 6789041407241773760524) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150666052579048063144) (lf 828753597075750950) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 15033172046) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 7674638245168773726220) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 114361021104176) (lf 1958115) (lf 1958115))) (node (node (lf 9887652990688889487364) (lf 11543814188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 138553095569492) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 972855591012335630) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 127557845188696) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 138554572144645) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091763) (lf 1022407285433204758) (lf 105015777091763) (lf 105015777091763)) (node (lf 9150593986187843141784) (lf 7305658333195195957270) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1121531563521933496)) (node (node (lf 2214813711) (lf 138553900974126) (lf 2214813711) (lf 2214813711)) (node (lf 1423171021246464044) (lf 1022421581634715708) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003056068993060733092) (lf 999903581618815008) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178789))) (node (node (node (lf 565253) (lf 3391845) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 123159664394326) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 9395994636) (lf 1663171) (lf 1663171)) (node (lf 1974509) (lf 999907981276004408) (lf 1974509) (lf 1974509))) (node (node (lf 79174434898054) (lf 1116991671687872519) (lf 79174434898054) (lf 79174434898054)) (node (lf 92484965266054652776169490) (lf 1135030266030194778) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 7674566191972782178324) (lf 48934106488855) (lf 48934106488855)) (lf 8121131109)) (node (node (lf 1677910037) (lf 123156845821996) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1044959918455324698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 999917874599100438) (lf 53332555817045) (lf 53332555817045)) (lf 139105000063164)) (node (node (lf 1297089471455625232) (lf 1080962874132250676) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 15235317828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 6789194542823244169252) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129755929673868) (lf 7010456380421731205134) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523735119) (lf 118759872987196) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 14630838362) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 1022431474018287628) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 8560117993903508357140) (lf 135804653068487) (lf 135804653068487)) (lf 8121147479)) (node (node (lf 14563877013) (lf 9371972904725949218860) (lf 14563877013) (lf 14563877013)) (node (lf 136901614297241) (lf 1022413883442593828) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401323098192) (lf 101165404979226) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 12214501430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 15235481688) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 8560136017098110894116) (lf 132506789404873) (lf 132506789404873)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 17047715966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078722576) (lf 7674638246268285353998) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919587536) (lf 108864805060676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422773267) (lf 16912539726) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 15234875406) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 5903651740395191353366) (lf 66526963769417) (lf 66526963769417)) (lf 16577781943)) (node (node (lf 10805797005) (lf 15033172014) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 16845684774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 7674593220167616217120) (lf 1859779) (lf 1859779)) (lf 3178773)) (node (node (lf 88858040197222780681601030) (lf 125356808634426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 999903582021468198) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 16643981390) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 7305739392490930634764) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 11811913776) (lf 1859787) (lf 1859787))) (node (node (lf 11610988683) (lf 376839) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 1035953265466703956) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076883) (lf 9530212366) (lf 51133264076883) (lf 51133264076883)) (lf 2056439)) (node (node (lf 3691175955) (lf 139654889267326) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 1022425977131155478) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191374874) (lf 999895884366217238) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1121530463204868280)) (node (node (lf 4228128783) (lf 102266661453876) (lf 4228128783) (lf 4228128783)) (node (lf 12685107373) (lf 124809469460540) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 107762877497376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 16913186902) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 5682272792713718054926) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 122058139467832) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 138550680018998) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1144052858447970394) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 6493992585651732906004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 7852564533)) (node (node (lf 2214797333) (lf 136350985551916) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1022413883174158368) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1044957169407819798) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902529086)) (node (node (lf 2617548835) (lf 138550545383476) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 124809469542470) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642343) (lf 792723700545093668) (lf 66528037642343) (lf 66528037642343)) (lf 3375413))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028197523471) (lf 6493974567954688507918) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114734831) (lf 127555966140476) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 1022405085873045518) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 7969840197942238478356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800631)) (node (node (lf 1269787) (lf 12080021550) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740264) (lf 1022425978070679588) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123710025179297) (lf 104463939911706) (lf 123710025179297) (lf 123710025179297)) (lf 3178761)) (node (node (lf 125906229436579) (lf 126456051843126) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 127558584352872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803301) (lf 114360215797796) (lf 136905372803301) (lf 136905372803301)) (lf 3244349))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 1026940568519524430) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206673) (lf 999900281875922958) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367650955440) (lf 127556503011396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 1026938369496236039) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1022405086275698708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 84672461881366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 66527500640313)) (node (node (lf 12684845197) (lf 16643981358) (lf 12684845197) (lf 12684845197)) (node (lf 103916399648923) (lf 1022431476434206768) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280644) (lf 7674638256163890004000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 819747502366670982) (lf 16912957498) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 963880284776317062) (lf 6125039685380314759180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909411) (lf 127554489745446) (lf 909411) (lf 909411)) (lf 3244369))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 1135026965347778618) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 6789140486433576091660) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7010609521500759752752) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1080987063388209230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 7305766415188206534670) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 118761215164496) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1080987063388209157) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1022420479438716948) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 7305631311597431685142) (lf 136903762043033) (lf 136903762043033)) (lf 136905775456473)) (node (node (lf 846764701211852940) (lf 16912072750) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 16845766704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132901) (lf 828750298540867616) (lf 130307766132901) (lf 130307766132901)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 15033172052) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 7969840193544191967244) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 7969840217733447778360) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1417357) (lf 12080685108) (lf 1417357) (lf 1417357)) (node (lf 131953275011216) (lf 1117019159478976596) (lf 131953275011216) (lf 131953275011216)) (node (lf 51133264076821) (lf 6789077440436839301140) (lf 51133264076821) (lf 51133264076821)) (lf 2056403)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1022405086678351898) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 999902481436082198) (lf 122610245066907) (lf 122610245066907)) (lf 2072827)) (node (node (lf 1288063580436119574) (lf 123157382692916) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 16980091053) (lf 16845865020) (lf 16980091053) (lf 16980091053)) (node (lf 128108608413863) (lf 999917875270189088) (lf 128108608413863) (lf 128108608413863)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3260777) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 131956025983066) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 7010438366023221690382) (lf 14027366541) (lf 14027366541)) (node (lf 7584211047) (lf 999903583497863228) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 1105998) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1135039062526001248) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 90169885884436) (lf 135804653084887) (lf 135804653084887)) (lf 16980549861)) (node (node (lf 5973155865) (lf 138550008463404) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 1022431475360464928) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139653010940118) (lf 7010483408616565243930) (lf 139653010940118) (lf 139653010940118)) (lf 140203773386943)) (node (node (lf 12013838499) (lf 9371972909123995729972) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 124808529150032) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738601) (lf 828752497564123172) (lf 66527500738601) (lf 66527500738601)) (lf 3424567))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 136354877866086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 999887087736193038) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 999917877283455038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 1022425976594284558) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 114359142055956) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 12550627467) (lf 12482723886) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 16845668388) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 14899429402) (lf 123709957996704) (lf 123709957996704)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 138550679552054) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 5903597691702104670220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 6789194543922755797030) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 688206) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 6789149493632830849036) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 107763951239216) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 98965106622469) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 138554572144718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586579) (lf 107761669537806) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 122060286951512) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 1117018059967332359) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 1044959918052671508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 999887088273063958) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905641107641)) (node (node (lf 103364428988556) (lf 138553095569454) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227823600260169882) (lf 124806918537272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 7010609512704666730528) (lf 134705543946405) (lf 134705543946405)) (lf 3522847))) (node (node (node (lf 106501) (lf 3490145) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 16643981396) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 108861046964236) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 855785090444673080) (lf 7315693613) (lf 7315693613))) (node (node (lf 3154239499) (lf 98961684070407) (lf 3154239499) (lf 3154239499)) (node (lf 3691421747) (lf 8855419057754612645974) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 6125039689778361270292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1728691)) (node (node (lf 963870386017198214) (lf 11543412780) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 1022431474957811738) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331803290) (lf 104463671476246) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 139105000128748)) (node (node (lf 1318945) (lf 16912908340) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 16845881406) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394278) (lf 1044957170078908448) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506479))) (node (node (node (lf 139271) (lf 3457387) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 125359358771296) (lf 33538393350157) (lf 33538393350157)) (node (lf 114362766885004) (lf 82472901722126) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523735143) (lf 108864268189756) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 1106004) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579221) (lf 1022395190134030348) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 7010591491709087449108) (lf 135804250415255) (lf 135804250415255)) (lf 2023543)) (node (node (lf 14563877015) (lf 8855446056262632734764) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974297) (lf 1044959918857977888) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555800609) (lf 6789140494130157486106) (lf 53332555800609) (lf 53332555800609)) (lf 1148555359906676926)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 124809066020952) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404901) (lf 7674692301558441803812) (lf 132506789404901) (lf 132506789404901)) (lf 3309881))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 139654083887216) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434513) (lf 91268994875406) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191877809) (lf 14899724350) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570207763) (lf 2064391) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 124804099964942) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 9932865556) (lf 66526963769429) (lf 66526963769429)) (lf 17114783959)) (node (node (lf 120409073868939) (lf 688174) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 1022425978204897318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 90170691190816) (lf 843875) (lf 843875)) (lf 3293453)) (node (node (lf 8412526040113757855876) (lf 117660227125306) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 7674485122781442850828) (lf 15369543875) (lf 15369543875)) (node (lf 8855486620552901755048) (lf 8560118003799113007142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 15301640270) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 7969786150348663422988) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 999917876343930928) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 11543830572) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11215841098488869093392) (lf 1026943867054456916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 999917874062229518) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1818716) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 138554572316784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 1022408384944848918) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454455960) (lf 91269531746326) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1121531563521802424)) (node (node (lf 4228128795) (lf 138554572144686) (lf 4228128795) (lf 4228128795)) (node (lf 173726931255340) (lf 1022425979681292348) (lf 173726931255340) (lf 173726931255340)) (node (lf 9003074083391570215076) (lf 104464342564896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3424613) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 125358687682646) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 14899314700) (lf 1794251) (lf 1794251)) (node (lf 16175177901) (lf 108863999754296) (lf 16175177901) (lf 16175177901))) (node (node (lf 79174434898054) (lf 12214919222) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282405043) (lf 8855473103149164445786) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419557713788998) (lf 7969714097152671875092) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121131093)) (node (node (lf 2214797335) (lf 125355869110316) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 15234973722) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 191321466445914) (lf 118757322850326) (lf 191321466445914) (lf 191321466445914)) (lf 1139548161054703804)) (node (node (lf 15100813465) (lf 138550545334324) (lf 15100813465) (lf 15100813465)) (node (lf 8523341883) (lf 16845930564) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 6936768495413189017636) (lf 62129454243941) (lf 62129454243941)) (lf 3309873))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 16913268832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332327052) (lf 693632414114856974) (lf 129756332327052) (lf 129756332327052)) (node (lf 8523735087) (lf 122058407903292) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 15033475168) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 16845471756) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 101165002326036) (lf 122609976533143) (lf 122609976533143)) (lf 8121147447)) (node (node (lf 12416458905) (lf 8855473077860397006892) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 1022418281489170468) (lf 136901614280873) (lf 136901614280873)) (node (lf 1585320401323098144) (lf 7010609509406131847194) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3514795)) (node (node (lf 99517145063587) (lf 117659958689846) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624729795) (lf 127558583386204) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 103365099356196) (lf 132506789404841) (lf 132506789404841)) (lf 3473723))) (node (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 123151745450062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206729) (lf 7969786151448175050766) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919587504) (lf 118760409858116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 125351037140999) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 16845488142) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769369) (lf 6789095455934860443670) (lf 66526963769369) (lf 66526963769369)) (lf 16577650871)) (node (node (lf 12684894363) (lf 15301640238) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559987) (lf 1022418282294476848) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859747) (lf 8560036935707285307424) (lf 1859747) (lf 1859747)) (lf 3195157)) (node (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 6051198665889813790732) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 104464745218086) (lf 909421) (lf 909421)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 2064462) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 7969822179145682452492) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 14899609648) (lf 1859755) (lf 1859755))) (node (node (lf 1155211) (lf 1105966) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 1080989262411497556) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 1044957168870948878) (lf 48933972369477) (lf 48933972369477)) (lf 2023651)) (node (node (lf 5838659603) (lf 11543101484) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 1022431474689376278) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191309338) (lf 96767089967126) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2056315)) (node (node (lf 1812127759) (lf 12080234548) (lf 1812127759) (lf 1812127759)) (node (lf 16980091067) (lf 1044959920737026108) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 8560181050895361425440) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326245))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 139652339056726) (lf 12550758563) (lf 12550758563)) (node (lf 14027415749) (lf 5903633721598635327502) (lf 14027415749) (lf 14027415749)) (node (lf 2072813) (lf 1044936275599786040) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 12483338298) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 8486529217773582450784) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 7010501419716539875348) (lf 122610110882003) (lf 122610110882003)) (lf 7852433461)) (node (node (lf 3825410069) (lf 16912842796) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 1022418281220735008) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202699612375) (lf 14899396630) (lf 140202699612375) (lf 140202699612375)) (lf 1720444884832141374)) (node (node (lf 3422855203) (lf 1144013269855010868) (lf 3422855203) (lf 3422855203)) (node (lf 8523341871) (lf 1044959921408114758) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 8560081973902582349860) (lf 62129454243913) (lf 62129454243913)) (lf 3424565))) (node (node (node (lf 1187975) (lf 3506545) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 136354743648356) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 6789122473134578204686) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 108864402407486) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 16107217008) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 1022407284896333838) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 8560136008302017871892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986798679)) (node (node (lf 6107127819) (lf 98961684070446) (lf 6107127819) (lf 6107127819)) (node (lf 1116994424628740248) (lf 1022431475628900388) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025113761) (lf 114359544709146) (lf 123710025113761) (lf 123710025113761)) (lf 3211529)) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1859806) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 118758262374436) (lf 132506789388489) (lf 132506789388489)) (lf 3277117))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 1080983764853276750) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 101164599672846) (lf 16174948497) (lf 16174948497)) (node (lf 1085497268139327664) (lf 114362497499206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 138552827502678) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1022407285298987028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 6493974572352735019030) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 13872496543863466164312)) (node (node (lf 10805747853) (lf 2064430) (lf 10805747853) (lf 10805747853)) (node (lf 103916399583387) (lf 1022435874480783408) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280612) (lf 999895885037305888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 1035920284480454790) (lf 139650460008506) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035937878814244998) (lf 6493974566855176880140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 6936804530807277813808) (lf 909387) (lf 909387)) (lf 3260753))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 1135030263882711098) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 7010501415318493364236) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 7969840213335401267248) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 138553498271822) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 7969849201842958352398) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 13959397456) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1080987063388209159) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1022425976996937748) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 7674566193072293806102) (lf 136904298930377) (lf 136904298930377)) (lf 136905775325369)) (node (node (lf 87971266199692) (lf 16912121902) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150620029082) (lf 1022420481854636088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644037) (lf 999900283083882528) (lf 134705812644037) (lf 134705812644037)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 15301640276) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 103363488743436) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 846777891189915704) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 12080701492) (lf 1171471) (lf 1171471)) (node (lf 131953274978448) (lf 138553900974164) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (lf 2056371)) (node (node (lf 819738705199775878) (lf 102266124582956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100617327796375) (lf 1022407285701640218) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 103364159832086) (lf 122610245001371) (lf 122610245001371)) (lf 2089211)) (node (node (lf 1288063580436119566) (lf 125356405981236) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1135011022429913260) (lf 972881979761164350) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 118757993938976) (lf 131407143297191) (lf 131407143297191)) (lf 3408175))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 136354072559706) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513037) (lf 7305586271203111387150) (lf 15906513037) (lf 15906513037)) (node (lf 8523751535) (lf 104466221613116) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 688133) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1144052858850623584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 6789194534027151147028) (lf 122610110881943) (lf 122610110881943)) (lf 16980549813)) (node (node (lf 10268893333) (lf 1080958476085788716) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 1022435873407041568) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139652943790294) (lf 720660608948895770) (lf 139652943790294) (lf 139652943790294)) (lf 1148555360443678942)) (node (node (lf 11476983971) (lf 9150620987438333214772) (lf 11476983971) (lf 11476983971)) (node (lf 17047216314) (lf 1044959922079203408) (lf 17047216314) (lf 17047216314)) (node (lf 66528037642313) (lf 8560118002699601379364) (lf 66528037642313) (lf 66528037642313)) (lf 3473719))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 16913317990) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 87970459942926) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 118760007204926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1022431474152505358) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 972858889547218964) (lf 53332287348821) (lf 53332287348821)) (lf 16712130775)) (node (node (lf 14698111115) (lf 102259816349742) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399003) (lf 1022413883576811558) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709555343520) (lf 127553684439066) (lf 123709555343520) (lf 123709555343520)) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 1135033562149208118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 6051171644292049518604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 8560081975002093977638) (lf 136905372803241) (lf 136905372803241)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 14362001486) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 6789194529629104635916) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 108863462883376) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 100064618266629) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1026938369496236116) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 108861181181966) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 14496268376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645284720644) (lf 138553900974087) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 15234924564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570648) (lf 87970996813846) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136904835801273)) (node (node (lf 103364831641740) (lf 138553498271790) (lf 103364831641740) (lf 103364831641740)) (node (lf 1548349) (lf 12348842040) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 103364830920736) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 2064468) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 114358605185036) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 999903583229427768) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 98965106884660) (lf 5301985295) (lf 5301985295)) (node (lf 3959857203) (lf 1135033564296691798) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 6789122476433113088020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9224480056518695862450)) (node (node (lf 963870385950048390) (lf 117659287601196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1022435873004388378) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 107762206408726) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1139548161054703804)) (node (node (lf 6509830169) (lf 139650057355316) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705591) (lf 1022425980218163268) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 14899478560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522863))) (node (node (node (lf 335879) (lf 3539307) (lf 335879) (lf 335879)) (node (lf 59926672416781) (lf 126458870415456) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963874826322060) (lf 5903651735997144842254) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449927759) (lf 114361826410556) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1022413881831981068) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 7674674278363839266836) (lf 122609976631495) (lf 122609976631495)) (lf 8523817079)) (node (node (lf 10805780629) (lf 1135030262943186988) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 15235022880) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555735073) (lf 6789194537325686030362) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 88253503491431971867082756) (lf 1135009372893036598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 7969840206738331500580) (lf 136904835916005) (lf 136904835916005)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 16913465464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 6789194530728616263694) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507057660081) (lf 127556100358206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 2064519) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 124809469083662) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865737) (lf 14899380244) (lf 66526426865737) (lf 66526426865737)) (lf 17114783927)) (node (node (lf 981886983751221386) (lf 14362001454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 124805710577702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 6789149504627947126816) (lf 1876195) (lf 1876195)) (lf 3326221)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 7969633027961332547596) (lf 15369576645) (lf 15369576645)) (node (lf 9150634525732254580904) (lf 101166210285606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 15435874382) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 96766418878476) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 118759067680816) (lf 1958091) (lf 1958091))) (node (node (lf 1206988890263601156) (lf 376837) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124826914795094032) (lf 1035951066443415636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 118756785979406) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 15570108508) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 138554572333168) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1022413882503069718) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 6789194535126662774806) (lf 1794139) (lf 1794139)) (lf 9187586568371679461560)) (node (node (lf 2214780943) (lf 1144046255204073518) (lf 2214780943) (lf 2214780943)) (node (lf 103916399665325) (lf 1022435875286089788) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 7305793446681575456800) (lf 57731273252903) (lf 57731273252903)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 131955757547606) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 127552744914956) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 114361557975096) (lf 16980484325) (lf 16980484325))) (node (node (lf 9664848006) (lf 100064618463286) (lf 9664848006) (lf 9664848006)) (node (lf 12550840499) (lf 1135033564565127258) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 720657310414012436) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121131061)) (node (node (lf 3825410071) (lf 126455380754476) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1022407286104293408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195735) (lf 122055857766422) (lf 123710025195735) (lf 123710025195735)) (lf 2089087)) (node (node (lf 15100813457) (lf 1026919677798547508) (lf 15100813457) (lf 15100813457)) (node (lf 4228309039) (lf 1022431477910601798) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 7010555471708161441828) (lf 66527500755045) (lf 66527500755045)) (lf 3162419))) (node (node (node (lf 335897) (lf 3441009) (lf 335897) (lf 335897)) (node (lf 97318390292645) (lf 139653010145376) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 84671925010446) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 12617220156) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 15301910628) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 1022398488803180558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 7010609506107596963860) (lf 135804653068439) (lf 135804653068439)) (lf 8523800679)) (node (node (lf 14563942553) (lf 1135033561478119468) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 1022420480512458788) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401054597152) (lf 103364428267546) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567)) (node (node (lf 99517413499043) (lf 119858981978166) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 1859676) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 104464611000356) (lf 136904835915977) (lf 136904835915977)) (lf 3506491))) (node (node (node (lf 1646761) (lf 3506553) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 16912121934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 999895883829346318) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 13154091076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 136347495596039) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1022399588717477908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 7010456384819777716246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2039929)) (node (node (lf 10403094669) (lf 15435874350) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559979) (lf 1022424879364341808) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 91270202834976) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 127005875314855) (lf 131953878499386) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 81373255860236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 108862791794726) (lf 893003) (lf 893003)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 17046683726) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 828739303424589836) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 127555160834096) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 136347495284743) (lf 11610988683) (lf 11610988683)) (node (lf 97318323159184) (lf 1117018059967332436) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972369429) (lf 14899331086) (lf 48933972369429) (lf 48933972369429)) (lf 2023635)) (node (node (lf 5838921751) (lf 1080958476085477420) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 124804636835862) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 999900282412793878) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1040507)) (node (node (lf 4228079639) (lf 12080283700) (lf 4228079639) (lf 4228079639)) (node (lf 12685058221) (lf 12617277500) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 108862389141536) (lf 131407277777095) (lf 131407277777095)) (lf 3162407))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 123159932829786) (lf 12550758539) (lf 12550758539)) (node (lf 14027415693) (lf 6124994650483552600078) (lf 14027415693) (lf 14027415693)) (node (lf 16980484269) (lf 12348784696) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 12483354682) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 8855464099248444571744) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 7231862348601457147924) (lf 119311441748167) (lf 119311441748167)) (lf 16980582645)) (node (node (lf 5972893717) (lf 139649520484396) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 1022420480244023328) (lf 66524279136297) (lf 66524279136297)) (node (lf 1144037465621479638) (lf 127553416003606) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1720444884832075838)) (node (node (lf 3422871587) (lf 9371909858729212428340) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866551) (lf 15235334214) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642341) (lf 96768029491236) (lf 66528037642341) (lf 66528037642341)) (lf 3473717))) (node (node (node (lf 1253511) (lf 3539313) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 16913301604) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 7010483402019495477262) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 936853182272372798) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 792711606386950158) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 103364025614356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798647)) (node (node (lf 6107389979) (lf 138550545121326) (lf 6107389979) (lf 6107389979)) (node (lf 9150418326558640242840) (lf 1022435873675477028) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123709622460577) (lf 118757591285786) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042021443) (lf 2056414) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789388457) (lf 122056797290532) (lf 132506789388457) (lf 132506789388457)) (lf 3326269))) (node (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 138553095569486) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353737) (lf 7010609502809062080526) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 118760544075846) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 138553095938138) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1022408384810631188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 6789122477532624715798) (lf 123709622509769) (lf 123709622509769)) (lf 13872496543863466164280)) (node (node (lf 12684894357) (lf 17046683694) (lf 12684894357) (lf 12684894357)) (node (lf 105015911276715) (lf 124806381666352) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678058756990325784612) (lf 96767761055776) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162391)) (node (node (lf 8486322021408760414342) (lf 138550947987514) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 6789122472035066576908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 828759094633889840) (lf 909355) (lf 909355)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p28963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fe5b985d10b663ec47db869b0d26230438a8ab316b2052c1a9872b16d620fc5334b6b93f60ebc4f0483f8ad61c74352869b16d620fc51d4b6b8dae19345b584de8e833d143a04b6b87e61d047a28598907f1b5c3268741110e216c41f8f7314392d662f385d10d361a4c38a8ab30e562d641a789fb11de25f453389e107662daa5accfb90aee1cac14e81ed13f61cac1d3893d135a0e440e68b5897831b7425a8f2f0b3123064608ab38e4e29ca460cb730e1e19c42e885e70b663ec42b58fb70c3e2acc284850114762f2c36c871d0e5601244608911178219343a08f9b11e52f2e03c80db08a12ed63fc8b5190f61d9a559c729176a2acc47f8b50976b29545b985d10e561a6c353871d0e1e2ed45a8cfb716e619c42f38f9d17963eb45a84f9d82ae2f8e06f807897831a9c34d83a9075e0cc44f04bb5808e01244608911066a193436b88bb11e60ebc2188741110621f440c8f9d11f12dce7d88fb70d461a6c30a86930cea19cc3898faf0452038c5da80791dda012c2d68b7312212ed601c803b17c62d942bc8bb496e72f8c5b9859717813ec67db86a30d3618543498fb114be176c33a86730b1e1c4c11480e300763ee647780789f6f1a6c30a86930bca19cc7dac4290e213ece07080789f633ebc2ed8a5e9f5f1a6c349871102b21c4a7d6c54f17b13eae29f8bde96d707c4393872b078608045b547618ec2043442887789e2f016c78b88129f53187c2284fa59f4a1d7a7d3c8111f4b21ac3fd4fa384520a7a7d0c7270e560f123cbc86b0f2d3e7e06b80789f3b122429985189f37221c7bf8f729f33056403c4f9786de3e2c2904f959eea14bc3128497092a08ec7c9c23700513e4607081b900ea120a754c39b1d513e3e16282c31e913e3639082b102be3adc28d8f8b8fb21f8c4104f898e4e1bac32e87489f0f1c8c1d7882c9d873b0c40b43118dc20c427b2c0df03713cee7b28748901321cc40448478c0e199479d88468fef20bc3fb4f8582b208a47c1c0e300f13e063f187d89eff216c41f4f298e460ebc7944f7d8e46057c28e4f7b80ee0aa27bccf430c493dde06a80b49eeb186c354852e8623047c1884f7387ea16627b8c22906c53d2e21380789d431cac74f838b1d420b0c1628f4a9d831cac39887330d323b027b7cf1700b53a7e3958623047a08fc74f4f6d8f221f2643587c88f9b20943e64f6b891612da7b4c5a50bdd3d9e31986729ecb1a841c24f638c8e1ce2426c84d0c0d3d8632d87469ebf1cc434b85289ebb1bb43a34f5b8e5614ac356838c9eaf19047ab4f5984720e6c7abc0a504e93d5644088168e7f1c7c39f4f538ca61cfa78cc65b0e9920b636d873c8eab1d54416450f80b63c641a4450b81fa04ba270c50b00ea143a152c22b053d0a86152806f0541136e270869f09b51cee38f86d70c9a1cea2cec56d0b393d46110821b0b213d3e2b8857503f91d663ac88470c0d207e3aa881e9e9b21f440c4f4b887610e40144f49886e10cc01447538ea620627a3c08f07b204140144f459e6222127a1c5730aea00a27a0c6d90e713cfe31e87329e7b21fc4294f3b9102214a79cc6471e6f1c7c39d4f358ade1b1431b85909e6715bc31d8d6a8f5f029413947578eae1eba3d4c59b0f523cc6439883c86bb0d743034f2f907e216c4054f2d81b60a9a790c7411e420a12795c0a504ed3ca6158836a9e4f11a4146860508bd3c9611a82b106e53c8e24384b48e731c7c39c47ab90b61eaa790c7ab10b6221a78fc0b9016e007403681289e3b03d408a4f1b868e016c78cc7cb1e2f21443b04f1585821abc08083329e270f3c1fe45a1809216840fe4f118072086c0e081e886030c641ac42f785ee1a641804f0f809208740fd4f0d891e14aa785c0fb01f21aba784c2b707093c1e09386f502513c1615a83329e071a8435684d89e0312f426286ae9dff041429284989dfb00dc0a8807889a7169421084d29df715c42d386249df307040f34ef7844e17ba779c04b1de53bd66b586250e5205ba6cec21d043609c26ccc6390c6617b26cbcd971b3a101c6cc4d97881a104c6cb4ef387aa0fea778c383038e090274ece9d08023bbe20d841d089535ae39582390c4935a66b48d75040e35aa6b4c20d042635a2269c04909a53bb6024821f00f13bae10a83429dd3149c3124ee7886a1892772c87b0f61134e0ff802707fd133e26984cf0d5d3b8e20e84829dc3012c21080789b6336c43318da09dbf09941544edd8ae21c9c37586ae9db705c40ba82fe9db30ba41ac4ed782fa060417f479590f61e52769c21b1da53b560aa81b89da701240e081fe8fdb21e43f64ed188ea01e23e8c7d110fa1e22767c3b1015e069a766c7250c6e1b143974ecb885601e2764c86510e61f4a763c06d0a193b1624384e709691f3e44087ce9d87220441347538ea6220a755c56b0d7618b47554ec18c220e1275fc56f0b1d3af637a86ae9d771ca421a852e8e6b1c9431e84350e6a1a5c2974eb9884a1c4275bc15f06e53ad61f680289d6710d42294eb191063abe43e87d09d5b0abc1b54eab839a1602754c23907113a9e15e83c89093181c441835d90fa21221adc35d00e60d6a752c3cf08361b041f84ea38e42057c1b7487f910221fa750c52f0d5a0e2a74fc52f092a125c0144e9d87aa100a74dc6ef0e9d17ae0368073055117a62f480770bd5) (ReplayFast.packedGroup 6 0x1bf2756c02d1f593a763948f9497831c8c7cb48bb8e3e3c82059c045016522062b68bc090fb0eb47c6458f8ade163a3d4c56d0f5121ee36e8f7290f31ca47af48738e4e3cea438c04b1d3921ae3918eb690d315b47f348678e4e3ef2430c7231d59216e11488ba8603052c1804859808e3c7a428c6411e55213e1d58f24905b1c7c416484d897a3bfa422c2251db120e606d8ede86df1c8c1b7457b8ad615ea085c02f021516662b6859883a300c40e841d38062074a0e7c031039d0f9601983e487c700cc1f143e780660f9a04bc02d012d024e0168092812b00b404a4099805a0262090c03f024102c601e80b083eb01040fa41f3808207ca087c02f021d0fa601983e8821b00bc08643f780860fda39ec71f0e79166e2b6859a906721f441947b791021eda417c8811071201644088048f8722043e147e990a21fa23ccc8510f311dae428876a8ffb214442247e790a21ff23f1c86b0fcd1e0e43587828eef21ac3bb47c18fc61f023c6c7e30f192036417880c8f1720bc3c5484b90b6213241ac85b10b1209643988708f7b21cc3de480390e6200a411c87310691f863f088228fd71f843f548158fc220523ffc7e10ffd1d8e41287628f6b20943da47a1904a1e823cdc8250f351f9643d87e4856721e4159479f90f21e7a347c8690d1d1ee6433868e8f6f21843474607909e181a3b2c84b0c0d0ace3db82b28ec71ee4159405b8eca016a3aec76300b51d6e3ae805a8ea31d6c02d400f8ea2003a2c0c1cb0b011f663ec87e311163cda7fac3b502be0db4346871f06de181434385ff1e6e2066441887d103214827a9c71f1ea50dae391836a86e71c8c1b9436d8e460db21b8c72306e11476390851c8a431c8429045198e42146228dc7210a35147e390851e8afb15ac2be457f8ad615fa2c0c56b0b010f5602583d49faf15cc7eb491b808e246a7e4c7271f913e963938fa49eef01147bb4f9b8ae23e6a7acc6411eb13f163198fc486a71c941a94ea98e563aa278cc7271e313d863938f609ebb1c9c7ae4f07808e3c1a2d0c21d0b413d462b78f509e3b00dc78e4f1380963c4a285c0470a153cfe3928f3e9e83194c7a04f0d8e523c32784c72b1e113be610d8ef89de3023477844d38442134a0fdc04903f507f602481fc83ff01240ff42038092080a1ffc04b07fd100e025840287fb012c1fe43fb80960fea200c04b08011d2e393874a8e931c9c3a4474d8e4e1d323a3c7270e8d1d3e393874e9d371c9c74d4201809208020f3c03903cd14b6394852c8a571ca4295438d8e560e32298c7290a6114a639485288a5f1ca429747318e4a1cc20e4c57503910f6e2b983da8173011405c45b18ae216c2094c047025104ae023812a825f011c097412d808e04b205bc045016d02d602280b4822b00dc08a4127808e049a2c8c56f0b21164e2b785928b5f15c42d745ad8ae216b22d5c5710b55079601c81e483db00e40f641e9807207a20f5c03903d50fc601d83f0870b1cac1c243878e560e1a1c4c72b07110e2e395838a8b2b15bc2ca47338e4a1cca397c7250e5d1cb6392872c9fc701147f14f758e523dd27a7c0491e9d3a9601d8ea4981709341248c0a816702cc044808b0c493fce5358ff192fa0a4449e4fef87fe15cc1eb86ae9fdb187411f823d0d5e3fae248849300513fa66c78e4f0aa2394a7f3c64d0b353f8e06b8fe287ab0f541fe4fe58d2a1a743884fe3811602d27f0c7210e4628127efc6c10ade164438982251fa13f7636085db0e213f6e31681cd04a52aee390871f15753ae6645827d1be9163e3608eb90b1d1c6e37384dd0d2e1c5238cc7190d221c6a7eccb730acd3f5e20f842507b52dce2838b729fab05340a587149fa71a8434c8fd18e221c4c0ac83589a8f299c1fa8a3a9a171ba42f383510e25318e6a38d0b033a318a7e7c87f10613f362b686510dbe3f326ebc1cd1bad3f360f8859a9f9704f478d4fc38ae23f0a7e4c6e31f491efe3df87a590b61e927e3cdd519be0b4c7154fc5806a00ec23c84549d5b08d47564fc38ba21b947cd425984b21892142c1ef051e0a127e0c5d11f7f196433a4fbd877e3e923fac85b0fe93eee25f86ae9f730b1c3574fb78e4608d41d5836a906f0b5c41b885b0f7d1e8e41a88730f453ec630c86789f5f105438e4ec99d921a3a3d4c6510dbe07c43d4828a8e3b1c7402d4fad80b61c7404c4fab80ca01a414f4fa58cb61d227cdc6590b59205e40b8881104e154a41ec83d10e61fca7a2c2bd06610d4e1a980350076187c2294b6590b620da56acb8516ca092c56a4f2f8e4e1cac1e34ee5877627323afc86b0ebe016a5f1cfa500b52f2e0a580788eff21e43bf4b738a1201e245dc15517c5218e43e88630d1d1d863b0805a907f203c3bac87b0ee91d9e3b38ee50531204620884fc8e83016c049871d96a21d7234dc81110d618563c881b286a72dcc2e885e70b663ec47db87290e4e1c74353869b0c2a1a4c41f867906a61c545e58741117611f403c85051f55246e0a681268f671f243d948bb8a12228e24080788e8315ac02380491236244419a864d0dae228c45d81f10e82166a1a9c35317971c9c39589fb16b329cc1d9897c8f8b21cc3e2435396e6179c7db8b5906a63ee25acc615107e11f433c4ab38d76219643988650d1d0d4e1a987270e560f145d648c190d620423b8c8790ee1)) (q (ReplayFast.packedGroup 6 0x9d40eb823b0051465641a86668f6708e43d94f058dd20d3c782458187ba16028c9c1530a1946460b4918f891e3aea844c63b2111428e39590a29e7b3cf4332494ba3160534094891b09820c948c44949929e2524299894aa31b179c4758078a31703fc08091898e121c1435741f3850207ca8c3c10101fe1aba8c2c6090c2e113a847c5ed211e17ca22ac4550c1e11328c1c2b9057e0d628c0c2c3047a0e2a8bfc10b22fb0d0c3e6877aa2f7101c1e6810d22ba0f8a8bcc59703e945de31d859086bf052c10f831d06bd45d601680c90ea1167e2cf83fc80af1844311845080a7016402b80530d3613da8b9c2ed022945c631785eea2df19743a747eb87c61fac3b7516d8be245ae0398512a2d301b4289516781ba120a4e0c073138145968ae810ca2c70a9c114822b0e3145862108400a2bf182430b8450a2bb1fac3be515b82ae144a8acc6631d31455e03b806f0905455638785f0a2a7038c241915180ee0a9a8a7c2b52235111e31f90bc887f10fc2238624866f0844018803f026e3dba197c3370d420cba2c1c58307e145363c18120a297090c0f3514982061aba8a3c02507f54516073810ca28707140f451418b1207a289fc58b0be544f619083150d5d44ee19386ae8edb1e6c3b65139a1c2043289bc58b07e144d6074810ca26713541fd51318eea0432897c3cf1db2173c1f8512da1c20252058c07d016144ae2c383f0a253020c06880b4a24f1aac34e8334a24b1a0c34591239e6e3ac41b5512184ea09dc88fc22303d1447617d82ff044a079a88dc6e90661446606f8ed49e9700ec7a551178e561c9488ac9ad222724f41c889faa223209437f510f89321aba549c48b090e2a4a886cec910c1442e3db886ca213030405f8d7aa20f03340618c5a997f00bc0198031197d441620a8bc6a207054417f5101894a0432797c0d51e5e02ca87fc319025943f618c814b06c143ee08380289db3106c76c50f9904a221287bc1bb039d43d613081e6a1e70ec411a8ecf0fa20dba75ec72b057a3af2878c149025943be06980b68f03042c3ba8780a1db195479b4c5f833a317a875c2bd066543a61098f6ea1cf121c84650d3857a0efc86990d4a1cb0e1c1c486a10c321d22871c2bd077e0e1a870c76b0ef1270603682a6929b270455f81cd1299437e367873ca16f1ba485b50dd81fa04a286dc6850bfa146286cc231051140461a79010a1af08e41cd8384a1ab1bbc1df8748a1a718641c64ea3846a3a8a868c3b513ed433e15e86aea16f1b0c85b50c19042207c7c08889218122ee32a88baa19b10b42f950cb839a1aec2be50c9877620b2863c60506e543160af90aca1870ef439e50c1876a1cfc39e85ff0d0e0dca85fc3bd0caa1cfa808c2b5202142f6363872ea1770afc0fe50b9876208d443550b7869e1c5285ac8211f0221aa859c2b5069e0be2858c15f06e142be0e682d6a15b122428d50ab83c60bfa854c3c92149429e1cc8f08a14b0e6484350a3856e3fb478450a184460a9a84fc4310cae118a84ec37b0d5d426e7f6838aa1331b2475f50978c02146284ac0af193e404c6b250938dc61d2a848c0830051423e37285b0a11b047c25bc4e9096d422e0a38126a113078c2c846df8ada1b7c4325087856e0e1a76fc6571dbd421611f8388a107057c1b986051ef90a2605786570511420603b80730a2941fe3dc84b6a0fb047c7b5507b8c4609d283cc431015e195c22f5077829a04b23e0c2d70f821a3a83ac21f04013de634886990e9218641c2416d82da05ac1c18f78a0e705a41e2507182ae145403881b8a0df05541b047b383c6214214cc7b30531407e15b82fa9a670e6c80f4c959a66065c64a426d84da1892836c149024d41ae31c83f0a0d305a47505067886a4152832c1691d75418e1d2872ea0c308e41c24be3856e1aba166c803104a219425682cd0e0111c65f18470a0bf022405c505d84723c2282dc15500f1416621a8528a0af1bac32e8746a0ab19040528450a0a71af4432505190fe14642fe8738a09f16cc1f985aaa097207c28d4f518b5616bc3048f51209607ea826c1c503c9412e0e08590a0930f3c1fd47b9901a1ee2823c65d0dd6107c21685aaa08b197437585b10b5608842f95043836e159a820c1911a5940fe3f283e4a07b08840fd503b81fa3c1a81cc3e3206f1fac02d50358c6e1b14396482f905e21b2819c5b30df9163e2f0858ea06318e41f78ebea05f1c7c1da82af1e6e40b64318882a05703f4814c14b024d409e0ac8514a04b1afc7fd5023845a17b2810c6b30b6e1bfa80fc239071540761cc838aa03708a41ac483b8862122c41d88411e9a1fdc406852108c6067425d47b58f6a1d7280cd0031109405e1da87d91fe94056157836ca027021c05c42978eba1ed414b50118d860bea807c1210efe1d42795c6e700e6141438c8f2b0e2940360438f76a017021c05a50098dc61d1a803c2af06e540167618554a0070abc432500181ae02da7ffc7f510393ff627685330aa53fee31e872c9ff3319c0cc8c4c9fef088c0f64fe7845617b27dec4891f5b10c428c4f978956200c40d4f95804a049a7c6c0fd024d3dce35a84ed0df93d7e3ae87b505313cee26d84d90926049a795c6c10bd93c9631f82a09e4313ac37e4f1f846a0dca3f9c7f3101212d277fc0d5016d3b7e118884a9db30f3c1ff4eb789d2) (ReplayFast.packedGroup 6 0x109c89b51fb843647ea3b0c02f0ec149360a690dc8fcb00d406c8078888f1f943f743a18742111a925c0e90edb12a48bd4097812e1db487b524981d20b4c08552218416488289fc427227d491e2c48f10a48b05342638128a4871d743e68342a48301cc03b83f1004a045291fc02700460fc403a8114a47b01c403783f1004e07a291dc0e9027e129441fc10d107e13da91cc4d1020204a291bc0fd123548d6200840300e248ce01080b49d8f01c47635231840e06ec0e9522f890648b63198452a093106c8244ecb81c63b2a915c1fd003e02d2914c03308223dba57fcaff0b2e2c1a909ca4d0b6a293a40bc489102d3b9677289fd075a278a772c3b51dc92e1e9098b55170e0b545814ae7817e2b9a831c63f0d2a418a913c5bb153548960648098a4470b4409e810aa4430c141a1521f8b76296290ec2d521ed486e1048f5ea43300e401a8276a23f15bc2ba911ea42f033c0608ae6a42b0b544db5213a4262c141678afca4270b441698b56a2070d6c881836095a703140668ad296e3484c5c0820916e1484e10b820d16cd422620f9088a4232c1c2598af6a41f212c3ea8370a41b01bc03683629e7b2dc45c0827d15e12a9603a807706c52a7e3148f3c93932a7c2da8aa4938f16d453249c3938e270c2da89c89ed315bc2ba8f68957b483455e85bf158548362db85bb157d1eee3e787ba968315e45a0520b808600fc58d4f5f81963d7a904c69d0d5215c42b983fd09bd481e25489b697232f845e986fb1721481621685ee978b2f142a8854f17992f165e2854d1785480e302851ea40315bc2ba822703d147f6245851aa3ef15bc2b983f0a11315c42b984c307fd3fbe21491690905241e21183f0920720cc2bd49018ade15c403180610bd91ed62b785711202240c2da8906852b1ed414a4fb58d3a1a542158fb49ed308940f44f17967a2cdc1698afa9db308b41ac49198ade15c403a80730bd924364108f8106d923de21586711167038c24148b182ce058c01448ad8c8e1b3c79b45a98d92422217ac03f05ea31322c9cf1709ed134e3ae87cd1dd50d7e31d8ebe85eb01046368043191e164c269831d18fa0d7c36186c90b52325c45684210836328417a8c8c915b1b24361804118da010c647889f191a22cc65082f58df622c447b8c6b094e0bd461c45a9829a132c20f851086bf010463684d3063a31f42c98043191e3c7461c835f192e0534265841f0a223a943608709191a3c442d48ca086bf3c7461c804118da134c18e8c7d0b26010c64788ad094e323420d835e915b010463688ad05a631ac78885890d82328437d88f686bf3c7461c85930086323c75283cf113e161c1af8ca0916708847b448b18df615e4486489f879e0fc2269c043191e227c26945a78fd2204a269c593008231b40218c8f09a632844588c97116601d403b841b0256323401180f503fe30e42d384a711ee1bec1b08c7c916722c464b8043191e010463684d3194222cc0958147029630e463e87190df623dc47ac4a5193522ce2c98043191e009401180f507fe30e42d3835f0d920fc464684a711ee23d437d857918fa0bbc635435f8b260104636835f18fa1bec47b88b3094e0b4c6468c6b0b1a0fc22d3c043191e010463685a70d221b0c75286c123ee323463584a70af223d2458c043191e010463684d31942164c0a6841f0256144407a86c31d4a1c343608c39191a31f478885a998d60b4c2bc88b08b2701046368043191e2bd45798593029a132c20f8511123204ac01291870b520ffa48cc047065a0c9c18e87130b4a3fba2c9c5930086323c44fc4d5193d164e64b804118da010c64785930b4a16a48fe8ca11db20ca418e8c8b1f1231f437d889f077a246276ccaf315ea23ee8c3812e8b27325c0208c6d0086323c57a8af31db2323490092031da6134c6358593194215e447a88fb09d22432901c32d064e1abc1eb8402a403480c269920102961c62901c32d063a1c52900c12b09a6008c38c91ff843e07fa8fec5a50b521c4289dcf072276049a78ec1471e3947ee0e081e4a3f30af43798332a3ef07a478882270b5947d6161823d070940f62d8903d0b5547ce2ca82271d7d47c631c83ed0b2947be3208276a3471acc8d151ed81b6038c22751eb8c6611f406c8450a3d3034c805466f8cde19b431251e7886a14b28f2c3bf1d35478e0e68de0a3c308940f651c1843a47028efc6590ba219ca33ec86d0e0119ee33e86090cf5477631984790ce521ee2b6887aa3b70cf471c51d9829204a28ebc6ad0a4a3a7c1c64817902e3eb2761cec31ff9475629e874ea3a746f433251d1883a10028e7c14b02593a862928ea08c2b1d7c30a51cd8dd2433a8e5c5bf0df9433e39590cea39314dc78651c784460a7a8e2c53720b11ec6063829501262d443d851c3a3421bf28e0c0e3053d46fe79b85ff06d5127e3de882510ca0b6424f8700a37b209442b51bb857a0e128dcc5cd0cb219ca8dbc65b1eb946d629c8746a367089c0f6488187ea22028d8c7270dde46be15a86aea35b08cc1b551ab8de61aba8d4c1c103f53cf632386cf0b7e3cf479b51a787ba114a8cac6a105f121568ca8886906720cc42a5111a22222128d2c5bf0afa468437f51a38b7e15ea8d0c83310dd467e0ab919d81c206e28cdc2bb02220bea8ccc6390896114c75f80dd0bc6178403c519784f2))) (q (q (ReplayFast.packedGroup 6 0x1d964118764a43302949a29218a6130ae4984534d8cba1bac2d6534b81ee04529a4c723103620844328f810c060dca24fc6b5093d20ee1fa883b10f54d1e29c8496a68b0e7c0da811326654866320861922be47bc90c81dd1da14c2611b9308a68744a40c55319a63205ba9a0c039006a09ba99fc16f01ee063a99ec53923cd12de36984b6a67711d41f85339804a05ba99bd14902dd42ae36490aa9dcf18cc77353358de23e6a6c3c07300da0a7a3d3c28926623d343d34d1f81fa4a7263dcd8718f6347a999c0a5031d41761cb905ca66312242188520959301bc03683608b231b242c84449959216dc56544418882112431251a58c524692997c609265b185c225532b84520d82994c42507e13ad632586668b2318e475f8eb50b214c9e1e4838680b7016c3ff846ea64b054c08a532380960fe40145321843e07f21ecc3d909313d6e7ad86230a593c0e781891b09c54c7e8dd86191d354c7622a845100763d2298dd31710dd4c660108498a62f1c8424488629d6b076c75a51f38b2a47cc0f2459d9efe167298ac75910a54c4e3d587c6850b196433b82851f3546563489194a623404c05c8089071505b621a863302d9125e98788b10a5614b424b843b00514c3e24a84390a514c3621a80a50c82114a881d10305f14c2e01383d725d94c260eb81c8a60f0adc699458188f2029402b84550b022142768c47b1da14c1631a823904e14c0e2df911111594c063188fa50d221cba907c723241d21563238629115a16fc42a52ff8dc61d2297ec5b71f994bee0af873f0e7a17fc2fe868517814be635d85bf25d5471624791c4a5ef0af41c551218c82448243cc7330c1e21e2451c47f11454bd62da8fcca35b0abc1c891aca44f16fc91352eb867a1b5437f42c782660b1a8c6c5e5231946663609198a1371cac84d416d8e5605b292cc61f25d5169e20885a689f304fc27c5253880e494a04bc207012d0bc60a882f0a2ff04f48bf508d8dc242327f6c72b1fd91f6636d87d883c70e7c0f151318e5649627a7cf4f226145b6216916ca24b17ec89250e78dc2439a795c0751e554bb632e92eca5e718c497252cb88324b2a964c13d25913ece0238fb2a49304f4924521d840e4872915c0d524554bc609d810ca2f308348bc5155845a45523d9c3990f6544be213912ea0431b44810528d844e4a32967c227259d42f61d190bca283089c8a0525b82ae496a977c14724c5493e2ac924ea27f089c89f528b84424a2a87bc20721ed468e31491a2a2e705448b9459f8842167a8a7c34f229d21ee327887aa37318bc8dc5133883a44ca895c427225502c605e80b0a1eb088c87a510981864422883c0cf220d43fe0a590fe90d31b5c43451a9843a07f2427c723109d21361e9884c907308a441c48678dde219a8b7c21b23510bd601e82f4913f106c44f4f298dd645ba1eac41d07a90d4e30683529e27106c7894ef980723be23ecc3af0fb23ca2976c6eb20794bae8a4808f02dd31ee0cb8c7aa5d30efc8dd52bd85764af2973cf491f1e05841c5483f827e20fa7c9c0a50ade10d474e84530c4a058c0b383ed1f254b961d28732a5c71b8c7b051f18bba40c20f1c6c903c621448f8823b046e00a415d811105fd4b860578657077a3cdc44387ab0fea0a343028462a5bf10b428a4f9984523e6296ec42b0ce208ac2f952db862e3c3a95dc54b25754a5694a83f0a5b310a4288528d884e4a3296bc03f02721d7a84cc1e52132079a96ac07700e20a7a969c6c10b214b4606b900aa59f162c0f4510181d204fc88052cd828a1d7a965c1450df613f2002c0330fc61d7c00283e2a5930b4c08752c782b6062a962d0450bd14b0e00d83f0a583182430c82709d9708ac76552bf811e023431252bd857200a20b5c16b00513ece0a48fb2a577103c25185a78b4e0f8a95cc6ed1f492f8e3958be2a56f34cc6b592b582ca05847a152b38d2e1a7c38a5169883a0ff2340c07122d1181e34186810c0d4ac639886bf0d8e26aa957c88b0e7d4ab6296852f091e1512955c1d903914aa68358450889b11342288639113d4a9e91c90dd0a5d4a96247853d0a514a8e319822b0ce23d2c225514582664512950cf0724721aba94fc4d502514a760a58319024d204e7b7881309f54a6e5a89278951f15e45475149820a452294bc07d252d4a66039806f03714a5e05e8094a52b18e42c852938066103c7b75291883e01e2947c7070e1a3c2a8d5c41f02ae130c2ad850c8e3b01fc064871d24f909e606b80b484df09bc3088278a263008c0fd81fd058246aa27cc4f92262203a946c58b0bdd169e2d384f6a51716940ff5289883a0fea943c15906c149760ac925ca50b109c1f8435f83ca0d7c0f4528382b21c3c2168510a50310841fd527f884a143293ec0c9012949ee064927980fe025293bc22d00f149d60ab80d3037149ce06c81b8a4e3034c05a526f8bb618bc33a526da30e04a2935c32506561aba934c14d0251499e20f83faa4cb1e3c0d9526381ea04a2930c31b06261aba92fc6ef0e9549761168362a4b710a42af8512a4b31b0c15b8f008027004c00b80788023004400a807885df0bbc16f86aea4af01b40388514a4ab461c922525380860f3481c5251845a17ba178c11505c20bc43574783898e4932163c0e70eee1e0c085812105920c0c163524f88520534263850ca26f) (ReplayFast.packedGroup 6 0xebc15886cf0e4646fc892849e974f0ebc158852f02b62e9c39e449d893a22b2405c6911f4916762ce880a9a3344a49688450975318bc9ff4a5782b63aea526d20306e528fe2df91c323451ee63dc8a5510d70e7476047b994aa1cd44ec86d50d6a27c439182b10f72295c1d7886b14a222b424e8ba9110a29344128a3f10c921ae3dc8a572006295431889f10e6a27641d786d50d6a3cdc442882510d60ebc15887230d1e21941c7856b1a512e9e7588372947f18dc435ca550e6a276436a86b50dee42f44d2835b067a1c0424d8e2c8f731ee44f8459b83e2166a3dcc73513b21b5435a83ad0c0228fc3dc8d190a7a284c4b98617015e4f648098c888f731c8c37b84e10f7228ca300c3ad05621c8c244815f27fa148430286011d9221aa3dcc73513b20ac427484870daa1ad41d6908d174e1ee29fec3ad0562057c9a453e78d9e3d8a84bc7210e72221484b8882a74b1ad424393a490c30ec443053d78ae217a45f053d59df20cd2979c6290522432c891c7a31fb51eee1578233039a0dc43dd82daa0330ed48d64ebd8766195411a9122990f123c75e42cb8b7e18a436786b5110e221424e8b65104a15f416586fe8e6b295439a93bf13e12b7e1ce93d68e6b321c56f87350c8e29543679035149a4bcc1d19018a7470ed479b52f3a06a293432386cf0e621b1c80cc9a5055e127439c473594a2295456f86cf0c6242f44d282af0e6a0e3c1d29019046624ca39ac631217a2694157873502b60ed439e88831d5e0dcc11a8972a0330ed41b58f8111161cf228cc8651036146224ec5bf0ad61b3c38f86b5110e22145b28825093a2192643ca3f14aa122456f86cf0d6a321a801c6531425321e38f83b5190e0e3c1d18ff5202e26943e985fb2005321e38f87311d9a1b1c52689a50ad6406439e47cf8f9e20c256fca5714aa1ad456f83a927fa1c8c6438a33090e1b4c9798a5126b2269415786d3090e1ad481a8a4d0ad616fc9d152f38e4618c497990bd206a24cc4d28a4d235a0abc9ea4d9182be1c8c85c93490fa64d442904c8795be25cc9fe8a55190e4a9451f4d59891e4162643d40314252b7e3778a551f4a29444b98c8713e20af486b839d12660a8487193d7052218ac0ad8adf147d34a67668a4c95bf1c844b98a13262202bc218933115be4f9a643c9730dee0ec4a0284e1146613a450980af190e404c42c80b71ab234a406981911b2150165099403278228faa01d36b10423e049ac90b9055e2692a00c8831d5e46b29ffc5cd0ce94ff61df89f0a70710c49c153fb8a821d2a08ec11d22fd4fe630c8274a7ef18bc75f5323a6460f6e1f683daa7eb059c21d8530a7e7194c39c48698b6e21a29f8c63504e94fbe30c8f56a09f1b4c27484871012209425a904f1d6d4fb61d880af190d4fae3e790b0a7d306240c7808502dd48ae10e922aa7cf3b7c40e4ea387623a8a9f2c1691a654d7e15f935e905b221441653e39ca6396c37d8e2aa7c3185c9ec53df8dda14f47b053dd8dda1aba9edc3c127814e3e318872c85c70b8c357435d9d5e4e3c1ae53d78e621a5c34c93d6a7b3123c29e8530a7af05a41c591d58c4614ba6bcc039006e0bfa68cc6ed23a931c66bc8d19032e31c2860c15f2182146a9eac56b1d9139de6768e8f094e39da84bc8651e9a425a347c71f0d1d4ece3918eaf27654f4e2df91a309461bf28dfc7d3237d1a3e892868f10ca3e048dfc885237d44963019124a7a3057c860936aa79f05ec22853cd9ca639242538cdea797108426d53c98d2e138a9e3c4dd09b612441fe53c5843a0a7a9e1c0a308a14a9621a92a4a7831bb429e874aa2a301c48a84d359b4e325c0cb8d348e9f14a434f874ea77f18f49dd53bd88ee0fc29ddc39d0e654ee629e8f5ca76f1bbc3a453b581460a7a9d9d38f10c54ec67c590aca56f0e7c15b8239256e21440eb92e6a00b14cc80293aa92ab14cc80290ac92a325442db89549d8711a476193aaa75f055c0dc53ad84724ba29abd2df085a4d5a9d5c5331f794ea615a8113069a0bea9d3c65d0b554e9636993a3a2163ada9d0c03b00721652813caa5204d4e7e23c9066896f121c25b539d88f24e6e3199399886a11429cbc6fd094615ea9c3d38709554e5637a8feca677114499d8452a7271b9c36182b71fda4072931d2bd0d5d3c1636182b5069e3c1417e811324c54e46243934ea71f180c345836a8e2f1ba4361834f0e2d4e362bc83e482571424280812aa3e71b048f9501d856e40729c5c4170ebd4e2634b852ea70f16cc1ee8ebea70b1b942d553838cae212a24ec6fd093a468a9c0c049009616c29bfc62304e5127e36a82ad093d4df60b49306976b2ed4237537b873641a29bcc1c103f9166e32285bb0da2166a9bbc39920d14dd61df905ca6e705a48e45365855a4d929b8c15b03554dbe1598792a6db03a408544af805e00cc257531f877e4c7a9b5c15f26614da63248666a69f15b49a74fb9804a009c7dc50b38d8642ca8f8c6c923e14d9e316857aa63715ac98d53658d6a1ef4412849f05b21c042528b8aa6c7123c3575361804e0fb48f9535f858200a275bc6b51d6d4d7637985aea34f10bc8d3535b87e211529acc63d21793ade3698eb6a6af01cc2f951a58c5607342df91a50afa1a1c41b53558c5216fc3325353a34620ce41986648a3f1f4c28f93518c0221929a7c6dd10c9)) (q (ReplayFast.packedGroup 6 0x1b243638a5ea007221c4428b65104a400a554c6cf22224f9a551ca470b7e290254eca9d155216dc55149c9a44e2722a10c07500e617b438c458f8d82163aa0fc5db0cf5163e32d86e30b1d0b2e16593e6a0071b3c801541d8336326a937c41f07fd3e1614b8215042e1bfa2c7c62f0bb649bc7ee858f0ce63e143895337a57e4cdaa0dc0df05515066043816ea82f11e422a5277885649daa0acc9f032e34f2a09c63127ad3d8e36c8f62a8231b3c39c540f838e0cd29edc7f508c54f6609681270dce461a9ebc6bf0e594ece38684c10d5d4e9e162838ca743036c154538d891212aa9c3c5431c814d862a18e94a6ab0f2486b534182b64072591c63316454cb607387609e6b3cd48fd85ac9feb0ed47fa531b8ade4f5a97dc41327194bae31c93609dcf1ca477352e58db25022865c62d219545562169154859b1adc16648378c5a432c0e68836a54718cc33a520383760c3451851d39312264c1fa89849a5314e48e9872d1a521a4430b91b4a3a714e4304860f236a472e34f8528a38718247ae51bf8a763d728dec6170a51469631f92e4a3431bac9d3508d88f2114422a915f08664a148ee4b2388f219e2301c81b104221947c0860306e11e6e21285108b5318cc33992a30cf10c3e23c94010ac206d4187430d964616a4846830d0d6a268419e8a3b1e7e40d47fd838f074a28d4348892f234a1e6c51b914587523e92873c5b30b354236186935914762c8e2748487061a1ad436a82b10e460c0c08f90e7100e218c5e8907716453ede29c90589f0f02bc64b44b9808600fc25c46378c6e4e82671c069007200dc033836105ed0c3618685a906ca0c0c9ed4bada6821ca49014bab8946338a5c7d1a11ee51f6631487c38b7e1dec8de859a8f7319142dd8b8e8b5306ec53983ad1e7e0e3c2d4459b8c9211a433243a18fa60dc2186c3a1061a1bb41b2830307823e9228fc65d0b5a4e9c0f783f3051a0eae23087f70f590c361d0851f0dda1ad436a86f70562291452487d90e6a13b49ac89a3067a1c04437886d1d5e1f0c4b883ab0b361ee48d6830d14860e3c49881ef0cba16b42d88ecd014a10842f9889f22ae11522cdc6d50b76166c417c82f1ee5127e31b86c509da1ad44018825093d1f663ec83a08a3f147c29987d90e692e3e8e98f7292a726a44ad82911245213e19e895a8fb314ec376836506061f061e0874a87430e840dd8a728a3f122435a86d5075a147a3dcc2b11f6d127e9c38f7287431ad40dd86d50dee0ac43918303074218c485e90350e660e3c1d28a4b135e24fc1ad8a6109120cf45c781cd0f810e861d686b50daa0ac41d085a9109e12249d9886f093d16a60dd86f70e460c0c1d283a3135e1ee449f449f8d6a06ec36a8ecd0b520cf424f43a1871e0e843ec884f8376292a3ecc38f1d9a1ad40dd86d5056216a419e8391093e4c6c4a945a9a6b226ba24fc6ff14c216fc53643a19d9a1ad40dd86d505621c8c1d08a61149626bc536856b0912423224ec53b236d0dae11a836a83eb1924234935483773e1c24e81f50d8e06ec398449d893e07d44418eaf03760ebc15885a91d9a1f6424e884f174f18c4399484f927246b44d447d9926a46b44d345a9925a46b44cf449f83ea18fc0dd873287873abc7a687d883eb07d436a8a2f0d6a18020fac1f5147620b451741f5949207d41d7836506061cdc52a8537078a39b20fac49f14920ebc39b830306ca0f0c5d68bab11063abc0dd86d5091e16a421a8ebb1cd62e9c0ad884f045e08d40fa89951eae19bc83345a9891e0ebc4418eaf14be16a41218a5703e916a644288250b5228ba24fc5491476127c51750c79c7e38dc2a78d8a8b531b542768f730b661ad436a8701127a0cf42d489ac8cd711a433548ad8c8e1992427c8ad110a209454f854b0ef51f6686385208f8b185c229479b8d660ac419e81cd235a0e448e187d28ef71acc8e5449f8e6a13b435a86d50dee0ac439184b1090e13849ec8f86861f144416cc63308f210b4212932d23b907d61588373109e08cc49041bb83ea1f640dd81d18f3626b20ddc38f075e0ac436a91bf104a1f143de8ebd093e0cf435b92eb05b20b5c187830d041a06ec3bd9144837706ec0e84ff59fea3ac497d47d9871e07d43ec50219f02222c3eb881f09163cdc2fe85208f43502450e479b873e24f20fac3af0e6e1bdc1b28303281e0b2419e835b078a38c20e8c7a10f3607d481081d0a81f0e8c4cf849f871e127c36a82b11d7a25f23ecc233280e1f62a06d1c51475502e81a8a5a893f0e8c1c7849f074a0e3c49182330fb2194c4ce49b38ca626caa04c6531e6d501e32a940684c7158c96c856484af095c1318624a80f194c4c2540581ee4c92a01c4790cf5500623c8564905b0eec41653239fd63d249918028a1b30a4486c53ff813a10dc22853fd8c723d249fe8028991302bc64453fd87da112a9f0c0af213d4f4e1ce8ecc8e6b1cd49df8a54a5f34f849dc510b84720a7a846d10b25f11ee61ad908d23591cd63dc87350781423684687d29a5334a439650038d6a4f4a526c0172005147e158872102be4ff428f8a4ca7df18d433a4ba98cb22ea29ecc88526cb2f44432482da1ce202441653538b7e4d4a901d3ef1f25470e3de82d6a24b1964827508d8daa0cf49b2500380be0452764c0af18fd38b6a0088ac9a531a5c294449f867a) (ReplayFast.packedGroup 6 0x42b40ad815f214a27fa091c3f90a66122428b943909da0c0c07991110d8e0b2435886990d22200c41284ab095e3dcc38083e10b6616dc2e2833b0666048c9d58f55104e152439c91a11e5213542a041238d321a44a1c86b107f213b4412870106760ccc8888f730b6e16cc07986c702450496319844a824729e45458123024a468494f8f288e73243ca1846ff8916057c29046278c821eba2fad057287916be0af843127061f5440e85818b5e42e2233c3b102be10c42d584670faa20742c045af8d1a1482233c1af015e195c21883b1046a1c8c2b587ab0fea4e0c0d48289051a41e4314820908ce3d7a2d5c15f08623b3c3c48f4d1d5e1606290868d1e3d15fe3698f2089df02bc84f8fbc835315ac0d440f381e613ba0d8c6290b3611a442b885d104620943aa857b0afa1c0c2ab83e1042206c229ac435089513c6311844a89df1b1c539449b8d8e28ea230c6c71491094e12a80c704a50ace23c9054850b3d5482841bf89da1cd20d4c62d1dbd03ce07981bf07f206a44418f4d1f7a42fa007c763001d06fe36381bf149106a6a1c86cf035106fe2d5882c8377503452440f3a22250e41fc87a10d8e29aca1c86cf01e606a6277873881e720b434b84f10d8e292435882c9222250e40d483f9037616bc1818885110e2d947bf88831e9a06fc41688250e6a1b3c079862d272e16cc142842f086218cc23c93c308c10a16888862d07f2122438f856b0d8e14840ad901d045e501c42540f387f2122435882c9222250e40d481bb0b5e0c0c442888716ca3dfc4418f4d037e20b41cc87ab0e6a1b3c36386990d2203cc2d982b3093614840ad9307070e40744ab8921075208bc30884790caa0a1224dc39922221b1c35884310b022512230c39916ca4444363846115150ace36386990d2217e431385f50bee14840ad9307070e255c49083a908f20a12079c8830ad64c5c2448f4d110a20944438b650dfa1bfc9cb84a30bee15fc2908211037a073c079936e837f2094367871f0ad616dc43486fd272e126c25185f70c5a21942bf81bf21ee1e4c3ce82b30fc203cc29085348b5f4444a1c83f90f4206ec0d487350e3e15ac36387df109228244ee8915122e43241cc8887110650d47a689590c5a2a343298431266216bc425484987f21f7c24494390d9e1cdc363882d109227949f9843111063d3442a4849a22250e435886c70d9e0fe40d4873508f220b4864888716ca221441288831e9a21242db85b30f560eec3198691114218142fe8431130a0a1454548a187f220b486488831e9a122439b88558a42056c854484989124e5c2fb862d0a42056c983893c905b06ec36389fa8fbf50e41fc81bb03521cd436388a1140a273c8e2882d14011e8680193e68b571a5c27844618d621a4432c85810c6611e47cd93c50ced07be32c93350b5607bc23044f182d2475480e41bb89de1a5c36394390d9e06ec1da8f3711063abc4be9017046a292452b836e89df1b1ca0344d38d8e25f21cac14103663db41a141bb876a1ac416486c7222250e41fc8395037606a439a86cf0e3e15ac348893d0c5a08cc26984ef10624d9c1ee863308f2112c2178a1d0f42194c42444ef90fe1e82269c6cf0b6616dc53386591f3607bc4be88bb051e4a8a1cad43907f2444436382c90d620e540ddc1bb0d9e23a44768a6b076a244c42a9303153e13bc27884d2872b090ca1c81a907f21cd436382c9072a1f743ef876b0fc2259c4b1853492cf0ed412183650e6e11e405283c71cbe48946144963a7a22872269c215019e134a2d7c22f268106a61fc81a928661cdc2a485af26c1244e36793e721f21dea458ce69033632622d7c1a90d8e14cc2d748a18d8e16be34b9065149111861f992e0835350e436381a9037627ea0d4c1a907f31b1c51741a992ce220c7a68885104a50e436791110d8e1a442768f730ef616cc2db8969035211841fc8533218911864c9865913290fe6a1c9111104a1b3c7b985b70b661b1c34b869108c24e0482785ad0b56258c0fc88a1131226341fc88b088c31b1c4c941a98d221b1ca1c8967110a444444186cf104a13b43bd8f730b6616dc4b483b50d621c0419d85c50b8622243c587551e9a221c3fa87ab0a921cdc34c8655046a42fc9d580af051a01040f781a90b5a279c55b8335086a11820d4c33b0a921cdc36386990d22185c0d489e7156e0cd4230c11726e24ab20d4c33b0d8e0b2434c86910cb216bc4ee891307e60cd4a188461022e153c0d450bf8d8e28724b4c6cf13ea282432c85ad0b5607bc1f9896925c227fa4b3d4390d9e1cf485f93f3076a259a458c8b11d75511e1d8836ea88b18641208673004e4a12a21c9f9076625eaa20c233076a0dba9c1c23527054d269a485208dc311e42b346018dc21802a1fc07100ea06e23c0cf81111642fa2cec0e702661e0225dc59d097550f62f48e98a877191c39f507f890e139c83f54398d861b1c537507f8e460ac408f86e120fd20ee36e883aa86f27047b243ab8c9602bc86c8469075550d63209434a85f14f4a17509f903a1fd484f5435a4324adaa19c69720c950c62aa855302820334921542f8d321a5c1cc81690716188c298542d814a1904846542b8cb646d2a14c6970d2214e48de91b4a84f131c27041b182820d0c3e581b11edd509623493ab1ffe41e2a11c4291165489e6c38f64a223)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c568c4c70a811fe6354861b02b614bc204861d0d5606843fc838f071627a40af8a108ff3030c040846f0ff22d4404a819d0ff61ddc0ad84650c3a1aac76f909107162cfc5cd8ad116322e4c5cb83c701b205240dc91010a764bbc58250918c36182c2288181168e44040c18afa97c315c47894b8397c22e0c5e44abd829243723e4c61b0c1605f422947b7808a42423cec1530852144a3cac56f0ae22af21a1c0f51e85074e07a9244839f15c42b9879c81db21bc37e40038f221f243c787950eea04f4017821105a64b2408583490686000c00580ed01d61b5435a875f039e074c3db862d10620a1a1fbc07d012500368bc8597001a0fda882c5590a1943ee2b8857322d143de020820d0eb543260ab8f64a18b094487b50bf817e032c570498984422622854c69d0d2a2a64389508fa11e06440c98ad8a1470e744fe4ab78d3a15bc2b88695156e1c4a84fc5710aea08740ff508f9622067456d436180ea01dc1b04aff95fe2c3272fce5f14d92ce659c8b42a117422c20c84171785422e8828bcea10b108c8fb4b399672165c5a6507d8ae215d48ff4baf975e15e45ad505396822d32580cb0116f93dfe30e86ab1efd1f3e86587cf235941461168988a07b186c3058450a06709f459c5021844207f2802c6a90c3a1aac30585750ae609cc0c1809b02f643ea7fec42d09352f762ae8bdc96a7084410a8b529f3f157c8cf4f7fa56a0e2a7b6c5710aea46a48934b4196822cda2d7c61b0c1616ba7b3c42d211d0e56065839496ef182c34a872c9027050c4094b019602129c5bb4f5f8c161a540c0872e9e53182c34a872d14e53c8630d860b08953c0e2b7857100e201bc2f64edf884a47da72fc97f052224fa5c1c6631705374611181e68f7f4d3c3e942d7855e1aec11981cd1fb61efc16b4bb196c215e45d84d238c36182c21184509853001c9784ab78e2a10b47f34a998d3a15bc2b886950bd2088438a8a05885a17b2223c2d105a637421f2c44707c9280692b89e78852120a4acc95914a5273e11892f2931310ac24d49698c22186433a4967801e35e485149638a761d2a4acc7351531251606f8fa2924310a44518514922f10a47cf49158e6a294a487c971052224c2466cdab1d1e154474348c99c26376c1258c2e91771c3478048a18352207243ac54f10d31534742467d8d9e14cc35a81bf050a19f242ec1bf0e0121562f285e700f121267448e8108ae327a417c653282120b62e893849047011c02584e2900b1a8478147f1876a430c7588f1e8fdf12cc69e47e19192233403c47df81ea422a3ecc04b25211ebe06d80e300ad1e861889313051917fe0a590dc8517230427e4283851617fc1414447888e0fda1e1c0b5201642121b9c48b20420f0c1b988830bfe3cda3cec41d07fd1e4e36c8f368f1b003c394861b0876498a39cc4870db21a3a364c38f07224ac2363c69f0a4a1d1a361d1ad1d624b92303c48920a516be04e84528973181ca0444b5846a511a24dc5710ade17ba1fccf6d03650f7e7c481fc8587089c0f341bd858608f41c6415d98fe36340cb8d228247003c17f82fb044a41ba079cd27032e320a078c72926c5003ea1c91110d8e03cc00785bf14d5003e079849b28720fe409191110d8e1ac4164848709d21b4c37e886d100a12e443a8b6510de3d342b58721274a23a4535907d0c5228fc7b5857d07be03c40de800f26622872007c15d02be003a079c0f30d621b0ca1c812307f2126c32d85af09d2121c36986c91646477423c822b0b661bf44368805096a0fcc39c8433250a11543c4c0db0ec7029414f47398cb64774591822b08f218cc3488fa50d2a1a4c312844b250a109c01080270bde40f484683bf04b651122d7c4e909621cd427084d38a663a3a24dd0bf0d8e126c2698a49024650e41fc86c30962138427486c70d2e18cc21a8ebb1a32325c057897c89a703cc24d86c70d2250ac524449ba8720fe407986c70d2e126c2d7873489374444a1c83f9024613a436986c70fb229aa224c30d13d1048e09184490d8e2782224d11128720fe426984490e6a1ce409186c7093606ea39cc6d50b6e20bc97e449ba17e50e41fc8449037e1cd424d84d301e61b1c3588a67285e1b5452485331f7a13bc40d83f3104a40cc8d047038b7e16dc53145af9f6e2922224c49b01e650e488886c90d861b1c29d849d089216fc2fa4449a0ae11242fa44ab98fa34840cb8d8a87c3277418689f6837727ec18689e0824703cc1f083bf28720fe40918735222215ac36389fb147625f424e8a6b143a18a40dd84618e4616ba1f0c0f328720fe409187350d221d2c29d849a850f0f842e1857a8363196c7b3412382460c0c85f943907f203cc88886c705921ac42308a3b09da4ee432d88ed11d229ac2df81b082470fe407991110d8e1ac409183bf143a14cc24493ab1036200c25788ed12fa119c4fd41238ec60fe4a1c84ed217e40149d58f55104e3ff406688210f1a20743d584890d6214cc39c8803095a04ec88884ab07be0f8409186d1095e209441183030592134c32b84ef015e010c1fb87ef0fe21fb43ba87cd0ea2042c2e280e70e0606ac1088eeb244215f42fc82868ec70fe4a1c84ed217e401424486b10a661ce440184ad0276444425583df07c2048c36882c901d2042c3b987ed07ee13bc269473987f214cc363881b2756) (ReplayFast.packedGroup 6 0x17ce318865b0ce901ae44c863711ae4d6445291a51f5618dc44981cd1f8a238c01c806900d623742f982910b7e36f2580d02511c52bfe35f873095fb00dc01c82cf05a2331257bc0370072372416a8cd495e70abc75e4aef8c622bae35f872e87e70b3c1f9482d8cb220b2573c6470ccd2b9601f8b2695c71b942e88710807718f401a803b1d652b862548e7895bb00fc8074ad98c5e1652559c56b15652b5e0ce8d0c950b2a14671490d9a8a317c680451b921a146a43ec53310f92b4e1fa8f22959b1b442dd8f729587432c1c89122951f1bd400782b501e118de3628636950b003c15a8d7895034a5c22b8bb4936f035c20e923307f922be4bf87b7876a25923b2d05708010e5610a839487e70b4c66e41cf8eca432a028c083014e1aa4355856f0aea1a545698051162205f40b98181163e2bdc0838b1909521edc56c80c1039e2c5c59090f516263b5c2bc9214839f014406180c1163a19c458b405195a60144041817d169d01465698083014e01440b9817b15f62d2425481cf167603048948ada839f020c59f8afb15a6029c1ee86ab0ade15d434a90f5159a2cdc17f89b715b5014656980830d521aac08387b715ca1aa43558107039e2b4c01a8051017615bc2ba869503023d7c1f980c301822a3c2148a8121ea19c45428ed7115e067459848af814e0f742b88a670b5e3d0c0258aff0096029c07384a922f622bc5ca82d516b52a060ce8b2887e7029c3db805115ae2bb407384a922f62a020e7cad3006a029c35486ab0ade15d42b9869507e643d45668ae1020e2b9c0c08ed7039e2bac56b8ae315ba129c16a88af013a00a20e7c6ab15a60fcc5668ae115ce060434a85750ade43d476b80a701862a3c33881cf179e2c245af8b97179a15e416a9206951f067459641cf8aea2b4c2b790f5014e2b0c0e7867115de2c2c57e9211161a128c5474aef814e0f742b784a715de2ef45ca8b5b175e4852577c0e715dd2b9e0418ae5a11e2c92570c5750ade43d405383dd0d2a020c355817302f62d1c57d8b3715b62cfc17f84a7136f0b5406189b7168a19c48294acd95a602ec35486ab0f6e402c08343f381060fcc59d8b4715f6033c0738b4521f62bbc5a143f395a61aa435581731ebe041c3db83f315c22bac2598acc95c312c406180c116f62df40e784b316f10fce1f98acd018603045bd8ac315cd2b365708ae5159a485a1f9c6a90d3a0fcc26f8ae701822b5c0738aef15d51ede01a85750ae61eda577c051014e129c8bd4ae7814e0f745808a9095871a743548ac309bd2b4e05383dd159f186c3058452959b073c561c41d24112afe214850c8107020c06280bf159a40045694083817e020c5794a858092427c7cc8f6c88e31b6c15883728107020c7bb84708ce310ac33843e380120f8a238c471225242fa541cb510eea30a404a4a8195ca422457749b1a1c249e24a6c4091edd24162068f6e9027043c3ba9264814f2ecc76f80a68ff34a6c3ad47b596da1fe4905479588fa3c0a33bc5710aea4c821a1c047068516e620a846f1f4e13da053cbb30ade15cc9428bb3210a029a238c0cb018a2b3a053c0a7035a159c053847115ce2ecc5c48b4b21162f145cd85b915e22f3c5b18b81007a050c018820f0c2916e6309860b173619dc5d98b89169611c44d880a715ce422c5e2856f0ae21e543da91f708362a045418ac3157e24142dc8a8510262d6c4a690bd1725204e22b83f510262baa542cbb717860fd44094a8395ce2a0c5e18b5d028600c458d4a838cc62b8422b8b78950315bc2b88a81150616d45424b9b8c162ecc5c489b10c2647dc038867305512db6021804116d92e4e0538bc515892e4648a8a24971301dc8fb4b4b8c3615bc2ba905503cd2cbe0a08b889637084c30a4ae7819a2b9a238c47117652a5654b85b7152911c623891f6810f020c043818c9363186c82a40a7814e26c2568c22d1df926c64d88bb29387053c0dc49b1a3ee2bcc238d1291a45029e5d986130c361aac2b7860b0ae215d42b98695014e3c4c23891f7250a3b7c03b842313622b4499d91dd1fca2d2c82a818103ce0bfc5528b91170e270a568cbb3287e47da544c62926a526c65e384571779250606c93ae88e315c47898b4308ae26c2053cbb30ae2029c2388f13168511c65d99085176615c47898bb308e2186c2b786ab0aea1a545a59055207a2c1c16181811ebe2d6c76b8941172911c65a58b2f0c361aa42b7857117c22ef4583903d02e63d7c2978a89151600bc20b80c3007a16d42dc8471026604fc58d8bb91776156c5684b2f8ae23c4c5db40a79766029c5974b4b82fa40f2597d08517912c9e099932c95f305240dc4a7f8d3a15bc2b8869508f2157c2f490230e2919c62b785710ce129ee20592cc936342145a246718ce23f9a3fcc31d20f9029e0538b49014e119481e861b0d5615bc2ba86951ebe06040be8b991616415488e856f0aea07ac4a08b60814f186c2328409018600f45d9860b014e2d3c81e817302fa2be49ff90550ff247da4a0c2d513691fe601d856f0aea15cc0318077084e109401481e716662cbc0728b27027e12941098760814f1aa430d815b0a5e11942b7860b0aea1a540538a7b14fe418c9ac872f128226c40f581cd166e060481e40a78ff2152c2a4861b08ca182c299845114ee1aa430d815b0a5e029c7af908f168e)) (q (ReplayFast.packedGroup 6 0x226e12482cf1245225e11b92aa8d670f4c1f845fb84520894137457b8c62196c339446d9fda0be415c81fa852b039c9114245805a031c7b741f58a9a050c2d341cf8b7e18a4359856b1136225c4b58649039e25fc38f86cf03ea25c421893f3110e244c5548b65106a212c0a2857b0afa22b45738411041e0914236829483eb25b40e7897f03ea47144b784e91225073e0fa8d29039e25c20fac97312d607d42fd885312fe17f643f93e68bf725cc3e1896f12da17ec95289708bf717ec4b941cf8b7e18a4390896b086219249ac895b1e7e15ac9df83a512ca247411981ce8bf73b0c4b545198bfa17ec28c47eb8fd649f2802c0490382125a7fcc56f0d821aba39fd04b13051cf64c1873d0e7e207c86d4fed856a0be27f5c15324fd3f9e1d990ec9fb314cc8564fd384460be24c1c88913061cfa7e7c6e50b9e3d4e360871293072224a1d8f530ca619544c14f539ea62224a03873e9ea7222486f94131ea6286a7e2c3a313513f0e3048746821312b4380810906760bea75ac21b26f1168e2d18ed28f470a4475a42558f4609527dfc6e30e293ece11283589f5712048214fa78dc650aa470c8e9204a23827cec64d11013e6678593248603052c1804f93a43a0b543cc87f38ef2001222ec20906120b448bf43438dba0fd4327843109161fcc22e402b80560d0a48bc02b122d3e3e01592b49eff00ac7bf4f8380564012490c02b1241215601588548f1b00ac3c647d980561f622c7c02b0b1d3db601594349ebf00ac9914f4980564ff27a3c02b26bd3d1601593949e8700ac9bd4efd80564e4a776c02b26ed3b8601592b69db700ac9a3459180561642768c02b1da1125e015849682db00ac0b648a38056228a76bc02b1f653b2e01592e683c700ac0f14eb380564af2750c02b1f313a7e0158f929d3b00ac8344e7980563b2a714c02b23ad37ee01591969b7b00ac8cc4d9180563a826bcc02b2135348e0158fea9a1b00ac7f64d0180563d1a67ec02b1fb12dce0158b7290b700ac42d4ce380563e3a66ec02b1d3d33560158e9c99a700ac7a44cc580563d0a644c02b1dd9317e0158ee0805300ac0144079805601e247ec17102ea23f406f80e1202230c4577c6330cf123f6007817511fa2bbc97186e30e261c442ad8ed495df05d480883c891fb00ac00788fd10aa0d5c0ab82fb12231a8438a48fd80be06e48088aef0ba216cc1e083c902d21274479c8ff11fa23cc41d891097cf09341248be69893309c1258dd49863196c1e44c298e4e4f72610c20120ea088438c4bf387320be25f1c6a90d3e1a9434b88fa97c319740fe4bcd805610a47c14bcb9ff2068c0cd8d0e8cfb152433e4bc98dce4eca4a6c0431299181e39086069637055458d4a83818a2a0a53dc04314f5259e15b896686e71b641b948058d5a20122d5c3b10b5505ae046816a8f6f0ef43db4ac384662b0a16bc39105ad29fe2158a7e978f194c9d142878d6a0a1a41dc64f10751eee1c887ba978b003c76d4005826600124b1c6ed12c52f0e00793a89777003c80f4bb9801e2f8a5dac00f24812ece007919a975f003c8d842f9801e0be217fc00f05fd0bee00782fa8d97003c3654bad801e45025cdc6930d2a1a5c34882f08a3f1bac28f4b97876236423dcc6d10f712e5631c8bac972718cc8464b89801e3b5a41bc6bb106d2e061de8c88947f1acc51f47bb8d761eea5bec39f24312dee30d925896f300cc9294277805610b41158f9c800b039c0854001800a1da404a8001001209da5b1d23922752d7e0079246929b03344a64b5d9b5e39b40cd8c9e96b734e464d81971b552d2e69c819d19352d160c98c4896874f9c7e791a291f323fc29988f8966f12a4073813322f52cb6348869709bd2ca621a816925592c9e0bd9398847b017c02e81b882d700ac11e816a964b0c9435742fd801e0bf258ec4c720ed2c6e90681b8962f034c76a4b01829648e489e8127025a135c8c34afd88a6114421180d7090517562ea8fbe95ef00ac93b47f9805a1fe2542cc21186e1bec61843e7879a101c1f34751805a02f43a8490782a604540079173084a14449418707252a0f4c17848eb8ed24a5a41ec351223516662cc883d08b92376015869f0e224acc116905a91af0cbc85d8332812f094404b48d5805e00b45f947c38c521b4c27587c2813f190411d809f04e50c0618c830121fa003c9ec48d1806243a2461c26f04ea070c0f448bd80563b4482a48a5805601e47cc822b0e25226601580e31d963e6438948938c5e176c9694891a3520cd231fc02b008e2f2a31bd0791ffe4cc22e9c021086e4ffc48384528547174c33942778066103c81c40698c12186413b4067994239bc1408dfa80cb36fc66582d51c1100e60cd81a319f900de37783bf1e8900ae01588ea806b3f0c2e886e91f920c5c389402b8056019403480370d7e2bbc397863f0546226444988dd052200d201bc02b150a22940158067007201a41648891006e18dc6ea82d306c638aa31bc8910592019c0348636806f2244164802b00ce00dc0348cdf0c6f0d8c31b48918dee2c0231bcafd15ed00d60158035007200ee7048c1704a236fa015c39d117a00ec015889880d71a640948334805701ac31b88d511ae2344461802b1122119a589c6bb215d2c460e68ddc87e70fcc71482d519a501ae812806a91c7498435782dd1fa5) (ReplayFast.packedGroup 6 0x37f6305861d04e936d6393812920ee1bbc8c34cc98c1e41ea431c60927f103b635b886301d932be8238cc8994b3294657426d883e100212ec25d04d93326393934d23423bcc77d4cc38c821142045c08b0171070e0e181ea839f073c4ba4c45a22224ea008c01300210eb61d68c44996336d46fe82d319910fce1f98cb11985388e1df90ea9b9b183c9bf4dc3933a11a44d24d478c52297a66cc96b14b30a44495434394b228d450a83431481333e6a38a1c998333046678cd905a637326b8c18704ca06226b7c99d015e256a660cccf05a20b3c6604ccf9b86333c16a8e229a27447c111825f209a1aba600c01f1a250d7e1af91431ae12fb65f68c00988f010c6234caf9ade328c09b8cae938f271c90f8a5c9d174e6499b4bed81962fb2600cbed019e031c6004bf5805e00c40168bf49ba7008499c4dc78a9e39a40cc8d369b070e043574c3b81ae279a486cc3b1219344e011816e89e3184427848d78dde235a083c1071989340e2b98fb8938f16fc4e34c3f807e30fa679c0cd082e1852639c033019a344a627c03f1a0530f60658c72921b243461e8c4f034633ca6c0c0611e8d35ce6b98c72994b04ec6524d73819e43ea050c0a100f135c62ba86ae9a27103c30a4d07849224d23b8c165005102c63a887710161340e02180411a2530fe020803d187d0876024821d00f132ce2a789a49963371c1688dd2995b034c57c4c5998f235440ce8d1c97f743746a84bcb9afe31e40cb8d1c8fc735fc0c88d1c8b832f2c6458d95032e34b2000d27d00021da42e087e307d1235606480bd19210f8e5f288d518b20f8c6518cb3195e32c465681370612103c105924287c735bc087877917f60f8c6b98d071b06082c7d04bfb9a0636046b880e70612082c8bf43e38fd21dac207929307c62fea6f6c0cd1bd91fae20787ea9adf04f409d813319fd2ffe6b78bfe87ef30bc1fb8c909897011484643e387c649f261dcc3d1896066c0cc8c3a868b0c241a24d7b9af63a2c2068e7c9af7105c2048e8298c3197c2414c13844608a417b4bfd975e1f025f6cbed018a03346094bed97fa03246bd4be997d2316c05e8bfc97cb2fb463080c901862f92630cc01017a31825f6c0c5019a02fc5f6400d881a0032884cd4b18ce0674687504b8dd2412a63bc19718ed441e64881971a6132960a081351949384670c854f1c2137b605f8c9098e744248838c7290d337b474a88691b412fa606280bf17d1449e0da81b700f1448e1e3914ea23b2874533883b1491446e498892f126e20ec4954fa992e225bc4bb883b12d5214e42986648c1b18347d45111852225ea44ac89d05222252887cd211aa6067463e50fd9aba36840c88d309a1304ec68450fb818231827d0c3091f412996025841b00f1171e2e385bd14c943b61078eaca1d3093404c50bf8852157c2414c2d97f242fc61650e184960262623c03d188d436e06080c717c9436607381209a7734ec65050bf881a2b92008c01102dd42f649a829112e942ee69f8197194134ee0cb8d3a9a1304fc0998d08994f04d40a18ca6a15f15d430586ab21320bf2482c043120924ce499829112e5204e09d8812a13f0384241509b89aa04ba7d0c13d22fa043a75fc6c11d7d3d160ab927e8e3b103c38e4e01881e0f343f54ded9d22152c74a4b259e3a003c5924de7801e0b9c3574c59808200f462c4de59bca37fc1078dc49bcb084410a8dba9b833e841804d899b12370410b82091bd937066c48de5041a38026c4c20b043208546f34d759bde08247014d6f841a08646b74bff9aea082c6c44bfb97f6082c5ff4d4985a20b546e04d458c4a149c99b4cf7a2ba0f9a5f1c4d117c5319610c938a98a70af47a2467d891219f239fc4890e7d312e67b8d45032e314a622c3b712c930f662281a1032a067c61e4c45921a064c0c88c44964b13045924ad798ca2b5c0c88c4a98cb352456b8c64a12f04f43b04e3798f2115c7074ddb97e2115c6164cd3992239840d08d5c9957084410a8dbe9893103c0004c0b98d631f444d8c82807700ec6058c4895ef384c6ed8e371136393a4c0cc391956067465449178a66260228cc519212d0c460f883f50621220642b859a8f8f193c44047a1801e15c437991ae88e3057c238460582aa038457b42e3801e0b8a188c0af0cae0c443d087c70c0a4f6a27dc139096613ea3f6c045122d1686069923307f500363cf87ed0019095e0e085a10092162c77c8cd304ad42468c391d888db055c2864221a2de08842364ad783262b5a2cac56f0b2a47cc01181c5221d3c8e3d590d8900f15b436e84e7090e0fd443188071e45315608b8c630322065c62a508d81aa01e271ccd8b1c72154471b508b8b1646ca4d9c64713651b5e36b9016a10b209c2aa507d9d6250ea4c0c15f276242c2322c049044201e21fcc64b0c9219144c0434987f20d226b3cd511aba198c6b34c258496309283ac6e727961c42834c5b50f9d388603b80730a19335e6e58e2105a6335a831c2b903cd181e303881aa0b702e405b801f00de07ea825c00f069e1c4a821c3bf24bd40f669e90ff1c8140e610a8614a03f08d41d9836e8f1b10e43c6500f877e3f221acc06d06b12b9e15a834f05f9217635a885c92ab06fc4aa4ab3867a1b5438047398d7a0abc39c48ad9df222b47694aa9844e08b417e4913855e2aca456c5cd27ed))) (q (q (ReplayFast.packedGroup 6 0x19140bd9333177640947118ca50a9217043a28383196611042ca91b30bda08145db4c3d8522446a5dbcc3f15ee27846bb8c7307e52ade009832307c605ec5dd87830dc6388c2ad87270e263de43a2838308824ccc19185590cbe0a842ad8db107c644a461e80130f0632942a486f7156e4d34823916f040a32fc32f82a105ea2bdc67990ba956f1524470826d188e2adc10082051af6185255bc1b30f2235ec62743e38646141c2ac85390dc6004c39383e30e1a2adc8be8d98956f0c8c2ad818f0ab6004c80987830b0b0de42e043e380261e0c191855b07c6404c3a285c087c70c8c2ad818f00260c8c29c92ff06f2374c2ac83e30d824ca422a43e38646156c0c786e30e260c8c97f855b00261e0c65285090a0e156429c85490e4e197c1bc8dd324ce16145fa8fd70ade1aac0538edf241601447818ab7215224047c18f6705fa402c1028bb71b562bec6b684a907c52ede053861518e6101c5db4fd78646004c29c92ff06f2141c2ac86e30e4e36668a48d39886e05ba2c2cb7b044e0044781933704ba161477c8f669a5f02fc0628bf08647197c1918cc19d8e279a48cc37b220d0fce64681971a5d0c8e19180131a7240940bd83f30e4e197c216850d123211b4710870f0f0617ac6cc85410a4a05a48c4865f07820ad48268cc11b863fcc8894d99a252170269cc0a506451136292931886470fcc00987270cbe10b428689190f0611b47638e210a82149429391891a721d149cc8455089a18e46cc93291ece009c19192ec9a73402c2e04cb38dc61c24393914907020efc8c4930b0931281664d81971a710c461db831087e7388486d8013230602147dc86e30e4e197c8be8541204a1494502800f0d821c348bd9067274207b46d88e8707e63302502ce2122ba1c4c8a48a0502b200a47eb850c87e70fcc6595215a29248245c151839f721b8c009872721b64854710818f06f2114422a8cc322fa18f442683a7001e238a883c2dd074d238e471871299f3441c6d04a058e261abc0ac9182802733e429c855b0ab2004c502874324664bbc0a98511084a423c22a52338e4e141c8be92472252490438492331f3149068be8db32481491e9778c629aef362c68783091aed490622a818b07e246c40129324a4673c2c22a818b05ca1abc90fc3d309314866386928f05e23e6424c8355211b006c5b94db38d8218e49698f0b22e61c4a502ccf900264bbc0a985590ab6281448691291b131e6c22a490da5de2432502c5590ab64bfc846915e802736cc67c85490ab6156490c9129223e197c05293a1140a30f405182f5243e423c922814d20ee48e487f83290046004c5d781e5080a10b42128db119ca362465f92218276185290fcdb319f2156c2ac92192252447c32f80a5274228140518c63248a053483b9239004603fc00986ef175e0f7c55283308b2b18e497585949b6733e42848507204a1b8c2ac855b0e4e487c92290772472009407f8ff907e23c845d78db2a43f33e42ad908f2431110676f8440a43b115431e903508a210cc1f8521999f2156c0c34cf98cbe3b1c4f38cf8a1b710d42a04f47826604f46904cf98cbe3b1c71082a7275e3d1c89485411d761a5c67c4f479d8e4ebc7a3506b9d7611549cc8495084a41aa869ca671fe241a690c8e1e9e8f3d1c22a4db3a5de41dc8698d3e997736cc66382cf197540ce5338a5f13f626b4834893c95b740cc56d4d738196436a69fcd73031134c669f8d1d0cc634c290ccde90b2e383a90bc6631cdd35ce0c380a5074d1f1630487c4987b30f46b95215a2be1d2268ac30b061238c2182cd2d1a2a0c1469052118e263c2c1784cf999f2318a796c0db1e5a01844524d63914a01841534d5d992235740ce8d30972f122c5cb4b4b9696358a904c0db114947fe6d88d67032243f43f186631a7d30de8208d4b1a1e067c6ca4c2f982e30dc3318c2ea08341046ad819919f541060ca904099cb3394665515b8ab6456a672ccf10cc633928ebc193191547565bb91d4a363003c17587129d0f46c474351d58d7e0e8c7cc51b19c36198c74b51a99c36332c2548e0c9adb36c438791b31b1632e41698d6ca34736c46b38193192144266b3819318f1423e8948c63a212318c62b819719f536d68468186940b197c2b8856f140a2e0a67cd245029a36d4009842d1705318e0c981911899315632f839d1fe5035606a88a48fc71f8c6a84b4599f231545a28c62966b423c59a45d98bb201e26d8cdb11afd1176073845ca3371ab419a51998a6629224ccc99b133e266418689aaa32f00bc30a517f8782090415f940ea2fb3b7c790443788aa008421b92a899830e9c66089ac87e70e9c889866307e545ee0b48540a2f3060c22a5113a22632c2831c2fb20c60bda0ddc1bb145d32be8d08caf209213c2083c6ab0d52041a8b5ceb305f536ce65882d505a236ca8aec06300be1432623c03f188d447e03b911ea29f018c02f85109a0b010c01f8d04a28301c40368510989f3624627875ea27710b42f8911f80e6144267ccc5519f144468a889c10a2143ee21283d3252943ae9878dd2a08f411c8d0934d07f6009c0fd508da252243283dc1c117c13ee676393ae889f279c2274fa193ce115212cc26704b13d1e7f581869b6b05346da4f1180ee45aa625c22b1895143e0a0850e9df740448a18f11066909a612d82690c49) (ReplayFast.packedGroup 6 0x54c131806502fa021465443f38e621ccc3488fc2810b004c32f806502a64bbc227808502ee0fcc8a8850c810b197c0098065089e402430b86090dc6054c8a8850d08a21f1423d82a7010a1b045da444f80ca004c227817d22524bbc0bb8594889f019497780132012184c30b86190c121b8c82b81530e4e197c227858d202603dc0bc8275022a003c334842919821f1423d89070e2616cc322876502d211bc29447659f5230f4627466980ca4bbc0a980130aca143421685ec8b1b113c03292ef0026402430986170c121b8c0a987270cbe14b40c584510f8a1634214847b2432171c38486451f320b941cc83350f81171e8d88db3264a00941f8444f8026402432f844e88df466c3e041df81c242fa080cdb11ace468c884866315ad0196032814d02024b64009810100ca053483b86ef0e8e1e6c997410180ca05340ef80130e4e197c3719009025249343048613004a040407f918727ae3fe40079329265e260483b90431a7d01960ef80650cbe029415043f38a12036c15082a704ca08a465840658cd2004c0ef846f00ca171c82b865f04da44a44f38c47189e44ec222854907f236bc1f98bb7042e00cc6d780cb17e919a600981df08de019482b865f0aca45b489485ec88df01940ef801320ae09b42378445225236bc1f98e951d0234f459b8cee88df004c0ef912900ca318c2f6817b0e1e159463d866919f239646e182d119dd01960ef865f014a0a840ef80d902ae02949d7855f0026415c32f806522aa3394894846f223e144494384250dde4cbc3a3446f8026415c32f91550676141c64480132126415c1368c47005e15246bd8e89109240f40998903040a2dcc44a906911e101960ef80d9275e157c2a4801320ae197c65781df01b206040b98013014a4ebc2af86f70dc6402428388e10eca44a49978669196635744248549211601945b98205115610242378c0b18f122ae71a8e4d1c1e226c6ec4065912a01944554cb3988e141c2a48ce50e2635ec7a38e890d82240c1f88205211932c637190090a0e021430c821d0d320cd41c587c0995f44ec0ef91290026415c1368ce51d1238746578663042a390a657c02f188e35ec7a389031d112606214855f22cd240e424805b0d03030c0678c7888df21240618981005e311c4c0846f0ff63d1c3af45c78d0203742b241df8026077c2e3814d20ee1bbc3a38511084a1f122e3c5c70cbe077c88845c7995e197c0ef801320ae44ec658826d04c604c42b2847b030e402c6238be90a92415c4818c4f07f236bc10b85c70c2932c60ef84e0995f077c654c15724b63622481c02f005a2fda1fccd3b1b590f4e06380c91c25077e00987270dc6402430c861303be003c1fc90110f822ee415b838b22921f141e98169093119a68088bbb0a370f0484943f98dc6004c804861303be1c9c3e283f905c70d3c1718ae687f3004c84981df07320f02171c2e307a632721a1c4890a35077e32f801320121f1421281df1382143481282a1051e0f7430b905707f21b8c272905508ca038c04286b10d8250a46a383431952240c3344ca98b6a299a64ed329226e3d4a0efc0132012077c32f844f031d077e32f80132012113c30b86190c12424c64e8cc127ae14240c38379074e09cc875933b03be23bc45e4c4f989e35f264ec01318ef457c8044be99ae62fa2227c6170c1231cc7638f45089d31ce2af915e989f31dc68d4bf58c2a2f9609d813519512ede209840d1ce52b5e0c98c9c8b2b2b5c6b240858a12141c6b14013802602140bb808502a6165428892d917c91656009808501ee054c08a85951fd6143455bc42908a9165637185390ab2141c22a843722fa21345dc816e8b1b3fac7638fa089e31c9c3a2844081e703cc6c744418d5e0e0499b42e785ce089c8a140858b1a44a432f8013010a1654216915b0b1a1e0c39384e1229e447c8a092832276152429c8559093643347c4865d0dd605ec31c80a5055213c4220844b1de62ada57bccbb19612ade17b8ca515ee162417a84ab07e632ac63945899b5632e46878d9f166e366a220c44120923bc42d844f18c7244fc2c484f1089645246a283d919c61aba2cac58d010a197c2ca911f2742004c55b85590ab61e0c2f64595814a1636009858d010a16522c6c0850026197c2c6842d2276456c7c4818f06f22edc2ac84e0976f44ec375865d0ae21c9c22a858720922eda2c3c4550c72161c745458d810a197c2c685591fdd1636009808517ea16340c78455156e14e462783791ba64ca2627c0130f0602142e08bf5a2b62f9621284548b1b021400987830c72138488f91410a9214e42ad8559195e063c22a845110e2109428881590b821d0c1bc8b7b180216340fe8bf50262311c5f2865f1af617b42558cf90552090c65990bb0432319475687fb189d32ce6018d691d59313e6ed846e976f10b49624ab7810a13822cad14120150f8e68e81991c150c8e3a18d82810b004c39386e3064614e42ad85590a0e14241f180850b2a374c0b7817b24ce04140818aff1ff24ca455b917d26664cbc8c492ff075202140b7817b176646848194ab7802e1c3c38692148b2b1654386870f06460f8c89480130a12141c2ac855b0dc61e0c32f8f2d0bdb36c485d8bcb0cc633e22cac3230ab20f8c894855b0cbe1b8c2848ab70e12141c79680130f0614e48be87270146)) (q (ReplayFast.packedGroup 6 0x419c29784c7074e403454783c50b810996455809f0cbe27048a882a11eca1454133905504ca0e7c1cd86e70c3e185c219845526521b0499b8f991ae117ae2f592571ef61452470c43326b5232674a8e890a9e36ba458c6170c124f3a455c65f2846027a3fcc3a51ff617ac3fc48998dce14141f148059b5234dc0cb8c988ff31afc28a45f19d7209ec13f8c6c8bdb17b42f8819f034231322f8cc57034633ea2f6cc8b1a5a06746ad434382be0d0a04fc09f0ff2161e05383dd1e4110dea0a8dae813f027c21b814d0b0e41c496f8515084a20140bd84548b0f027c21b814d0b0b10a428a4437813e41c404f865f0bda10b43fc925725be4d5c03981530be21bc421b915f0c1a061c2c3900b0b0917b63fc809f1132495c22a84250a2a054c0c3900b0bd922660bd91fe908b240c22a482382a61452402d1ff098e26023fcc09f0cbe28022e9c0c91891027604e85d28f473b7c48342f388120bca3a8c39f1ed91cfe15a88aa8d27031c87044718a661cfa1d7c3af08e119a618c8dc089f7102c27d464f8c561e8a31dc03d0ea1171e09990d88b7b1bbc71145998e1e49722c4c13b194d0f6e21983da8a3f05247b244bf843641ea1fcc6570a3d0f8e214889883df1bc40f743d18c763a7a1bec64f0b310dee06287f885e7032454042eb8c823b8215dc6231d9500e663880391882066462d4293876a2f62080c8b11b51027e04f870f05262e0c812870d0dce040424780f1057605ec75d42e3a42e398215dc43520d6330c48c4101813e1c3c1498b83204a141428182bb030244a4052817b01460df40808c890e4e130c45d934d220e299c62a906885770a4c04f870f17061c3437385050a06457c22a860d05761d1c3a484bd1176498442282dd06ea340c94a42bb813e1c3c1be82938a06197c8b38505233a027c386870f0dce197c1498729091e356461d9157098e311c1bd4293988e14148ce809f0e1a1b9c32f82e30e4e30ec8ab82eb013e1c9c1798b5b013e1c9c17990250e1a1c3c37385030dee061c15d8c011ba60f447ae90570f822f845db83fd20960e9c1218c3f14ce2fa4834829311c236bc1fc8be50b7a3ab430a8bf7233230b21e8c72705e61c3438786e7097a0dee47185c085e71c342828bc9062a4f62171c505233a027c38686e70cbe30ec17982e305d70bac7cc42e3813e1c3415d82e285e7150c5ef42e38a860f1c5ae409f813e05e48c7809f03060b8c8be809f05c605fc0bc82f300ca1b9c28184bd22f2183456a85c685c71b9c04f865f05c61a5476f87131e06060c7d042e3813e060c04f817f02f2197c179837b22ae0194373809f0e4e0b8c28184bd09862b548d091b10b8e36cc992802303fa07a45fa90d286f70bcc04f817f02f2150c03242f38dce027c17982e38e4a475204fc2e302f60b8c0c0809f0982423a04fc3d105c6060404f86e70a0a140c411902522fa44a4080870918c6028c03c837b0d5e4f641f182b51a7d10de894817b18c50f46171817b05c6131c0c0908e86f71cac3538aa91a7d0b8e04f850322fa10dc171906b27323564952863d0c82131c8c88175074e2a3c1e280b90b810b8e04f84550c1a45f43738505204a0dec26384c107a20b8c1d383e30e1226021f1d1cd27b10b8e00782e327b10f4622a805707a10dee04f837b02ea409493a8b4b1aba12fc1f18a54897f466452a43e388d228321bdc09f08aa457c373818706f61b0438493291ba60de43a4837d8a8626021bdc09f22fa140c21b860d06fa061c22a86e70dee1c4c8a4816f07320e6c1bc837b1816422c78084c1097e16241f18d7e8b132ed42c489491d2916264648dc714a90df604f86e70d7e18f4228839d16f6061a04fc5030cbe459c282919d0cbe30ec04f8d59098e4a948c883c70b81027e32f9157187614148ce8187204a1b9c04f800f0d8216241cd837d06f21a4c30b86688d27197c61d8505233a1b9c34987c50cd31d2433446938d82197c8ab87090d2630ec6238505233a3a9422193290c4a009c3348f8917c2434a334c54316b916266008dd3074e07a49948bf4813f197c61d8505233a061c37382bb16f6027a15dcc47030e1b9c60583790982170204fc6e70e26197c61d8c470a0a467481282bb0e4e027c3e287490e8e252c2618589145e29548cc8a04813f14148ce81870a06197c62386e718764094221809f097a131c27885c0857714148ce818718021b9c38985030cbe120c02e8c3b188e40942a1809f08a636f432082c3074e0bf457392370cd2170204fcdd30dce1c4c942913708863f3c1fe809f074e0bf457382bb1009027e04f827302de18848a448af915e1edc1d889fc97b341f41b64bb7976e261a56ac709189d0bce78e84c1001e0bcc1cf82e50d5e2f6456a8948989f46241728f98988f3b7c56748f991f2242261ec69127910f4682a864104e60f4464e49e799de279c7204c0b8e5642725fac6411b9a114a5dbc98f0a6626325dacca51972362c6d08d0f1b2a34146cf802f042a033c18384091e352b5e21687050a21279e1698de0936303244d849819d12456470e4903884a4872478cd3d1aca067464f4833906615f2455cd81209922568fd904d06611d9697b83c88cd30e041e24595844602122c6c13b19a111be0178fca889f18a43158934810b418c0f640659b5e35940c88d3c8027004c032808509c2) (q (ReplayFast.packedGroup 6 0xd660378358918719044614d4382b21432679ccf31f792b4e36e8ad291033cc42fb88808c0f0a1484243b38c0e3ef21b5c3b306ea0daa559c6b7156534ee4878a44893f127c4e24d378d82178481848338c5220ca4e9c99f145a0cf44e943b9924a0ee448e4d2b852225b268dc7ff08e52a7e5228a41153e291a1ffc02707fd343e2838ea093af268c4eb833d148d34164be83b913c133ee23c863308a133e60e7897899eb0a444b741cf839e25ea679c81f111220ba570ce9515c233ba668c00f19a1338e3698a3e99a3246438a41bb837629ba660c723055e1af488646038d821c42076c2af01d91486301852086734c8419c4cbf8b7e432a1bec3f506f90dce15783728c071c8c3014a518c1e112a499c93314a132ee21a922c997338bc65c8d2a816300f40584cb9861237ca307c60f0c2e19ca65ac6970d3e1c4a171c2e31c1531c603e827d18e132ce79786311e4932c62c48d09196932be10582151bd132a669780bd18cd030610a80c1212d23ee12c829e8a5f003c60488fa889b38a42974105820a1132042c08505de07b2381c9c714b61c0c5344ca79bfa379c1374c9d844a079262ac46918a9120e03a806d0905324e5dd8dd322d532262fd826f18f70bb41b14c71842a1ec262dc5df0bba01e262aca0d09ce283a040c07f01022fc2628c0e11da9305660a8e18989f1ba46044c49856a0bea5f2cbe51cc5311e13c80212511310609f810a9877352c63381a11b2930b607b8028984b12a4674459584c216525facbf51b9e30947034c159c2a15346be4c0b87663c7a2f5d0d10bd5302600791ae97eb2fd460a82511b712fd6126824918112f96649819b1b452f860ea82f897b32f5c5e9854d169d244e391891289db233451084ed14712f266c98e650a9a39a2149c2af05252ed615a834f21661ba49ea4ad59e7e2b52466c4eb09ce28b243ac8751199282e5058e9495ab2b5452a4b83a16e269248cc35712312dee34b869f0e212dae42a8710966b11f423b807895ab2b5459a4b4b846e00a259ac5451d2914ae2a2852a964f085c7b74ad58a8a282a55bce670a9a365243ac8751b4e152c6d04a819382406a514c79514a9206621888192811282e6d7854d1d2128163748fdc932f1ae449a461f8bca187a12ac62d0466073412a8eaa8a7f14fc74a49498bca2522484c3e114d1240e53489dd067a26a247fc43f0cf1238e05383dd014a2b3a470c3b511c10f861f08a2a8a3314cc28c48e1a35a3ac486f451989121462455c1591ee122667408e990b2e37e23fcc40d082639c23cad199145d1cee67a8c51032e350a326c42d085219ea1d2c425156d0d0e0538413080e2ef214ec9d1067a267206ac0d516ee0a7206ac0d512120a74471850323ee1414373861b0c161a541a191ed11490d0e309860b0cea19e43ca918c81ab140c14e80d523ee3dd40bd8ace81ab0a7406a8047008a017447c93af0c9903561a1829d0dce1a5447185030a0a3e3c1d292e3098e1cec06a90c916690e9614e8f29145e28145244343853a0e94471829d0a0a140c1a1873b8c26182c4a486748c9b2bb458f819716910d0e1a18bd6874b23e45eb43759f024aba14ec3a528260a7452a43438a0a1b9c28188f908820e9c0078899241218cc8af89490ce50a761a1839d05390d0e14e919106ea0a741a186e7219219347d292e306f23bfc35fc4c718c519362a18a2f23323a52278cc99032635821bac29d07360a841a1429d874a504c1ba83a5068614149718f65098e196c77f93b90a06193414d829d09e119361ba86e7074a3e9497184bd074e2ebc1e044f18022318a1d2c8e106860e94150437586ea504c1ba83430a0a140c278837514e60e9c3268a8f16d61cec4fd464d950228ba278c8ef08830a6c14e807886eb0d0c4708503120622cc31e8b27231d0d0e326834325c6131c25e86e71f4a196c9dc85050c6619d433c87090bce467c27887ed18c50d0e1a1809f14a10d0e1a1839d0686193439386e711c2196c7d292e306ea12f48c492a286871104a098343013e28aa1a1c64d254a1104a09864d08821c9c35f809f0ff23c0415589f7148a0e3c2998343076225e23fcc6bf04cd110632687270a0a1b9c04f88ab0ff228ac32d8fa525c618cc25e84c70cea19e438485e7233e1fb42208c6291574a9432647f98c9a1c9c28286e7071e238432d8fa525c60ea425e8633115619d433c91890556265c47f87f8932f14cc1a148ab917e22aa326c8e3282629cc471864d232227ec505873b871e35648c784c302b620b4533873b11063abc80f897c8daf183c30b86788c9b19344cb864d073a292432686d714aa281650e93ab103e260c1de897c8daf0e74539464d91c6281456a8a2f169618c47e0838f13d628a432686d6969718c47e089ef14860ed439d88831d5e0e8c1d289a3235a24c256ac8e3140a504c52a8a81949228749d5881f1306282e1da89fa940b238ca098a72932f0e7451749498c66176c42a847d0146099240bc533102d24661aa8078920f12247cb93aa904f0a144134903813e0e3c5228a6d1fea27da471d02511c3027c53548ab8c664a8c33c87f988fa215230fc5db258621522f5ca0b0762265a04fc09f1156161a133d1c30e590996470845081ab011406a409f8cbe027c13283a50bd6140c3fc4265813e43244558265091e4a9421a91911ab2) (ReplayFast.packedGroup 6 0x4672041c02b014e0f745ee8f208057000c05383dd0ade15c42ba802b00c20124025849b01062ce45a6890b1682238c0f340838056000c2b7857111ce000c015849b008e0114590819715e100ae0158003014e0f7417e8f210852208c05383dd0b5e238c17e8f2108522b3c041802b0006182c2ba869503fe420428a85b3213205640a690af020e3e3c0bd872f170e445406e41ff8006029c840851507fa05345868b21166e2f6c8448bbc81072d2404182fd0056000c05383dd09c2495c84084b103fe01e42148f2083ff029c1fe8bd5082600cc2b885750262054c0ac814d16162e3458f80e704322b74181830903fe2dba1fec0031ff90d7e2db8aa08687000c55542fd8056000c2b8856f05fa2f6454a42fd85fa00ac5a68b5506850bf60158003014e0f742b785710ae617a479084770ce241444c483fd17b22cbc1af8a530e6a2a5c53a8bbf079a2de41fa80830b4e2d1a015c5870ad22f5c23c861b0c1615c42b984dd0ab21a7400180a707ba1aa417e84a9161e054c96c84e30b5e00aa2b4c56708f2029c5eb856905fb000c17e452981c610a4750435f86be2d9c10a8b688687000c5c842fda636000c2b785711392000c2b785711539000e30d82fd014e0f742c3805d00c60d0c001855f245e0d0c00185870abe182c9eb82fd008a011c0b98f7511f22cc458f819d15d90d0e1a180030d2a1a743888a7f0b0d0d0e17e823d00050376053856f01ba481c58242fd86863dfc294800305fa055c2c380e1085201e43058aeb0d3a1874355869507c61c4c11385788a53000c17e81570b0e038421480790686182c575861d1232216c1128f7f0a5115e617c852984e214a22b4c4a317a50d0e00182fd02ae03542c3855f157d0bf67f280030b0e1a7434a86050e290ba658480a681bb029c5ab85791739000e001869d0d2a037438986710b0d044687a818e81bb182c00180a707ba186c8f688e31f4501462ac84368007000c355805101ba0bec17c80a707ba15bc2ba88e30b5e04440f38061198903760018051014e0f74567860b15d61a7430e86ab0d2a1c4c900827101ba05dc1c585af222a00ac59f8b2b03222c6206ecb871359014605383dd1e422b3c06e8b530852184c2b7860b0ae2056438786770cea01441aa891911be236446d87ed0b6a3cf444e405196a61c3c05383dd159e000c3058aeb1ed20ba417e81771eea28a45a980a707ba19dc17e8acf0c3a182c0018f6904e216bc0158b1500a21aac0bb838b0e1e2dc457580330ae215cc2a4850124de0d0c5a78615222a04d458c42fd96a61c3c30586130cea029c1ee8f21159e10a48b38b530e1e19dc5b885710ae61524280926f0f6a0d0c5a782fd161d14a688a8ba085d318743058271014e0f742b78b9916fe2f545b08bb11a0d000e0018b5301aa029c1ee869d0d2a45f456786710e2610a46a184791071000e1748b5301aa000c2c3842923250ba65a985870852000c06a915d0a1a053405383dd159e05ec2d781068007182c00180a707ba186c0c1845280072d4c2a485710ae6035493780a707ba1a742b7869500061c4c17483430f6a19dc5b88bd7161e12a454d82fd814e00cc04192208007184c5a985870ab2402430593d70c361aa42948abb0a9203543878da300062c8c6d18b3d0d560bf42a485710ae649bc05383dd0c3615bc305857512022a645b6933b0b5e00a489480e50ad22bec78b8adb095225722b4c0830d46029c01986150366101c3c78b070eea12a497840038ad22d245c68b0b16c2163404180030365035628080d48d4704ec0a08b0286bf082c1048b7485d3029c1ee869d0d521a8c2b78695044a0ba41af4b5597aa15345e74b5397b22d4c30593d714a92a6e8298b3915352c2625184a916112d4e34e86950e2a159c34e856f0ae21a543888fb508f2408a59ecd9b16a6083c5aa4b2f967a2cbc5a34da38ade15d4900839f0585368611382f8967b05140a18b3c9b372d4c5ba4d7585d209ca58ac041007e2c5267fc261238d2a565298735152932be2708ad4915b003c02488ad1d660be2473c8d911ce16dc46d449b80c6018424d44498cb63612185c44914350c1e4e8846913b90c161828307061531763948ee8988732bc6ba4c3b9876066c0ca8c568e77150c8c785448117022c31243398e760ce462e819d19fd0ce60c9819118850cce19c83329017202c9c74d9981c23b8a6c9c32f23f207f268acdf51a2a34b26c4ce571ca6152c727472da7121cb26c2c67b22e219e265dd3bd1975360e04f80129b03150495c85429afb1bd419a44dd9dde0ff226dc6e709b632c426e804b20ea237259dcb3b1d0935de10689049ae7390c67882d31bc50c2e1858dee9adb29bc4d6833d13c135a66978ca918052cee3318e9295b72b6c59d45f18be2382c6f4828118f1357637392b309bd342692b88688407080c0fd45d58c223ec2101c5d5040532de2d290208b1b32dc0a0858c996f361409e8cb699b7294c6ae89a49947051409e8cda8b1316246514c45988a29a2658c6910d2e1372427c961109e25ea264c4c91f75328e6848cb10272328a6a4c66308e51416282850300f133362e78ebe8bb30fb48c245d78bae176265ecd49197a0b3c66643b9877224fa6a5cd4b1c49358e11381e49abb0cf44ec429d853a286a6a5ccdb05a6373a692ce51096634926a2c423213d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c11c885121423d621c4c61720aa3d641cd823910a2088c071866d054d06160c282c3858a05846994185814a0e6c11c912105763ccc4288f59044619041c48d33057a061432d82c2871302941cd823922420aec79988511eb2088c320816102ca0614014866d0bb10b0e1cd82bb014a08e48908f3310a23d64111864126aa0b140c2866d20a9061615d89c1054e045406f91ed030a0fb43b8429b875211c2095d12925a2061a035c38d02ea46ea00bc29b025601ac00b869f0dce1c1423c86e102e6158475d8546802f04ac00b806b0bca179c2ed8389088202943709127036a011c00c804b1aba137c1618ed90d5a2e22220c389053604ac03584790c66159c2b080d9036a151c30f8534871304ac03584790c6614241c485350146187a1c4c12b00d6179c1c480a316e50e26812806b0a0216cc23c858d11e50ace0238c628537196c591812b00d6179c3c44017802e04ae03585db1725005e374806b0bb611e4319902506a604ac14d80470036005c02480a50dc2500428092830e124ca419a844b057a0ad448583a716110a6e095806b0bce11e40518cfc825701ac2f285e7224e01ac02f812b1646036423c861f265d04ae06c806b0bce1d8a035c4790c66500c3078cfb089601ac031801b07e204ac360929480d711e43078cfb280601ac14d81810dd2036c31986730c3206c4597869905660a7c0b993c5107a0e2c1e342b388f2183c159429b80d6500c23c860f19f6036c3198673036240942208b3316620e2414d8b730e32055480d43898302186459581730ab60f241c48ee5222a3912599c0db19fd2cc6a0184790c1e33ec06d8441001e2cbc3508b8900d52cbe3888d0f0e251106a0184790c1e33ec319844b00c6006c09592d307e104ae03080db025501aea0184790c1e33ec06d86330896159c035806100364ca4449812b84c20a7a035d40308f2183c67d80db0ace1424283821d0a0218cc2258b731d42088c96983f1004a04ac374806b1a1504aea0184790ace142428384410c1e33ec319844b01b62dcc11192d307e200947508cb50a0215940d89025025644a42a383c920ca3aec772817702f6304c88a815c96571c644a28566964b1ed438681590a212c8625284f6963f31b41848c4c963314ec2b14b1588464c3248dc72f123516060af84310b012c3e241812c961b07c46fc4b0b8a72374c29d83fa96134fa42938188960f3f544c44b058cb64792581cd331d4e3aa2573c1531d6a2b9a39dc73b23cd1f4611a83b11d9e1f448034b01873a2bfa3aac4e70a661d523b2c76507112bee86f9125110911c60ad8470957704bc07f8aba8117417c0454af184660abc1c8891695db1b3c86f90f91ee5211e2dd883a8adf1b442b7480d8ad616fc4234755903e1d5440691fd0aaa06447b54aeb88d2205a56dcda71abe064c64b40a1888218d411c839b260a09d411380a08eb319243ac4ad993e627e45a189fc959f1ed41ad4a3f87ba28fa4b0c96112d908ee11d8b4a887b110c21e861c889319342244abf801e440a55dc7df239e0bea338c6350ce12aae6c38dd126560be2317c62f18b619ca550c5ef0ce525864b28961061a25ea54ec3991775107679d841d22d23e549e34a9b92021c5254cc6e71a4620e254bcd251c950df636e837c8533085414c8346952b03f47c690291e550b76373800f0e2a0b740784a8fa5a210da001c00318b9022e001808a8993000c2644a7f800632ca47dc00311f50216001808494eb000c93549e38006379a4e4c003189d14be001852e84d3000c13449bb8006302221fc003087d23fe00188fe9313000c9364259800609624aec00324210976001825c92ab000c592494b80062ff2334c0030cd12446001909084af000c12b430180060c02485c0031f31241e0018b629203000c58048f9800644f2473c0031851238e0018a8e9177000c45d40f1800603c246fc003266d23760018c8691b3000c95f48d780063b9a41cc0031771208e00191308fdb000c92a47c980064522177c00305dd1ed6001926085e3000c17847b380064a3a3c7c003254119be001866e8e5f000c8c3471d8006433a357c003175d1aae001918a8d53000c4a546a380064622059c00301651a760018f0a8d2b000c78a44cf8006133a33bc0031e0119c60018d6a8c4b000c77a461d8006189230dc0030d5d0ede1db89e28c2708d4803430b86162742305c3f527c117a65178fbd143916be00781db15b1169e50a87b31255163631991de8b0f184430c86728b0b12ec1c641f58d1a07d22bcd11d14750c8e0018727064515d653789e1240627ea2b9c50b0b8115c664a8da48adf15b42dd80ec8ad33bfc63144dd99ea24ba25dc69912210eee1dd896089370ea461d42039e1e080a226c4171a910dae32a836a87fb11347ad43d18a66241a1afc72907a10d160488ca8810704dc04143438d2e43ea000c40f00010bf63748efa85d300bc38e41ff8a9225520fac6dd0975041e34b88dc814f3e2446b408384160d12015c4a303e9000e01580a702ae020c00185850b0d029e5bb81ff020e2f5c174802b014e0f7430d856f0c1615c42b98a67159e05cc26e82fd06be0d0a17ec0a7179e2c345998bbd027e492a0ffc02b014e0f743e4410796ee2f5c174802b0006029c1ee86ab0ade15d44718f21159e0b0c828818117122e1c4dd40dd8292) (ReplayFast.packedGroup 6 0xa560298d7f02e6305c0ba8e0902e2332c70d80410502383c0048d1d007e00049688f9f18a231e470b8e03017a102c25984a5052a425c27c8773067e1dfc2e3404180a601046bf428180a635fc02080531afe187c70d80531afe47a463c817119960b942528e1709860a02172c0531afe002468e81330ec50a060298d7f00023d148d4413982a648dc926903b12a904c60a992ef0fbe03d478e8f07098226ea087c2e50c35015e2108cb70b4a0ffa020c0091a3a03bc07388111aa100260048ccb005e05240008b85195a0bd463c805715f24a648ce80bb01b20c047098c171c0604f40878d511f1a0ca494b8c430ed201046328e171c3e1aa492b410f800232b457c8c7901b2305c475800919962e1402b800125320c04701813d15f205248ce8e13017632b417a802f0eee3194924913526da387c6df82c92352162c91e4057800232b463c80571c1605247c6810e80af382c0a4800102622af48ce817302ea015c09c92a5115d04e670d80011e7e28a202bc2bd00ae0e12098ce0b021f06846a84009800205c46a88009195a31e40bf8e09021e382c1b38131064e0af46f4828112c904c607a906c821f0c943ef4041817a00b47d7929680132e1407a8149022a003c3c78e1c8003000468e80090082385c09f8ccb01ea05147018131170a045400789011c3901060048789062a35fa004c58d0fc6000468e8009199613942ec92ee8013163470e80011a3a043c0a58e1b094a00bc2a48b850aba240470984150272354488080e924761dd400484b1182e47640968023063a37a402082f30ec243dc1038e1f175a36fa09cc55d1c26386c25283410659043e70d84a51c0604e48808d51021e16321a0d1e90d01043e08782d102ea3822196c0011a3a2af4258814901fa15242ae929f1c2647a471b85b885171e441a0828a827316347018139182e386c25285490efa20549658e1f0ef2000468e814901b20f2c196842b1dae19141028de9008248a42228e0c865b0f2c0008d1d0292380c09c8c171c3612942a4877d102a4b2c70f8779005e2e147098415164212c48ec812d22520bd47b78c4319560ca45af832d0d290f2e09c8c170c4a384c179d1290d0104e600480530c4a35fa004c77d102a1de43b584e51c36000468e85491c26159c20a8149164249ec2588bfa8003163431283f7199600041e984708003152431287711c361e2470b83f7199600040048e0d1c2610540a78d510272383c0be8c17005a01fc179809518f21da43b7804501a6230496b87ff09f6081423985c91e96387a09cc5490c4a1dc470d87891c2e0fdc6658001001238342ec90488013384c20a8139022e128c95d84f700123164407912916a2305c1e980948003384c20a81391aa212c42598e0f02fa305c1e9807f012a1dbc3ff904908e6383425187eb00020f2c9408e1e88e305f460b43f79c361fe43b88d51026603bc3128e130a9204343bc876b0f12385c20a883f0966383c93d8c1701b244a4340847107ed1dc63b8881182e2332a3b8d1e918f2204409980e70ee120460b88ccb1c361fe625287e39c2e1e262ad8e1c8ee3187c3b1d139252d18962ae8e1c8c3f05cc60b45d99c2e2e140298d7f029e176468e80f50fbe3c1c78e89bb09a238722ecc0531afe05c46a8814f0962045c09c819f01de316470e8e0b0a76176482f92712252007403d8c17022a0f4c80e8095078a1da4181914c8bb315742c6c0531afd0dee18b916e80a7014c0d68bcb20261f8a095c4c32091014e70e837b1c2e1d8c1bd8e170256134426b84d51c1e1634665802f0bb2102c021831500a618522ecc0c5017e305c8948c7880a70dec09584b109a2135c2c68ccb1c2e014c2528e1a8b1b2e143ef89bb1e3904ae0d692ef0bb2384c095837b1c2e1764709862525de1634094814b199604bc17a8c79017e066c70583291886187c3b1c54d1c351896208840b1c1a383c1e791328c3f00bc18a86148bb31634094806d0bb2382c0ca819b1aa2402c63c45d986f6385c20a85510b1a04a40a592ef025e0c541948de91886010406691971995163607e8d51032631e400e80b886f70c542c685d91c3a382c3c19245098e2c746a88025003a0ca40c98de9188631e40209129016a499c60b80d71c1e384c204837a8bb3163470590ff098e38722c6c1951aa21e0c70e4315970a050c0a081350276385c7018d1d19961f7c07a92ef06420c545cd84c10c3511c602f807300ea449a1fbc13301ce2b9408682050ef21df462f8a650fd2205470f8e0d07d217144084389a252305a132c8d5244a0fda0e2c54b1d2106162a18a0a80570e6c74e8185047221440ec91810c82007c7ac838905861894220802b038a3d64052823907361cac21e88f7031e44647cf91a514521c646768e3f1d2e3a3c72b8e7705a21bec4dc41c5814a063c13280751ec900ae1cd9181003e3d643958f7702b608e442881c103b2071405282c304863c740b8811502a248fc992813108aa119447b91a50e321b2c5c88a0b0a86436c9d684b1099e163460184711832307c60e802b1835163638c8c3f0b1a2ffc6cb83451d59163601680c501322d442388a291c7a37ac3fc90f688e3275c4e9829d0c6e213a220c18504720e6c1618f5910a2076405284412666045491f845508f22702015c3cd005511061cd823910a206140ec942d036e)) (q (ReplayFast.packedGroup 6 0x2e54461409785621b6c3f840958656255497740818282032c81c4063a64e0f12030cd9523ae356a02fcc45000101760c492730319014e06a82dc809741b487886ed0e5d012648d84cd20ed011e29e80128037003c37187271f924b8c1e0834f056a412c85b85e50d5219dc19a8ae70a19005607e906c8023159c2b286772505001e00a8011000e320c0238c630b820de445f4015802a31f402e8ed50096323c0038c8302ea315c0238c4d02fe30e464d8c9f0a9215742ad8c91192e1024259923a80230d940038c83002a31f4023805f00ba01840318af5003605e40ba8c39193610dc2e080110a4a012445a831b0f6a26ec1b1870d0fc2129464b404986060f0200dc04b191e315c0238c4d0566327c0af823d11a6156c8e48c970966233a00ccff30001001e003935911dd001e0038c67003605f461c804918da011c62680191f26025200cc00718ce006c0be8c39002a31f400c8243193a31ac16a88a68037001c633801b02e2315c0408bf1002a31f40248c6d00a60b24176809718d5014e526801b97e2005463e804b191e01246368047189a017c00c8c3901a631ac029801b259e32842cb8fb326ba236a00dc01b00c60fc461c8047189a0b2400287790ffa012463680d318d6005463e82df0266001c633838f0096323c03082f50aee42ac2c58ca1041a165c20682450b960004077c65f2835014e0298c8c81a709447c9400999ee0432003c38f035a001c0048a4d031d00260038009012b31ac0308019014a0792004c007008e313409a804b191e01246368031040e025464680d3149a30e40048779088a253464840d3809231b40038047189a2fc41288f93050102560298c39000e2932029c047189a012c0298c8e800f012c6478047189a025461c80071a5e37b42228c8d00a72cdc64d40078592011c6268095187200143bc87e90ed61dd40178135035a0e3c0258c8f009231b400c82f51aee32840698c6b01de1d6c104800102223234003857700a60f9a003c04918da0824000801518fa012c647801900c2079c87a824317e2099400392dd0e1e325a088c58b022103be0258c8f0036101c17240d38592011c6268095187200143bc8799005e04d40258c8f009231b417a8207218a25347b78bf11922101c2228c8c812b0b2400a8c7d009231b41768c6b01a602545f88251218a1e5c3b48098812b011c0d6809481a706b40238d2f012b05dc63140158092011c6268b1f002a04ec06980951871034e0238c4d01a605f40bb8c670322315a069cbf1005a00540258c8f00be006c0778345024210342038409081632846468c91192e44dc9428c6b0aee034c449847925bd048609d8049008e2c7c636820b189a04dc17a924281df2fc409d80150092011c58f8c6d0416313409b805f05ea05c462b80ef193e04843c3877f0f9a3bac0008f650aba156c6488c97082a45d209dc01900c20b2409d8c6b03ca097c1358c8305a20a0212fc0610592006409d8c6b03ca00540248047163e31b41058c4d026e012c64782f517e200b41308c390b8e0b443c28c8304be00040638245120a101c65092cf191909861648a4c8277011c16982cf1872320c0bf817918c500560238c4d0096323c02f8063096212cc64b8c9f220a00540238c4d0096323c2598c970962012458f8c6d041604dc02f8063052a1f2c28886f7068d00560238c4d0096323c2598c970962453c09d82610592011c19d804900361bdc3748335149a1a6461c871305a6005463582e5a26e3232130c13b04c2011c626804b191e12cc64b84b1009231b409d82950f96020c37b914e852b012c6478c91081201240238b1f111e313464f84b3192e31b4105813705ea25347b78c670ab622e423588b684c3011c626804b191e12cc64b84b11922453c0258c8f008e012419d8c4d193e12cc64b8c6d041604dc37b86e901060cd43e582b5111a098200acc91008e0124626804b191e327c2598c9718da082c09b8033002a020c3e58261929a319c2ad823c802b00cc0258c8f192210240238c4d0676012419a82b5163e31b41058137002a006c17a8295059e31ac78d873f11aa1a041308bf0852b012c64783cd006610243568699009231b41058047189a04dc0308af505ea320c14a8c6b2286344c2bb8681207e1d6a14ac2d30503293461c413b8096323c0238c4d0966325c031805f0962441464f40d3809231b40238c4d00ba018458f80d31872293416492310f2e1da434982a70001034e16980958b3a171a003c42b040a102c003820918fa0004071863f189a12cc47a842b01c618fc62680e7107e152447b40078816319c09d8345005a0bd41058f6f0eb61de45a880d3094e32341408c6b05a6310400380948503089c2c59137004e452c75640d385ea0d14633813b005a2a0c3ad40538952326a020c66d11f5002616a80048003010400080531afe0a040048c5901a6270a140c0531afe00240208c590712332c0298d7f001201046a88c5901a600049d78e1b1c2e44043bc90010ed649ec70940419c3a386c02082811c1e014c6bf80091a3a00040b88ccb052a384c20482e518f249d470b84b3094a152c41f42e59c360a0470780531afe002468e8171199605cc60b8b371c1a05d47048133008200045c281a30ec64a5c70584a50ed2385c3bb93af20e2213408592230592380c1ac870d0f69) (ReplayFast.packedGroup 6 0x20ca159c469056617dc22f4287876210c40af84610d1219fc341868b269109563548679050e11e431986db04aa112c9978a73014611e433982a50dad095636d80910d520a1c31983dd14e63cfc9dd838f135e24fc12a89fc8db719e41438577172519e6539828728264694518873f0db6056c28b854302be24fc3a890a30cf11d462bb929920e207b47468ddf037e07344d5473f8a662564a098ac68db71b6c28b8543143e404c64c80af12fd1b6e28b85431ac10a1e36d89fd00560a1a36dc6db135d1c7639084310eb11b6e53682af0d5229cc812893f14e20e441198cbf27d620c2354d1a514e519e60c48f1d0cf119ce3188672865f0cbc81d83308d3b197c15080010d2b34ac4964375a0320ed41ba4007891e4fd40034679a6862d122d7d3e90f9206222c8c4e713d514d62d780750b210fbe3188a7f0bb219e218ac3d30a6a4e641f780a300f1026e010801d01360c52349c3171fd91a0699f818a8cdb0ed4a1d466b857a1c7419a81c104bd0c8615a800f25de262419082fa83bb0d2c0ee8fec8cb31bd44dd465790122b4a32ac69d022918fe64890ef10b2404c87e42a38cb211fc15145d1905a1b942e8800f15c61c4c2618e211d8e0d5c3ec462fa1821a341da908283c3178c0f092d28c4b17542d48968892f2a248d3880c8883125c220461f86be3612302c6190c22176606b80b28baf13844344265873a438a003c00704c9098600382608883001c220402b800e00aa11dc007047517360038a988b97001c31740a1800e0282294c0070a5116be0038cd08b53001c302459d800e175a282c0070a090ff600383fc8b2f001c6494591800e2daa2c7c007123116360038b348b17001c4a44571800e4c722a9c00722d5152e0039126820f001c08344fb800e22f227cc007179909de003827689ef001c45243e3800e0f8a267c00715a113360038920894f001c42a44a3800e1e3224bc0070ea111c6003858e88d7001c2d44459800e3d7a21ec0071e9110ae0038c5287ff001c7a143f7800e3bf21f3c0071dd90bae00382ea87b7001c2c843d3800e3b421e5c00716f90e26003849686bf001c45142bb800e0aea0f1c00703c50d1e0038eb2868b001c7504341800e0d7a19fc0070fc90cb60038e9c864f001c73c4325800e259a18ac0071bf50c060038d9085e7001c6bc4281800e348a12fc0071a01089e0038b728443001c42d4203800e33720b6c00719a900a6003802880f3001c03c416b800e0e644b3412189da15c2046c399000e0adc007865b0e4e048404691b70dda19dc1758d8702d62524388416b800e0adc090808d2572196c376800f1af21c9c1758d87236e133c86a82f3265616c411091a08243001c32d90d5056e003c3198727164619d433c842b08fa05b409091b70dda34344738d79099e187447f843d092223646808cc90b5e05ac45682f90b623bda0b5c007045a41bc568818e8243001c32d8b230c6619d433c842b08fa05b40908f191f4a3e2487288730d3e4584113925107b605ac6c041218cb62c8c31986750cf210ac23e816d056e435400787270242186c3a18203044e08b48378a0b1721089e00382b705f60be411381131669080e12f879d05f50486003865b16461a7c0908f6082db001c15b800f0e4e1b8c971883919a219dc090cd910a810236003808d002e1b8c97188391b220482046c007056e196c86a8633011a4604983838b0406361c555862326560a0417c8223053e2cd48f6928d0ce50236003808d056e003c319865b0e4e0e0c0b6861d08660bcc3758edd0f921262179c0070e4e196c31983830c3a10cc46c82b721aa0bac00386331b0e4cac17d82f901ee088c014829f166a076c0388aa0811b0adc32d90d51f923e9482e8f8921ca21cc8fa869f011a001c5558d8723e24cac20082fb07b630b2176c65b0c390b96413855285bf3a443f78e8085bb05d479f40459e46221a003c8c5113a0114057800685a7116498a42cf8c724e62159c6490cd50a5624787290dce3fe2146c18b280a063a143c2a11cbe0002140c5cd269909ae3a386911ff509960078eb30c35098600f8eb312322f8212fcf11250d091635e9390847b14e40698729261e415c9528403267a28ec667823d002629ac7d3942b1e321a4434f86ef159e35b4719423d8ac62af40ba8a968223244c44240d391de034c52a9115071e4e7c12283c70479034e88a838f0a92044447780d2840f196c46b41af8caa1e4a088c26502b6098423289fb135a0abc47688e911de197c88a8243071e287498680a5040e25f41af88d7046a0ec432b80af1e3e1f4452f82370faa06bc24b8a2f04be2d943d587f5022229bc22f85f7050d097e4d68a2f0d7a27ec15788ef0a921c8c88a838f12fa0ec4135853d04be28ec824815b090e20b478f87bf14cd09ae4fd897d135a0abc539826502b61e046054265a22a23bc2a4838f04bd0986833911484bf10d432080a520ce034c1038cd4848b034c12282371db50916052906708f63d5c85091ee847b26b44fd9115071e29cc15788ef12fa2874122853714761b643f8815b047a44a412f423d91de25f41228537047a15748334245892e007c122425fa1de062a122c0b9170108f64868188840f19b4431413b8f6a1c5209bc7df031904862a092e2822302bc32b828924360a32069d067261a108c05291571166))) (q (q (ReplayFast.packedGroup 6 0x109420f8e5b1c92393410c803300b603cc805818a812301fc727800d144a24540a980091a4e363c09a803f174a02442868feb083e10b47248e4d1cb625740198219001e016c14640919b1e01fc72780cd001a289448a81531cb200246938135007e2e942618503032239346ab840902ee309c146802d001e40e44ae83811c1101fe0068a25122a1cd40a98e590012349c6c78135174a10a4286861d097a0244715807f02a60b2400789e307c6000465580cb069100360a98e591b1e2e9472b854f1c9e10a4286861d0a2a12f400680918f660bc2006c1531b1e395c2a78e4f0852187428a8091184e062c14692d1001e0f8c00640918012349c6c7808782ee018a03fd32501ee018e0c88d5680ab14143738c3d09c6242c24882610501013e3d99172809b02fc6c740438016337a012c70d11f20122005c4a51cad002672c804f001638ac0318d570012156c26381d3248a337c09e91ab1c9a010c9278e4f009a00944a08c26809b38ac10582150432084412b8df11c12396c6ea80fb1c9100961748f451c9100260278009004a309c0648054804b0024012804d1c990096027814922524a7c641802501860242026c04d1c92013c0058e2b00c605f46ab8cdf1ca6395c0a2924a80ab0154727404d809e002c7158063001205f46ab8cdf01d2394c72b84a5009a3824880877d102a052402a8e4f1b12030c9658c831cb6109c62540558aba0372026ccdf009a01540608c83010e49c2004ce53009e01fc613817d1cae337c25280631aae337c074800b1c5605140588e4d0086102c3b082150422095c7048dd51c9216542bb80088163018c6ab80e9009e03640058e2b028a052489480b105ea1d84102821918be396a03fc00b1c56394c0a280631aae013c0a4807f1c9a135494f92ef004a337c8998e4f0d1641249e6407f80c6355c016800b1c56394c0a2804f029248e45d28043081601fc7b7877901ea0a2c66f40f5a5de093c3ef407f80c6355c03f800b1c56013c0a482150432066c12b8e091cb6050c1938e4e80c7002c715804f157a1e0c0b884b109aa394c6518cdf1c9a05cc61391e91906395c03e80bd094a018c06e8e531c9e36240e085b880c7394c205804319be00bc7158ca30a9215742c98e4f04ae050a005c04f174a240434c80630016391a031c66921fe0c6468f92990a76018a005c0f51906002c0d08d56801703d464182f5009e2e94480800f02922af400a878302e205cc26a8303063a394c66f8e57184e39346f8813f094a102c0058205041a0d8c3858e5a801702f431d87610f3e002c0f941439c924f3470040f5809e47a45d289010d22052491c912924e2063400e82f0809f363c02780f5048e394a07ac3430f060622027cd8f01ea0a5c0ca8e4d01ea363c05f8e2b028206cc72980b105a64124623912925de39249e68e4f184e050c02785d285a7065472681b31ca602c46c780f5017e0bd4977814283670654726841f01ea451c92241959b1e2e9402182d3029a1e0c6ab834319be00bc0d98e2b032606549228b1d2472320c7238023003a03fc181832b0c363ddc0008081072a10347e38bad1cb506ce16987831aae363c07a81b2868703d497742d381ea4bbc729840b1b1e010c07a80bf02860a5e2ff81b31aad0a2e8808e568367065487f8e468287337c0178d8f1ca6050c0d993cd0c2a095e715821104ad06ce6c7802f028618547158d8f028606cc145881284af095c6ea40f581ea131c72984d51c9a363c05f824719be394c2058d8f028612c42308e56817f031405f8343184d03d60a380f509a22e94093824f8cb23c72123c54d1cad066e0a380f5174a082c10c82111be2396c6ea8b5f120d02c620a819f012344cc727400d99060bd46c78e2b00022e8c5d28b9f0122066c723819301e639646ab80fd248a394c1e78df104fa31c4121803b07d20c0c195800d1c9a4a7c26a8073016201d41fd40b1804e0f5c29781e4801b31c4127824704fa00b410a81410196102c33f863b052e02c478d84eb001a166c22d82d287d303f49228e53005a0bd410a8d8f0282032c7c6909b00ea01b4726840b0cfe0a5c2a48c611fd10f3e07e92451ca6363c000819b1c8e00b410a80cb0652426c7268a7b11d50d0e8948c82863f0c0c184916f1be1095e7158ba50416085410c8df11c12095c72d4115826600fc0e58221000205cc1078c270076031c7564031806210941118d8f063e2e9401f834302a6144437b81911aae03dc3d181151c560b24108850e8703312c079434399be10941118d8f026a00fc0e5831f174a0cdc0ac92830a22396c1a187070e1a234494a861b0ef206640c880051c8e355c1648b250702340a19bccdf039638ac7e383370fe50c7e06680c51c9e111461342238ab611b20e0c45723d2320a0cfc40b082239341e78e4881f707045af8ba501f60fa471592db1c8e088c3e4872f1aae067c6934223863e168a07dcb5f04462e9407d8f4e87d309dc729814506761044072801d004a07041ee822319be154c9e681e90aee45941f4405b819a102402d912908ae320a345c9b1226919fe021840b0101095e89b802504ad19e637286f10a21187628686e70a2916963ef818e87ab0f3c2cf8443251616940e383d50c39118634d8b20862320e44dd83c483eb0c4408f83f503e9065e5fc8bf1032e300a22fc5bf039a) (ReplayFast.packedGroup 6 0xadc048814782e2051c5e24091a10e01d4007842b1f1a02442e04147844a0bea03ac0750122051c0f98155029617020a3c075001e10ac1e4407580da01d415b800f0e563c241c58147040a0f240d086f50d262eec3358eb502ee19bc9f88ba91df1081615b807500da051c102820b87923c220a3c2b707163c2468f81471775079e0f3820986ae07ce0898bba83cf16342f3805106aa1c6202acbb503ce0f248fa4051856e003c395805105f60bfc0ac8529044a0d7c02a90110e0e1c3c30d89691e120e2c61883c920121b1c0e9c6770a81015615b805105f6056417f8225099901460a98055099a0adc0a981d300a225a41168da080a3054c02a842900a208242884051856e0e2c968872b1e1204e40b881f300de054c02a84290792081402885128413127428a4205834235f20f9c21f04360be20e9c1c109f1015639582b70262003c0f981530852074c80e8165040a208c264847d00a9081621480170a19074e214838308f2074a0f9c15308520adc007905d1e1247d411f85cd03e6143424084f7094e25a20f9c7070e0a0be4071896883a7054c28a83f70a1907061148fd2836709f46fc40e381c6471a0d0c34b069a01e2030c49b00c1067e31e8435174e4e740bd872c8337111c6e282d51c4d066672a819599d60b4471d418d99de34f4720845d1bf105462b18ad4828b1c0c51b8a19148a20ec5314143802a169209fc2f705fe0ad4943413d8c6610942168a50826b4cbc235412d8e4e0bb2083c1071ced04ae3da83c8822b0afc30d4107894a2eaa07fc321157503ee7be8f8b216103d639e88831d5e260c40f862e81e73a248008c9e81db1b8c30140e984563eac370829f0a960294213941681cf0abc122401985420062068c3a7222a0022067c5b1250216b2065c0e11f3e041a062c00f0f6a3122061c00f0a69001e3948006818318e418a40bf89ba28da05dcd290479026e1cf809a8163109c2c1404b8e4e012a048c6210c09021e2ae8d9881070bac01540818582008c07e833280ff1c8c076406399764e6a02cc151191100f601e80c080af1c8428c404f9072252a026d1f51b25010e1828d14807f09dc1938560806332f466b402d824e04b424980ff11cd00360a9879a801710b432240098016013400580091a4e003464180bd033a00c4613400da3d244a4006818c8017002c00480f30086002c64180091a4e003466f80e7026604340ce87791aae1dac94b80628017400400580331b11002e0198e53001a337c016800b0066394c0048d27001a337c0738133174a20fc086841508221064205819f0ee6393c7248e5b1c9a110c3bf859f0b8e0c0c1ea8df1061238ac2ec85a901e500b60198e530012349c0068cdf01ce04cc01f84b109663934021810d0ef2013c914802c809f0024693800d19be039c0998043021a1df440a87790fce00cc72984b31c9a3964258805909fa013c6c7807f1c564f8c10580571be101fe02c820500fe396c10b85c91c1244642ae84731c9d01fe0aa80091a4e003466f80e7026610842d0833f0101013e0d680091a4e03cc0c890131aad010e0198e53001a010a019c05b0066363c05f85490012349c0068cdf026600bc01f80f3032206646ab8e47009e4034727800100fe020c81c875f1ede38ac3fd8779000a0b242cc844d1cb5020e0198d8f0012349c0c88d57009e393c72c8409081e39340958e4880ff082410a820f1be238ac1bd8dd4806700cc02d406382e6309a02dc05b0012349c0068cdf01ce04cc031807f23d205cc040cc830ec6309a03fc0630012404c07940638012349c6ab807f0322363a02dc009001a016c079806301a2063a031c0091a4e363c07981912016355a02dce5900b602ec9d7405b801a337c72b84a91c92109423684b102ae145402d8e4f0012349c0738133005e46ac72684090102171c56e878500c6095a040c05b1c9e46ac7268409001a337c72b84a91c92109423684bd02ae187428a80091a4e01fc0408dd5022a0cda040c303174a0204387870d044a0bbc7e840818012349c18f8e2a80ff055c006805c80c70024693800d19be04cc017803f04421c3c0008e5b019e105c593405b80b600347cf818880b73e7c027d2d1001203ca019c55b1cb1003600681711aae0024693819d21de320a018c1731aad00b68248e48801b00246938d8f00c6003472980091a4e363c09a803f01ee395c2a68177184e00b406280f325a240347278001082a020471591731baa00ec876400d9b1e00246938063006639242128e59001a15647278d8f017e054c0048d27026a00fc5d2817701ee2134613828d005a0b2402787a30a2238ac12b86f7139200c456b8679232a396c76984171be21d743e68082806310940a98511001e00246938ba512ba278c8978dd51c9a1024018404f9cb203dc00484c50a6e20e4a0c80f28067363c0048d27010e396400685591c9e103c0198d8f017e15240048d27026a00fc5d28c2703160a3407b800f01e6403400080811c560b8400891731cb600ec10b8eac801b0034512891502a639640048d271b1e04d401f8ba500fe393c066805b0d2e1a7c25e850d1fd6101420f842d1c92393472d871300660f340278dd5042640dc97d405b801a289448a8ba500b638ac3d9870705e1016e6c7807f1c9e0034512891502a600246938135007e024430e870500e2)) (q (ReplayFast.packedGroup 6 0x394812903514b633e44fb8135143104e6812812d01ca4efc484412d88f203da083c0f708f2041a07bc12d01ee06148129035234a18c45d3849d0cb619cc11581390546152c2b39141053d04e62f79205084e159c0c08454825b03dc083d1a5054103de0728185204a40d49ac91a51a5204b40008a691ff63cfc9df8691020e487422a884500ee2a94213841b0ace07b454280f72342254c0bf824b12a235ca083ca69030205ec2b285670a76447c89490cd07c205140cf8c6281cb0394083817f1e7d041e32f91a50542469412380e504220b740c29025000246949ac9035048e04e4072810705d2157432f8549113e09e46b38e8719ca2cec69891a11af648ec25987031d0509e621392c4820f197c78e82a10d3a000408380bf188a42f41ee84e919c503960c282470ace03949ac8f1d206a4694694863d277e027413c818701fa05ba13cc4450423041c34e40e5848e06142b382e9204a197c81a8d290c7a3cfc9df809d08ea09e40bc8dd3161608440b7858907e24b1438180e51d2e39ec741876d19e109e61238567206a18f404e827918c50ba60c29057204a197c81a89c70be904e60c28247206a4d648d2853b02721bb4658869d0d2e3c7426c889f020d091e0c290250cbe40d49ac91a5002614ec15083f300020e3c1ce90bd188a091c4a942d3a282159a145c15f0c6d067e32e8f89065216b20c2c28b206a0ba42b38185174e06045c94185a34a0b4c8129359033e40d479f93bf071e3fd416a899b124e27cc0c289f685d30ba4145884501463cfc0bd90350c7a02742b2819f0a2e151c05a86be85d30a2c79f818110890b4e9ac819f206a0bba145d3bf234a4d640cf903505de0a2c169847913ed0b4e1458ffb0d6211948129359206a191c4f989f91336117c493428b8516283417b9035204a0ba49ac819f0912191c8608ff506ea0b4c3649003134d0bde145847914310ba6495828ba04a4d6481a828b127624b4174847912710a2e14582f726b240d44d342f7a04a4d6414589ab0d9e08cc329819f08621c842b5862d1096221c5e3428b833e409481a83b50722194c8d6828b1f0218b44458f370d9e2972145c6530515041e0838e77184a39d2177c25514c1067e0cf9025148e469481a82ef26b2268c5258a4112620614522863127760f1a177c86b204a4694177819f206a292c52389ef076a4d644988a41134638b43e78dd7148a16cc7fb867a85df0bbc23c8465033e40d452589ef076a409454f42ef88f211940cf903516020e7476083a9153e292a149c5650ac21b5c3078157007d067e177819f15be469431e84350e5a056c79f91c5204a4d6481a817b08a64e641ee8465071e0bdc149893913ee286451b90d10d850a4e1498ad885ef18f438f899b1f8a26ac4d389b3124608cc314849685df40d45309359206a28c417790251e7e18f48e28435135626fc39686d309d205ec5c98453147e272a177cadf234a27f449f90250c7a471421a82af04660e445388a3d0e5a121c369815b12260e82176c6cf07220abc75e897085d70a8469d800085d324d4165892285ab0e744fc42d3a8764f9ca2142d1a1ba4bbc0c3412d8dae1754318812c858308b4224915482771ba409d41d983b2225c34c9176852f1af4817428b846610c438f91ad06ba3e0444184b8835f0ed40af8372808b0ef402281ae84cf47442b342618da6122c9a886fe84bf0ec41fa80af1909095e35b82af172d093e34f8fb6848f40d432f8cf90b7e34a48d29035089e273c4958931050e249a0a1c6ff0ea61e4a034d0a100d104de0a18136848b101c1e683e4847f0c2c506423d817e0002078c6f501e1086e15786b710c9084e15c930903ae0be410f8abe817727ec4be82131492238c05d4213876208d4517815f143a0a1c3d386610c6d08465859044841f186425f922b04e508361cc8171056e048a105c6951455081630c86091aea09d20f9c4c10cb1043e007810e83cf0ef41db41d5877625fa0c5d1b31fee19d20c2ccbf0bfa20c209cc53b04cd04d6316828681ef37246ee86fb1bc5036e23480a1815e03ca02ad055014a3732008c01100aa0612048c07700de2aa403ac079099e3682008c0750c9a015415b80510cf6003c395809105f6056400892de8123054c96f81530a2219dc2b2405580a201d4577805100ea17547848055216e30c202ac0510baa3c2415b838b0cb619ec2f285e7283e1cac3878bbb05f2044c050813900a901d603a80910226162c046809100a2161c825820a8123061402882b7001e1cac04880db0cee23245c840db812213840c2409181b6059415b81850e56003c02885650cee01d406d80f7026a009c0488301093102460c282b70e56003c02885650cee036c0e0818b1e120c8c0484135856e07040c58f090e56003c33b80f7005204d421c825f0646151a09ac2b700a21cac0078677001a054c8a0813483170adc395800f0cee450488540db856e07041c5910b01b6062a0c2c05102a3159c43a8b908297186c3da8707250d01d615b82ff1666063a028c14b011a01d4028815108f203848ce8ed503e5052e03a808d01230cb42a34075811a052c15b8091071601d40f38051001e1cac32c88dd039206140ea8204830b0d7c8ce8185172107263958659056e0e2c7848693039208160b282808297082c048c00f08560f2403a858d210e) (q (ReplayFast.packedGroup 6 0x4ab4441815b1d5e5102088c11107460454072899b0762256a08ac39d02234d640888ecd075202fc072899d134e269456f81150a7a4c0457f89a113521f0c4d5412183ce0752088c879073a04e405f8135172204441d48ee50a5a4f040ba850b09c2404c090414582d23b9209ac39d0c2e04441d4874d1dc904461d4839d0222185c74d88ae822304440ba852c822304d42478139017e04445c84135875204d48de8e9a822b045409641398752424c09ac39d115d04b607289ae80bf0a8402f4115876a266a07dc7090fd900d60078035003503de2e09013186d0396812803701f604b48d28037127602fc52980e5148e2bc451640e58d7615ac01b812d01ca045407b80bf14a614f451c907f145904b601b93bf13f1039608a91a5006e24ec05f8a530592277c09689f905aa2b7c9e9886725d2291c52e8c450542070c0e680e51b7504b681a91a5006e24ec52e8115025a1f3c56183a910163112096d1a5006e24ec52e88e5025a46b41d8897a825b073431686bb04660e4415787d50fa62d943d287bd1d563f6c1298b1305b6104c10a846e822b00dc53891a512760454157839106d625ea08ac0bf006e03dc4fc8adf0a8503de05f803701ee4a648d2893b059240d452e81ed23c503de07b8d59017e00dc529811189c2282a07dd03514b903de8d2803712760b2452380f701f604444fc81150d8a29740e68e551bbe07ac0f691e1230201cc9a58194822b00dc52380f701f61cc2088c0fb006e469449d83911ca903ee01b91a512760e3c16a82af046603ec2188a1a81ef02fc01b8a5301cb14cc51640ab837e14cc9c640378dee02fc5c8863d0e6603dc01b80ab022a469429e86f70d6e0b2405f8d831ff61b140728111037e134a08ac0ab01ee4a9401b91a5022a1bdc0968695121e3b0c66c412d8cbe469415081ad182a197c05f8a011c21045609680f70156045401b8daf0cbe1bdc05f9299234a506c83892a5017e288c0df890f1c29045601b811501ed04b601b80f7022a03dc01b80ab234a14f437686f7059203945088a2308d202fc498862b037e155c3dc882b148620d432e90e71e6904568d286b7022202fc0df8ec30a6607fc2aa815b02be20a44f4882504ca2acc4e84111a77e24b44f58a0d0c560abc0af839104661924218920f0d121a0c290410796363902055d1a5006e03dc00986f7059202ac81a84ed01ca134c34e40ab8dee03dc01b91a50026197c31e843509da3fec34b86c51d76346415081cf192e00040578a58807b059c2928115048100de07b8037007a28ac52291a515be24e44fb8391254a28dc369848712f20ec4660856b281500f607b86f7059200f4055903501c902ae07b86f7017e4f7c27080ab01ee4f7c32d863105921c948d28adf10162e9c81a83a907de0e3c0c58107124e2c444f941078c62196c8d282c90316041c50a8a350da6121c4ba8cc1015e2ba2083c56b162224bc369848719822472055c0bf0dee4f7c270865b0c620b248d2892d206a289c0c58b10807b1bdc05f81bf09da4f7c511403781ee1adc37b80bf006e06fc27a84f309da232c4638a2b277e1bb48d289eb1f4a283449682af02be08cc1c883a9086246b407d8bc10faa1f4c3eb854d0d0a1e94412878b206a43cc0d38a2701563e147ed40378e4203dc35b82c90e4a469401b86310cb6041c9df892d13d60abc0af8233072242c43ea87d30fae1e943de881f04c2288495c83a907de283481a8431144e062c5e081cd0f9e2c4c7ed87bb091a31ac2e1803c820f14cc07b865b0e4a09ac40583ef0dee02fc7479071284e2d6a01bd1a501ee1bdc16480bf145624e42998af113ee0e740838111006e16f498f91fb1e3a509c0cd8ce682230b2437b80f7145614cc8d2893915e227dc08389dd12060ab436a8a2b17160ecc50c4107873a02fc906835b1636409c1df83c317c903de0838adf01ee0b2452593d305dd041e8d280f7127e27f41c882af046628c448b8a4b01ee28c408380f702b627f4157893f04660e441b887d30f7a1f545b288af206a29843e787bb16263aac37c84a11225041e07b89fd115e02fc51881bf0dee3aec242848f147a138436982af0d6e24fc8d687d30e464d9207bc6b70d9e4efc8d280f7071e041c15788e1076a3fd449890df0d1e220c2428eaf14ae0db2083c135277e4694096833d0d9e041c7b99035139a04e44f989ed0b6e0b2c4fa89f70de6051207bc6cf020e1cc47668691027204444f6892713e603dc2db82cb13ea27dc0a2c8af15f5044636788e1076a24bc49a90df090e044209cc6cf027223841da893512562bb42db82cb0b6624dc49c81ef123904e6367892713e627a407b85b7059616cc4fa89f703de259209ad3bf026a21b443f90df076a04b209ad3bf234a1b3c05f885d020d04b6367886d10fe430c4b2410793d6238449640e581ca4efc4f740f7971e432a072c0e50486290407b810713ae1bbc0968ac30f9e451469d412d9482291c2d98aa30b6e291452185f30af647047cd410794820e4415782d7106e0a3c2d98aa30be6291207bca4705da292a072d1a5126102fe0728185204a40d49ac91a51a52041c000812d14d204e4175895301ee46fc86a80bf19f21b4c12b89f681ef0614694812d234a0bac07b846501ca18249dd81351252250c4a3828b123d04d630493bb030a46940968d2905d6) (ReplayFast.packedGroup 6 0x3c06889630c3218247c4800104e6334c25f86630be23ea2025c9630026047417887490622012c0ba81b702e60064034c06910c50bc64b1804b0a160c4435086e302ea05c4091833f06b60bc2096c53902590d5e14e82e7214e0d6405b8ed50b820bbe81593a7205100c657b827f00610b9e1df82bd21ae006216fcdab283a39aa01cc17505de00e20a7c14f160d0b46556898b14fa032455a411f8a02047a14ec4410031053e16885ff0d82508208fc033163100b637686ef005a0b9c3a1811f0ac641dc2b28a8f00c9047e08f82e70dde1bb48788743005a053c375829d08fe157c20082de853b0b9c37786ed0e8600b437586e306ae47a4106835b053a15821abc02d036e047c17387430dde1bac37186ed0d4234cc152901d06b61584877829d84da212414e8e40854b17541528586823f0b9c08f86ef0e861b8c106835b067e390208fc2e70dde1bb48788743005a053c375811f002634f46b282df033a327c4db8560823f277408f8d3c83eb099416a81f5048d0c462b9806085cf0c4417386ef0dc61bb428590130b82083419f431185ce1bbc37186ed0a16404c2e082f1041a0d6a178ce3118fa068c69042e78dde1bb4350817f0097018487885ec805b00b40a786ef0dd6276452789730192284a016c02d0dde0b52014c1690051010e1cc8010805b0b9c3a186ef0dda1a44021804b005a04bc285806d003a02d4030404385e20b9c3a1814f0dde1bac37186a100863b4c5f9833f023e3482178c2e70e861bbc371835b15923b5482e839900220062173c14f0dc61bb446684e11d2107d606482be82ff417c809838c829f1bb406640f99706294a064c1f10ca207d205fc0df22c502469ff843c809f4c1c82e839911fa0042005c00b036e3b1a005c17d275e0d5c1138507029e05fc00586970d4a1ab434f86550b1e024465a400ba75e4bbc0bf8357044e141c2ad814f01921a6435386a101f213dc4ae865505e2002c2f182e7009e27241888839194e3b9405f8cb9124903269d7855b06ae05c40bf80c918e64022064c55b0abe15241af8e89186a2f7c6b280c90d4649e474c876f082e346a1afc0170ab6157c1af83c70e562c0c35182a113010d7e1c3818a86af05f49d7855f06ad0d7615e838686af003422a41cb865a00da02ac64916ca20d42be866526d2072c232828f00a90d56216815900f10d3638a85a90e210d260a084e715d50d0e22a83db0d65034e29184a2806f00dc069433f806e35b219ec03714510cde01b8d04865300dc2f44327806e15e2191c03716b106ee01b81ba864300dc88a431f806e2eda18ec037199d0c5601b8ff0861700dc8cc4309806e34fa182c0371a8d0be601b91d283a300dc0e842f7806e2a4a177c0371fe50bb601b8fe085d300dc56042e5806e297a16ec03711d10b6e01b893c85af00dc47642d5806e2782165c03713190b1601b8992857f00dc4be42ad806e257a151c03713fd0a2e01b8a78850b00dc4da4279806e2b12135c037130d099601b8a6684c300dc4f24257806e281a12ac03713f5094e01b8a8684a300dc4c7424b806e2a2a123c0371439090601b8984847b00dc5574219806e2ac210ac0371519084601b8994840700dc53941ff806e29aa0f7c037141107b601b8ab883d700dc56541e7806e0e9a0eac0371359073e01b894e839b00dc4ab41c5806e26420e1c037154d06f601b8a90834f00dc53b419f806e1b2a0cdc9ed0b2227c20cac0c70e81062615f83888053080c0de83fd071a10e421d82c5005105560c4815500b906363ef8188831722bc7364141806e295209cc037149102f601b8794817700dc5374033817600cc29d90570dda410c0da80bc826b02940684033806e127401980bb026a00041cd8ff2826b0e6c15040338abe43bc8df8617093a00cc82a82a0806700dc27f849d237e152c019855f0c32182429d80011fe6287496082751b3a2124112817d0996063205dc1ad093a4a9405d89f7148a28642d5897881770f0401b83bf017502f620e8560812701f405e8767012504b63a6874b0c2e472a08ed00121de159a088d2d123d2159a085c169267903ae01b8a2e81a300dc06840e5806e15d2066c037147502fe05f80cd1822092460340cd84a209346db40bf9b9638141258c2281573a540e28e8880af1cbc9344019803200de072803726b2267a01bd02526b204e49ac8111017e245401b8057015640d409a40ab817e2454088863d26b200dc0df80ab27fe26742328816815702fc48a811126b200dc02b80ab0d9a06fc066899d1d860472066c0bf122a14cc7b08e8f09c2495c26380b520e22d6a055c0cd10de3d349d580aa819b02ac7b985b3017e06fc01b93590a66122476193ab102e206c232812d0af60472055c03726b2267202bc6b5037e14cc244867d19e61b3c02b8607050a0b940a0880110da033405584af095a3dcc20780eb021608643bc88a91edd04469ac811101ca268a0c2c2a1047904e607289aa826b09544e2412d84aa127c4de411d81ca26a208ac6571109044679f80e526b22b7c4cd91a5124608cc21a863d02220e3c08a836f02b61cb208ac0e5204a4d644d580bf022210d48d28923134a2b7c4cd838f022a04b495289a10da613ac31e87d3101220947fd90350d6213844cc899f134e15fc3808303096e17143968179023a33a208ac73721be))))) (q (q (q (ReplayFast.packedGroup 6 0x26c4b280b321263f2402581ef04ae0a8c07b8469015e43bc6488047010d026e04d93c10271021e1a680871659026e123809b057d02ce06387270dc6424c2638a9b0d8202cc01c93c10e92190c7c4804b001203844b2831f038a0b1412082cb04a218a42da8469029e214a070d093018e1c9c37184c715361b0401c93c1060a04e4123828704a9031e01c93c11f9208440f7821503da026e057809a816700e49e08fc9009600641218141071e027c2fc813903a2095407582af122d027e09c824704aa0a1c15f40399f920b9c8498039098e1b8c3a486191f923e2454a82ef0b0900e637187490c123f24025872700723de487291f50f92027c7c881730ae1027e04f909300724394809805a813f1b8c3a4861900720e1435691f51ef2429c7e482e70c123e24388871509be10845408f57013d00e637187490c323f2406a839b05420d5c25d838d02fe00e204fc71109be408c78991f280d7354c6c581911a41017607e8129090621d202dc5c10f06018201dc0c721d100ce7368c9f034634f2017c0330095002e02d802f0076002c2ad818a80b700ec00583c6807700ec017855b0abe055c7ac80df04ee0d1411487d90a0e2a941b0905d260e0c5c18d900d22a23e6c4248899142d002e017855b0abe415c005805b04ee1c3c160400b805e012c019800b0e4e00ec2ad805d0452089496090090e8e1a44350869f05fe2b3a02ec02f0076156c0db854b044e2a941b086ef07961d1a02dc03b005e017406f83450452016a02ec02f0abe052c33d855b053a01741a8851a80bb00bc03b804b0066055c288405b873e089c552403b805e00ec112812100760894017855b02ae0a942a58425128a1934570805a807700bc2af803b09fe08842a5822d013d00ee02e803b02ae038201dc05d007600bc2ad806b005e141c2af870f044219ec14e406b8a360f1202ec13300760c4c0ab805d223e0d8a02ec02f171206dc02e403b805e157c01d80df068a08a409e82a8807700bc01d855b0abe04fc037822d043e0d2c33d80d10e560af403586110c3202cc2f8898112f104fe01d81330016055c1b1813f0297052c0c083a48297152c0174133805e0d44090c5070a9503861b08510807700bc2ad8e6d128a00bc025855f077203840ba8173007503860258ee5214a166404fc67b0031016e1058000805f467c0174047a572077a017cfb902ae3d94070800f037249cc023867b005e027c0a5805b073e006202dc1571eca49d4939805b032a17ac0998120832b00047378c2b1916085c126809282971bb43a482050031027e0008071013e0b8c617805b24ae1874126834f064a3b941d6874910c62492070c157037249cc7b2802f16360d6438680d5026603440708863276d04ce21591ba81c3016c01b82030f6e03662a18e6c80fb28dc1fa8a18808f055c38792de805f00bc023805b01aa3b1c76a4047808e4ebc03e920c80bb0e940d0404782ae2b240dc402f82ae06e406c80df01c201c4017800f00fa2b24383870f0cf60f2439381330f8201743e481ff008e34e202ec02f00fa01c407080d900de2b2438383c902661f04393800f071e055c0ca814b05c201720cac157097a002c02e413398ee208c111407d869e41c2017c02f275e037c000402f851e16640ab93af00e2036490683590e1a1c1c189807d0e563ee445d8655005d01f61c78321006e218c1e3872703a64022017c221162e0bd40008cef1d32327c0dc8217005e01bc07080d90cd23a2461a8d3d082e01f4126813303290bc600780c30e2610a42c742d197da4b445f442bb8bf60c82152c22518f50a5e38f86d9205a3d8a139c5cf01d9093e12791b480374b8c2e8801a81d303a48ee4185877e012a02fc18509d6017a01ad00f0069075e24e829c839308e439586590392075c140427180a20a92133c1650b99097e319805104121cac4e4834f20222ecc12f918107ee0aec90f844a84bf1cac4e4816502ee162c1a183a50e2d0876a1b8f58843317841f58ebe83d7201468f84f11b5105be24386d9052d047e08f804a82bb1b942ce8712829f3d542188fad0a3a1a241b4871c825b122443e411d815e3c9a040cd8d18fe05740c98f8d1aa901ee32f805e8097258c025865b1f4a4edc1788859202643bc61b404b8102012c7c48963023a04b41688aad13162ad44ee83f5015e4edc0a790ef053a01ea0a7c14f04da099a0a7cc8f1b3e21648099040823b0204025812d14f9020614e89631f12012c040409b8762057c64590131ab5020610a8219042207ac0f784310c163ffc37f407b8c1221c45018aad131629f412f8ab480e70ec44fb406982e605d4431404b92c6004c08e806900c204b402586ef1f1202042e0829d02de43749db8609138201cc04d801880e7258c2ff90dd1382000403986ef1f1202049db8619025a04743938c0102de0344052862707be01ec121814f0f8a4b3c2f88c430f622a144bd406980964edc3778963025a3e2414e81b7043a2af4600817502e60ccc0048069056a0c8210ec1b5036e258c009804b053a497c2ae93b70c321824377811d0e4e17b448891d9001e008c06882730012087413884bf175a17c41718d6706ce259210ec00f0d320872139c963002604742f6872700961bbc488800f0d3206d40db812d053a497c2ae93b7030209cc10ed15122c608747b8833084e7) (ReplayFast.packedGroup 6 0x95c12d828c8037081c07993b909c21b8c09f814f0e4e1c2400d837706fe0c0430d401b81e64ee42708ec7275e053c39380fb01661c240ef8153027e081c82f84350dc60f0400d8309007a090c052812705a204fc1e083030dee04aa0b2c96d12de25dc569896a8257329400082990955049e12c8269031d03b677f8058814301e42c782ba81331bbc0934049829a003c0f980490656262202ccfe3042100ee06f82d2800b00ac983839b0472001400e92e904bd00160528239073600ac78482c301da4a74164824306ca04ac00483930fba1dac3ed8777260e17ec002900d0132037c050400580120164000803b17ee00145fc40999ad202640cb40ed80564c1c9be839b02ca165c089817104723c241e480ed04c504ae015930702ca4df41cd812b0b2e05c4021412b873600ac0288239260e05949be8f09001e0b0c39583c9025603b490f83d9043e02948c24263995e151c13141f3801e07cc0244271806e0022136c02d003a049a0f0c63903c20f4a084c68d05561a1c08442678472418414d838a80fb0d3c1cc8a9d1fda2ecc977807d1769097e106804283ff0cfc08f833f03fe007428d853902720cfc19d80131f7e1ac400e82d501d60334300825483ff005c19f41cb871e072a00ec65f003901ce32f807280c301840ff401b803607fa12bc2f103fd00d601a81fe80bb01740ff425384e207fa092c12503fd010e02181fe809f013c0ff425184be07fa00cc65f0031090614981fe845b18940ff405180a207fa103c20703fd004600881fe845328140ff40bf817e07fa113d39d03fd0896a0b81fe8187030c0ff42238c3e07fa110c5d103fd087e33881fe811b02340ff421d960a07fa00bc01703fd08662e581fe842f33ec0ff4215a73607fa031c06303fd084e30781fe808301040ff42118dae07fa107d3ef03fd082e2c581fe841319340ff42058cbe22ca100d00f03fd07de7d581fe83e3197c57e41ef91fa07fa0f6c96903fd077e25381fe836306c40ff41d7a54607fa0e9cb2303fd073e23881fe83931b840ff41c5893a07fa043c08703fd06de5c981fe83470b640ff4195a80207fa0c8cba903fd062e46b81fe82ff47740ff414fa5c607fa0a5c86703fd051e8f581fe828746e40ff413f9f9207fa09ecfa503fd04ce7e081fe82530d4c0ff41279ec207fa090c5df03fd04762ee81fe821f176c0ff40f38cb607fa074c63503fd036e31981fe8193179c0ff40a18cbe0a9a041c47903fd01ee23b81fe80d319ec0ff406181d22c8a02fc1f726b9007615f829d003a009c1df806920ae01ec02f8a13149e27640648a3280bf00740349057004e0efc03d8061075207fc04180a113aa276c1fa805f07562492050cb0d04c9020e4e88b0d142d01ee00e802700d20efc1d481ff00f6036c050808303e203cc057824681e707fc32582830f5a1d5c3fb885f0566091a050c9d1060e028206dd05701b6285a041c291004e00b43a38609077e0ea40f880831f9a4bd42d9866301e602bc2d38fdf1429020e325884110861fdc3ab811d048d01ee00e8027005a01a43a386190c12415c1df83a903fe284c52789d9015e01ec3d4828f1eb224ca03dc5b324264b4c7ef81db04ce4072035c139048e50940754069803a009c3a280830031007600e806b0055017e0ff8013005a1d1c821805f043a0194587886880bf142c8098437286e01a200ec06b053a07fc00e801300f60a8400082911266254c173805f06b6476c492406b80320adc14e801d26ea0e5c983850b26fa1504988821d086d00760eb801d02d24be200ec2e7005a00740078839056e0e6417981650502084c00c401d85ce0d6c0878cdb0242284c0578c7d016e02e4809806d003a049c0354121a1de31f40578a12821f043c01582ea821f07fc07580fd848e3b0c05d40fb8e0a03ea07bc3b5028503d61da80f481db0e5c0e440e182ea051a063c399041102fe32d8b22816708b41aa409b865a0f1a04ac7230add02460878ca6810f005c187407d8c72076c048407780fa404c03b843680fb019403bc3191c8101ce3208cc31a8a114a033ce4502ea03545e4406180e6308202ec4790ace0b641a2404789da2e4201ccab705bd00a604a87de804f009c01c8fc9141e00a40098a368053009c7e48039146e009c01c896f004e00e47e4804b146611a401480af0c7d00a602584832002467407b805d00c1009e01c8fc9008e019c04d802900ee009c12383f5010e39fc2d985b509ce03b451340778052026c02380391f92009c03b807d1cfd01de04d80391f9201f47e48039008e009c72e806709ce00a402380390dc61d247e48f890096009c03b8001017e454c6cf85511cf901de059820a804f3e2491a84030802009c03b915103fa17c2039ce21040100a60148fc9008e026c01c80131f1209b4039807d1cb9026e7c4826480cf012c7c48a4f008e00e437187490c863f247c4804b04f2094c00983f500ce397404d85b310f6210479887f710ae193c0e780b30cce17dc05784628167182413d827f1bee323c894820e81373a0c07685b505d1019e01c8fc9009609e400986e30e9218247c49235080610048b0802704321c6499082e90b6a019a023c04b04a200e402380131f12090416280870b6616d407681c4810f11a41be888110f500a601c86e3009600a49fd40479f9225e201cc6e30072)) (q (ReplayFast.packedGroup 6 0x1d92016d01326850086045802123d2022c190801d0036008458d929902e600b419f83bf25d2013431180dd00e100b616d808b0642007400d8021244e2c6c94c817102e600b4001806d011e0efc44a82bf015e00c44ce408f82e62c6c913806d02e2050400a82d5057e02b4054808f1a2e303c6ff8cc702360464185912d0219023e126824904fa30148fd8c0c80db2fac1268c6e80430c848c090e30116007400d929903f60794913833f06b606b415f81d505b6023c877806d04920082036c06d18d20674688408f8fbe05246568af724e62f9c126827d1819022e190808b21c60d6c19f818d26860ce2045c321003a00b4079874906420efc19f835b0706058400e801b028203cc88b808b031e04dc992887525a212aa045c43f218d0216372871080e3036c228406f800a0062020d2a5028201bc001801308ca010443a818108aa0b3ca1f86b28083000c03780410a4a004c232801d10ea00243568037010a044c0be81b908aa0b3c03886b2810b055417d406f8006004c232801d0e52419c75d808b02ea05cc0b882cf011e050494c800906421abc831906f0dc60214037408fa53203ba045c4650006004c43a814080df11a462a8bf51255010682c84650d3e479c0378b910bae05cc020406f8006004c8f384950d3e1a5c388806f02e621a40a0406f886a114405884548083457c3a3402f80de0e2400f9271004600bc9b9816923b223c2017c06f0712007c9388023005e022c019402f878e01bc0da83890036042c017933d002601042b08009006e0ae407083d2811747148ec406fa38a0e2400f806f016a035c2b2407f81824ca2037c4370712008c934856280db353458d8d4080834cf429c81750ac500fe05d803f02720104123865d0dd603ac9b5881b209e0332020c03f027202ec0368041037a211c0e14041807e010409c815f017601b403784e9047a16ec193406f803a004c6af8dd30222100c64b8e7f015e0be2036c15f002600740d3824b051601b4244856d0b761b74274807f1d22357c14281050d5d01b60d3830d04c100fe05d87270272010402591bf005e14ec2b1865d007e1394024815f00de42540d3824b00da0a12037c26b058a0ab4036c4890129010609c8041172202ec76180ea80832e4407e81a6807f10dc80980648043353c68b819d18dd006e00b801b030a00fc136802100822c740e44041808606141ad81ff095500860c281c501e602dc77f905b017201c4037806d00420264111403f803609b40798040807b020c01f401b803603cc01e80418ab6018201fc219036d00f605f801b036a03cc01f817e803703cc0bf801b007a03cc02081d2808f159c02b8c628083061c6b8822b276900f600d81c525de318c0e28eff2002159c0a98209002e144200dc1c90006012c0ca874301e61c9c01e801b1ba644ac06d88de8037006c112403d81e605fa00dc01700360654025874300061c9c0bd93e90b5e040c0078003009615640e2924d18021d0c05f88ab033e050c44883c08037000c0bb81790d02023c10b400381e6093c001803d0036446404581750a7a2af494c8171013a03cc023813f014e1d243508040808f000c01e808b02ea027429280c304e1006e001808b02e6006c62882148037000c0458175013a006c0238009006e07bc0dd4047807a006c0238003011605d40b8809d0a4a1c9c06280d08037011c001808b007a05d429e929902e2027400d813f172213b404986ef1892225401b8d4b03a9024e01e853d027e2e4427680470006022c0b9817523d2027400d823f12c202bc9f68c7517de32041268926808f000c045803d02e605d429e8abd253205c404e80e904ea09bc11b8047037603cc624834103d1011e09f81cf05fa0f02001c09d007a022c293852502b614f400d80f30e4e011c1c7817b019e04fc37183a90166079c12180e904ba0964107800302660f042d980c9045e08dc0fe813b0d321c2c19a81170126039c4f689eb13ea27a424387c681cf1c8c1b787d30fae20243c58165035602bc4ce8a17141e039c506409383360dbc3e987d70f1606ac0d280f90a9a30cc6f28093000103e639186f7144a03e451980e7149d033e01e808b0a7a006c079815125a2033c9db8310819f00f404580470a7a149404e80f30e4e1d0c067850b0a5e29d40f38341033d033e01e808b003605449688b910a7a13b469a40c38d5e0f02023c01b007a14f404585250186033c3578abb02a24b440238d34819f027413840c3813a006c37182710167003c061871100da082a04ec169011700f404583e7019e14f400d814b013a2e4419f80fb016643c488740fba1de400471c409d819e006c9598eba811700f429e80cf003603cc39380db040e10d40458ebb02da1a5c356869f256604f45c880b307824a649138911066a45fc0e3809d032207f2045c0f30e4e036c04540cf840e036c079872701f6022c06740fba23208b2067c141003603cc05980cf216e080401b80db086a05b40f38008819f318c01e8be31d7502ce01e853d003613b456d40998dd6033a01ec03d23cd01060918270807b03cc01e84350e9d00f60208173007a05a40b18167042a03cc628818b261e188c8e5823b22fd01060a78b910036282a01ec03d0132142a01ec0f32771006e0798727277213847108ec70dc64ebc10384350036075c0d88041053e) (ReplayFast.packedGroup 6 0x150c5ae802d00220de41e3401180060024000854316ba36bca0a814117be282c024802926660082000c0030a86004c8778001006603740a4851f005d0006001854321de000c0188013078e0f240028011244e0004108800901ba0de447840318006004c1e483c7000a0044913800100120de4478814715f100b600185431aca004c6d78193193e44a477f8059200201c2008c013073200b402880111786489c017c1b90422051a00ec013003a0e641f38250803b007400cc003056a003c0788545078e00648028f04803b000c457801d0057000c1e3401d8006036200dc0031651006600183e72245002e374810f0d8208a414a800b0e25000e075801b003200c40098003003a0b5c09c82dd04aa02ec0e782e5048e119c15f401b805e006437b80050026095400d81bf00620afc0af8fd910423e0440d8825100614cc35a83b1096a3c7c309838f0212075200cc0190dde004c018801b00060cf409c80eb05b61c84244803504020efc05d81bf0d6a00ac258816b03aa091c9d5843107a2207440d82bf09de06a4122856d0da20b32015c013003600ac10e40358062004c001801b027203ac19e825502be2bc47ec81d51036208440188251f02004c00d803501761ad40df8255000604e415f90b91d460e3c084401985aa004c00d80030032073c09c8721067a03ac16d82e5048e0afc7de8431114100660098003027203ac0188019002614cc05d86d5011a0cfc01f881f1f7a091a01fc013003621dc42e40198376004c001813900260954158814f039e000c17680310036057c01f80bd064203ac8568221091204b440d82330032073201fc15f0562004c09f83a900620db43eb881f1fb203aa018c01300360502005c01302b2002c0188429007d00c6005803100260564212803f802e1432018c0132506084c092400b80260564005928309c2450496c805d00d100be0098003027100ae0018540804f004c00b814f067a14fa00ec013005a00aa00cc9970dbd004e00c8139003a03340098203005e3d8c4418f4d0061006600e80cd0026080c01781411ec6221440486d901d6006418e8ec4803300fc00e802f00260114172856b0dca1ca406682031ec6220c75780eb090e1ae414b82ab003214ac832861b02b61edc00780268033004c101801d019a00bc0a08f63007e01141828887106a010424a8b7b26524c3400c40458dca1b0469b85cf1f9e350c388402f803a00fc0298139005e15ac2b682e504ca1b0431c8ccd0b9e1b941f6904900da3d4402f850900fd00be0298139005e07541238013040600740668647009a0ffc02282da809b09540b780ea805f014c09c8013003a033401f82c9009a0b6c0e8820307ce1edc007802f086a419c98680a5268a026c02a847b2002108c2ae808103ea02840ae40538026007401f805300d601cc1cc82b7019a122c10186d900ee0cdc993815b00dd01de06383990e5603fc5da81e100f901ce00e80cd0916004c10186d904aa1edc0af806f9032091a035c053003a033400982030c8e110412a83af01ee10bc16a8055873e2f0c0ee84fa80a700740668013040607540d7825508820062026c013040600740668247008b011415f404b9f3a0992018c33d0651007600c8013003a04e48e2848f0e5200fc37382032322029421a918f20ce09543db807302b62c54102866d11063abc01380530122063a013c25503aa00dc80a401d8026080c00e814101d6110412393d104a9007607580130406145c18580f504aa0e6c13382b70026080c28b830b01ea00ac12a4013803a009c16d862b0026027a013c02700620752020c5b300ed00c6009801d03c60c1404f4027807e009c08f8013028201ac15f4027803a095415780eb002604e4013804b009a091c1d485f9216a4daa013c247019a03ac00983490271004e07582bf007e091c01383a90062050400e92a5019a004c02082550e4608d405783c1216e075401b86bd055e218440387d504ca1eac13983f905120b9418285b300aa0c5201fc0bb00de03ac00c82bf014a190401f8031086a4a940df84e1048e07c47c3403f80de007401f825480df021403780cc810b03ac05d8085037e050410186cf011222144128f73159a1dec2d9826505ca03f409c918f2322058c0b380e507b6116406881f903b102264178246810b02ec10193e700de033444191c50272091c7578f4d057e0064002858104a901be101806f01d602ec75b886d10fe3d04123406f81d602ec10185bf0b760b941328085172201bc05d84e9090e080c367871f04aa039400c86f3014a078c15f88af1e7207544428883055e1ce410d904f1d5e3c7c1c78bd118e64b1a042c0bb0b7e0b9407584e9090e12c435a86cf0e3e15247b184e1110a22245e888650eaa0aac09c801903c64f9415f81d5006e2bcc12a40778b36091a036c6c10109013e06684e701d5013604f80318a7200ba016c04f000900060008543193e00b40838030805b226c6f08089057d0086010802d06420cb4026833b00da01dc000889b057e150c6f08c9f011347ec0d940778282445c9138543119210dc5058c9f01c600a44f38d6e80db0c84010802d065a013419f82bd06760d748fa838500da361c3d793c5065d01b6190800100de226c0f685431ac63782026d38716360d6c018c54300ee2d72016c021064200b48f492710112))) (q (q (ReplayFast.packedGroup 5 0x14041915f02fd001e0098001000a001c30b817e800f004c00080151b0e0014008817f0026000410b8009116206042b48565000e159a00ac0130002001404180688023004c0418000800f131c9538014800b002c00380cd0026000400886cf0d6e1bdc2d9824727e6221c4428b65104a1bf42728019000a0b6c86582e5023a04842a581c8803300040088247238a04e436793f311063d3412a936b01d5004605d8013002e0002003c4b10592001c068801100260004395808301b64e64196816920ca44a40c086970d3e011a008c0130002005404340078002004c04184b120aa419c00a82408003000400880068003006c0ea83e704aa0004005802102b6006416a8097057d008600980eb003607541f382550002002c0a0918f23ce033402782bf04421b647f38247022a099200dc02104860b2400d80d080430b6c164800b07fe00dc12a82af06d60afa00ec013056e010c1cc820d0039007e28b82f7091206f2001c003064500760019326802b000c2a340118006150a005c0030405001e0a080071192282c800800b086e10a40a6850c8017000400981290282001c4648a0b2002035421b8131098207cc0128d59067a00a464c40078002002c0038c5101ba3e7c38d40078002001c009814100d202ac0ab820a8017001c00080130252050400580dd23b201a435580aa80170004013800b0712007c93880148017001c000801300223ee485b800b00f6032c82c400b80260844010852c800f00040058027028200040118a0b01aa002c003801d1dfe0cf464c8101100a07ac78e8029833235ba011c0df0a3e432426d400b800e000c00080130312002c9878b2900c6007409a4007800205040088389003e008c7bb8007025e0056001803320e623c2003c0031e1a0514001930f0dce3c340038169006e0f140334011867a3a52000c003000200442a284b100520f9c47183c51dca00b494c906f005e322c018816302ea05c40b9801505f633846158d2d05720b1c47540318006151495685ed09ae034a017c003002647a407692ac805b000c0008013005a03b406d8d190e7500b600180110a8a000401483e711c63b941e2802d028100a600180010e76000c0148011000205040b48167078e22bc05c802d80b600e2014c001005200860b4817504e100460008011005a3c34008907100420502016c01302d205d40b990eb00120e2401b82b9178a076c0314011800600040088b5d005205a41e3402980061cec000401180021ca400981411dfe016400880650a621a5c34f848f00ae00862768e908023050480592d11a11000600180110002150c0a0802d25a22322008c0030002) (ReplayFast.packedGroup 3 0x5c00280a302f605cc0bb8043039206ec0d180068007001400180010026036c04193ff002e003c10b84550c1a10cc109824104220d1c213822b0a9607240c386770019000e00080130016091c32980030272005c05d86cf000a02940518009202e0952004c0130732094c80e40038002004c002800f07ce089c12a8247225200ac00182bf1d9200040098729238a089c75d818303021a7c6da80570391001e0d08c48800b07540008013000e0b240e58017000a002c008800905b602ec09c82bf04621b3c86188870f561fd400a8069051e0a24123401588ca41e4123401180160ef415f4007800e002605280010026)) (q (ReplayFast.packedGroup 2 0x2940518009000e01e403a81c100d1002600080130106068c0048427265e0182004c0010026020c96a806880070004009800b01b6020c9ff8017000a003c123800300124e6410b84550c1a04e42198213048208441a385b3084e08ac2a58043039206ec272884d0cee1e84066801f0095002600080130006) (q (ReplayFast.packedGroup 1 0x740dd40038002004c041801700060e3c002800f056a2f0c003821722be183401e8241042200ec33b81f6800f0004009800500060e3c5e182b50106) (ReplayFast.packedGroup 0 0x26000400280170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28963 : (runProg 6 (evenMask 217) (s28963,get4 s28963 0) p28963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h62 h64 h78 h79 h87 h96 h102 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28963 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z968 u87 87),(R Z5557 u62 62),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1816 u103 103),Z6787,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),Z7641,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3881,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5732 u103 103),Z1146,Z1146⟩,⟨Z2076,Z6996,Z2076,Z2076⟩,⟨(R u57 Z2919 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4651,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z6122,Z1340,Z1340⟩,⟨Z2274,Z7193,Z2274,Z2274⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R Z5263 u87 87) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1485,Z6486,Z1485,Z1485⟩,⟨Z2585,Z7436,Z2585,Z2585⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z7688,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4246 u62 62) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5777 u62 62) u106 106),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2145,(R (R Z7036 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z2938 121)⟩,⟨⟨Z517,(R (R Z5071 u62 62) u87 87),Z517,Z517⟩,⟨Z1377,Z6226,Z1377,Z1377⟩,⟨(R Z2321 u47 47),(R (R Z7247 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z719 15),(R (R Z5343 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1544,(R (R Z6566 u64 64) u128 128),Z1544,Z1544⟩,⟨Z2646,(R (R Z7478 u64 64) u128 128),Z2646,Z2646⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z5626 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u102 Z1957 102),Z6905,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4416 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R Z5841 u62 62),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z7089,Z2219,Z2219⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z563 4),(R Z5140 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,Z6318,Z1409,Z1409⟩,⟨(R (R Z2449 u79 79) u103 103),Z7293,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z840 65),Z5399,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z6652 u64 64) u128 128),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2679,Z7513,Z2679,Z2679⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5642 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2002 u47 47),Z6940,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2875,(R (R Z7786 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4457 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,Z6054,Z1317,Z1317⟩,⟨Z2240,(R (R Z7144 u64 64) u128 128),Z2240,Z2240⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5209 u32 32) u87 87) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1445 u96 96),(R Z6386 u110 110),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7392 u47 47) u110 110),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3355⟩,⟨⟨Z905,(R (R (R Z5441 u32 32) u62 62) u96 96),Z905,Z905⟩,⟨Z1726,(R (R Z6710 u64 64) u128 128),Z1726,Z1726⟩,⟨Z2706,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2706,Z2706⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z5582 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6801,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z5741 u62 62) u103 103),Z1153,Z1153⟩,⟨(R u57 Z2089 57),(R Z7006 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,(R Z4668 u62 62),Z440,Z440⟩,⟨Z1349,Z6150,Z1349,Z1349⟩,⟨Z2287,Z7197,Z2287,Z2287⟩,Z3092⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5283 u62 62) u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1497,Z6514,Z1497,Z1497⟩,⟨Z2601,Z7442,Z2601,Z2601⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z6852 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z7695,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4271 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1234 u96 96),(R Z5783 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2154,(R (R Z7052 u64 64) u128 128),Z2154,Z2154⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z541 u79 79),Z5111,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1384,Z6246,Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z7260,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5348 u32 32) u96 96),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1553,(R (R Z6597 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2659,(R (R Z7483 u47 47) u110 110),Z2659,Z2659⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R (R Z5630 u32 32) u62 62) u96 96),Z1087,Z1087⟩,⟨(R u102 Z1969 102),(R Z6913 u110 110),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2809 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5858 u62 62),Z1288,Z1288⟩,⟨Z2223,Z7108,Z2223,Z2223⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z5155 u62 62) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),(R Z6334 u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z7304 u47 47),Z2454,Z2454⟩,(R Z3259 u128 128)⟩,⟨⟨Z859,Z5412,Z859,Z859⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z6670 u64 64) u128 128),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2684,(R (R Z7521 u64 64) u128 128),Z2684,Z2684⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5647 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2038,Z6948,Z2038,Z2038⟩,⟨Z2882,(R (R Z7791 u47 47) u110 110),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4461 u32 32) u62 62) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,Z6081,Z1325,Z1325⟩,⟨Z2245,(R (R Z7166 u64 64) u128 128),Z2245,Z2245⟩,(R u121 Z3029 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z5233 u62 62) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1455,Z6406,Z1455,Z1455⟩,⟨Z2507,Z7398,Z2507,Z2507⟩,Z3375⟩,⟨⟨Z914,(R (R (R Z5510 u32 32) u96 96) u103 103),Z914,Z914⟩,⟨(R Z1738 u38 38),Z6719,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2713,(R (R Z7577 u64 64) u128 128),Z2713,Z2713⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6820,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7675 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z3923 u32 32) u96 96),Z228,Z228⟩,⟨Z1186,(R (R Z5759 u62 62) u106 106),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4704 u62 62),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1367,Z6174,Z1367,Z1367⟩,⟨(R Z2292 u106 106),Z7204,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u15 Z706 15),(R (R Z5301 u62 62) u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1505,(R (R Z6530 u64 64) u128 128),Z1505,Z1505⟩,⟨Z2608,Z7456,Z2608,Z2608⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R (R Z6877 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z304,Z4291,Z304,Z304⟩,⟨(R u57 Z1248 57),(R Z5812 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7074,Z2189,Z2189⟩,Z2946⟩,⟨⟨Z546,(R (R Z5119 u32 32) u96 96),Z546,Z546⟩,⟨Z1389,(R Z6278 u110 110),Z1389,Z1389⟩,⟨Z2347,(R (R Z7282 u64 64) u128 128),Z2347,Z2347⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u15 Z767 15),(R Z5365 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1567 15),(R Z6614 u110 110),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2665,(R (R Z7488 u64 64) u128 128),Z2665,Z2665⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,(R (R Z5634 u32 32) u96 96),Z1093,Z1093⟩,⟨(R (R u102 Z1974 102) u110 110),Z6921,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2819 53),(R Z7760 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4438 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,Z5990,Z1300,Z1300⟩,⟨Z2228,(R Z7124 u110 110),Z2228,Z2228⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z586 68),Z5179,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1429,(R (R Z6348 u64 64) u128 128),Z1429,Z1429⟩,⟨Z2472,(R (R Z7342 u64 64) u128 128),Z2472,Z2472⟩,Z3325⟩,⟨⟨Z887,(R (R (R Z5432 u32 32) u96 96) u103 103),Z887,Z887⟩,⟨(R u65 Z1692 65),(R (R Z6685 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2697,(R Z7527 u110 110),Z2697,Z2697⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z5651 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2053 u38 38),Z6973,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2904,(R Z7799 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z401 1),(R Z4536 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1330,Z6094,Z1330,Z1330⟩,⟨Z2258,(R (R Z7172 u64 64) u128 128),Z2258,Z2258⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5239 u32 32) u87 87) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,Z6442,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7415,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3382⟩,⟨⟨Z935,(R (R Z5514 u32 32) u96 96),Z935,Z935⟩,⟨(R Z1762 u106 106),(R (R Z6730 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2717,(R (R Z7596 u64 64) u128 128),Z2717,Z2717⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6831,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R (R Z7682 u47 47) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z4202 u32 32) u87 87) u96 96),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R Z5773 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2131 u106 106),(R (R Z7031 u47 47) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4727,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1373,Z6194,Z1373,Z1373⟩,⟨(R Z2316 u47 47),Z7229,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u15 Z711 15),(R (R Z5314 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1532 78),(R Z6554 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2634,Z7466,Z2634,Z2634⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R (R Z6900 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7726 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4344,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1270 121),(R Z5833 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R (R Z7081 u64 64) u128 128),Z2213,Z2213⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z5123 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,Z6298,Z1393,Z1393⟩,⟨Z2430,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2430,Z2430⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5379 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1571,Z6634,Z1571,Z1571⟩,⟨Z2670,Z7507,Z2670,Z2670⟩,Z3560⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,(R (R Z5638 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1990,Z6933,Z1990,Z1990⟩,⟨(R u117 Z2833 117),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4448 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,Z6034,Z1311,Z1311⟩,⟨Z2236,Z7131,Z2236,Z2236⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z592 68),(R Z5188 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z6364,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2485,Z7365,Z2485,Z2485⟩,Z3341⟩,⟨⟨Z897,(R (R Z5436 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1703 65),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2701,(R (R Z7551 u64 64) u128 128),Z2701,Z2701⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R (R Z5723 u62 62) u103 103),Z1128,Z1128⟩,⟨(R u102 Z2070 102),(R (R Z6981 u64 64) u128 128),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2909 u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4584 u62 62) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z6106,Z1336,Z1336⟩,⟨Z2266,(R Z7184 u110 110),Z2266,Z2266⟩,Z3061⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5243 u32 32) u87 87) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1476,Z6466,Z1476,Z1476⟩,⟨Z2576,Z7425,Z2576,Z2576⟩,Z3417⟩,⟨⟨Z958,(R (R Z5518 u32 32) u96 96),Z958,Z958⟩,⟨Z1805,(R (R Z6763 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u87 87),Z5562,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1817 u103 103),(R (R Z6792 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1150,(R Z5733 u103 103),Z1150,Z1150⟩,⟨(R Z2081 u103 103),(R (R Z7000 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2920 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4655,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z6126,Z1341,Z1341⟩,⟨Z2276,Z7194,Z2276,Z2276⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z695 78),(R (R Z5264 u87 87) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1487,(R (R Z6490 u64 64) u128 128),Z1487,Z1487⟩,⟨Z2598,Z7438,Z2598,Z2598⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6839,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z7691,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z4248 u62 62) u87 87),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1231 u87 87),(R Z5779 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2147,Z7038,Z2147,Z2147⟩,(R u121 Z2939 121)⟩,⟨⟨Z529,(R (R Z5075 u32 32) u96 96),Z529,Z529⟩,⟨Z1378,(R (R Z6229 u64 64) u128 128),Z1378,Z1378⟩,⟨Z2332,Z7248,Z2332,Z2332⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z722 15),(R (R Z5344 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1545 78),(R (R Z6567 u64 64) u128 128),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2648,(R Z7479 u110 110),Z2648,Z2648⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z5627 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u102 Z1962 102),Z6906,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,(R (R Z7732 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5843,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z7093,Z2220,Z2220⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z564 4),(R Z5144 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z6322,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7296,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3256⟩,⟨⟨(R u65 Z843 65),Z5405,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6654,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2680,Z7516,Z2680,Z2680⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R Z5643 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2003 u47 47),(R Z6942 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2878,(R Z7787 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4458 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,Z6062,Z1319,Z1319⟩,⟨Z2241,(R (R Z7151 u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z5220 u62 62) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1446 u96 96),Z6394,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R (R Z7394 u64 64) u110 110) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3357⟩,⟨⟨Z908,(R (R Z5442 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1734 u38 38),(R (R Z6712 u64 64) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2707,(R (R Z7566 u64 64) u128 128),Z2707,Z2707⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z5583,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R Z5745 u62 62) u103 103),Z1154,Z1154⟩,⟨(R u57 Z2095 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4676,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R Z6154 u110 110),Z1358,Z1358⟩,⟨(R Z2289 u106 106),(R Z7198 u110 110),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3093⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5288 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1498,(R Z6517 u110 110),Z1498,Z1498⟩,⟨Z2602,(R (R Z7443 u64 64) u128 128),Z2602,Z2602⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u68 Z1015 68),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4272 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1235,(R (R Z5786 u62 62) u106 106),Z1235,Z1235⟩,⟨Z2157,(R (R Z7067 u64 64) u128 128),Z2157,Z2157⟩,(R u121 Z2943 121)⟩,⟨⟨Z543,(R (R (R Z5116 u32 32) u96 96) u103 103),Z543,Z543⟩,⟨Z1386,Z6254,Z1386,Z1386⟩,⟨(R Z2344 u110 110),(R Z7262 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5349 u32 32) u96 96),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1564,(R (R Z6598 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2660,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2660,Z2660⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3805,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z5631 u32 32) u96 96),Z1088,Z1088⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6914 u47 47),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2810 53),(R Z7751 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,(R Z5864 u62 62),Z1290,Z1290⟩,⟨Z2224,(R (R Z7117 u64 64) u128 128),Z2224,Z2224⟩,(R Z2998 u106 106)⟩,⟨⟨(R u68 Z580 68),(R Z5170 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1422,(R Z6338 u47 47),Z1422,Z1422⟩,⟨Z2465,(R (R Z7306 u64 64) u128 128),Z2465,Z2465⟩,(R Z3260 u128 128)⟩,⟨⟨Z864,Z5414,Z864,Z864⟩,⟨Z1659,(R (R Z6672 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2689,Z7522,Z2689,Z2689⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R (R Z5648 u32 32) u62 62) u96 96),Z1119,Z1119⟩,⟨Z2039,(R (R Z6958 u64 64) u128 128),Z2039,Z2039⟩,⟨(R Z2883 u64 64),(R (R (R Z7793 u64 64) u110 110) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4462 u32 32) u62 62) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1326,Z6082,Z1326,Z1326⟩,⟨Z2248,(R (R Z7167 u47 47) u110 110),Z2248,Z2248⟩,(R u121 Z3036 121)⟩,⟨⟨Z644,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z644,Z644⟩,⟨Z1469,Z6416,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7409,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3376⟩,⟨⟨Z915,(R (R (R Z5511 u32 32) u96 96) u106 106),Z915,Z915⟩,⟨Z1741,Z6720,Z1741,Z1741⟩,⟨Z2714,(R Z7584 u110 110),Z2714,Z2714⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6823,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4138 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1189,(R (R Z5766 u62 62) u106 106),Z1189,Z1189⟩,⟨(R u121 Z2125 121),(R Z7027 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R (R Z7848 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4713 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1368,Z6178,Z1368,Z1368⟩,⟨Z2293,Z7220,Z2293,Z2293⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z707 15),(R (R Z5305 u62 62) u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6534,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2610,(R Z7458 u47 47),Z2610,Z2610⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5618 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7715 u47 47),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4303,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1256,(R Z5821 u62 62),Z1256,Z1256⟩,⟨Z2198,Z7076,Z2198,Z2198⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5120 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,Z6286,Z1390,Z1390⟩,⟨Z2349,(R Z7284 u47 47),Z2349,Z2349⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5369 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1568,(R (R Z6626 u64 64) u128 128),Z1568,Z1568⟩,⟨Z2666,Z7501,Z2666,Z2666⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R (R Z5635 u32 32) u96 96),Z1098,Z1098⟩,⟨(R (R u102 Z1975 102) u110 110),Z6923,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2820 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4440 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨Z2232,Z7126,Z2232,Z2232⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z587 68),Z5182,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1430,Z6354,Z1430,Z1430⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7352 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3331⟩,⟨⟨Z888,(R (R (R Z5433 u32 32) u96 96) u106 106),Z888,Z888⟩,⟨(R u65 Z1694 65),(R (R Z6686 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,Z7529,Z2698,Z2698⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R (R Z5652 u32 32) u62 62) u96 96),Z1125,Z1125⟩,⟨(R Z2056 u38 38),Z6976,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2906 u128 128),(R (R Z7802 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4548 u62 62) u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1331,(R (R Z6098 u64 64) u128 128),Z1331,Z1331⟩,⟨Z2259,Z7173,Z2259,Z2259⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5240 u32 32) u87 87) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,(R (R Z6448 u64 64) u128 128),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7417,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3412⟩,⟨⟨Z938,(R (R Z5515 u32 32) u96 96),Z938,Z938⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,⟨Z2718,(R Z7602 u47 47),Z2718,Z2718⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6832,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4203 u32 32) u87 87) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1221,(R Z5774 u106 106),Z1221,Z1221⟩,⟨Z2137,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2137,Z2137⟩,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z505 15),(R Z4732 u62 62),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1374,Z6206,Z1374,Z1374⟩,⟨(R Z2318 u47 47),(R Z7235 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z713 15),(R (R Z5327 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1534 78),(R Z6558 u47 47),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,(R (R Z7467 u64 64) u128 128),Z2635,Z2635⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5623 u32 32) u62 62) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z6901,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R (R Z7727 u47 47) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R Z4364 u62 62),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5837 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),Z7083,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z5124 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z6302,Z1394,Z1394⟩,⟨Z2433,(R Z7290 u47 47),Z2433,Z2433⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5380 u62 62) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1572 15),(R Z6642 u47 47),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2671,(R Z7508 u110 110),Z2671,Z2671⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5639 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1996,Z6934,Z1996,Z1996⟩,⟨(R u117 Z2834 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4452 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,Z6042,Z1313,Z1313⟩,⟨Z2237,Z7132,Z2237,Z2237⟩,(R u57 Z3012 57)⟩,⟨⟨Z599,(R (R (R Z5195 u32 32) u87 87) u96 96),Z599,Z599⟩,⟨(R Z1442 u96 96),Z6374,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2487,(R (R Z7369 u64 64) u128 128),Z2487,Z2487⟩,Z3351⟩,⟨⟨Z899,(R (R Z5438 u32 32) u96 96),Z899,Z899⟩,⟨Z1706,(R Z6702 u47 47),Z1706,Z1706⟩,⟨Z2703,(R (R Z7556 u64 64) u128 128),Z2703,Z2703⟩,Z3601⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1134,(R Z5726 u103 103),Z1134,Z1134⟩,⟨(R u102 Z2071 102),(R Z6989 u47 47),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2910 u128 128),(R (R Z7817 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4599,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z6110,Z1337,Z1337⟩,⟨Z2267,(R (R Z7187 u64 64) u128 128),Z2267,Z2267⟩,Z3072⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5244 u32 32) u87 87) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1479,Z6470,Z1479,Z1479⟩,⟨Z2581,Z7428,Z2581,Z2581⟩,Z3418⟩,⟨⟨(R Z964 u87 87),(R (R (R Z5519 u32 32) u62 62) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1813 u103 103),Z6780,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2726 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R Z5564 u62 62),Z970,Z970⟩,⟨Z1818,Z6795,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7643,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R Z5734 u103 103),Z1151,Z1151⟩,⟨Z2083,Z7002,Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4657,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z6130,Z1346,Z1346⟩,⟨Z2278,Z7195,Z2278,Z2278⟩,Z3086⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5266 u62 62) u87 87) u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,(R (R Z6492 u64 64) u128 128),Z1495,Z1495⟩,⟨Z2599,(R Z7440 u110 110),Z2599,Z2599⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6843,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z7692,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z4262 u32 32) u96 96),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5780 u106 106),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2149,Z7042,Z2149,Z2149⟩,(R u121 Z2940 121)⟩,⟨⟨Z535,(R (R Z5089 u32 32) u96 96),Z535,Z535⟩,⟨Z1379,Z6234,Z1379,Z1379⟩,⟨Z2334,(R Z7254 u47 47),Z2334,Z2334⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5345 u32 32) u96 96),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u78 Z1546 78),(R (R Z6568 u64 64) u128 128),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2649,(R Z7480 u47 47),Z2649,Z2649⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,(R (R Z5628 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u102 Z1963 102),Z6908,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2807 53),(R Z7738 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5848 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R (R Z7094 u64 64) u128 128),Z2221,Z2221⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z5146 u62 62) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,Z6326,Z1418,Z1418⟩,⟨(R (R Z2452 u79 79) u103 103),Z7298,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3257⟩,⟨⟨(R u65 Z845 65),Z5407,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6658 u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2681,(R Z7518 u110 110),Z2681,Z2681⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5644 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2030,(R Z6943 u47 47),Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z7788 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4459 u32 32) u96 96),Z387,Z387⟩,⟨Z1320,Z6074,Z1320,Z1320⟩,⟨Z2242,(R (R Z7162 u64 64) u128 128),Z2242,Z2242⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5222 u32 32) u87 87) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,(R (R Z6400 u64 64) u128 128),Z1447,Z1447⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3359⟩,⟨⟨Z911,(R (R Z5462 u62 62) u103 103),Z911,Z911⟩,⟨(R Z1735 u38 38),Z6716,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2709,Z7567,Z2709,Z2709⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6807,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3910,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R (R Z5748 u62 62) u103 103),Z1155,Z1155⟩,⟨(R u57 Z2102 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R (R Z7843 u47 47) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4683,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,Z6162,Z1363,Z1363⟩,⟨(R Z2290 u106 106),(R Z7199 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3094⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5290 u62 62) u87 87),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1499,(R Z6518 u110 110),Z1499,Z1499⟩,⟨Z2606,Z7444,Z2606,Z2606⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7701 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4275 u106 106),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u57 Z1239 57),Z5792,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z7069,Z2159,Z2159⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,Z6270,Z1387,Z1387⟩,⟨(R Z2345 u110 110),(R (R Z7264 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z758,(R (R (R Z5350 u32 32) u62 62) u96 96),Z758,Z758⟩,⟨(R u15 Z1565 15),(R (R Z6600 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2661,(R Z7486 u47 47),Z2661,Z2661⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R (R Z5632 u32 32) u96 96),Z1090,Z1090⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6916 u64 64) u128 128),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1291,Z5954,Z1291,Z1291⟩,⟨Z2225,Z7119,Z2225,Z2225⟩,Z2999⟩,⟨⟨(R u68 Z581 68),Z5174,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1423,Z6342,Z1423,Z1423⟩,⟨Z2467,Z7309,Z2467,Z2467⟩,(R Z3261 u128 128)⟩,⟨⟨Z882,(R (R Z5418 u32 32) u96 96),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z6674 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2693,Z7525,Z2693,Z2693⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R (R Z5649 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2040,(R (R Z6970 u64 64) u128 128),Z2040,Z2040⟩,⟨Z2895,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4463 u32 32) u62 62) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1328,(R Z6086 u110 110),Z1328,Z1328⟩,⟨Z2254,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2254,Z2254⟩,(R u121 Z3037 121)⟩,⟨⟨Z645,(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),Z645,Z645⟩,⟨Z1470,Z6422,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7410 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3378⟩,⟨⟨Z916,(R (R Z5512 u32 32) u96 96),Z916,Z916⟩,⟨(R u102 Z1744 102),Z6725,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2715,Z7586,Z2715,Z2715⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z6824,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z7679 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4140 u32 32) u96 96),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),(R Z5768 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R Z7028 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4714 u62 62),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,Z6182,Z1370,Z1370⟩,⟨(R Z2294 u106 106),(R (R Z7226 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z5308 u62 62) u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6542,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2611,(R (R Z7460 u64 64) u128 128),Z2611,Z2611⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5619 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2783 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4320 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),Z5828,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u47 47),Z7077,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5121 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R (R Z6290 u64 64) u128 128),Z1391,Z1391⟩,⟨(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R Z7286 u64 64) u128 128),(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R (R Z2372 u14 14) u38 38) u62 62)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z797 78),(R (R Z5371 u62 62) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u15 Z1569 15),(R (R Z6628 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2667,Z7502,Z2667,Z2667⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R (R Z5636 u32 32) u62 62) u96 96),Z1101,Z1101⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6928 u110 110),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2821 53),(R (R Z7763 u47 47) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4442 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z6028 u64 64) u128 128),Z1305,Z1305⟩,⟨Z2233,(R (R Z7127 u64 64) u128 128),Z2233,Z2233⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z589 68),Z5183,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,Z6358,Z1435,Z1435⟩,⟨(R (R Z2477 u47 47) u64 64),Z7353,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3337⟩,⟨⟨Z892,(R (R Z5434 u32 32) u96 96),Z892,Z892⟩,⟨(R u65 Z1698 65),(R Z6694 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R (R Z7530 u64 64) u128 128),Z2699,Z2699⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z5710 u103 103) u106 106),Z1126,Z1126⟩,⟨(R u102 Z2067 102),Z6977,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2907 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,(R (R Z6100 u64 64) u128 128),Z1334,Z1334⟩,⟨Z2261,Z7177,Z2261,Z2261⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5241 u32 32) u87 87) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1474,Z6450,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7421,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3413⟩,⟨⟨Z940,(R (R Z5516 u32 32) u96 96),Z940,Z940⟩,⟨Z1782,Z6734,Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z5606 u32 32) u62 62) u96 96) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z6834,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R (R (R Z4204 u32 32) u87 87) u96 96),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1224,(R Z5775 u106 106),Z1224,Z1224⟩,⟨Z2138,(R Z7034 u47 47),Z2138,Z2138⟩,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z506 15),(R (R (R Z5060 u32 32) u87 87) u96 96),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1375,Z6210,Z1375,Z1375⟩,⟨(R Z2319 u47 47),(R (R Z7237 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3105⟩,⟨⟨(R u15 Z716 15),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1536 78),Z6562,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,Z7472,Z2639,Z2639⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1951 102),Z6902,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7728 u110 110),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4370 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z5838,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,Z7086,Z2216,Z2216⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5125 u32 32) u62 62) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,Z6306,Z1398,Z1398⟩,⟨Z2439,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2439,Z2439⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u1 Z819 1),(R Z5381 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1573 15),Z6646,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2672,Z7510,Z2672,Z2672⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1107,(R (R Z5640 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1998 u47 47),Z6935,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),(R (R Z7781 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4454 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,Z6046,Z1315,Z1315⟩,⟨Z2238,Z7135,Z2238,Z2238⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z614 15),(R (R Z5198 u87 87) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1443 u96 96),Z6378,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2489,(R (R Z7387 u64 64) u128 128),Z2489,Z2489⟩,Z3352⟩,⟨⟨Z901,(R (R Z5439 u32 32) u96 96),Z901,Z901⟩,⟨Z1712,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1712,Z1712⟩,⟨Z2704,(R (R Z7560 u64 64) u128 128),Z2704,Z2704⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R Z5728 u103 103),Z1135,Z1135⟩,⟨(R u102 Z2072 102),(R (R Z6991 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2911 u128 128),(R (R Z7822 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4616 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z6114,Z1338,Z1338⟩,⟨Z2268,Z7190,Z2268,Z2268⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z689 78),(R (R (R (R Z5245 u32 32) u62 62) u87 87) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1481,Z6474,Z1481,Z1481⟩,⟨Z2582,(R Z7431 u47 47),Z2582,Z2582⟩,Z3420⟩,⟨⟨(R Z966 u87 87),(R (R Z5520 u32 32) u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1814 u103 103),Z6781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z7633,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5570 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6797,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7647,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1152,(R (R Z5736 u62 62) u103 103),Z1152,Z1152⟩,⟨(R u57 Z2086 57),Z7004,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4659,Z436,Z436⟩,⟨Z1347,Z6142,Z1347,Z1347⟩,⟨Z2285,Z7196,Z2285,Z2285⟩,Z3088⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5275 u62 62) u87 87) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1496,Z6494,Z1496,Z1496⟩,⟨Z2600,(R Z7441 u47 47),Z2600,Z2600⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R Z6847 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7693 u110 110),Z2753,Z2753⟩⟩,⟨⟨Z281,(R (R Z4264 u32 32) u96 96),Z281,Z281⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5781 u62 62) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2151,Z7048,Z2151,Z2151⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z540 u79 79),(R (R Z5102 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1381,Z6238,Z1381,Z1381⟩,⟨Z2336,(R (R Z7256 u64 64) u128 128),Z2336,Z2336⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5346 u32 32) u96 96),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1548 u96 96),Z6581,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,(R (R Z7482 u64 64) u128 128),Z2658,Z2658⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R (R Z5629 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u102 Z1966 102),Z6910,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2808 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,(R Z5852 u62 62),Z1282,Z1282⟩,⟨Z2222,Z7107,Z2222,Z2222⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z574 68),(R Z5153 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),Z6330,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7303 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6666,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2683,Z7520,Z2683,Z2683⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R (R (R Z5645 u32 32) u62 62) u96 96),Z1117,Z1117⟩,⟨Z2035,(R (R Z6945 u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2881 u64 64),(R (R Z7790 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4460 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z6078,Z1322,Z1322⟩,⟨Z2243,(R Z7163 u110 110),Z2243,Z2243⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z5224 u87 87) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1450,Z6402,Z1450,Z1450⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3373⟩,⟨⟨Z913,(R Z5501 u62 62),Z913,Z913⟩,⟨Z1736,Z6717,Z1736,Z1736⟩,⟨Z2710,Z7576,Z2710,Z2710⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6818,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3914,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5755 u106 106),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4703 u62 62),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R (R Z6166 u64 64) u128 128),Z1364,Z1364⟩,⟨(R Z2291 u106 106),(R (R Z7201 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3098⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5296 u62 62) u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1500,(R (R Z6529 u64 64) u128 128),Z1500,Z1500⟩,⟨Z2607,(R (R Z7452 u64 64) u128 128),Z2607,Z2607⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R (R (R Z5615 u32 32) u62 62) u96 96) u106 106),Z1023,Z1023⟩,⟨Z1871,(R (R Z6873 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R Z7702 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4276 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1242 57),(R Z5809 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z7071,Z2161,Z2161⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z5118 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,Z6274,Z1388,Z1388⟩,⟨(R Z2346 u110 110),(R (R Z7271 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u15 Z765 15),(R (R Z5351 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1566,Z6602,Z1566,Z1566⟩,⟨Z2663,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2663,Z2663⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3809,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1092,(R (R Z5633 u32 32) u96 96),Z1092,Z1092⟩,⟨(R u102 Z1973 102),Z6917,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2818 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4436 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z5982,Z1299,Z1299⟩,⟨Z2226,Z7122,Z2226,Z2226⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z583 68),(R Z5176 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1424,(R (R Z6346 u64 64) u128 128),Z1424,Z1424⟩,⟨Z2469,Z7332,Z2469,Z2469⟩,Z3263⟩,⟨⟨Z885,(R Z5429 u62 62),Z885,Z885⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z7526,Z2694,Z2694⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R (R (R Z5650 u32 32) u62 62) u96 96),Z1123,Z1123⟩,⟨(R Z2052 u38 38),Z6971,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2901,(R (R Z7796 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4464 u32 32) u62 62) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R Z6090 u47 47),Z1329,Z1329⟩,⟨Z2256,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2256,Z2256⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5238 u32 32) u87 87) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,(R Z6434 u110 110),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7412,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3380⟩,⟨⟨Z917,(R (R Z5513 u32 32) u96 96),Z917,Z917⟩,⟨(R u102 Z1750 102),Z6726,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2716,(R (R Z7587 u64 64) u128 128),Z2716,Z2716⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R (R Z4201 u32 32) u87 87) u96 96),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1207 u32 32),(R Z5769 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R Z4716 u62 62),Z493,Z493⟩,⟨Z1372,Z6186,Z1372,Z1372⟩,⟨Z2295,Z7227,Z2295,Z2295⟩,Z3102⟩,⟨⟨(R u15 Z710 15),(R Z5309 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1531,Z6550,Z1531,Z1531⟩,⟨Z2623,Z7461,Z2623,Z2623⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6883 u64 64) u128 128),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2784 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4328 u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5830 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R Z7078 u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z5122 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,Z6294,Z1392,Z1392⟩,⟨Z2428,(R (R Z7287 u47 47) u110 110),Z2428,Z2428⟩,Z3211⟩,⟨⟨(R u78 Z799 78),(R Z5376 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u15 Z1570 15),Z6630,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2668,Z7503,Z2668,Z2668⟩,Z3553⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1103,(R (R Z5637 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1984,(R (R Z6931 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4446 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,Z6030,Z1310,Z1310⟩,⟨Z2234,Z7128,Z2234,Z2234⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z590 68),(R Z5185 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z6362,Z1436,Z1436⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7361 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3339⟩,⟨⟨Z895,(R (R Z5435 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1700 65),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,(R (R Z7538 u64 64) u128 128),Z2700,Z2700⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3863,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R (R Z5715 u62 62) u103 103) u106 106),Z1127,Z1127⟩,⟨(R u102 Z2068 102),(R Z6979 u47 47),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2908,(R (R (R Z7814 u64 64) u110 110) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4579 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z6102,Z1335,Z1335⟩,⟨Z2264,Z7179,Z2264,Z2264⟩,Z3052⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5242 u32 32) u87 87) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1475,Z6462,Z1475,Z1475⟩,⟨Z2560,(R (R Z7422 u64 64) u128 128),Z2560,Z2560⟩,Z3415⟩,⟨⟨Z952,(R (R Z5517 u32 32) u96 96),Z952,Z952⟩,⟨Z1789,(R (R Z6747 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z6835 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4243 u87 87),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5776 u106 106),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2140,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z512 15),(R Z5069 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1376,(R Z6218 u110 110),Z1376,Z1376⟩,⟨Z2320,(R Z7245 u47 47),Z2320,Z2320⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1543 78),(R (R Z6565 u64 64) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2645,(R (R Z7473 u64 64) u128 128),Z2645,Z2645⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5625 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1954 102),Z6904,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2788 117),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4372 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z5839,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,Z7087,Z2217,Z2217⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5126 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,Z6310,Z1403,Z1403⟩,⟨(R Z2448 u103 103),(R (R Z7292 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z825 1),Z5389,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1592,(R (R Z6650 u64 64) u128 128),Z1592,Z1592⟩,⟨Z2677,(R (R Z7511 u64 64) u128 128),Z2677,Z2677⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3832,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R (R Z5641 u32 32) u62 62) u96 96),Z1113,Z1113⟩,⟨(R Z2001 u47 47),Z6937,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z7783 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4456 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,Z6053,Z1316,Z1316⟩,⟨Z2239,(R (R Z7136 u64 64) u128 128),Z2239,Z2239⟩,(R u57 Z3014 57)⟩,⟨⟨(R u15 Z615 15),(R (R Z5206 u62 62) u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1444,Z6382,Z1444,Z1444⟩,⟨Z2498,(R (R Z7391 u64 64) u128 128),Z2498,Z2498⟩,Z3353⟩,⟨⟨Z903,(R (R Z5440 u32 32) u96 96),Z903,Z903⟩,⟨Z1720,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1720,Z1720⟩,⟨Z2705,(R (R Z7561 u47 47) u110 110),Z2705,Z2705⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z5730 u62 62) u103 103),Z1137,Z1137⟩,⟨Z2073,Z6992,Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4644 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z6118,Z1339,Z1339⟩,⟨Z2273,Z7191,Z2273,Z2273⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5246 u32 32) u87 87) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1484,(R Z6478 u110 110),Z1484,Z1484⟩,⟨Z2584,(R (R Z7433 u64 64) u128 128),Z2584,Z2584⟩,Z3422⟩,⟨⟨Z967,(R (R Z5540 u62 62) u103 103),Z967,Z967⟩,⟨Z1815,Z6782,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z7639 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28963 ok28963)
