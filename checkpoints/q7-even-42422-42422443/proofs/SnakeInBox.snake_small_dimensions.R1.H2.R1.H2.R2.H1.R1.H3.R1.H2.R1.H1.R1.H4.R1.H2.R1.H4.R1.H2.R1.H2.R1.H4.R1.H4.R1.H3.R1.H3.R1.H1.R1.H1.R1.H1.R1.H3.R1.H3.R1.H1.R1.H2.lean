import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 17181573200) (lf 90117)) (node (lf 2617548835) (lf 1135043453861691420) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 124805575901204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 17181032462) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 10603446277) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 9298122878036193493036) (lf 3959808043) (lf 3959808043)) (node (lf 14832771213) (lf 1022420480512458788) (lf 14832771213) (lf 14832771213)) (node (lf 16980549813) (lf 7305658333195195957270) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027202705) (lf 15435874311) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 16643981366) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1044959921273897028) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975708) (lf 7969786161343779700768) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 981886983751221386) (lf 1116987273641295900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559979) (lf 138553766936676) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401054597152) (lf 6789140486433576091660) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7231979452087373643814) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 117658348077086) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 17181925396) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248886961) (lf 846764694902669332) (lf 17248886961) (lf 17248886961))) (node (node (lf 13624369291) (lf 11678031918) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 136351119769646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130791) (lf 108861718052886) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1035941172919189582) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1135043453861691446) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 15235481688) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249067261) (lf 7674701306558673305632) (lf 17249067261) (lf 17249067261))) (node (node (lf 51129505521677) (lf 113254932594716) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 1026940568519573594) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 1153024868095590412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 8117504237917893689392) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 9371972897029367824414) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1022418280818081818) (lf 5973352521) (lf 5973352521)) (node (lf 811059) (lf 846777889042399252) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590043142) (lf 113258623778870) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 846771849111306380) (lf 1144013269854765108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791027728) (lf 1022420481854636088) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 136905775456441) (lf 7010510430214329516058) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893719) (lf 1035947770123173978) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 1135009369001033786) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 7010402336126691033100) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1153049058693939232) (lf 3326217) (lf 3326217))) (node (node (lf 34636696838159) (lf 14362001436) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198964) (lf 1022408384273760268) (lf 138551150198964) (lf 138551150198964)) (node (lf 1108012517094375590) (lf 9529622542) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277119) (lf 118759604551736) (lf 3277119) (lf 3277119)))) (node (node (node (lf 598033) (lf 113258623778823) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 1022420480244023328) (lf 1663171) (lf 1663171)) (node (lf 1859763) (lf 14496235540) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 13825515598) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 9150566944242804670516) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 12617277500) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 120956614574106) (lf 1024123) (lf 1024123))) (node (node (lf 50029859676187) (lf 10603446300) (lf 50029859676187) (lf 50029859676187)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 7305586270103599759372) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 1153025969217847332) (lf 3326229) (lf 3326229))) (node (node (lf 855771350710796430) (lf 1117010363385823260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 1022401787338113038) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241449) (lf 96766553096206) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 17181409340) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 17181671516) (lf 286727)) (node (lf 12013838499) (lf 95668115193886) (lf 12013838499) (lf 12013838499)) (node (lf 1614019) (lf 124807186710548) (lf 1614019) (lf 1614019)) (node (lf 1663147) (lf 990874387567788052) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 1035914784640122910) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 98967723868206) (lf 11611234443) (lf 11611234443)) (node (lf 120960239353996) (lf 1022435873675477028) (lf 120960239353996) (lf 120960239353996)) (node (lf 2023543) (lf 1153012774138593302) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1117005965339246646) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 1022438074980466758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 6936804522011184791584) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477275) (lf 927837185984806940) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 6936723446222775697420) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 1153025969352065062) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 126454441230366) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1022408384944848918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17181769904) (lf 990879885126008852) (lf 17181769904) (lf 17181769904))) (node (node (lf 9887580933094851559428) (lf 95666437881902) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511147) (lf 8486430111093989425198) (lf 103915728511147) (lf 103915728511147)) (node (lf 114363102478534) (lf 140752723427366) (lf 114363102478534) (lf 114363102478534)) (node (lf 16577781975) (lf 120956346138646) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 12483035194) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 15235514460) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 126450682740764) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1035953265466703968) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099004218327990436) (lf 8560145011103226118156) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211577) (lf 17181311024) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 9372080983420424912926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1022431474957811738) (lf 14027399367) (lf 14027399367)) (node (lf 2056437) (lf 855787287454646292) (lf 2056437) (lf 2056437))) (node (node (lf 96217938911371) (lf 126452763508790) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 9371783757939645825076) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712329) (lf 12348842040) (lf 1712329) (lf 1712329)) (node (lf 141303956283577) (lf 8117396139432208695322) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825475609) (lf 138547391594592) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 117661569302606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 720652908340871180) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260685) (lf 6789194542823244169252) (lf 3260685) (lf 3260685))) (node (node (lf 88521357582479) (lf 15435874332) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 1022421578413490188) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 6125012664882062114830) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 17181376568) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 1089564) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 117659287601196) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 1022431475360464928) (lf 14698537163) (lf 14698537163)) (node (lf 8389599349) (lf 2097172) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288604689) (lf 14362001415) (lf 3288604689) (lf 3288604689)) (node (lf 855780697969082510) (lf 963872580610506806) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14832836805) (lf 140754334220348) (lf 14832836805) (lf 14832836805)) (node (lf 2072827) (lf 6936714450018637217824) (lf 2072827) (lf 2072827))) (node (node (lf 50031738740763) (lf 1026907583170199580) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858458776) (lf 125358956118106) (lf 136351858458776) (lf 136351858458776)) (node (lf 68725987057693) (lf 6936669403027247153164) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277079) (lf 8560081975002093977638) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 1117012562409111580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844126878) (lf 1022418280012775438) (lf 105015844126878) (lf 105015844126878)) (node (lf 9150634525732254580904) (lf 101164599672846) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211609) (lf 114361960628286) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 9371756724247253647390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1876165) (lf 124808529051668) (lf 1876165) (lf 1876165)) (node (lf 8389500973) (lf 846761396367736852) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 11543085061) (lf 9597722763) (lf 9597722763)) (node (lf 12550758563) (lf 102266258800686) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139655) (lf 140752723410980) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 7674674279463350894614) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 17046741118) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1135024762163740726) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 140752723689542) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832075838) (lf 8560118000500578123808) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 51129237069845) (lf 927840484519739420) (lf 51129237069845) (lf 51129237069845)) (node (lf 102816351084699) (lf 8043744299713359953998) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859747) (lf 96766418878476) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 8117396151526836600880) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8412643126002923978782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1022431474689376278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974965) (lf 846766893925957652) (lf 974965) (lf 974965))) (node (node (lf 11610988683) (lf 927840488345157684) (lf 11610988683) (lf 11610988683)) (node (lf 103915460059277) (lf 1026916379263762478) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813011087502) (lf 1022425978875985968) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872496543863466164312) (lf 6936696432321592819738) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7895918115861830975622) (lf 1035945570965700694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449987383320) (lf 16846225512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3514795) (lf 108862389141536) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454287) (lf 12482723868) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 1144040757645852768) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 120955675049996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 1153024871048380472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 8412526040109193527340) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 16845586458) (lf 14564270277) (lf 14564270277)) (node (lf 2056439) (lf 12616957972) (lf 2056439) (lf 2056439))) (node (node (lf 7600770206283894702214) (lf 12483354682) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 12080382004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107586627) (lf 1044959920468590648) (lf 6107586627) (lf 6107586627)) (node (lf 141303956054201) (lf 7969840201240773361690) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416393367) (lf 1117018060839911524) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 126457662455886) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439131) (lf 855760899175251980) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 1153018272636338212) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031895) (lf 963883575726948380) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 1022435872064864268) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257893) (lf 7674566188674247294990) (lf 15638257893) (lf 15638257893)) (node (lf 3227975) (lf 8117459208518689669180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 117656670355484) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 126455380754476) (lf 15637749925) (lf 15637749925)) (node (lf 14027415749) (lf 15235022880) (lf 14027415749) (lf 14027415749)) (node (lf 8389566517) (lf 6936696430122569564182) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805715087) (lf 14630838362) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1116994970222805046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269854691524) (lf 16845881406) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072701) (lf 1153011675298037792) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820747) (lf 810742494416699420) (lf 120407194820747) (lf 120407194820747)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 2072797) (lf 1153006176397639692) (lf 2072797) (lf 2072797)) (node (lf 3244321) (lf 7231952430489609371686) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164750401552) (lf 136347495694364) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139650795946142) (lf 1022438071222370318) (lf 139650795946142) (lf 139650795946142)) (node (lf 892971) (lf 8117423154432903200782) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 17181425726) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1116979577059983390) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1859604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 10334978068) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403045515) (lf 981879285692973100) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 119858445107246) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322785372643846045710) (lf 1022421580158320678) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986798679) (lf 1153024868766679062) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 981897977390645326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837768498751226002) (lf 138546787385398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 16846028880) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619838) (lf 8117414157129253093408) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 18143888187405) (lf 1116991671687872540) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 981902372954128470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 1153022669072302092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 104465416306736) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 8486484145493424947230) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 16845553686) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 846767993437601812) (lf 974947) (lf 974947))) (node (node (lf 43433863667727) (lf 1135006071070359604) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 9298194936729743179822) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791076936) (lf 16845766704) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303956300009) (lf 8117288053041151606810) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 8412679170193105797178) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043033) (lf 639588114242846732) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211529) (lf 120957017227296) (lf 3211529) (lf 3211529))) (node (node (lf 34636831121423) (lf 1116994970222805020) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 124803965157388) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 720654007852498958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 1153025970560024632) (lf 3506491) (lf 3506491)))) (node (node (node (lf 139271) (lf 3473791) (lf 139271) (lf 139271)) (node (lf 3288670245) (lf 981879282806997036) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022407286104293408) (lf 15638143177) (lf 15638143177)) (node (lf 2056419) (lf 12751192084) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 102263507648570) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 138550545711156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728659) (lf 1022425979681292348) (lf 1728659) (lf 1728659)) (node (lf 9445854497302812229816) (lf 8117423161029972967450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139161) (lf 1135033558995271782) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820241050) (lf 9395404812) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157))) (node (node (lf 720663361889681550) (lf 1117005965339246620) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216672815) (lf 1044959917515800588) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257833) (lf 8117315068041846112270) (lf 15638257833) (lf 15638257833)) (node (lf 3490127) (lf 120958896275516) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 126452897726492) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 927836087681400876) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 140754333990944) (lf 13624713357) (lf 13624713357)) (node (lf 2040053) (lf 87970996813846) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 15301910628) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 14630469686) (lf 11879702701) (lf 11879702701)) (node (lf 134155184259268) (lf 1022425980218163268) (lf 134155184259268) (lf 134155184259268)) (node (lf 14020088513050138345532) (lf 91270202834976) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 837756402512576650) (lf 927836086473162780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550600218) (lf 16912449632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287299617) (lf 7969714092754625363980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789))) (node (node (lf 10805821584) (lf 1117018059967332380) (lf 10805821584) (lf 10805821584)) (node (lf 13356277955) (lf 140752723230734) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 114358739402766) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 120959567364166) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 120960775323736) (lf 155653)) (node (lf 87650737709102135901454371) (lf 1144050653250650140) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 124805710135316) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 720658405899026452) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 10604290078) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 981879283209945132) (lf 11745468587) (lf 11745468587)) (node (lf 14832672909) (lf 1022421580024102948) (lf 14832672909) (lf 14832672909)) (node (lf 2007269) (lf 7674593214670058078230) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252850316) (lf 16644087928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 16912449590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 47834326425623) (lf 140752723673156) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 8117360113933724549152) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618172539877081226) (lf 1135001672419213340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944727638820388896) (lf 6936714439023520940044) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 7674701309857208188966) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 119857371365406) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1022401787874983958) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638077617) (lf 855771894291628052) (lf 15638077617) (lf 15638077617))) (node (node (lf 7453250302387237781643) (lf 11678048302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 138550143057966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 1022438072832983078) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130775) (lf 1153030366324899862) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 1117005966212005966) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661720085) (lf 113262180548666) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 16846094424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067257) (lf 8117423164328507850784) (lf 17249067257) (lf 17249067257))) (node (node (lf 51131384602653) (lf 117653515976732) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 1135026961187078234) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099005867797004484) (lf 7231979437793722482700) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3473719) (lf 114361021104176) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 9298194927933650157598) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 1022420479841370138) (lf 7047094345) (lf 7047094345)) (node (lf 679987) (lf 990893079265738772) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 113254932594695) (lf 96217938927759) (lf 96217938927759)) (node (lf 846773498580074636) (lf 102266661453876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712335) (lf 1022421581366280248) (lf 1712335) (lf 1712335)) (node (lf 136905775325369) (lf 7010555466210603302938) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214797333) (lf 1117012563281772634) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 1144016568389992506) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398212635) (lf 8117206980551277395980) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615255) (lf 14630469660) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551150198956) (lf 1022413881831981068) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908841) (lf 6789077437138304417806) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 120958627840056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 139646903238663) (lf 335897) (lf 335897)) (node (lf 7046897705) (lf 8043618180232095678508) (lf 7046897705) (lf 7046897705)) (node (lf 1794251) (lf 1022421579755667488) (lf 1794251) (lf 1794251)) (node (lf 1728691) (lf 14764703764) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 13825531982) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 9298140896832749518900) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 15235252284) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 1153042461221421082) (lf 1040507) (lf 1040507))) (node (node (lf 50029725442067) (lf 963857187447488540) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057755) (lf 82472767504396) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162391) (lf 6789194543922755797030) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 1135024762163740700) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 1022405085873045518) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835899593) (lf 1153018271159943182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473751) (lf 107764890763326) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 6862999530218191224862) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 124807320944660) (lf 15369543875) (lf 15369543875)) (node (lf 137454121730218) (lf 10066509844) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 1006739467) (lf 1134993976442454046) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 810743596881182766) (lf 11745452195) (lf 11745452195)) (node (lf 120959836651660) (lf 1022438072698765348) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523817079) (lf 96767089967126) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 16912449543) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1135020364117164086) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 15235334214) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141422) (lf 7010591498306157215776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 51129505521691) (lf 98959670804508) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911276715) (lf 138555109113976) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 7010510422517748121612) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 7969930279830390702118) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 136350046027806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1022418280549646358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15570960560) (lf 10737680404) (lf 15570960560) (lf 15570960560))) (node (node (lf 9887652990688889487364) (lf 12080685108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 9298086850338686091310) (lf 97318390292621) (lf 97318390292621)) (node (lf 936862535504150670) (lf 1022418282294476848) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144050661371723990) (lf 127553416003606) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 118208171548823) (lf 981902375437156438) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447603) (lf 125356808634426) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769369) (lf 16846127196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569869) (lf 136347495350300) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 1135032458745249888) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1153025967607234572) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 7010609525898806263864) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 1035923583082487942) (lf 95669054717996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 1022438072027676698) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 936852081955274772) (lf 2007267) (lf 2007267))) (node (node (lf 113810124955787) (lf 136347495350279) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994319) (lf 113261777895476) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712273) (lf 15235219512) (lf 1712273) (lf 1712273)) (node (lf 136905641238713) (lf 101165404979226) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972959257) (lf 138547525812320) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 119860592590926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 738667307118788620) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293453) (lf 6936768495413189017636) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282391) (lf 16643981340) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148527) (lf 1130507969470382092) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500738601) (lf 7010456380421731205134) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 104466221613116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1106053) (lf 1105948) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 119858310889516) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 1022435873407041568) (lf 13893197963) (lf 13893197963)) (node (lf 8121131109) (lf 84672461881366) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (node (lf 855780697969049742) (lf 981886979388424246) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443482329) (lf 1022431477373730878) (lf 16443482329) (lf 16443482329)) (node (lf 2089211) (lf 7010501426313609642016) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776339) (lf 1035914782559158300) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116994424494424216) (lf 126458467762266) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810651) (lf 7010456379322219577356) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 1153018272770555942) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164884652056) (lf 1135026961187029020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139650796044462) (lf 1022420479036063758) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 103363622961166) (lf 909421) (lf 909421)) (node (lf 3227993) (lf 118760007204926) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 10603642910) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 124809065988116) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 855768595756695572) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 11543814188) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 837765194645454894) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800679) (lf 8117396137233185439766) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 17046683655) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 119853210615862) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022435876628267088) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529086) (lf 7010609512704666730528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537051025421) (lf 981883680853491740) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 9298122896727891165262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 6936804511016068513804) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 8560118009296671146032) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 8486430102297896402974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 855774093314916372) (lf 958563) (lf 958563))) (node (node (lf 11611021453) (lf 981883683739484212) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 1035923578652721198) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1022431476434206768) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 7010483408616565243930) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163571364) (lf 139650460008506) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 2097379) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 8117504229121800667168) (lf 3547567) (lf 3547567))) (node (node (lf 34636831121435) (lf 927843783054671900) (lf 34636831121435) (lf 34636831121435)) (node (lf 11658617006051033448476) (lf 1144050653250650208) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 108203214782563297027211302) (lf 8560280119092047478796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7674701319752812838968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 9297969755648862617644) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1044959918455324698) (lf 15638012101) (lf 15638012101)) (node (lf 2023651) (lf 140750105313300) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 927843786745823290) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 125356405981236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 140752723574840) (lf 1761491) (lf 1761491)) (node (lf 136904835801273) (lf 8117414153830718210074) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813337) (lf 136353267253326) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 882782497342128140) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 8117396144929766834212) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031887) (lf 981897974504865820) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 1022438071088152588) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835916005) (lf 7969714093854136991758) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260743) (lf 108864268189756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 119855693643804) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 136350985551916) (lf 12416589993) (lf 12416589993)) (node (lf 14832771275) (lf 16845635616) (lf 14832771275) (lf 14832771275)) (node (lf 7852564533) (lf 7674566193072293806102) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 1089632) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 1135009369000722486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776290500) (lf 1044959920871243838) (lf 120960776290500) (lf 120960776290500)) (node (lf 14020088513050675347548) (lf 6789149504627947126816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120409073901723) (lf 94561624227868) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399003) (lf 15301640288) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800657) (lf 6789122472035066576908) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277089) (lf 7674674288259443916838) (lf 3277089) (lf 3277089))) (node (node (lf 88521290481808) (lf 138546787385372) (lf 88521290481808) (lf 88521290481808)) (node (lf 1597507) (lf 15234875406) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 104463134605326) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 7674737355146901635140) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 102265185058846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 2056212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735087) (lf 140747823333396) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 94566926254124) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 11677728814) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551566) (lf 1022424878693253158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798647) (lf 7674701301061115166742) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 113258623926350) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 139646433230902) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 1044959922079203408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140754603163838) (lf 103364830920736) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 33537319477269) (lf 1135006070465789980) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 9298140915524447191126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 7010609501709550452748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 1153025970023153712) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 9298140884738121613342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1022405086678351898) (lf 7047028807) (lf 7047028807)) (node (lf 974931) (lf 855775192826560532) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 1144013270325116980) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846773498580123812) (lf 837768490630168628) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502259728) (lf 1044959919931719728) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956299993) (lf 87971265249306) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1677910037) (lf 119855693693018) (lf 1677910037) (lf 1677910037)) (node (lf 1098981675319574692) (lf 981886979791339578) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711885001) (lf 5903597691702104670220) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 1153042461624074272) (lf 3227913) (lf 3227913))) (node (node (lf 17044242358287) (lf 1135009369000722460) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971885) (lf 1022401787203895308) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805189808295) (lf 747675606019375118) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 1153029269094957112) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204807) (lf 3506559) (lf 204807) (lf 204807)) (node (lf 3825541157) (lf 94564442882092) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022408385615937568) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1044939574134423572) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 1026922978548154426) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 1022431477239513148) (lf 14698602707) (lf 14698602707)) (node (lf 9187586568371679461560) (lf 104463939911706) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320454294) (lf 1144040758250029158) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11511025036863824265240) (lf 14362083414) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020867820175514) (lf 140746883760140) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227925) (lf 8117414159328276348964) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802187414) (lf 1135020364117164060) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216672799) (lf 140752723214348) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904835915945) (lf 91268994875406) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244369) (lf 8560280145480326545468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646725) (lf 136348368306204) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 8043744281021662281772) (lf 3154485291) (lf 3154485291)) (node (lf 14832722061) (lf 1022408385884373028) (lf 14832722061) (lf 14832722061)) (node (lf 16712114357) (lf 6125057705276382412822) (lf 16712114357) (lf 16712114357))) (node (node (lf 14026940557) (lf 15301640199) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 786486) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308420) (lf 1022431477776384068) (lf 134155184308420) (lf 134155184308420)) (node (lf 114852565098911132447113276) (lf 8560036935707285307424) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 981871590588432522) (lf 963864884028997660) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178115550791936065562) (lf 17046683744) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323098192) (lf 8117288045344570212364) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 7010609516003201613862) (lf 3195173) (lf 3195173))) (node (node (lf 88521290481808) (lf 1135032458745249820) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 124804636262420) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 118756785979406) (lf 811051) (lf 811051)) (node (lf 3490139) (lf 17181491270) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 17181638744) (lf 90119)) (node (lf 11208532131) (lf 1144052852273938460) (lf 11208532131) (lf 11208532131)) (node (lf 1459205866317692932) (lf 124806381305876) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056395) (lf 828744798566531092) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 10603446279) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 1035922479141093420) (lf 11611234467) (lf 11611234467)) (node (lf 120960239354052) (lf 1022425978070679588) (lf 120960239354052) (lf 120960239354052)) (node (lf 16443547829) (lf 8117315072439892623382) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 17046683702) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1022431477910601798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513900345000124) (lf 96767761055776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143888236565) (lf 810743593928343580) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648939) (lf 136354877866086) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859683) (lf 7010501415318493364236) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8117423167627042734118) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 10603986974) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 1022405086409916438) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248690353) (lf 936836688792256532) (lf 17248690353) (lf 17248690353))) (node (node (lf 1155085) (lf 927837189676056622) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 139649654702126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 16845684774) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114783975) (lf 114359276273686) (lf 17114783975) (lf 17114783975))) (node (node (lf 84022336846697872777953286) (lf 1135020364721520718) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 117660227125306) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 17249050873) (lf 104464342564896) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 119852807667740) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 1144034160576036954) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099005867797004452) (lf 8117423153333391573004) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522871) (lf 8117540266714912718896) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 9371981904228622581790) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 1130507970409906202) (lf 7047159881) (lf 7047159881)) (node (lf 111830139851395718072385586) (lf 12348489748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124972175) (lf 117656670355510) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1022425979412856888) (lf 14027448465) (lf 14027448465)) (node (lf 141303956283625) (lf 96767358402586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3825410069) (lf 1135026961791287386) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 9372062984415078187066) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 78074720927756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7010510435711887654948) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615247) (lf 786460) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135011022429913260) (lf 1022418279878557708) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500755045) (lf 7674521152677973508110) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 1153042463234687032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 95666437472284) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 837764095133827116) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 1022424878290599968) (lf 1663115) (lf 1663115)) (node (lf 9224480056518695862450) (lf 140752253059092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 14362001413) (lf 3288473613) (lf 3288473613)) (node (lf 855780697969082534) (lf 9372080995515052818484) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14832836819) (lf 1044959920737026108) (lf 14832836819) (lf 14832836819)) (node (lf 1007707) (lf 17181130778) (lf 1007707) (lf 1007707))) (node (node (lf 50029725442059) (lf 981871586225405980) (lf 50029725442059) (lf 50029725442059)) (node (lf 101716906541208) (lf 139652339056726) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555816989) (lf 5903651734897633214476) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211543) (lf 8117360117232259432486) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 119853210615836) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866527) (lf 1022407284896333838) (lf 140200551866527) (lf 140200551866527)) (node (lf 16712016073) (lf 7010591488410552565774) (lf 16712016073) (lf 16712016073)) (node (lf 3490135) (lf 108864402407486) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 98966650126366) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 138001460477972) (lf 1646789) (lf 1646789)) (node (lf 8389501029) (lf 720660604922314772) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 94566925910060) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 11677384750) (lf 12550791339) (lf 12550791339)) (node (lf 120960239304844) (lf 15235055652) (lf 120960239304844) (lf 120960239304844)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 981902372551442486) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 16845946950) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 8117396142730743578656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 837768490630152220) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 139654620758136) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 8117315066942334484492) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 120957419880486) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 138549069316126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1022420479572934678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17181573296) (lf 140748226035732) (lf 17181573296) (lf 17181573296))) (node (node (lf 9887652997285959254020) (lf 12080701492) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460059301) (lf 9298122879135705120814) (lf 103915460059301) (lf 103915460059301)) (node (lf 114363102478478) (lf 1022420481317765168) (lf 114363102478478) (lf 114363102478478)) (node (lf 2039929) (lf 17181098006) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 117656804655190) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 126456320278586) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 1044959922884509788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 8117450185926272122912) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 138546787041308) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1144039658134208608) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 8117459182130410602508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 8117414170323392626744) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 783720899605282860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 1130524463084568602) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 972880879511109652) (lf 2007251) (lf 2007251))) (node (node (lf 113811198828687) (lf 138547391594550) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 117659824472116) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 12349038648) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 7010609509406131847194) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5973155865) (lf 139646433230853) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 13825212494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 828739301008375820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 8117360116132747804708) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282383) (lf 16912449564) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 1022425976460066828) (lf 34638576148511) (lf 34638576148511)) (node (lf 13282128667113555558440) (lf 84671925010446) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 1153025970828460092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 113258623778844) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 11543511084) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1022438072430329888) (lf 14698504387) (lf 14698504387)) (node (lf 8121131061) (lf 6125039690877872898070) (lf 8121131061) (lf 8121131061))) (node (node (lf 5436219409) (lf 14630821978) (lf 5436219409) (lf 5436219409)) (node (lf 855780147877691534) (lf 102261024309302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449541) (lf 1130524465500487742) (lf 16443449541) (lf 16443449541)) (node (lf 2056411) (lf 8117306070738196004896) (lf 2056411) (lf 2056411))) (node (node (lf 120407194820755) (lf 1116979577059786780) (lf 120407194820755) (lf 120407194820755)) (node (lf 136351858360472) (lf 136354072559706) (lf 136351858360472) (lf 136351858360472)) (node (lf 16980353243) (lf 8117261023746805940236) (lf 16980353243) (lf 16980353243)) (node (lf 3178785) (lf 6936804525309719674918) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884652048) (lf 125351037239324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139650796044446) (lf 1022425976594284558) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 1153024868229808142) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 120959030493246) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 963857187447685150) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 124809334456340) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 936833390257324052) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 11543085063) (lf 11476770955) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 113261375242286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 1022418281623388198) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800663) (lf 101165136543766) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 17046757502) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1117012562409111606) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1022438075651555408) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 7674692299359418548256) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 51129237069837) (lf 1026919677798285340) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 9150566958536455831630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328477483077) (lf 8117396131735627300876) (lf 64328477483077) (lf 64328477483077)) (node (lf 3244337) (lf 103365904662576) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 981871586628550686) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1022438071759241238) (lf 4899528773) (lf 4899528773)) (node (lf 958547) (lf 990882084149297172) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 98964972765236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1135002771931267118) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1022435874480783408) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466033208) (lf 7674566195271317061658) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 963857191877664902) (lf 1117010364392734806) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759972) (lf 8043708259921224646714) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 2097403) (lf 16711885015) (lf 16711885015)) (node (lf 3383707) (lf 114359947362336) (lf 3383707) (lf 3383707))) (node (node (lf 18144022421519) (lf 981886979388424220) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 1144052852273938528) (lf 103916399665325) (lf 103916399665325)) (node (lf 135805324288199) (lf 1153042460281896972) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 8117423177522647384120) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 3825541159) (lf 837764092583657516) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 140752723329050) (lf 14564335817) (lf 14564335817)) (node (lf 2023635) (lf 882809985133166612) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581174406) (lf 927843783054671879) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 126455917625396) (lf 105015240155307) (lf 105015240155307)) (node (lf 1794259) (lf 1022421581634715708) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812360920) (lf 103364428267546) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416458905) (lf 1144039658604183652) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 138552290541646) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 936825693675880460) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 101166076067876) (lf 3326223) (lf 3326223))) (node (node (lf 105014031999119) (lf 1026933971449659420) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 15234859020) (lf 69823216705567) (lf 69823216705567)) (node (lf 16712016103) (lf 8117288046444081840142) (lf 16712016103) (lf 16712016103)) (node (lf 3342663) (lf 114361826410556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 6442680327) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 14027415693) (lf 1044959918857977888) (lf 14027415693) (lf 14027415693)) (node (lf 16980582645) (lf 7969714098252183502870) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940559) (lf 786439) (lf 14026940559) (lf 14026940559)) (node (lf 1369121227842846736) (lf 13825065014) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 134155184308434) (lf 140752723623998) (lf 134155184308434) (lf 134155184308434)) (node (lf 14020088513050675347516) (lf 7674593220167616217120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120409073868947) (lf 837764092583575580) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 15435874400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 6936696424625011425292) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326241) (lf 8117396146029278461990) (lf 3326241) (lf 3326241))) (node (node (lf 88521290481808) (lf 139646433230876) (lf 88521290481808) (lf 88521290481808)) (node (lf 4765294659) (lf 16845488142) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 1153025967741452302) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 7969930297422576746566) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 837756398552432670) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393167559) (lf 127558583386132) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 738678302235164692) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 1026915281966759980) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 125356003328046) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758518798) (lf 1022425978204897318) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7986667575) (lf 8117423158830949711894) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 113258758144078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1135032458745249846) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 140752723771472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204511772862) (lf 1153024869437767712) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 51129505521685) (lf 102258474139676) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 1135024762163822678) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 8117414146134136815628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 8117450194722365145136) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 9371927861033094037534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1022407285701640218) (lf 5436416069) (lf 5436416069)) (node (lf 974899) (lf 11140382740) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 1089590) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 792728653582860428) (lf 12080037940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252492816) (lf 140752723509296) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 141303956299961) (lf 1153009475872096282) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214797335) (lf 119855827910746) (lf 2214797335) (lf 2214797335)) (node (lf 1098981675520925860) (lf 9298140900131284402234) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711884953) (lf 6124958620587021942796) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 127554087092256) (lf 3260681) (lf 3260681))) (node (node (lf 34636696870935) (lf 1144016568389681180) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 1022405085738827788) (lf 103916332548268) (lf 103916332548268)) (node (lf 1108013067185963206) (lf 855761998686879758) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3309885) (lf 108863999754296) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 1116987273641377836) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1022413883174158368) (lf 6107553867) (lf 6107553867)) (node (lf 2056371) (lf 140750239547412) (lf 2056371) (lf 2056371))) (node (node (lf 2214731791) (lf 1035930177802911802) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 8486430114392524308532) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1022435875286089788) (lf 14430134467) (lf 14430134467)) (node (lf 9445854497302006923448) (lf 1153025968546758682) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 1135043454465704056) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 125358687682646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 5903633720499123699724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 103365099356196) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802187406) (lf 981902372551442460) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216607263) (lf 124804099375118) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016101) (lf 1153012773601722382) (lf 16712016101) (lf 16712016101)) (node (lf 3342673) (lf 1153042463503122492) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253521) (lf 138547391594524) (lf 1253521) (lf 1253521)) (node (lf 3959791659) (lf 963864884700430380) (lf 3959791659) (lf 3959791659)) (node (lf 14832771269) (lf 1022413883442593828) (lf 14832771269) (lf 14832771269)) (node (lf 16980549861) (lf 7305649325995941199894) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 15435874309) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 15301640246) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 15235317828) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 6789194540624220913696) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 981886983952621714) (lf 981879282806915100) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323098144) (lf 87970325725196) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260709) (lf 8117414160427787976742) (lf 3260709) (lf 3260709))) (node (node (lf 10805772432) (lf 1144039658134208540) (lf 10805772432) (lf 10805772432)) (node (lf 14161600707) (lf 124804904730644) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 120955809267726) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 118761215164496) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 127558113624156) (lf 155655)) (node (lf 11476967587) (lf 94568603549726) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 124806918242324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056363) (lf 972859988789870612) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 10604306462) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 1135001672419639340) (lf 12550774955) (lf 12550774955)) (node (lf 114362766885004) (lf 1022431475628900388) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007221) (lf 91269531746326) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 16912449541) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 981897974504865846) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 1022435875957178438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1139548161054572732) (lf 8560081971703559094304) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18143888236557) (lf 11677319196) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 138553901154406) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 1153011673955860492) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 104464745218086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 125354929586206) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 1022407285433204758) (lf 127008023109831) (lf 127008023109831)) (node (lf 17181769936) (lf 972865486348091412) (lf 17181769936) (lf 17181769936))) (node (node (lf 80999653353768227677749252) (lf 981880385204600878) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8043708253324154880046) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 1044959919260631078) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783959) (lf 118757322850326) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517438318590189256710) (lf 1144027563506122759) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 119859250413626) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 140752723837016) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304291885304) (lf 8560145022098342395936) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 51129237020685) (lf 6442893340) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 9372063002007264231514) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 104463000387596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178809) (lf 120958090969136) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 8486285992611741450374) (lf 9372062969021915398174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022425977399590938) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 140749836845076) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 125353251864630) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994343) (lf 837768493180338228) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448465) (lf 1022431476971077688) (lf 14027448465) (lf 14027448465)) (node (lf 141303956283609) (lf 6936804518712649908250) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972893717) (lf 126452897726560) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 9372080998813587701818) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374922) (lf 693631310173995020) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282395) (lf 15301640220) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150149804) (lf 1022420478901846028) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731273498697) (lf 82472901722126) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178821) (lf 127555697705016) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 98959536390151) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 113261241024556) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 1022425977802244128) (lf 13893198019) (lf 13893198019)) (node (lf 2007157) (lf 15570108436) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 14362386518) (lf 5435957261) (lf 5435957261)) (node (lf 792729753094504590) (lf 12482723894) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832787653) (lf 140752723607612) (lf 14832787653) (lf 14832787653)) (node (lf 1007675) (lf 6789140497428692369440) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 86867861291036) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858458792) (lf 14630518874) (lf 136351858458792) (lf 136351858458792)) (node (lf 68725718605853) (lf 6789095450437302304780) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227927) (lf 96768163708966) (lf 3227927) (lf 3227927))) (node (node (lf 10625473221738958618640) (lf 1035947767908483100) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551768223) (lf 1022408384407977998) (lf 140200551768223) (lf 140200551768223)) (node (lf 16712016041) (lf 8117396132835138928654) (lf 16712016041) (lf 16712016041)) (node (lf 3178841) (lf 8117504245614475083838) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 8043591150937750011934) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 124807857881108) (lf 15369576645) (lf 15369576645)) (node (lf 7315693613) (lf 828746997589819412) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812062219) (lf 837764097616855084) (lf 1812062219) (lf 1812062219)) (node (lf 11745452171) (lf 95663954509870) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 17046683653) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 117654187327542) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1044959921408114758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884832141374) (lf 101165807632416) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537051025429) (lf 12080021532) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 7010555458514021908492) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 17181229094) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 139648580960286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1022425977131155478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140753059315888) (lf 792723697592205332) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 9887652997286160605188) (lf 927840488210939956) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 981880382721572910) (lf 95119232770189) (lf 95119232770189)) (node (lf 114363102445710) (lf 1022421580829409328) (lf 114363102445710) (lf 114363102445710)) (node (lf 66527500640313) (lf 6789122479731647971354) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 711652314142883974) (lf 1026938371845161046) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996995749) (lf 136351925076026) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900403601495359512) (lf 15571116136) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3416479) (lf 7674737335355692335136) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454295) (lf 139646432886812) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 1135033558256894048) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118798918) (lf 114358605185036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 103366441533496) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 98967589650476) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 15234973722) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 990895278289027092) (lf 2007219) (lf 2007219))) (node (node (lf 6420178585566483398790) (lf 12483338298) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 119858847760436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 16845832248) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 7674692296060883664922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805780631) (lf 139646433230855) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 125358150811726) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 846753699786293260) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))) (node (node (lf 87421577519247) (lf 17046683676) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 1022431474018287628) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282196222757367775272) (lf 6789122473134578204686) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162439) (lf 107764756545596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 113258757996572) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 125355869110316) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1130524463487221792) (lf 14698504331) (lf 14698504331)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956877) (lf 14630469639) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 1035930175722176566) (lf 1450033) (lf 1450033)) (node (lf 16443482309) (lf 15235268670) (lf 16443482309) (lf 16443482309)) (node (lf 2056379) (lf 90170691190816) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776331) (lf 1134993975837704220) (lf 102815008776331) (lf 102815008776331)) (node (lf 1116994424494424216) (lf 138553095848026) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353243) (lf 84671790792716) (lf 16980353243) (lf 16980353243)) (node (lf 3211553) (lf 7010591501604692099110) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 126450683084828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1144019321196232862) (lf 1022431474152505358) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893003) (lf 7674701296663068655630) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 1153042463637340222) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 86867861487646) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 138003473989652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 990876586591076372) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 927836090164428844) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 117659421818926) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551622) (lf 1022420480646676518) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800631) (lf 103364159832086) (lf 8523800631) (lf 8523800631))) (node (node (lf 945853788618670227) (lf 963883578881130574) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550824083) (lf 125351037239350) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 15235416144) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754603163894) (lf 7969840204539308245024) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 51131384569883) (lf 1035926877187244060) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150619963546) (lf 1135020364117311566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 101164465455116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 8117423173124600873008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 56628003266595) (lf 8412697169198452523038) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 15234940950) (lf 5436416071) (lf 5436416071)) (node (lf 958515) (lf 140748494503956) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 1035926879402246196) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 1144009971320225838) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412305) (lf 15235153968) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496542763149099064) (lf 7969714100451206758426) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 963857191810515078) (lf 1135024762768031830) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098981675520925874) (lf 963872581281824826) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564384921) (lf 140753059471464) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 118757993938976) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121431) (lf 102261024309276) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021045) (lf 124805710831654) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288167) (lf 17181016076) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 104465953177656) (lf 3473723) (lf 3473723)))) (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 11543167020) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 140754333941786) (lf 15638077641) (lf 15638077641)) (node (lf 2023603) (lf 990896377800671252) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 981886982274367546) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 136351522422836) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 1130507972691607612) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812360888) (lf 1153024869035114522) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563942553) (lf 1144039658738401380) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 139651802185806) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820241098) (lf 990868890009632780) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))) (node (node (lf 7010483411371519295630) (lf 1035941170838618140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 16845471756) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257865) (lf 87970459942926) (lf 15638257865) (lf 15638257865)) (node (lf 3457359) (lf 118759872987196) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 125353251864604) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 139649520484396) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 140752723378208) (lf 14832722117) (lf 14832722117)) (node (lf 16712114405) (lf 8117288050842128351254) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 1106016) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227708629008) (lf 14362001462) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134154915823812) (lf 140754334236734) (lf 134154915823812) (lf 134154915823812)) (node (lf 14020088513050675216444) (lf 7969741125347505913888) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 120409073868939) (lf 11543085084) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 16643981408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555735073) (lf 7010483400919983849484) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522851) (lf 101166210285606) (lf 3522851) (lf 3522851))) (node (node (lf 10805821592) (lf 1035953265466703900) (lf 10805821592) (lf 10805821592)) (node (lf 5570617411) (lf 1044959917650018318) (lf 5570617411) (lf 5570617411)) (node (lf 909355) (lf 7969930266636251168782) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 118760544075846) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 113260301500446) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 17181728788) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248886993) (lf 828750296124751892) (lf 17248886993) (lf 17248886993))) (node (node (lf 11476885643) (lf 1135001673023848492) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 126455514972206) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920480632667160590) (lf 1022431475763118118) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114800375) (lf 104463671476246) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836931263069331460) (lf 1026933973664432206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33538930286613) (lf 1135033558256894006) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1022438076188426328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304359002361) (lf 7231979448788838760480) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33537319477261) (lf 442396) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 1144031961552781398) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644005) (lf 103363488743436) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473717) (lf 7969930285327948841008) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 96218610196643) (lf 1144001175227203614) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028805) (lf 1022408385213284378) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 855780690384781332) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 1105974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846773498580123788) (lf 98962489393204) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513262256791076880) (lf 140754334122032) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 136905775456473) (lf 6936714446720102334490) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796951) (lf 1026922976333529146) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117012018962432152) (lf 6789041407241773760524) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293449) (lf 17181179936) (lf 3293449) (lf 3293449))) (node (node (lf 34636696870927) (lf 13825064988) (lf 34636696870927) (lf 34636696870927)) (node (lf 1135011022429913260) (lf 1022407284762116108) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108013067185963174) (lf 990869989521260558) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244351) (lf 114361557975096) (lf 3244351) (lf 3244351)))) (node (node (node (lf 335889) (lf 8925921287) (lf 335889) (lf 335889)) (node (lf 3825606697) (lf 1135001672419295276) (lf 3825606697) (lf 3825606697)) (node (lf 1695947) (lf 1022418281220735008) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 13959299092) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 1135009369605242938) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 981883681256456244) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1022438074309378108) (lf 14430134419) (lf 14430134419)) (node (lf 9445854496202495295672) (lf 118757591285786) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437673631771) (lf 774706000279355420) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 6936651388628737638412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 1153024869706203172) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802154638) (lf 1035945568885194780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 96114251522628260181950494) (lf 1022399588314824718) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638241481) (lf 8117360104038119899150) (lf 15638241481) (lf 15638241481)) (node (lf 3359063) (lf 127555966140476) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384593) (lf 139646432673799) (lf 1384593) (lf 1384593)) (node (lf 3154468899) (lf 8412679162496524402732) (lf 3154468899) (lf 3154468899)) (node (lf 14027366541) (lf 1022418281489170468) (lf 14027366541) (lf 14027366541)) (node (lf 2072821) (lf 7010510428015306260502) (lf 2072821) (lf 2072821))) (node (node (lf 14027071633) (lf 15436128358) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 15435874358) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 16845930564) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224522429) (lf 7674638256163890004000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 981886983952621706) (lf 1035922479140667420) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105016045559987) (lf 136354743648356) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401323032608) (lf 1153009474932572172) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309861) (lf 1153024869840420902) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1135033558256893980) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 124805307432980) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 127552879132686) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3318163) (lf 120960238452816) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa63f4875990821d628b8c7450e7145be3b881f0994b014c652516d820e049a836c6eb20d945ae0a9812ea2d320ec3d051678ce620b641d882d0c891e6e19288470f351d3641f874ca2c3458459847e38d3214143f185ae8e8b21043a2516582ae458e07e8088a2c30f3c581515f81fe02228aec53d0db1456e3bd87388fdb03fc0fe473d80d21cf43f65157a2ae1cea8acc441029615e429884c10fd71fac8abc8330fb5255e02782ec92ab25544ab8088a2ab03d4044515382b202223fdc5350a3905fe34a84cf0a921fec40487b910b60de42fb871282fb05fc014817ca2a32e043088a6ea29f0be4174514d86f245142a744fb84b20862279c4f30c9a13ea8a5c3fd07f213c28a4c317062a431286cc6eb21b1451e372830d02d240c42a491458f761f143fe51438dd61a9438c51418dce0f3c87c504ba0961fca84fc6ed0ada427a89fc0fd03f51f8641d87e0a0171354805513d90121f6289dc15904e6040404451398f8a1eea89bc7a3214b209c40b45ff8bfe42943db50a18dce0f3c85051358dce0c341e68374a267109c2de5131860a1992897c8510f621c36371870d0c7a0dd2896d04f108544ae2678546a2531b9c0b4854aa24f42e43055125908e200a853c589214d448e34986130e15448607980d0a23f10542d750bb900e42ea88ec4c30955446e2298088a23312cc2e18626a22f118c26a856b0ab91dce3b991158e7a01a2889c7710f5720cc3d5511188b202223d7c7ff0f5d141e2678506a21f1bbc1f1871aa21b1cd43854823904617fa885c4690c15431e3538716a1471bbc3318315062e431c2af472f8e5e211239ac5670dca214442a87350e5e210c3fa90a30bde1be2884c73510861bd2883c28d0c15441622f80cd0959440e269851ca203193c33184f4a1ff1bbc14683e30726195c38e50fd90a61fca85dc6e50a9615242fa90ba8e231b8c38850fb8c321c4287cc6970e1d201e370885110aa1cd439788430fea43e2398c731100d43e62a585490bde18d437950f7821a05ea87ac10d026d43ce33f84f4a1e33ce42bc8ffea1bb184486e870aa1df135c26c8034a1db1bbc1f2871ca1d709d41814e7f82460f5c11c8e7e8a431bbc0b99016847f08fc176451b8a42195428d50e98c361b8c34b83d90e19439e2358467006943963c890e38dc61a4c309870c8b6716242d950e18b1a109c35485c0a1bf117c84050dd8f221be286dc7210e3143661f18718a1af16342c8824686d30da4385481f8e6a207c2ff50d58bfe210c429881ea1a73cac15d82f9048d434639887faa19f1b8c86686f3206b210c39a87f310a240d2866c45d0c321b8c31886350e1641242a350cb908e1fd2864c46f218f11b401a50c588ca118401a5049a0921fd2861c03102f5430633290bf81420ffc08a8034a17b205442b50bb8c761c2a85cc58f0b2200d285bc6950e1542d6371870ca167162c33e85a4a1630334857c28d07c20ba2856c28d05d142ae2c590808f23426c42847338e661e4240ac83b102942a614082cea14f10542d947e3902e209c3f150a5904e208a851c6e50ace151c31a86f6a1430c341ba470b8dc61c2a84fc67f0e0142763f9909b90a6210a84cc8270f1d425e1ae80690f5a1cf6412873ca12b0fe4215433d80820994102822e86670ccc327833ca12703f40fe509180a6099c16c8244816b00fc15b80b4a11f050c084811903d642363ac88410edd156626d8558a1170c3c1c94f0780820a0c10385dd04593bf68458efd04c63c1a845c25f04c23c42844c58d0c15421e102822ca10b1a1c19b4f2f80aa0fec22f84289e57099c13282ba9e533ca421b84351e553ca6797843d1e51420e633843718d1420637782870c1541fe22f860aa0e7014c839507d80a609a4044507b84be0d6a83cc28320ef118c3055063a0c60bc283ac08100fe01b4839c249006610b2838c055089a0222837c11509aa05ea836c6ef07d941ae2c686eb0d4a1992834c2b920c9419e15d9065807e02d2831c7930ef721043bd505d80a6417282fc26520bd41860aa81faa0bf014c1028248a0bb092400f8088a0b7014c133824a8f9f20fc3e750598dc2415c2a583770fe618dc39a88430df5415e37087b10f721cd439888430ff615242a586350bde1bea82ac6e30d2e0f6c389505388ae02222f6c5ed0df6210c39a87b110520dd42fd86448bdb17b42f8864506ea20b441d87b4a0a305b40b88034a09f214c3d8504d8dc60c3434b837d204a1c32825c85310014126397885483f307e42af5047884200d2822c6e30f661ee4397873110aa1fec38585f50a95410e37183d30c360a04388902506f1407e2c386730c1e407a820c30f067540fe0ed82dd03b140f62c585a2a0771d9c4198750a0730bbc15150378dda118c2ae50358dc6186422e870b0c76151a819c4510da940c60b4837ca05f404c40050198dda4062816c2292057162c20885a8a05319c430883ad0de9409e371870f0e2218c42f586f4a04b2154811c8470f6540861848374a03f085c2ce501d8dc61fcc3fa87350e5e210c42a86f30bd61c2a80dc16905021524321837ca03311a480bc4db0abd2086371861b04f61c341b4c5ff10aa211c410436786d2020c1b35015861a0dea809c85310a1404633f8706a01f1cc442d41f989c2138c01a41f783ee01f40fc500d87f610c2805c56d0aad) (ReplayFast.packedGroup 6 0x3f463018293052219947bec4dd09be00d23ecc6030c02028c85c47139fa216b47be449b8dc6186424d8713201e1f628ddc0f5094646ca8dcc4a1236f0fec21551b58c96194c36a51b3813a03428d8c04f00a60b9a59ec6e50dce2cf28d7c6770bba1b528d6c60f042e0a82899c6a30b1a175489951a5a34a457602a851aa0671644301822f05793e2633c915c9beb37d41648f888b4719dc81985a2a3571a8c28e864d0db146a63518679234f14d436c51a58d46146c28e83fd08551b7e26984f68dbb1b7432386dea343369472b81991e45467e0ab81fc9adb06140cc8d6ca33b054c0a886d8a24b14e428f51098cf2139c33250d988be12b284bc67909aa19927c0cf81033a06846ac4f819cc606646d84f479dde38ac1908f0e9e8b01c4013822e9dd735dc71181a71e4539f6011802502f539ee5168b7903ca27326d4c4c30c59368e263862c8f631b843d84bc98b12185c34d8bc8908b44944224bc9847216c2428c6e11b51203e0a290968fe719bc30686f58dc21bd22aac58d23490b4614382bc80d724243708043231e34d4168919b1cf623e445588930c1a19bc45e806b119e09f41d385550f1e24443d890a08f1f1a7c38c4555861a466c44983a704fa010c8c788f90cde183437083c9234101ae45e867b0086463c47c866f0c1a1b8403b807500d6008403c807b051a39f4187878f12220e7443491ab0df6210c42987f310a23d141cd815d101e0f6c441817311da395447386a30aaa163432f905d05da073c066842b0a45203e146830f073621a4020867b067201dc03a807900f62f242aa86a10d8241747758da3101d1556305815d0cca3d1c2aa88ec979301dc03a807900f616345e4905d1dd53d1673e891107c2220c82a861311fe16343508f449ec3468c7084f478c16199422d84cd0a9939ee168919b1212010c8c78041063623e444983ad042e467c1688e7b122239f634f90d89cf70b44146919b063634d473d8f811cf601dc18d80791a6a0b44021918f11f2466c449821706ca22f41468075008201ec7b08f5906823d1c8ce905d0c9e175436b4e7b80ee0c6c03c890905a2010c8c788f92336224c10b8365117a18343388075003a01ac020807b07c204bc73d91090b1a31fc613905d068a31ea73dc883003a01dc035812f117a161c03a8021008201e403d86a10d4623fc82e842d11ce184c0918e7b1cfa41542d688592316166a884c2d107c2220c4848043231e23e48cd8893117a0eb430686710dc23d1447f861320aa4424428478d904e1e327c0c65723393d162ea85bf05b2396a168c9090dc2010c8c7804105a2192c2c686611f023d1447c88a1119e23fc8d388ab0c1a19bc19d8339117a0e741a783cb061a08e434d86fb069245a442451a78cbe192c021856109f13e06035807905a2435c2c68075007e010445088ff1e8a22ac3c783b5117a0c0c449823919262f0414d8c7a9e8b0b442c688ff114201ac03c90d700ee010418d88bd06ca08e464a8c03064231ea40bc18d18751ece0208c0919020c8466047a3882a342a168c9090086463c035801f008201e469a82d1234e1c248d488f91142233c45585870c360a041e98245117a0fac8d28697061a23fc11c8f811e8a165c2d88813102e211c41387b30f4642841a4839d069e0cca8d4d1a70dc2010c8c788f9114222ac306866f0c361e3c45e839d0d2e0f6443491ab0df6210c42988510e251e3e020867b20810b464848043231e01ac00f8079048a46948d4878f05a23dbe03b87a180ea07f23c7c70900ee0c6c03c836500d6007c122804107d6228446788bd11fe0f4c11c878e85a301dc18d807906ca01ac00f8245008223e445088bd11fe0f6411c82d10f1f3dbc71d83211e890b4645e88a111fe08e4183860d0e1201ac03c801f048a19c402083f105a2224c10b8f4685a30f6434b861b0dc200fc0208287057a0b04177839d070621a48d586fb10962124413883b0f1e1e84168834d016e04840ec51ab8ad223ca37bc6e10ded40861409020a35334d48d3c9110d3e1c5a8d2c5d50d4216fa897c2a90c15426e72d8f27846a0bbc1674f1f9c5a35fc0c68ebc9cb71754314480f807e01044074e55899e15226d4c6f5213644ba3ebc8270fad368e01f8da30b2e396c6d481991e4d368e01f80431caa3c7c0cc8da2a34735a46ba818d1d6135a60c281991ad146861ba87b1a2121ec2872c6e121ca1bd2285c50b0cc92f2601f8c0b179206646314eeb80ea0104146830f05da0ce41cd81c520c138ce18c86649b0b1b9c14083cb06e9203e7198eeb033236123cfc325101e209c3cf519f877e3d7a8cec3c70725466e01f804123330be414182bc8f170a84406883b0f15465e84c87b6a32b085c640519384a2329a8c8c2d705ba0e6a8b8c06922e202ba7b8c2f9078d3d0e02080431e863de42cb8f70a31f162c33b85dd0b45463629a8518a317209c40751898dd61bbc16e83eea30f286c8c2c3db15cd460e37586ef05ba0faa39dc8330e7601a23bac7dd03d21f0c3ba5157a2ae01a28adc06922b608628c0c66f0c1a161c19c833704260e742cd86f522ff203441d8848a2fb0544044517b85b2091a8bcd16522c61b623b1c83f0ec545de85287f8a2c705548b1482b908e20ac32251758ac6433a8b9d17314c20e8c5275173874e0eb456142f580d21cec419879505e9)) (q (ReplayFast.packedGroup 6 0x1dce075877303cd496e1538332a4b30fe427b52578c120afa92ac1230d3a141a929c30d06ed494682b8376a49f054c09a524d81ee121a925c2690495492603f808303e9449e0bb8175071e449a923c5651e71430638a90c1210149160f28f36a487134c27a524182aa0db291fc40909e148f60af8376a4770c3c19b52399e363c9475d9237870605f291ac6a70e3937ee75381b51bf548ce0a7812ea4631d6439b522f845216a2916c30906f548ae817857ca4530ec48375227850e0e4a912c30f0cc9455e14683f0897b455c25e5223a1a2216c38752218d1619a4908521f8c1a19bc379521d8136035a90dc287211548661489217852643ba90ac09520c946fe11082ba8ba7174c8df52138d4a1c5a908d01d0a8e17bc2fa86f30f221c2a907c5270af948361c58291052643bc83548039006200439790130de617ac385520b906e20d48659209a026151c2fa870aa40f462c2cc431980560c62902c5250d61480e3c886f4a403082411551ff87f210a28b8d17110991d063f28740a3fb1a9422584590b7947ee1358244a3f3213437951f7a196151a8fac3af0df547ce0f28f3ea3e310143e18068a3df19f438045e38fbe20d22d1c5e30b4547b64158854a3d70a3417651e98132033a8f3c72f106d4796137836ca3c704348f0c151025d206633585c50d65127e22e84cf10262064865913d0fca153c24f81bb0a11477e17482eb051609228eec50523b71f843fb51d9851a0e4a8ebc09901ad475684e86faa3a71044278504b83ca058482551d18d0640f28e7c09901a1473622f84a8a39715ac8e4c4d50aad412e2a4904b0af9471e34191bf882240f28c8d09d0ded46068968378a2f715c438051718e6215ea8b6c26d0465458e22e8546a2b3043409747978e721e5c17b514d89b6155a8a3c60d0df544ae29386b0a24b0a041be511f8fc2141206ac0f301a943e613d881aa1bb0fe421650db8b8a1ac2869c03722e1425e3709180a11f1b9c8a6506f8dc2437280dc3d1203517b637085eca09b013c8df50338b1640ca3f1c5890fc540c61e6914682ff1b9c0bf502180a6434a80ac185211d07e637681f89e0f09b478345a38b16168a72ac0eb22b135b634c911e9ad31b9c8184853879e4132423c6ed212d21060ce8d6c907f1bbc8c8483b833635a241cc6e7204120ce024916c9063014c8bd482f84e6458a414c6e31ca9209e3519124904b1b9489544fb807613ea11fc28b047d208e37590da903b1b8c87c4811812641ba1bcc6e706f116662c38598823300e408c45af8b1216ba10dc03b0435086601d8218880f00f42034405807a1012055c037015502b601b80ac814f00dc05340a9806e02a2057c037015d04a60248128824f012409341258092049208ec039023902ee02380ba817f011c05f40bd808e02f2060c047018108f6025823c8477012c11d411f8072047a08dc0390235202e37390148833013420c4417809a105a20dc04d08351c3e371870e8b6316242d84809908e202a39fc8530e7d1f7e42988108fa7214c3ef4019904a00623e5c8250f951e1641287848efb20943be4749904a1d223a9c8250ea51f4641287d28e5720cc395478390661e0a3b3c8330ecd1d6e419875a8f8b20cc3e842038f8a080a3d2c7c50f491f9640487e49037209c411480d907620e23cec83b0f391f3641d880c8f871f0c3e647ff8f8620723f8c7c30fe11f763e187dc8fab1f0c3ea47c98ffe206a3dec7ff0f791e5e3ff87968f0f1ffc3c3477f8ffe1dfa394c8410e511e0642087c88eef20fc3c04645906219123a0c82f0c891cfe414864484071ddc10140698e8201a239cc73f00d11cde39c80688e5b1cdc03440198e5a0062395c72b00311ca639480188f771eec3e2885d216947161ea816906ee190c37183790bfa18f42fb90b510aa1fd642387f50a9d43ee37190fa86eb1b9c1ba437d8dce0df21bbc6e706ed0dee373837a8de71b8437946fb8dc21bea37cc6e10df1152e372854a8a9f1b942a745478dca151a2a4c6e50a911536372854c8b37161c2cd459d8b0e16728dbc055236d46e602a91b8a367013c8d9516b80a245aa3c7c6eb0f1d44860279120a387130c86c514f8506453a863c6eb218d02d607c80b4a0231ba4808509580aa425287ac05121e9470630c90b6a02f1bb480b45598dda1562845c6ef2115421e1329086848b014c122424780a6091a124c05304910936029824c885b0154216443180aa10c2215c055085510a602a8428885f0154217500d80aa403238cc6eb0e311c6e375871a8e2f1bac38b471d8dd61c72125c053049508b6020822c8ab71bb42ad439b8dde0e6a2afc6ed0abd155e37685568abb1bb42ae500b8dda402a382c6e90e0908462c882108803163c20040d3809e034a06bc04f01ad17062c685c082630144098413380a204ca09bc051026d04d6028813481ab013c06a40cf809e033a068c04f01a104be028812e8b4b162c2d245a78b16169a2dfc58d0b7d16f62c685bc845701041154233808208ca117c041045d08c6020823087271bbc1c943958dde0e521cbc6ef072d0e663778398a0531b8481445a98b1616a2383c6e90e0d1c0e37487028e031ba438051bb809e46ea59ec6e11679445e37691169e8b01047a250d780a6435a8dfc0cf013646f604e860aa01f10b42c783fd0cc91f6633281170fb1) (q (ReplayFast.packedGroup 6 0x1d2e132824480cf0194030806704321dfc3af874b25b7046400680a6a5730194030800f00264ae296bc51102654ae605392b902354b56084818d02354996215920d8d5214728e6c09f02f5454604580bd01521d143a7511b82324b04093470d812203bc06846418dce18e440d87b710b21c3231cc6390c82440e85a90d9a04a0dd2823c4690abd2dfe7be92f70a3204b48234b3984da08ba31ec56324c916d607e906089df010c88d42d58986117c25682d50dde1bac196c3eb019a0fb216ac4c305aa18ac13b86cf2602117c254844d00aa12b48e692d70c16026c170832d0bd213bc31e85b50912121407790dd16fe4bda577c4db0a3916d6261845f095a473430582e109520b5431586cf04ee113419685e909de18f42da92db06cd18f638a83ea8b6b1584261845f095212b416a862b0d9e09dc8e6860b01364c0402a92d725ee1474103820f0c9a0d9c261845f095212b416a862b0d9e09dc22691cd0c160cb42f484ef05c209e42e1910307d60f24390834f06760e745c28b870cd21bdc4248843101a413c359863d0d220dd457744ef80aa117c96b838b06ce4bd434287151fa2403a196c4c308be12b48e6860b09520b5431586cf0b86015496b84270b6a174419684ef16712dfe14290649673026c0778b38967b1a3c293850496730d9c83282850d6f1a1c87784f689df026c17080ef019e074c96b84030906156c277872720220ac483245ed8cd61a2c359883d106a462c80985990bd642d2277c09b04f20f241a7872106ce0f943438b3d09ea133433190ef040e0a1419d839d09de2d8c5818b8b16f22cc45c0868f061a149c2c3866b0d6a1cfc41a44ef89de17b433486b7106e1cbc3f991510de913be27785ed965e2d845bb8b0116fe2db42b1866f0d3a0c342f644ef8cd213bc59c868f0a4e1acc59f883d0c1a481a59cd2dd16721bd48bf859889df19a4277852725ba1bd44248843101a413c35990918c7a0dd2277c66916b61a3c359883720461cbc1ba87f309cf0c3458b432d85c2026c96b8487091215c427384ef0e4e19941b3920d065a0cac18882c305290b56261845f095a12a48e6862104e603cc97092df21b2182c14282d521221c542df92d4a1b3130c86c52df8986117c25691cd04e64b8484082dd0e460faa969c08f017912fe3b38124897312e403084bea39b117c261858d0b16473436782770bd2113425451cd8ca619642c685910c96130c22f92d70c5647348e1804f01e60b7406581d509524bdc96f92d2a39b117c8e692ef09594c0e2208d1aa5df194c2c6845f01e60b7497780cf21ba024424351038986117c88184a8a313341c65085ad1a49460e07982dd2312413286cd18321b14bfe042808706d92ece5d985c517594bce03f92f2a5bf130c391871506ce4b6c96a862aa5b7437402a8277089a17a43429302a20701542d584c325be4b6c3158277089a17a497f86eb0e2a0d9c342910321ba4c0e807832d0b51440e881930182a20db297fc4c325b618ac2d592df089a09dc97a85e8a5fb3c0c7d285791f414bde7be851ca5eb117c256858b00aa4b5c1b3836d0d0a01f40a892f508424bdc97dc6570cc6147297bd2f70ca21954305809b05c241341f581d305224be608b8034a5ef147432d860b05c23f441f552f586ce1a1486e842d090e16a4016822920c94b6e96f827325b64bce03e836ca5b74b7c2d584c325b64b56139845f0dd61c5425682dd25c24bbc86e84870556024430580cf25aa4bc6042836ca1bb111c86e52ef84e6015422f92d7083a02240a89102a5b709cc261845f095a0b7497092db21020faa96dc5ab25b54bb64068856a5b7194c32592da85ab182c16a83eb21020c0a975c20104314ba615a822ca5cf30741918c8ea5cb0e944c752e3a5c60e7c1d08976a5c729841d589b0a5bf1c8c36786c90d7a4b7a970c2dd01e60c0a96fc4c30c5616ac96d52dd8c1a184453f52db88be4b4c16e84aca5b30ebc4bb52d7808600fc24352d384e6015422f83eb07e21bbc96992d50c1642041c58381071e0c0c807807525054b562c7865f085a12b40ea851ca5a709cc0408085088e0c0c1b28487076a0c3c15a833aa5a30c3c8abc39922ae0e52284c4130a114b3e1d892cd8c221be2965c79124c14b261438396a58f193c1cc52c5829e04d2961c11925831d643b252bf8c3642d295ec681076e1c0a95dc6690ded4ae63a4875ca56f0a341cd52b58d161c3a959c3b90e054ac634a870ea55f043409852ad8c7617d42a352ab90b62134954c7110e1e17ac953c6310de54a963459284a5471a1c33252a18d52109c2de529f842e19cc2cd529d87b6207294dc5fd06f94a5e1ee9296a5330e8c41c52978c361c4294ac6810e054a4e14182bea5230a0c174528f8506182a946c16906f54a2e10b8324a5130f8c38e5287a092152a3d5d0e70c151e563ca87ab06bd4a1637987910e1d49461d4816724a14a0e7e88398a50316343548664a4ff1a1481e527d8bf2151a935c6710c2249aa93dc6110de549e60b3817ea3eb19c48fa52778752415c8e252758ce249ce80e90baa4e30c3c1cc526f84521692936c6a90b7d44de34d8239179244dc1a4526b875a1bea934c5890d3620b2933c30f07294996403870ea1f3187487c526385260e5a816c683205949861d786710ded497e40686b4a4bb04dc87a810f0729) (ReplayFast.packedGroup 6 0x30d23d0c76d0ec604922f6c355133d09fe2f683bb170a1e8413f93f5278a31d49f493cb15a14f16356858b0b1a16447b793c503fa0214041822f0bd24f6c56853f58f422e142c5858d27ea2dd213fc7a10b1a2dd42f683bb04fe2e1435693cd18ea1e842c593f58b8a2dca9e6c58b0b1a09dc2f4808506dd34b62c585912799349e2c5858d13de17144f645ed8bda1e845c2858b0b1a27145b98b750b8a349c69653e186aa2bea2f6c3bb170a170c3d083b90c9615c438087210cbe162c32584f908062dcc5688b2916f62bec1aa83cf0bd9347e6208c3d06422ff23d0cb850d5a0eec301858b0b1a192c68f93f508aa1e8430f93e90bd209d438084810579319623f84f88f93165c63247a1a7c21f2468f940108fe1e845c2858b0b1a271c4e494038b8a34baa00c64b27c24ffe32f84f8a7fb04f409353e1a7ea1f241dd8b850d5a1bfc31482b305fe31dc9f093fb82b20dba9f0c58b0c520adc6698c1f19224f845ed8321033226529fcc04d009230ba9fbc0e90f2d4fd632f864b0ae213d2693c6ff1a6d1f261dd8d1f0f922e14356865f0b161634325827f233e07f404280830bd2349c37f84f4a7e7194c32f851c9a3f2e1435683bb0b16163468f827f1ede4f148cf81fd010a020c2f493f10dfe349a9f8c65f27d7192c27a4d279a6e349c3578cd29a3f2e143568d1f27d6162c2c686270c5a0bfc9f7c4590bd14fae37f93eb18e14fb606284aca7d7345c9eec5771a51347e68e86ff1a3e31b49ee8c6a9a3f4fac2bc85771a3d4fae68a85751a254fa62c5859104e208ba9f3c65f0c9613da9f2c16727c7133c2a447c980ea01fc07d810120651ce63e487389a3b349c68e857918ed4f8631386291a6e0acc648859708fa340a5c2cb850dfe34ca9efc2ff04ee18a25c2c3b90c961c04392872113960e7458086010cbe16345c28b8d165e0f3c87188552046494c0ae81670aba2db29eec57318d14f6e6478c1d064233429ecc85527af408c1bb4bd397a606740d08bb88f431e846368bd397a6066460a47a18f422ef40ce8bb88f4306840d38bfe84ff09fc0aa87a083df1cec0f753d5833230729e8c159011209cc9e853d387720fb29e8c26f05794f3e2f28626925b05c40b690b8923b194c300865f0b1a01440278055128e148c258892d0f4624729e6c26f045d4f2e62f8c5906422ffa9e4c2f907d50c2e6858d210a0230da13fd3c5263108de17c8628840709fc11b82150616080a9e3c27706c934b6696819d18394f1603f80fd01ee40ca9e1c07f03f94f0622e854aa77f1c8438b53bd87921c72937c68524dd4b5e81e833c8a2f054c96b45158a2a145c33241ef8ee207ba9ddc26904914ee6102822aa2f719fc8bd4d8981f2419259ec4cf1679357e6c483471abd4ede117833d04e216fa9dac31505220e4a8fdc5c123f616f29d9c5a904e240f275fcebf1b06063471853b181f2040424353af8d7a1b24332524d81fe49329d6c4cb01ee1222817d02f0af94eae028804f03c14e9e0b990a3274d4ea60fc8398a74f05cc0fc839aa147198c85141f98c120a4414981f8a74b03f48cf525fa4be215a9d1c1231d514e8639090c6a56719d4959539f8baa189a9cec58d0d524a8a9cdc4f7090613d2951c4d325454e5634a84cf27294e66868885b23814e5e901870aa727133c9c953958ac648426b6c5891ad94e4e2b1909d8de642748b153918d1e158c293938f8de64e368f386b0a717109c95093850a4617048b5826b005e09129c4c1231cf14e1e0a881348fbf1f7c42150a38abe11bc8515385884e1aa428c516f8e7645ba9c1c57120214e062b69010a6ff163483f537d880616629bdd01322454de62319016a0571a0c815537782e6411a9bac7210e054dce13683028bc71d1c05345af8d62178c2d7537186260cea9b7d0b50bee0dd29b6c5d10c4d4bb697690b4a6d709c4119473f860e1cfa24bc8590fae125a9b4c56322c6434442686f8a6cf42742a4536584fa0dd29b1c411231d485e331933b242e0e629b0c40908014d7e32b8334a6bb195c1cc535b84520aea9acc4d30a7d481e4048836907b481c41e535785860afc110828900694d5632a86daa6a719c41d186f4a05f40bc385535182e6445a9a7c46923914d3620884f8a6970c8410c534982660446088810f0cc94d1e04880ef20ca1c3406787d588be4a3a00ac015001a124c05e84170faa1d529a2c28b04860b929a1c0f1038a07ca9a0d3310e594cfe083811ca67b11ec305477581d61dd425d533b862a0a441cc53398f5e1d7a013c277004d4cde2d6823ca66b03ac3b887db03d212ec0d6848f0e194cce07180370286047c3ae8749222a001405453318ec61ddc092823b035a0b14067532f81c600dc02481070e6e1d64995532d8c121222888c199015d009e013801f02b24442995c19902354ca6084818502354c9e36984590b5217a2992c6850b514c8e22685b920fe10aa990c04d00923a8298fc57920094c76041853e8cf7115c22a8087010a0db41b2867b0da94c6e03e853e80270494009823aa63305540fe51cb88c6472a98bc6470caa13d298ac157261e4c4e04081fca6230f9c38d530f82ae14fa986c08503f94c2e07b919ea61310ec39d46818d021c1a983c4750c154c1625280d2a5eb044c049838703014bbe0898664a5bf041c08d52dd841208ba2cfc59f045d)))) (q (q (ReplayFast.packedGroup 6 0x109401a552781f6529aa92c051009e077a890c2e522420bb2a91c31529ea0e6aa90c36d0671547e0fc90a3073554762d493b30455546e14683e10735546622f91c328be12228fbd0b7099e47dc42a4f278c563c9c2df535f8c8e4d7a8dfc285237d545e2e1834f0d655456146908aaa27031425753a982e64ea2a88d387066d449e23191268b371834337859aa193198c18990c90abd156e81b855b09c6543e2378034aa1b13842368556aa17118c8405509a8020cd2a83c03500aa5392a82c03307fa5392a81c221042144d637a912d226954062b38161217553fe14382baa9fb53d499d54fb8b8a2f22a6dc8430bee536a84dd09b0aa953e60b487110e1e17dc2fa863b211d53de2268428a9eb00ac017817aa407480c85a54f3a6a644b494c536586120e7c9b254f186aa1a4435954678286519aa74c58d0f554a0e3779282a24f1bbc893545184b65142a20c1432881510e09e94428fd3051c3f451f1886a47c2999c1992665412e2b2904a9fa31bbc7e8500f80aa403a80dc6e72035537e34b94e88d0b1a14a6f54a58d16529200ac0e100294cbe09e932ea64f1a149a6463984ee4c9a2f9c5f30c7149462b39250a02b00e480a54e7861a539aa62c1452989457e028915ea92f0384a4b546381c2518aa15c2512855080e2c38202a657050c995515181b6454299bc257266d4d2e12d934aa5cb0e7c97252d9875a4b6240cc68d1031533e0a994cea92709c4a4945a184e21682a77c3b70d01167e138859ea8ef055ca3b54a388ca528aa48c26b29214bae12892eaa83b061ca0e4d6d8c2a35b2974c26d25d1174e33b85d2906704ec419483184ce20c2a2fc09128bd50260779408a9db1a9438e522f8d0a48ba8ffc44723fd46e622491b8a12b111c84a50878082421aa75c0cd05d953a61e787bb2141539e13e83cf06e9539635291faa9c706d46f454bf862652faa70c1991c81537e114922f09060b02949c2f92525537689c884f0ded52f634f94bca9b7413c1ba54d982ce152a94ac3bb2529535e2a594d5a09242d2a69c5eb0be2440aa68c4810c59454e1399152a99f144c09945a78d06169aa49c4532925473e0e791cea4ff08ac93f822ca88b19dc2d251bd81e6034ca2291bca99b0a3c8de54cb84d616dc35c85e88b43168411754c9829a1ceaa63c0f9294d4ae607991e880cf4ae403354c58642047aa61c0ff233d530607a80d2a0a709d4829409f8142027c30554bf862200d23a5c2050e95457e0a7915ea97b1c8c38b52258dde4892a5dc3e70e3152e6188831321cd52de22f91c3296b0b5c079904ca967193432a86d8a963112421554af8e9a1d8c05e800d02494c6e040931aa95b212c8c5859ca95703c48e754a981ee529e0499064a94b19a49cb54a381620a2405148538502214aa50d0132381505e0839416a5bf04ec96f52ef822a4bbaa4fc08b293d4f0e04193c2a93f036c054549d855e182aa4dc017043552662258088a92f023ca3147e982361fa429754958d8e1aec08846b78052009400e802f0d6d524e2d085e8a92316e4124548f82b20db2046c18d01195236226842ca917116429f5489a07a08ba3d0c7a103cd423684681e6a90f03dc832408d811a02a2a42c2770111520e07881fa86bb04fc131812506ba511e3d7876aa82f04eca239416a55f070c95754818bba18a23c7c7230f1d51fe2258428a8fb1dbc0f85443820e510aa3dc10d026551e626a9036a8ef115429f50678126419a984c04d261151d600e8025011151ce00d802301114b6e3a292daa6734ce408f547180fa02049ac546f8d461a8421651f1809a0fd48f8546d84ee17a2994c143265151ae08a84d5030151a604a80970c15519e01c81f10ede1dc43ac873b000e046aa32c2cd01754ee613293b8a8c7124c05e54278072509aa30c1d323d1517e0779064a8bb134c291545b807e03dc04454598946182aa2bc3e7048951561dd8680894f129c30542d785ae182a680c2551a01514e22685b9236d51463d7835aa89f051c08d87e90a59513637f8726a89700b4069544989a614d433c84f6a88f4b0408d41ef81d207baa22c09b05ae034aa21c19d288307a4846811aa0a70404829543f811e02ea41dc83b1a8e06246a7511181c64442a1ec099217150ce3019432a30f461c5998b05079a28ba8c3d187079e0f54509543b96520f3c57d543987aa2832a1bd41918fe33041918c06a86b03745f7543385822ce415f54318cbe192c20184f695bb16b456e542f863e051408c542d8276505e08381249a030d041ad4cfb99f6340421e8d1aa327505c8c98c8ea8570c8c97554298296050c6095427a22a1d7408d542581de508e04880cea8430cdc59c541f808200fc160541d81c602340534b398b16164459c5313810a4c4aa0dc3e70e395066a0c8c09063a3002a0cc31f0642320266eccdb0af23372978c58d0b1609dc97885e8a82f097412b8c7a99f7110c21f8cfaa2b708048ad5415a82a066c0c48bfca82b30240c28c4284ff09fc32594138ae21c1a693c0e301d62f3a4f8cd2713e1504639d87370e8e4b6e3ac92daa80b50145e38199181150160cd9404a81f09cc1b6540d9a3615e4692540b8096011c5f354098122034aa03cf2b049150160cf8bb8a8030cec1b353f5a7ea32ec1298ca6a7eb098412b8c929a43345c2bc8d20a78b06146274b85833a) (ReplayFast.packedGroup 6 0xc3434883cf0efe2de294dd02321964a6ab03c6570a3958161aa8ad8ac0713548234c6585060afc34396032bfa149435885c318ca18aa83cc6ed0b1a41e2b01c68705060afc24184810c56170c358852509ed4df631584850b864df2902c683238e10442e1920509e14a162b19284abfb1a1c27a55d989921034315845909e5151618686e72bb2214c42c854510ad4a6e94d854e8a8b20b42a295fcac0357f422d8556abff0e9c3f755fd8dce186c140881aa9e319b4a78504584520cca3bfc1670aca41143bf55a782ba411aa7cc45109f1535ead395f68eff0df42fb85fd29ad08f63bf839d079e1fbc11e914110aa408c929944fa89e27323bfd4f9073a0f3c18684d5208e05743bf8376a9f30e741e7869129f21864afe90b4a9f30e743f7823d16a947168e2902529f1513e0b38b6ea7b30a0c17c82e4a7af44e442e87b921a2133c85a85f50a9d423e35490948fdf1a4433495ec847b08f43358635073a1a443f793d927ae0eec37483cf12ee29bc2c5944f0bee17d427f908f14d5513e1e794df216a215413c90232216494c0b38a6aa7b31fbc1ce93d707761a441e78a6712ee186485a88552046494c0ae81670be629aa9ebc7ef047a19b4348944f27ad1f9e06682e68be715b4a3c44ff8ada4d3a11ec39d079e0c343488645101a45a43ce91030e121ab41b885f3099a19fc3f3831b06aa53c4193832509fe0d9c35a834b0692095c083813b0402149c29284f50ac23ee41de83ed052e06b411e81268fcf0e741e78691061a1fbc9ec95ff27ae0eec4bb8a6b02ce15943f353d7873a0f3c1868acf2282263c42a816727ad57fe1ce83cf228257f642a902324a6057488b544f873a0c348818a89149e09fcad453d98fde2b441dd8a6c8fdf0e743c3d4e70eff44e442e9140847b1dac3c3877f047a206410d47e7a08a0dda27fc39d0d220f3c18685f30c8a20348b4879d22060d54a788327064a1ad41a5834904ae041c09d844509fe0804296944f0fde1f9c3c38763047a049c30993d88bf3059c2fc55fb884e148aafcd0370c9a1c02afbc619216957b618683cf29a61bd4af69202abeb0a0c17345d7854e182a20fc5d70d52107c2de48538c36214aaf9c287057d57c605c8de8abdf0a1c1815203a9a6480aaf6c8430bee413c8504a3582ce28d2af5c6a90ba216f2af4c791243d579e186837cabcb1bbc1cc866120fd578e0878136abc30dd489686faaa7f1a94a9f45a1850a1682aefc79d064957762108400abb7010c01f848aabb30f6495f55d7874a539aaeac27d29bd574e11c87b522d20d2293ec07f0187030c8ef41ed9092210c41690fd24f907ae0f5805d03d957460888136ab9f417c172535b85064d6aae6c745015d476e09181610a0e476c2a4514d88c615bc8a655cb84d6092aae4c829209242daae3c09f0301440e1e9861b0502440aae2c09f02f14f660af83d527b242d2ab1c45d2ac5447e88f8856aa1f5434a878556ab87184c2d955c18c224a12adfc84d24c146068c086f6ab7b0a041bd54dd874653722acc1730ab156ee3538664ab731c8438050c9865e199280bc4db0dda14740e890c9202d39360c28e4cab6f010419d55b5873656ce32b871cab6303dc98c4fb99f721bfc7da55af82e6546aad6c2390b652ece261862a8be71b8c2f94bb197662ec2abbc4c32aee564aad5c9f3243e27b2ad4c6ed20f1569e82491628c8b1ed4ad345f38be6191441691392b4f215c9b745f38bf617caad2c1df03b6026406954dda9ba20e2ad1c26706055686a5b8da8aaaf147428d865b0cbe137c26e80552aad567e1848abeab3b1a9c38c559b9e7639940cc8db4a11f059c8475571aae20e6aa98c3e502e654c2accc3890c15565e98382beaa33130ca8c55958d4e43b2aabd5570c15564e2618ec2a20b130c88255918986117c243558f8c4a121a7cfc5771f3d4b0e083813b2585552e04f954aab1b06946b2558ba5e64c62ac4d52923f5561e1dc9226ab0b055c0fd558387c6476239fc6910e7d006600c8126ab031a9ca0d557f808601042d4557d840a0af2abdc2b5066555e632d865f20fd55dea2f84aaaaeb162c83f50c9a19255ce3008664aae30a1c1e350c986224322ab7d4bf0cc90e5e1cd8397061e0f1a203c597080d4d563269354aadb110c39d556b831a35eaab4c30f2a35559e35085bcaacb193c32b86daaac7187440d556180a601542e047858c120af211dc23b0f0a1da2aafc087048d557686e84a8aab70814123555982120462961d2c3024955262c495489c6700c40198e32aaaf0a3c1458034aaab4314242401980321da2aa9c54d2aa317f41bc554f81260602aa6c1c703e5552e97781809d93061476445f98a9a17e441655498d3220b2aa3c5c324dd540e1889502aa8b1a942df53358e764cd224fc415093e35b2a81c2852a05550e30482c0aa83010401f82c2aa7f08d42df4ec388be12220c1c031030538fe041807d0605363e71f8ec3031a363a6cece4f1b3a066478c553d84e60c0aa9dc1a5034e3c626f5ce97036a37aaa71cf0f29c63a52a9cc18f1d5d54de143830f076a0e6290dc3b5243554d622e854eaa6707e48518398aa630e6c304871d0caa157a23cc4790c154ade1f192b6aa5f066c0cf8d4caa5b1a842df50c3805a430a8d0c3e12a293bae8d08eeb033a06846a8552b8b86084c2d2552980aa)) (q (ReplayFast.packedGroup 6 0x2e605c8b04aca7104c2de520f83ca483ab28cb23047a2bd259ac3d32ca12c1e583823d166916be2e285aeaca30f64573564f82e640dab26c2a501ca0a82904d0fd24114126824963aa1f3183c87c564b88ca3622889c14903e2444c1ad4a5f874a297ab24cfed037237f2b23c61b0e1559162b481672175278634a89e0a557434495550918e221c3c2fb9090ac870a04ab147ad8efa1eb2b20c697160144d613e83a72269127e34c849eac7f212c90f51fb884647eaaf6c6972bd9406e87e904f203558f62108522ac77186438554d5a9aa20a2b18c45d2c6119de33b87398d3e168a2e7c7390b9d58e62549637889610b28fcc09902f144ee35186da8b471774a4091af0b46189c89d86d6a097133c825463d900e42ec31e871121a218c42f591f8ac6b058475d548588ae5212b19ce01036a3ab2b18c61923ed58be23495feac5b1a7c38f8716ac57159c34256298d161c2ab12c6830b49588e2b1921ea05f1a2c2b2902eac23055c044844b08aa12ba3fdc4d30ff5456e015802f03011e0e128915a80271d9c3c18012abbf022c05d530d856e531a8bfc66525de15440c05039826a04bc3518110907b19d4380481988a2010c02780f322a51e6e40c85c510791e661dc90108d671c9c314452188c6576a0bbc45f0986121205cc521171e0a8c59986ef122a244435686b316e215b43cc83672c22404488b8463071205cc0bb81752172441c83f80b916ad1e662b694ee8d671acc81c8ada8d671e645c18521171e1a4418383550cda4e0c8e3902b073a170c109879b0d653d4e11c8b888f331b944e78521171e0a8c59986ad0b0e164c335903906ce584456d830716f6159488c8a770756085c85583250b8617143cc8b890e7e133c5b2926d210e15c47a9511987724e0a855c3ab0f3d40e62908b8f05462ccc7e2c3b727053eeea8d86611b33452488340b9945e123c55283f101ae02e41eb8de48a4314844e7480ba4d60eb410b95df10911ede26186268d0b133c8b145b18b86166e2cd917f243d14862d886690de2245448882a316661ab45bd87270ad2148453b83b5243654dc14391270d0a117c3db90ab10151a165b8815d16ae11742a5900921a21a14426880ba43e2e0a290c2a3166616c45bd85690d5a1bc439386690d2249ec3db8b7b0ad219a493d884d0e62210c87e8849101a212c30886ad0de21c9c3708d9916ca2d5c290880a9b33149c2bd91190d61148618786ef273a2e242c4852108b6118c87c8b71154a152c0ae951a90172dec0fb91f3145d14862908b7108ba152c87c815d2a362a923dbc849101a212c8528b7b05462ccc18786ef0d221ab46d484c308be189c2e182750d6214942938b65273a2e245e48aa5220e0bf42c58d1d261a17a22d8c6690de20a8c59986ef0d221ab41b3961115b60c1c1d785b1078e0a1c5bd87270ad21bdc42488430f3a203487e8327064a1acc1098fc519a641fc2b5902b16ae2dc45c1845d0b2e152c7dd818d090636622d8cadb075e584435683670de21ab43938fb0854708f45bd823d139e1edc5c783a90cd215a437b8843209e3614552923d145e43f442590a50d5a1c9c1868691054640e440583770bee09f41e4834114ee453c17c80cd0c522d5c2e196270b622dc483c8b88a07305740b3911716e10a8e11e89cf0f6e2e3c1d486690ad21bdc421904f1b0a2a94424880d10961e34356872706e21a4435985c30c4e18a417782f9020229dc1e1861104fa3ec440582a32632061c78e47b78ae208f4b1196250f6e1ee48c5878d21a20dc433f8707077a29dc13e89cf074a2dec48a89112aaa2e0c335903916ae589c8e58b70ac4f059c9bec565278140e6307845f0986564c9be80a52071589611e962314ee09f44e783a5101605740b385f316e1588e2b896230f6a203411e8b7b0cfe1a44a2a961115b619b435a85250a4e13d42698b64ac4715c411e96211b0a2a944e7827f16f61ab4a2a83672c2256a45b885651f8558861ce9382ac3f100c27c55558ae245ec8e3902b08224c9c30f822509b25552b0ec107284d586e85993b90b7d47161ea91c4a20f1bbc883561987ca4e9a203c43f080d54ee0cc953aaa470a44a91510b8dda442a83bc6ed20ed005621b8014abef1a54afb55c38d26570a94fc60f253d4d060259340a1831bbc860479f8c1e4a7c10b879e957317448e3479b8f3620da556c60f0b8a4a7c903881895572ab455c84151555585ead280f303bd3e067c08f391c56069c6be561582ba0ddaae9c30d2ba636122ffc2810bfe3612b09c647277d58461aa8ada8b7b1a942de482da8be4374ac845fb8fee1ff441691390bf60deab07c4c309515836105824cab470e8c4c742d985b2568ab05d0cb1049582603c804100ee0db4199560181ce12f2affc0cd096157ee8968d84a47b0c341e6923c8fbf487c3ef94fa9b0b0c346c2511b820e446a822c6a92bf531968b486448fdf45fc379423d847a45023bfc2f90c5515162e184b30c5508f611e93830efe1fbcaff83a912ee1dfc3f783a3075219a442b880d047a1a4418686e7131e41144e385870c1a20b426696011386151463256018fde0ea4373830d0d22215c11e880d0746263c82289c710b22154397921f0ac219a42c3882d099a1834b008c65930e0be463250458cd24112a8bc28504894116937951720891dfe4e691cb16de) (q (ReplayFast.packedGroup 6 0x4bc4298851f0c4e1b44393451f8cf614c4228851f00864bc426591530c521b443594531a5e214c469b91b517625b1468e836c8a63147c4aa92f11952464c33d80430b16163439386ad0a62111c84a848f098618ac41787a3129a4fc42418c89190e327c5e78c691822012c071819902964ccc4fe821721a5322672a8c5918b600ec0258bff177a051cb00494d991232846898c6b0076012c075942909791e8e3d184450886344a3d1d3031a4914c6298873d8b1a2e22298c95525e2197c32591890f4613d421c804d0e4e1ab428f895525e232a48c9867b08fa18ac6888f41010a424c494814b0af203ac298894d0e793d06021882f1caa24a2688cd1b0b5a327a4adc155212524a662d85ad18e91e8e97887270d5a147c33d80430cbe192c3d18929127311f427a49298c5634144178e5518cd1e8e206867a8a3f255497886530cbe1634038805100aa256c67c93e70a3e447449c87a3125133e6b758d369953194c330864b0cf63d0422886590b1a09bc0ac836d0a6a403ca56895525e234dc6548cf91a213d06a56826f1a5a0cc497886530cbe192c36a836d248234749cd89f5280a2ec47a054ad84de4f9c2c8858b045a09fc109867b08065bb4b638b8f0c1a19bca56921ead8f197c325856109e94f9e0ac86d106d933e62d68b8892ab16342c893ba8cf719ec32f864b2dd2255427b4c9bad8e2dea4aac6d12dca1c9a33dd6e92dce4bc4329858b0b1a164431386290cf609cc080969d04924f9c0ac895519362e242d68cf91222428267cccf90b2e3212b74d6e927cd5bb62c58b82add34bc4b7496ed08aa189ab76c1592dce4bc42c685910b1e192cb7486270c521c0c1398101281e0924a3a947300d600d4850895b2dd732a42d68d10add30564330864b0da20d9c1b6826f06755b9e97886610c9634dc9f386d102b20d9c1b6826f0e4e0cecb72c6ff2dc15b8eb6f951aadc3197c32584f89a071b441b34c919a6e340c2cb8c908f931f2463a56df82d605bc85c56dd81722e32b6dcf531549595e5999657171d3d4e7a98b04a5e34bc43678d32adb32ccc1e58b049a3b197c32581551a3a13d423e84f6adaf1b3c13b86530c9645e4b6156d5a8e64192b69c4592d9d205e40b96d18332061c5fe56cf84ea43625d8c58b0b1a2ec2b66c58b0b225a6ab65c6010ae21222b64cc5d05323182b63c1e5145d5b1613986b2ad83162c2c682772d815b0e31586cf0c595b0622985e8ad7f2ef462e829b18b15af61168331057d5aee1648c5aad7309ac1235549aa9221223e6c7cd109240a23f7c6610b16192c19a8b830fde2e3a40bc81717fd5ade03c807506055ad6040807f21b15ace12d825f18f9302e6418cc30642302ab58cb7b139e28bc2b481e50b051fbe30182bb15b61fbc53b56af9a1215dc68256ad8b1a163c288842c993731ec2cb8c9aa32b053c0f947ef875a46523e4c7c918b116663f78598ad5703bc04456a986120e8c19256a7842e29dab52cc91197a0a6c5ed56a39922334c1908c1ead4309ac86b569f8ca6197c33086590c96072c0e387d8ad3b162c2c882b32d3709b41165699a7aa2f62b4bc00d265550f6086943c9eb70c7c1908f5aad2b115c86c56938ad6445c23184852a4e122aab8d5711c5a06846ad5571833a55c28aac45522a9570e89190bd2b8555c60d38d7e9de355c41ca4d87807e010471b8d8703323bc2879c4d321e55a4629a86d4a443133c91045e58bca179c0444ff99ffe37f42498ff89ff740047fd84931c0112c623484b0ad1f01bc03994bd0a7e1a9c2699530a23b0154027845f2239436e34690daad1b1864b1455678d4a5582a86cf3d0b5a3cc22add50d20a2156aab1c5d52acd145e22585170a2200c4214553180a201542915499ab6654c28bbc5011d59428602a9498904b1824aed480f88ba20948bb90a68b3b215481188570f3a21643c6918b0c1e09f4184839f0ce6085c94f90a105420c94b2683290b3a10fc130880eaaa31b949b4863f2ac555262679548a0b3554482c568ba12a146a8cbc617232d5a261d3827d2d0f0f4cb42c61b10a14b1e1dc8287258e1c1ab41c61107621bea9bdd37b10855a060cc8d9aa7af06c46f9529b899e4f5c94d837d10aa17dc85a5535899e54d2853c699214d55be34386ed0c0211bcab755738dda55cc2af51358c2244d2ae9c69b2ba559fe23580cb096148b61d08167245943562c3860d21aa1fcab3ec8430df11ec63d8837aa1b316342c585e890a32144b3e863721b159f685a863110a159ee42d87b9061a4dbe34b936eacf30e9c308827d0f7221342b381670df618dc1bd54f78b8216fc1fd94f6a32f0f2c6c28239232e0b3aadec15d2b7959de138822caceb0c54148839aace751a405a567188c2441ab37c68706760cdc1379240acdb1c8495e4fbd882a3ef2853c615214d484626786952421536e0498034a447488c2a55203a9a6480ca6d86f4acd7076c04c81deacd31a1c0208338a7db13149f655218d0e01e402080772a411cae2098b3c80b71d6c395805b0231583e22f960e9e573cac1255667850e0ed415d566583ca270ab31c04b0f0559860b4928d0c861522b1fc81b2c7d597e89687f28b5f1a3c20a86150b5d07e61c781f8a2571a3c89550f98b0e43e2b2ec2070529596e04a80b529a159661558d88acaf0ea44e756558c121212a55c1c52955) (ReplayFast.packedGroup 6 0x45e4037913e92b3197c325939a928f112cb5649419282251c2b1895897330af41e3479b8cd618343cd49dd973227742b48b9a968f0724a414b45838e07da523c5910b1e00fca6d495784ce244e16d90d691770984984481385ba51822aec1090ab91fbe13b86d32d291ece0e791e88e7b012c12b87368b8f1984325969d284110ce21996cf19f516c615c945e8b07024405a455d8286046228fc3cf15210f165b4821714d50cde47c929f1125079e0da8be0819306bc0d88bde8033147c2c1835300320f240f383c5066e2a942ae80c9092a5b743f7839d0c5612cc329864b0db614942c58b8f17061fcc42687312d61160e00c83c9078a0cdc55281e701922c14301866105ca28bc1e68b331ee20e4a19bc3c503ce00641e48aa5066e1576301858d20be2ce417243378192079c2ae8b050032180c2c5858d0b2216c41a085831902325ca0383368b07079c2c180c9078116c606481e70aba160c28f83c11981160e1e28aa51222080a1e2cb0500320f24301866107960f5c5178b33122a24441e241e7960a00641e4851f0c061984b3481e707960f5c5178b33122a0f16b6f839a83cf2a9400c83c90c0616340f3905f05ca0be4b6641e78a3e198432583388193147c32986610b161644325827f0b8e1cf42c8827f0b1608c400c8b050b8e147c329864b2dba0cdc36b85c318fe323c1a0849518f500665828019154a03242d881e705f2192c28f969d0cc20ce41e343538b1a1644133824884070f14029860307c2255c1e240c98f660d4c330851f040622ec0648ada86a7079c10189cf0f66180c8d886610a3e22ec1e28a2f06a6204c1c18b7b03ee07945a28c3a878b1984b7143539226170c1e287b303ce0e7400c851f0ca6162c3258b832dba1fcc36d8b7b139e2134292862b0ad21cc425985832d620f841a949138b62198428f820311761ecc0f380c9078122eeb3488ba8193147c330864b01920ce2487c11f009a10ec91843538a3e162c2c68cc3195e098c0a480e917122e0c487891306a50f162d88b8e8193180c8d8865f0cc216342c8858f20be0b9c17283ed019207540e992f884070c6c2d881e70f66080c52383c5168b0574329865f0cc2192c51789cf02c255cc5b84a478406057418d85b103ce180c330839b0781080e18d86030f6616c40f3851f0b1a080c1e282e520be302a1e2c3e10781080e18d87b30b62079c2c58591078a080c041822f16890f1618d851f0c06163417482e720be291a101c6030f6646c42d881e70a3e080c5a383c4840716340978ba70082417c85c809904052e9e6058d1f070647e21e2c70d0636180c2c5858d0b22007401480d100fe0924117903305ca347c1c183c4968f0c6c3d981e70c06162c2c68591018e2d1482f823105ca0ae42d881e703ea0f041c18bbb102e273a5a2c31b0b62079c28f8c0b148f347c4a6c3830781204e30182e5092a33ca404c27d2bc11ece00c8aa48b63171c2d8827f0a3e194c330858b0b22192c39ed6dd0dae59dc19c45b18b2209fc2c582310b620cdc64145b18b62192c38085c78e4a5b722d8c59104fe162c11881e700321bfc2d88383154a0cdc4e783e1187a28bc0b0909f16e116c60f3827f077912562c6859107ef09ac12441e780321cf424a81e719a90cde56d96a71705079e28f8cc10b62180c33081e707320cdc3d996df07ee318464d89ce87ef198430183990a3e33042d883370f665b7c0fb43378a3e0fdc56d41e78a3e1984325833703ce2b6a1a9c5c705e9079e28f858d03ce325c82f943683cf147c660835506a60c6c2c58591068a30b440481e7010608bca0c48098636147c66086530b1616342c8858f0c960434a0c8c4327d208bc67280870b5a3364215842d2d5a04b480c86db148e2e9c0b48b4483cf04bc0d681d1039607546218c6117d60374a1f874d0eda50540f345b180a2014c4a64495892a16c22d9c5b3075e0e845a345b3940a0e8c4de45b18aba09fc56d8a770756273a2aecadb171e0ebc4e744958a3e0fde330864b066d080e61f8c23068a3102047c5b10c5500662c68591058a093400c83eb2db6326200cc2c50c0619841fb839b07e2080c2c68591049a3d4c61f89cf092a316c07e81cd17ce023c00c8e3f03f912560c28c0287ef16342c882c5049a24544888f532dbe0fc464c4203858a1634b6d8494803316345c4869b0c2e243c489858b17061644162824d187e32641f881ad176e147c64a827f2a6e15745c78adb10962124427866f060e080c1a990a522d20d3493485b30216140c1fb8018892b16345c4869b0c2e5b742c58b830b220b141268c9907e232241c1839d176e147c329864b1012125413f95370aba2e3c56d884b109219bc18390a522d20d349348bc90b66140c2e18b650a6a1b6a24ac58d17121a6c30b96dd0b162e0c1628591049a2edc53b827b0e4a2e3c3f990d51096426485282d3179216cc2e184950c56130c5ab4809adba16345c4858b1706164428f86530cc2192c36b85c31792204c404872f0aba29dcb3b929f06722b6a2aec58b1706180432f827f2a6e2e3c4e78adb0c1a47d42b085670aba2dc2644c6030cc216442c7839902de05ac48a891100692ec66608c5f0336301a4a6cc2d068a325a494c085010e0d9228fc51f0ae245ec32f864b09ea1b44b6e46b39a22341233dc92918cd14c624790948a3f))))) (q (q (q (ReplayFast.packedGroup 6 0x10c048803501de2ffc62c865f0cc2192ca0480cf090631b44188c25022e4c34a308c610676318c19181a9068e262a418c6010b1a04b4aae473d98ea155c62c825d007631a4221873d0e6e1d64027858f0b22010c0488035020a2ffc24193f1023a4f2c413c8190c551cf632f864b009a01246338c250cf7111cb56939a8aaf31d42ab867b0b8e18aa33dcc750aae31a42c5859104de34b4116831b06622ffc33d8c6b028e4fc4241803918c20a5c2218603177a0afc07381a525b61cf44898c5a8cf7013c021860108a213a40ac96ab0911155e02780430cbe113c23e80f50aae09bc696808902b257f22abc58d10de319c21d847f177a00dc2c5859118be155c14b96cd0462421c62e831b18b603945ff8ba7028a047c3ac873c8aaf317c131858d10de319c21d804d08fe2ef45ff85c7174e051462e80e521a502be060855718ed02b65ff8bbd008619ec3ae87490efa02bc05680e5001e31749a5881918bd19ee5ff804f0c06163496f94c5184a317cb56815327a241f433d897e8fdb11fc31186b3177a317407287ef17fe317c5d38145015e1d1c3ad811f06364fa49e546b38b16164414b96772d7d155e67e80430ca6192c2ab87ed0d66189c22988268d6733f432f85570d661fb6274883108fe30f23a1c5910b1e013c04887428aaf33f42ab81570fda20c2437c4a5212920c627480430c0220c424447438e8600d2418c0f702ae16442c78bf9009e024401a81f50e87197c33081c9038a045a2abccfd0aae20c432f864b1272114c02186530c961d0c36c96d7223a21ba418c8310c4d250607886530cbe163486e851d03924652418c94119f9155e41885571283197c359c47d27d5155e41880ff08fa2e6c41880430b1a123c84a844f08fa45ec07f85570fde055c0d689410bca0144027805317be2f745f486b317cd2506418858d091e4254329865f28ee26245fc455782ae03fc32986010cbe192c31485571282454c36b947713a22fe24a0c58d009e014c5f68bf717e22f9c2d6894093a3194c32f81fb131307242914831891e010c300865f0cc216442c7883109d212245fc804f0e1a02440e481c525f120c602186530c964c4c31388278e861b640aa96d70f8b01b40fe4743ad9e18b2060c0c118e233f45558cfd08fa320a359c345282d106e09d911a81832a9c060841b18e1172630084ac883733f420d847d01fe11fc2778bcd17224542277c58d0986425220dc0b719fa18042c68bb7016e18042c584ab13aa180405b84ab0b1633f420d84530cbe16342e485e909de053c0ab882713a113be67e845310de170c30084ef28b64eb4b658561195d172605b860304ea09ac6588c9d05ce0b244c4441b883603dc2418b92883702dc6448c0f1a1e2f3401c841b0886180405b84ab01c2011c2c5858d0912527c27489d713aa1d1c68385c9028e1cea20dc0b70c0216345db8d0481832a9c67e8c97083603043a18601082602dc25586030b1a1f14675862b06a61acc64f82ed059a2aa23e2c601016e12ac2c685910c5620c435989d68e87197c325847d01fe1d0c8a881ad2b0a13d23a7c13b2c391d0e23f8bd48183104c06080db01be1d3c23f86231785030620987430e8e1d44a4f874f08fa03fc23f862317861f140608b91835a2e6a3e2c2c505925a845e0474f88a602dc30087c48e87114c20980b70c021d0c0d691510e9e1f162558bcf090631ec437945b04ea09ac5c88cb30592327a3a7c47f0c3e2f6a3a1c413016e1d0c3e2874f01162e4423e80ff17351d3e05b84130f8a1d0c2c584530ca6163405f874f0e8a02a45c880ff0c3e41840fd80831f1217a25cdcc7b03e92e4622986010c0612ac5e7848310de31ec4c48b9128b51f16229804317351d0e2298043058a5a843a18c9f05922e6c6594743858a5a8423f86230e8600dc5e082c917851d0e3e280ff058a5a840238c93196a325412f87432b0a328265ac0ff20c11f1607f80470592188c3e2906119551f1612a87432b0a32d23a1c4392991106e634847f177a00dc04580db015245443a38743035a1d3405f82c508365a8462d82c90c46317220dc75b0f8a011c63a843b17fe4b7c612841b18be0514131873a8837255463a843b082619ec20d84fd270d32be2cc89da93a30c2c4e846fb874e1bea64bcaa70c02104c05b84b3095626fa5c8c26b05cd2a9e67e8aa7172230ec64b848318da06445ff4ca98c1a19bc8724c9b816e322264bc81717792e465538b91192e313a64cc06f03f9325e60c818d17a93226300858d176d320e07f8b9298f7055c9f84c418aca2772605c66f27292ede2569094972303dc5c88b93a33e4fc25c8c48319f92aae2c6848f212a302a1aec34306b92a9e05b8cfd0c0216346388bb708fe12b484a8c0b0ca62edc523865f0b1a33f430080b708fe12b484a85230906155ca54827f17220c2c0ab8d290ca6291c32f8523295209fc07b8c191a1606a4671930d2a9a32dc05b86030b1a33bc17482cb1556159c5534b918c0202dc256865f0aae2e445c985671a512ede300865f0c962edc27a94c3091130f660c8d29034e2f525dbc0b719fa18042c6847d095a42545db8c0b9a2e124c6854bb799fa13a42c690950cbe194c28c8bb706162d222ccc66f0c1a16625dbc14f255d291e028810d148d2e9e23e8c6d08fe069c5de4b9b8ca6192c13a96cf0c42) (ReplayFast.packedGroup 6 0x1d7c3d780f908fe14b402f80eb0272331c048895703d60d6c64f81ad0682033c16e8cea8a5b030422980ab028616442c592e9286e047c1a9c75928f9030667e80630b22162c97480ad01f211fc22984e908a202ac0218c15182215dc07580c100a2054cb5691530112303c603824f009a10dc0a4916e818302ac67e806308fe304407584e9182a15dc2c8858b25d230042298bfb018250dc603835304b6300c1a29112818302ac09e8cfd00c611fc60884e9182a15dc07c845308a2010c40c915317ba01540da8c0f086e0302229ccfd00c613a40558bd308a64c342968c1503463022296ccfd00c613a4055819d0336337a229ccfd00c613a43bb80aa80c702ac67e93f108fa018c22984830f0609d4296867b0e7a304c0cc8bd08f0733f403193f108fa1e0cb6196c08f0702ac67e93f108fa162c03184830ae2170c2b0878318262f440cc8d2113da16644f9478399fa4fc423e806308a602ac24185710c061984325852d280a19ec39e827106722e6233dcbcf03323042296d3f100c6170c2b0852d0b3202ac67e93f108fa162c69089ec8a5b02ac67e93f108fa15c469089f280c719ec29680631a4a095c4aa8ca080c714b433d87a30a5a1e0c12b867b19fa4fc423e80ab1062327c2bc80629063255433d47ed8c06162c2c88c7d2d7a34b2031c06300be093c2c5859112aa300c5e091931a5a08b418d8297033220c23c1c52d00c6017c127867b19fa4fc423e80ab0b161644a068c1d0f0634b4116831b06620a5c672819b0fda2f64418d2db28f9204e07988128fdb19ec29687a38f06162c2c892e912aa4fd23c1c955232514b62968cfd27e21fb429680ab19fa4fc423e87a32852304c68980eb0cf620c448980390e6e1d646928d0726121dc43c18199265e4cac0f48c33020a06b48f048318f0602ac67e93f108fa14b468980eb0f46163484a848f090650a460984bb17a224e40cc87db10ea1cea296c7830a591d5e0cc8bd48a5b33f49f8847d01561d5c60c93f119fa11f43d1867b0a5a244c055814b007201a43ee84c1106124e601c80371771244e4aa83be906333f423e8d168fd7061441347578906349a296ccfd27e211f4055858d212a437424784fd09061e0c693814b0a5a1d5c3f88bcf182200dc0cc887500d119ee67e93f10fd619ec418848317b120c667e93f10fd619ec4188483178920c63f5867b0ca6192c36d93f119fa1fb49f88cfd08fa02ac3578b770af2120c5e748278212509a3f6c48317a11fae301858b0b1a164412787eb04c2098c12e8257195631fc64a822d2d3a501a3f5c24f0b1a164466882550492329a33dc7830156038c67e93f108fa1e8c33d87eb28ce30723f5d3d5015519ee055867b0fd6066460347eb8f06194c32586db13e119ee3c186530c961b6c3f5867b18251fae3c180ab0ca6192c36d819913e11e0e0558cfd27e211f469040af836202ba3bbc7771896061460a4777831606745fe47759a2a06746084757888212ec3f5852c8e7b43643568e548d6706c4a4b455781d2038c5e143bf809a012c64e41fb849e435c8c9413981d650d2060cbdd181e3044057c4930ee902b601c803b180102ae05580c1015a31ec07881fc815b02ac06080ad015e33f432984e90c9603c498c86db0ae21c9c0fb81cd0e3903060608bf2815b03045f98cfd0156010c30080f1077e02b4274815709121d0c0fd40ad99fa02bc05583bf0c42162c2e186530cbe1644325895909ea5b2c2b581392cee155c92481c90159155e2c5859119fa02bc05583bf027259dc229865f0c9613d42b589592d9603c402786210b86010c3298089029e02b628e894106162f540568cb70536323209cc45312b203c402786210086180c15e827127d207dc044831b035a07240e2813912820c2c5ea8c37189e30640c6911a877f187c05740ad94fa29ec53f8a810ac61662055c0af018233f432f864b17c602b431083bf015611f43f684f4877f1b3cb6040ab99fa02bc0608be317fe317c0a28c69007202b422985c30cbe192c62e80ed04be0efc86c86cd0e4a31ac4ac84f508822ef435985610aae31649f4831b092a316c02587370e8a1d64055800d0239155e30186610b16192c109832106720af4529859914a10efe62f8c5d04be31a40768bff028a00e42c78453009e010c300859104d609c462d8c592796012c1df8c6b09d212240488035020a04743ae875f222a514484183452d5a30921dfc04b18ba03b45ff80390a4a11044ac86b30f0502b61df8625089e03d423f847d0aae316432f864b2d7e2ffc27a8ba7015919ee3578b76877f31d4634844317fe0efc5de80e70c5619ec0a2814718be2064635467b8aae31644ab8c5b0402012c63a825d0076010c39b87590cf64b5461d467b92ae316c079804f0b22163c04c943d006a30940829341068e204c63143bf97fe0efc0a2814718be209c63543bf809e163c2c88043012200d40828bff18d231d42ab8c5904ba197c330864b0e7a03b462e895718b6080441882c505ba244ca1e8c3b107e24e41df81190eae1ddc99b867b18cd0efe5ff8c5906360c8c9e58c6104e6054415b836f0e4a0efa49cc191090631b2489cc6318b2255c62d8201020a02440778bff0cbe180c330864b184a045c1a3930d2662318419d83930eae1de4191942b02320e9455d483192ae316c027858f0b22)) (q (ReplayFast.packedGroup 6 0x30e461b82df05b60b8ca6684a71d3e182c068845b28a60fec31584b3089246e421485bb0482090ca768251124e218c24c808925ee1f5c0ab8525100a39e44a78e0b10fe06742bd4251a64209444618861079e54a411d88d484a3011c022804d093218643eb88590e165a3434b885f1196022429c92f6847705ac18b951a843703d422484a5289610aa0f8d291048907a60d7813d0f41079e37486ef078104e615592148237046c0314129a33e13da08fc5671741046e20196e0823302b406c919f00ca31c2056d43100c5019603280e317a9019603280eb00ba036403184030b1616342c8864b007e4ba408d81390b06321c027809112ae336c85c8c9f020a047c2cb8d1b025207a462481e7015a04646088ceb0ebe0c8c0d987af202a340466386391a4107a62c8858b25d2321c608942b052e531a0f3c11b0272013c01f80912172197c3308116825303ac08d80630b2201942c592e9190e047c2cb8d1b0272255c64f8201009e00fc04890b9020a160c02e80d90ca6180c33087790efa1d7408c8c3103ce33ac16e862128c2034c38b83990659046608c8cda823f03ac2c880650b164ba408d8c870272255c64f8201009e00fc04890b9020a160c66d805d023e33ac09487790efa1d740f38c310233291ca0a8c11064604620f3c05d00be03641a393308253080402f821b052e362208fc065023604e4027803f012242e406c865f0cc20b740569461022d046e325848100c6100c9ff40c18d2e0c3494d40af8b1a163ca5840ad83aa0b7406740ab84760492032c0e9196d018e67e80ab00ca018c2ab847f0181018e0558cfd00c613a40578bd30c02122460c814300ca162c2c880ad0252093c064811b0e8e1d6c08f831b1a6608bc30f919312aa4f6a064c24f04c2098c12e87ed195502b60558cfd00c613a40578bd301921d9430084891832163405681e7020e4b7c0da875d27fa1d2427e949f21ba2f320f3ccfd00c6114468596ad186d04a60558cfd00c613a40578bd3019218042448c19028600e40268737087634cc30f8d2e823702ac67e806309d230643008489023601942c5859122220a5c697861f2cee5a9208dcbdb0c3e2f62057ccfd00c613a46948cfd08fe02bc05585771a2d032667e8063183202ac3ac9329015e13a405492df17aa11fc0648a47186215dc61a40c9815e33f403184e9015631242bb8c4a815f02ac60c81430072019467e806309d202bc23f855717a6032408d81290ede1dc40548bc311762f32094c0ab19fa018c27480af08fe2f4c03285571832050c0f8411b815e13bc67e40c9815633f403184e9015e11fc5e980650aae30640a180c9023651f40558cfd00c613a45e980650aae30640a187590152047c5e2831b06424fa45df411b815633f403184e9015e11fc5e980650aae30640a18bd9015251f2064c063015e1fbc69740a98e8a1d64b4b80a8815f0194315806319fa02bc36996c0815f03040558c19028600e40328cfd00c613a4228858b0b1a18b436694930bd201c4127826b015e42541df80c90eb61cec08d84370eea331ca628c868237306467e806309d202ac6848c85198a0674a6240c9818202ac60c814319fa018c27487710fb6032426084371a1206740f840c9818202ac60c814319fa018c274877503e1030603280ab01d603a465940af815630640a1806519fa018c274848f015e1dc43ed84b90eea32cc07481f0815f1804254875b19fa018c2748601091202ac60c814308a2010c2c690dd2d5a13f42568b77012242e4082811b170a02ac60c814319961d6c3b3811d06aa04a2056ccfd17e616344378d0a80cb33f403184e90c02019424486251a6501960328cfd00c613a429680aa80cb33f423f80ab00ca03ac68b406581824c3467e847f08a602ac0578c1117fa02b45ee81b101921d543a687dd0eda07a403284bb1936124c60740c9815606c467e858d0d664b4c2988c0e815b16442c592e919fa018c0578c0108fe3044060930d015a114c22880ab0086197c330804f0122255c40c90b91806301c08b804b04a20524b568c0f086e4cd2057c0c1261a03e467e847f08a6018c22880ab0086180432f8661015e013c04890b9020a045ca2096ad035a12a406840af81824c3407c85910b164ba467e847f08a6018c22880ab008602bc8a980c903ce07ac61185910b164ba467e806301f2010c228915301824c3468f847f1892198432583390c0216340a996ad011212ac13a8267187e311c629849315b907ae08481b12881079e055814319fa018c2288be917c22fbc5f28bdf04b65ab45f6804d086e1faa064c0ab02420322057c0ab0286014402a874f015e032608394410192079a057c0ab185e2f7c6118437015d030607c85910b164ba467e847f08a6018c22880ab00861804330864b067603040f5881922a604e4028805509561cf43a78353185e2f7c6138c2d09260c8c45843538156050c1a992de8e9f02ac09c8cfd00c613a468a8bef186206d4a21473d8c0201542558053008a01440558139028633f4031864b0cc20cec274858d2d5e1cf46438cdb17de30c419181b5223622dc20a88b08e7b33f403184e9015615dc21b8c8b186a328c128874e83d702ac67e806309d207ac296d3dd0a5919ee21b91148a5b33f423f8d1683d733f406084530156050c2c8858b25d250dc08f87590ede) (q (ReplayFast.packedGroup 6 0x8439e89088ecb0084484473d8e7a224c25c83b9073a1d923bbc55303011d9646788ab0ede0c24881868b12051d1e22d86408e7b0e743b7861b07760edc447828129be22322ddc6872c1214863928702877f0f4c3d1406ba83e0a1c46740218e7a01ac01f80432b22008444b85bb0a420efc3ed4021807e010cac880210b7623e430685210e8e0f6445e474780361f72010c0210c1a16e2010c03f0086564401088af116a45d445985218ad61482010c03f008219c4010877710aa1cbc37986f50ac20e74aa195da804300fc02195910d161a5434987472892008403d84292ac624c2035c73d0082010c99286f1007e1d943be96092a82550cac7806a8efb1a1c1ce83b50efa17c42f5860d11b6537c463477d807e010cac8878900361df43d082810fb91d9601f80432b220efc3b288970fb722648ba889a8f470a04b42473d8e7a1a1c308829700821e8c820830f073a59a400d803f008656443b287db0fbb219445288a9114e15a486747db8de2010c30d94a50e8e512403586d109e6158437c8843202643a485b88c48f47184414b803f00861e8cac887650ef91e8e30883a704fa1e86b43876e8f070e9c428477d91b2234c8ba88d68ecb010cb49473d9156006c450803f008656448148843202643a439e94490ec91d1e01f80430e8d1cf68148843202600fc02195910e7a5a344604777803600fc02192bf216a1864ac888a48eeb0f4c94c476f80362282229c30708a51db67158e5f0af239822abc1671c21006e00d88f90aae010c8c7401d8d42175436a401b8ede155c02194490cf200743bb84f309f21494266801b118a1a542ab803f00861dd4ab188c92246215c3f08505082a1db23bac03f0042010c03d87748eef00742ab8561243e12e4466401d91e6006c34b8077003a010c2ab9449026619e4371877710aa216c398877d0972155c33c80430f0625143c4c4d50ad613e23c1c0430aae512449b90cb00ee133c3c185610d0a152443e892502ba059c0b088df11160f8485880cd2126075a3c1c03f008613cc2468525096615ec2b2887c8efb161c021866f243e1fcc2b08563073a13e4266866309aa20acadb830711651dbe3b7884320261dde3bb807700ea01e403d905d00361a5c38591230efa1864490477d80361a5c8a0929d0e1e448c44483c911ba0a34a7547778086155ca24803f004201ecab18775ab2210a23b8c4d526ed1dbe2ab80432892210c809801b007e23148e0876dab2223023b3c07700f20db23b2c8e12382239a3aac355060e0c923a7d29f240e53c2359c2170b3516e62dd88f88aaf006c38485e30e4e178c48488f30d66170c020902b0e9e16e447c8041008632442ab88ec8b73006c2dc860d22ea23822dcc01b123e16e48ba474f807e010cac84747ab221cf62f1895d008240ac4a8860d16ee00fc021892322ea250c2b5846309151ace00d85e3008240ac01f804300f201ec8cd95910d662ddc4a8895d124618348ba89430aae436469b46b3807e010cac885e3008240ac35983bf0e7a246c44d86190e8e19f434388b5075a52923a3c5610ad6433c49d473d808240ac2f1803f0086564435983bf0cd21a2c3a386b10a4a13cc39e85610ad624fc867891e8e8f19a401f80432b2220dc41a872f20261bcc2b085630cfa209432590772d1a246239ec04120560efc334804309e61584379859b1092210c406901322565a3448b889709a6085c27b8687115d1ace34580431292254c44f89250cd65a3442c88572316203494f86b1225622e429289370d0e1b7a2f1c077008601ec33f85710bc519f603b804300f6178e279935909f116ee02080430d0616a22abc56b104a41da25cc72522f5114e2c391668037244400d865508a507d6293868f0d69006e0fa84b9003601dc021807b0aae13da0fac01b0c8e07d22dcd19b077d155e29f9581110514b6267936889731a7c229c01b03eb506c441401b803a006c0d681f502f20f8c3c7801b003a06b40fa84b902f107d603b8075035a07d422986f10aae0f8c43488cf02be0ea4296919b0785155e3c788f308a601dc021807b246a14fc2ab84d509ee191c38e455780ee01ec29f8075035a07d401f80412056155c0f28583128624ac2938e271af2063475b458383ca58d22abc03f008621ec439887710e219a430693932b2221b2298c249224114b601f8f6088a723cc0d6890910d219fc0f2857110d201dc03a81f5003a006c02184f909aa23b40bd856508a513be89485fd2cc106ee0dd8e7889833b9c1918f088977191c32a84f8897301dc021807b2512191c32a86a70a7e13da24cc66309ed114e01f84519c5255ac75c44079a9e38840c38e10877f1834308889c86a719a49c8432d8c22202216fc587103e1e248d642518e4a20f202dc67d2afd0166029804f0c120bb2022c5972936101a004c0471b8e012c7439321187230dc00480f301ea011416f80c70c16015ea29862a808b011c6e3800901ea03cc03f804b1d0e4c8412585b90c5500260238dc700963a1c9908c39186e011412884a704160cb4122400780ae002c0048007000a016419181a500b6178a196d32100963a1c19685b91872011c6e3804504a21294133862a865b4c840258e87008a30e40238dc704a230dcb0684a684a3034c016802b01360274844955f085501160238dc700963a1c9908045009a) (ReplayFast.packedGroup 6 0x7e600d81f88cef006c33b473980361ce2493c01b1f75249600d96108f57006c3d5492380365552490c01b2b11247e00d95329237006c82849198036543a48bc01b202d244e00d96189223006caab4909803654a2481c01b274d23fe00d912691f3006ca8348f380364ea2476c01b22bd239e00d94b891c3006ca5f48df8036454a46ec01b1259236e00d921891b3006c90b48d78036428a46ac01b29d1234e00d8b7e919f006c94148cd80364bda465c01b1ef9232600d90c0918f006c7e847d980361f62462c01b217d20be00d882e9187006c8a448c18036431245ec01b21dd22ee00d90b89173006c83e4035803600d2044c01b011122de37786ed02f922d600d9356913b186c44e48b38472229a458c13f0f2a0bda457c66f228d1cfe39f883491571bacadd48a98036197418b8315050e1eaa41fc28d0dde448417682e50132027441f86612969229e85390bd2bed1b76125924b04d61b72452c12b03bd22868c885489057079479c46738b0e19cc183882a913f197c32a865b0c9a5742270c4e109b610c2092c13f024919ee026867a8b47168c3a540a981c602a20f4c10b03d1011612e8044807700ecb3145af8cd616ba44ec69529a9226e3729642901719c440548838d3a220a0f5c18503d51bee30886fa91330f3cb3d461588be4fb224fc615093d20261e595d282130424404455d830a157203cc68700f1001e14f8006912f1c8431448938b1e59c2447c3e52931137626e95dc911b036caef488b8d0e48ea444c68724490cd6343833486771a1c19d4009809200222cfc6870b3d220e26791da83db1b940f6487f88be55da43ec6872a2121ee354938a90ef1a1c84b479f8ce61e7a43ac67129b91cfe336873e90e700f48f848718036116413a916483df097c0f7467b81d619ea437cf3f1fe206e47004417882e0ec41d78a4e90db0ea48c048698e5e408c18493530be20dd2432c3a92479218e00d841109b243bc86280b10915218626985350f11217e0dc81c11ce521460a581490d6920f60dc81b71b8d20c62b98f34904f1edc6d484c308be163c2c68063291a100c25595912762508c412c2f928bd207e1518a2a8a73006c3db8da904ea130c22f91c309525684079844d20e2192c32f865321b214e48ce851c8b47006c82f86a10baa08dc9dc90870d0e168a40cc2ad094d20260c7942e900b0f0c1e3838706731a1c19c45d98bb218a23e8c01b290907ae06e81ea882f4b644c740118ea61f4405e8011082d1fbe0a2832106b513ce23f848109e51fb626986a323191f76377830f27391f6e20a8b3c8f9b03341f091ea8f47006c35484270b8257fcb3f824321ce3df409685228f431af436492ee8f1319e427a476f82a6143429f4767899e159c84e4765901a45a4348835529e20d242e1953e8e7b0b2c1648f848cfb377c6ec82c71be1178e35186792d21023e1618213011d0a861cf827d0612085c339860f10962124421918b0f1a1e74827901f0542593415296a906520dec21f825f031a051441345bb803636622dcce53033236822d3c02d006206022a6c0f526090cde14480b105790b4651f8a17079e2872123c1d123c5049e343937080f705040934079876e410203bc7b922724344427854d0bde1be203ac01b0112454c13a86d680b7006c080905322a61b5a020c5dd2889007e00d805122f9006e03a801f0036228446780410b761d9a020c8bd00b616e40208333073a597c6c24075803e0c3c2dd952080870f943c7403f8c12121a010c3cb29e5007e4558021122201e403b85bb06de016c2dc8903003e170c03c807b0b2617a402188cf00ea188401f88930f9a0cda01fc03f00820b4203ac01f0b8601d445e87f323ce53c2021c6a50b4d007e02188f90e7a006c00f8079048e19f447f42478036228400f80790b56091c2f1473d8036228400f80790d4a091c47f85e3917a0d542f145a78c1a006c45093bd29e5010e02080430b4d016e02d89088cfb09142df45e384723d0a02dc05b0a42178a03ac7a30f41016e03a867d0d0e016c38f876480b701d4909873d00ea016c03c807b297a17a239ec67d00360eecb5b86288cfb01d433e86a5277d19f633e80790b760e7403a805b00f617a4390862905de006c45088ff119e22f414091968cfb01d439083b90b76016c33e890311f223fc43488ab117a224c33685c5060e0d54855467da42601d22ddd4bd00e90b7e339928a80eb0084488406b8d0e4102010c02112120b7c0358077007e010403c8075073a0a6414e85bb0a42352c455836f063e360203ac05b11f201ac39e87250ede22ac10b867d008200fc6c18e3100ee01d443481fd03323ba233ec6ff0dfa19f23b7c73d0e4a1a1c2dd87658dfe19f239ec06b0ede186c3b2873d11551d9602d88f900d6085c4348f6f1b0d0b7e03582df073a1d9402d85bb0a421e2414b801b00ee010403c96b711f20dbc10b8f49063e38ba3d1c041063a0c7c71b47a180823d641918e468f130b7c1ce87650b7622aa3bec30922050b7e01089090efa1dbc035827b0c361b8c02d8297003600fc02080432d6e22ac47c860f042e0b7c7a58f5108b61bfc245477d8ede01ac30d87650e7b16ec1db88cf2baa22f2035c73d0efa01ac449477d8ede1cf4010877d121216ec455890306121a2c88183a110d11df639e80211212148633a85208e7b)))) (q (q (ReplayFast.packedGroup 6 0x346407585790aee348c69584e919fe121c21e800b1a1a21cc1fa84050f8e1f0c3b18761265231440be8093035a0604082810d023a30e418d942d06a2340c667400b9a3210f407586ed0dde0d740a686cd0da234c4667826300163144086954e8017050c99487eb0eba002c3e5840486bb30e40838d1901d61bb437586ef0dd21104628817d0b4e1c9c0d68c390896194430287fb085212b40e9835d19e1110661c8143030a4ca40d7908c87df20cc96092de829b112c28880bf82a614fa023d3131a6a1ba43758727193a327c2d6862b0bce175436786ad1a32196c3248d231972333c22080ed04be0534023814f001230e460d84f7007243740348d0d0fe2140429740479972333c12f80ed0dd6181437787c50112516c0788bd7095a2fd401b808b085e011c3968d0d0e9a124ca3180bf035a0b1416583ef19e116b637586510c921ba407e87270c421b6c0aa88b9105e155402880551a1a32946918d31187216b4280893286bb1b4466786cd1a621ab41ae4c9d9a6a326c84986e90dd61c9c64e8c9b0cb61944a988605194218ac28c85d50bca42549264b95960e2e52650c6eb0dd21c9c366862a993f1bac3748d350e4e1b349d2862a993b181425680f103fa326e32d8651029e055c28e4c979876317c5ff908518c20c7c0c7898e992b18042434c939926325413082531ef132566498f6304ae3e4a649c25504c6097c7b44c8d84ae098c7794c8b9df6095478847bd84c655b23afc2db0767099c1224373831e55641b9875f0f7a0eca644d263006920ee203819f1075321e9439628990b0d5411c8b9099074b8c4c74193831e064c6a44407a346101a006c2c9001931ee0c381851ab506ee63581bb035e371a636c9b112c205a44e14c6b9d7606ec6eb4c69941a2b440f2898e98c745ec392872118c6267a501c9af0546280a633c99f065e193c38187210a42318e61f82a31395316e204803490370b141f4463f8c2209ec370845d0c3a18fc40d87f91096458c31a927a8c7f18fc319909c989f1e4493d4c4b933e0f2c4c34c49879a26ba623c961079a267a61fc30f136130f679d81911c5930d626791dd0d0919de10191068a8b1c8c33b449d882a35b42a2849c986743b432990de8fa3055407f87d08b7719842dd478384fa1e0a618d04f20260c341e7936e985f40a447a82a19096462c150929e985b1a1c8644c278c225a22611c27d074e537a60ac7212529006e027801a9827081c11540bd80725042000c049295e02f4000872c982303d402781590fa1300e16d91bc8fd3140408387e8837706c40dd482982ce0dec8a2882897fb384c75981991ad52fee106824897f30f2c4d74bf79ba23bd41648efe97e305140a48e0297df062c0c28e6297db15b4afc4be9a96613da5eec30917b92f9e0c681871c4528d6079808893cb27944b38a35143927964f289b702c22cea4f2c15f02d227925f2cbe51aaa03ac6a44be581ce038c7124be197c236c46ac81911add2f865f08ee1034e38625f0c18d032a398a5efd3ab03c2076c0788088900320042be4bdd860e2bb25eace69030a3cfa0f7c14903dd2f4e104823086334bbc332831903012f4613e95e6961706940cf8e2a94a329446bb8f13034a388a528cb0b033629425e7d31f20012f16186827d1ad12f061ec89869733367c72881991e350b4616883d517312ede14f8ba78b2e29ba5cdc6a30ff52e6658d83cd16852a4e5498b4316360f2c55b4a9397322a4c1ec8aec97330f4c1e78a8e9727416c1084b918d2e0d2253cc41514f12e16a39947503012dfe73581b51b992cd617091bb0c15209e5e4897e8a7314e441395a0963f19c41d195ec8efb0e843be4b118aa605ea585d6811c912b762b3921095570f540b4863c95530c441164aa7841e182a498c46d12612a0633284f114ff100c0314a7d80fa0d9253dc31702d60e5230bc6172b59294e72883211eb92946711819f1aa128fe7248e41068238e250bc3550d221ad24f9c1a51ae527b6138827706712286a7c84f490d30a0ca8b47118e42189a318c3992676198418b87aa8a3f1594a6c40bb874621a2055cb350a3e2a32009c6310c76159c450400f903a1c3c38890d12559003612980130ea202ec006800f0155275e1e992be93ab09b419a481d903a216c42685632551207642d871113e627b44eb885b0c321c3c40e869513a927ce4eb885b21c6207458f437d861a059c1be49d790b620744eb8251256a2c024ebc57113ad27c6321837693db216c95a881d1601275e42d92b513ae1584426870f0e22207431885eb0de62c824ebc56110b621344eb89ed13e243ec38787110c6217ac37989d493e3216c95849ed90b620724ebc85b103a216c388856110b621342f589d7254e1c3a4ebc85b21c62c7a4eacb1122662c2a4e8c3b90f6e36a413a830301e6470a4c4d4bd16ed21b60b3856710d92576374860a92b3117c9d880f321ba12aa4abc4610801254e45e84008e271c4c7ed495182ba580a4a7cdad1b1a16b46d949498bba189a431c86309e125162ee926e9287024c0bc49419ada42f48e047e38c2610543f148b387b222ca49fc69529ad04960de813f06860494a23907a92770d14961401b80364552101c01b040524e600d96de926f006cb4f474380361d0a2f2c01b0bc924c600d956e925b006c850492b8036547a2adc01b0ab5) (ReplayFast.packedGroup 6 0x549408680349c230e0c1f54e0d81d203ac7d04975930225d411e89729af3169c2154c9f8dd20ee46bc818084c3327c1304e078a26077a6aecd5d034e380a6dcc6ef070e24e43324d3b9a76069c6dc4e0586860d047424d8b8592362a6ffc093294e0ee40c0408d81ce02326fccd4720c925be7568e691f9238047f88fa91f1e04ec1a1896e9ac339740c88edc8eb31a0c9a640a98eb24b7c0548d609bdf0ae4834807f04593796201806305c211e26efc58f0b1a1804b1c4d679ace03ac0748fa29acf3c140768f349acb06740c28c4c9a534c2c5f040dd81d603746fc49679aca34a44b38e290312385a4b3c967032e3832694cd651ace066c6944d659aca38844b38e4e9acb359c78c81851da52fbe6b28bef1d7606447154bef97de067470c4d659dc2398c0c28f3898cf0ccc63390849a931d2c126831106692106a6381aa880f101c4208d491aca069c7064d49832a06446a44dd99a8e549a6e8caa90465370e6e18f3e9b8b03d48f44dc39dca06bc7564dbf8916182410888c09b7719e436b455f89aa157a6dac08706d936061e183c105720ce20d1cd81034638b26c0c19d1b0136ceab8959a880b101479e4b35966a41322dcc5b91e3935566aa81592109355684291e5067531ee78f8c7b1aaa386a6d6cdad0cfe0f026d6c701078136760cf819b1ab535360ab913e9a3b34740c381851a9936667718e65031a36d241dc83b1e09363613993fa9b0f0e941d48a749b07238419d41a38346394a6c0c1a91e390e7e8b9839f15b135ee18a80349af309fc9774d678352259c0c88eb0987b359c61e8e650316386a6bac0b11176351a6b5c20b048935a60c2819b1dad351e158860a97c75aec5f148419082101c0c581a11a8d359e61e8185033a3b8a61ecc3d1d79355e274848699fb194c99e8cfc9aab06646b84d53850a0af269bc8690e960af24b7c0df0019035616e80d480eb03e403a473d80e601bc29f44518cae045a203c40708a119f639e867d1a6e3e5a4b1c3970785257e4b1895f0c2225ba4b3c19d0346062c7084965865e48024b1c96d12ce25944b1835312dd2e9e1c2829305222e9a092c029024910162028dfe9a4304fc69040a388ca028a092c12503b12fee82f8bfb0671353e13b93e6841b1704a72820d20d5352e14980d299df33bc6df4c5b9386158c4e24aa9955242124a9c8c118b6254a644d3b514f632226a1c29300692aa655483329a7f0e0c1e14d37859a3d92698c6eb25de552c1f2817a9a5b0a142ad48bb8cc2197c45d4d29831e3ae264bc661282a325a693c8e121093496347868d16bd348e84283330cc25272690c3450019347e4d88987131e21d44e64c9d86220ce241dce8b035e3b12130cc9d04c23d2412e8f92880f210470b81871aad064e41d8407032656347064d1d9ace06647074c0f92c2286c1d48a2c9777286c0f28b28810f021c98e4bb980c6303c603814910e5205e40b8bbd2da22ee40c28bba9a37272c2f6898e9a2b09b451a473d8e7a19f2689c3a1075e2cc2160c6030581344697783832b8d343606981d89a130aac3054d079c96061476741ab9a1a341c6848d49035638a2686cd0d033e066c0d18d569a1b36740ce81a11a9d34260d4953b1af5341e6ba953b1c4130e61f281de917322e461c4d03889610ba680c2ad0c1533fea7695ce99fb11e425d4cf3812651aa677c199033a350a675d47b03bd337e1ea918499b7158c31f439fa2e60e7c53a4cd99d1a3eac1a38f6c985f2c5c5768a5b185e2c624a9c9530069335621f843b1fe5333e366948a8983130470e8e1f063a3882663c15328f52ce659c826d056648043324cbb807200f401b8d529947522496e8ca2992706dc0da8dee987330e4701813f1c3d093e127824b192532761308c9c995b06dc72c4183805a060a63ec38d0cc92ede03182c3178632b465d8bb718f933166618fb31d360d147c14cc399863a441a08e8299870d0c1a38f7299830d0c1a38f74997f0d0c1a38ef29177045c45d4cbd8b1e38ca65cd1d10679217e6e2885f1d3532d62568cb3895e119c216404d80920132658d4ed23bd32be1a08e6c994f06bc0db8eda9173050c45c4ca586fe1992130c26104b2097c64f8f56993b327c64e4ca38b22199264fd2d71925327612d82631e9d0136026804b1d01099e029826701111306260831f06423ba2646cde5036e370a20dc5010835322e4708116987305140a1813b1cdd2fd66468c8a97e332fc65e8664811b1d743a4808c946b013c51a490f921e374210fc21f06712e9e45e84f9022e316a487c85f1e4122e60a4813d1c0920be1f381de8ff708b419c47f1809e03bc04447eb8fd63e7c7d247eb8af215d47d047cb84da09cc19c47c786864b0a3e2cb55170e127c5b747c38396148a3cac13f17e10d7e12f835e8ec71bac04f88f8828f050c0a3435f828a4ce41af42f18f2a0bc23b0cbfb20be0cea3a6c26f06751d16354905e8b5b00e413080e90286243a1fac05307e90a6e14d8ba68a5f47fc21483fd09f111060a8947a880b06d475543f591c200d4102833a86bb06d47054147828e04ec73a414b827a052c7034351a4fe0ce2098c0df01ca34fa053d495026100163a28005014d04ce16382cb1b7504960a98132823b074487a410b82160492082c3f90069011e0558aa48017011c6398c1b028634d437686050dde)) (q (ReplayFast.packedGroup 6 0x3d9a147d3a5233e03c498d828f1c4e18bc2ea8d031c8d389e9d28157199e18aa3f1c4cf0fc537de34390850cae1b5a6cdcecd1c9206346cd4dd38cfe1c0a6e8cd931c82063476349a7974a059c5a141bd837a269c7924dcd8296051c7134109807248c40844dc18d0e574264ac06308063252659c8db0735329e32586610cbe2a025fbc6612d9a0cea5e7cb63164a0e8c56641839116060c6934ba38b161a0c9774ae5979e3cfa2f0c2711ba1177e2f085df0111081e103969a95934cec1c58293022e00d23a8cf3703663faa147c28f0ea218aa147c4ad0c56175465940a3851e028a0dec9a703792996ab18726943b1204005933c93eb27d40d993d693eb3b6c0dc8dcc934f269c6538e6a8d971b2c3608664934f06cc0d78e9e836f3fc40db8eac86bb0d746e049a39be63a7c0da8f248ea31134257472d8e5a0ec41d48a648e5b2a1c1d28b4081832e8c5ce8b411632059c06044bf93ea2ed2168c9a712d627d42b38b3b047a2c4a001c2d1168628741ed8aec800352bc000872d0ea2000c25f47eb81f61faa4bdc9810a4e25ea3f5d215260d06f675d81bd1cf107a607581e88aeb1fac2ba85770ae6374c1648ef68c93192432886da91fb068c79d819b1cc91fae3f592fd11fa3bfa4a7c6950d2e268a2d9c5b315920ea4572457597ee1fac2ba8f8b059237da47ec5731e011b1636286b90cc910ee21d8ff4806f00dc4a788fc9ee751a46c449b99ede26e27b8d65d052a083c19a444f889e11242004e618c2239826b5c60b28d25972134c2691ad53dbe33492a4833f4fc40cf4f438d2a1a5c587483190623d0a0cfd011033d3db697192e5149d3da67928feb0aea3fb27b2c3cf133d3d267a490089ec72de44e283af15a134b637684691a5a182a145c28b20ed067e8e5819e9cdb0d8c7364f61882e273453a83ab15b1361e7b08d8714c20ec45984f61936225dc1d389cc9ebb0d8c1b08f588dab179436a4f59899613240444f5784da49fa7a8c28500693d0e87890028f1313543c448319e8620c479b4f438aea15dc7fe4b2b96f229b41d889c4833f3d4459590091fb2067c3938b5b1e862d9a0cfd00920063ce42bc8fff0c4a130c2658f57033e270c4e089cd137e273c6d8d0cd2729067e79c819f12ce529c6d84f578dde0a1cacb4f538cde4e5a7a8cf211e9f3d2c7a84f499e7e15d48024b2b96562cc45958f491fb22dbc5b19657289e3d3a7a4cf4916563d465b7856513993d3e8b080c116052cae7a48f4b1e9e2ccc5938b25272a19bc595922126c62cba7a7cf4b1fb20ea44e783a913863d2c80487271e9e0ea44e083a9074e48443378977128a271a7a7c3a3159a4844337936315a53d2e2b4856313853d267a48d4093eb27d45d24f4996b62d9c7908f4396f62de49088f418cde4d8c5b949f58ace27d2790ce1913893c7e5bb8f1996b62d9c5bd8b7924423c462b389c49a833b045bb496d96f22ca41d18ad092d735045a0496992d225b42e2896a9df7375c0e08e789deb15dc7f647c38f861c72779cedb1cb206346d34e9189863a446d44ee99c763b9ea2f91c29dc73e04a538bee9db348acb464ec195f60a8c5944eab81ea11cc88380d29b6f39a46db81991e7d395e71b954a9917322c4a9421f8622087a71dc4e92b2138665b3856716f137567728db7031a39a2677ccef1ba9372e5a182a31635207e509881f1435372619e95eb20bd36f64d889cb047a267a6d2d6dd164e2be411e8b6c9b174c1c3164bad9cae3b640c68da4967f2eb459f823d162d35067558bb49a7b132c31649b795a22dd45bd8afb15360d5418383d9226d061e0c38e2b1afa063475d49a793ea269c11e89b6826704cc6a082c7059634f26a0cd8b1a8104ce099818d1b7a0b1c1658dc89b7b372c1648ec0826704cc71d82c91b79061e7718e19030e3562771c199030a35ba08fc7f3023d122e30482932caa122c26590649a87045cb3a8d4307353b4e1ea8ed29daf21648c5961f203d3b4e9b290252569382e8f38a169b23116422a862a995b32b470540e981d2038c6c84ecf88b211543174d0f80c610fc21a8d0e9d8b17142cd4eb98d1619b494e835524bd3ade57a835515953aae11e8b189d3723dc1804e91a96a12aa746c317070a1eaa6fecdfd03623b82745c2fb05fa0222742c28110d90c0617f830101113a0e2b492609d03158c7314e7583be0e0c0ec46938dc61a4c8f691229ce711cc31648af9b521b345d9489b915e183444d884a9cdb0d840444e63a19a40d437b4e618c1a29ba72fc5f123e9392e19c83c6942350ec5bd4a0b942250e45054ca583ce32941e04e479ff62d3271cd009200215dc79f4df59e723aa40da8dfc9bbb37d416382cb1bb9223681d888c9b5739746d5818d1db938de302848698d709dca47404781565b640234b7f887a00ea0ddc1bb16fe31aa719c45f236538c6a2f94a703c137ae41980110ed131be6378c729acb58cc79f48a98cc222a249bc1cd126d35266f58f1a978b492c6a441bb82ba06ea555c56315551dde1e68bc48b4702843bb405380a6168a3f7c25b0fdd1ce6391873899e304ec99f4cd5888633520a5c143029525762c6895c89bb119c26e48c9871a232202dc45500b524863548920922f1a1c48b4c6f99e206cc6284c17982e35946374e2fab9a1e4a710d6491e7137e6a348df89c3b03a44394e1783be) (q (ReplayFast.packedGroup 6 0x575442a8a8720460be4929815d2c0612765cb849d114e02dc11a95f492272c641868bb50d2a2ad46509102808301045bd44e78aaa558c1218a3e85a31bb42aa95630baa1a8412186db197a246c49484288083139c02082d107920ea4489866f2396296a2dbc7352245139e02080b309ce0b465bb91cb05a1139e7a183c9075219e4526404189ce1a1c7a183a9008228442db8b770d561c9c33482d119ee33d490184d52261296e9b18ba917421cd487145b787523d04489404189ce1a1c7a18041075202cc2c68a1114b62ddc393866905a233dc7e6920309aa0f0c18293d9046e16dc3324a5b8d0e3d0c1d48a4d8aaa175435082350db60d3c57d830d18ca2e4251fc68709aa246c8ff84f6923758bc211824889cf3d0c1d48a1109ce57b4acf9202922757b457d44e78ce22b42020c3a91e862a4c489804116ee08f454783bf184e183452d902d167d01061d4804109ce2a3c55995ed0c2619bcaea8ab1128a2932273c3a9077e440c306830d26c62c5a020c5550e96010454d83bf22061834273491392260c241868abe9227440c9018671151516be541902d17410a3e6e58b768493246c82340b381662712115c3e5029905fe68e8b0a816702cc33f817f0ae256e20a6c7210e3502ce0bf80b32636021c147822b04920f942d7814d072e0a34149872d01a6364405f81d68b5f05fc12483e50456141614395b4849314141e482491aed141611580b3051e053428283c31e7607720a6c1db029a583a282c0b302fe08ac147931b03b6077438e8153299e14fc0148d9105f2034a23cd0650fd64cf423c80970909092688b822b82fe02cc11583e5198e4c6c147871d0492529c2828ee92b25141614780b30e7a4c6c0bf822b198e05741f289130e3a09245bb94ed1a4a05bc0b585252b4a43fc1e38a3f14fe2d6c2828b97175e16bc5d545058a0a2d9a53fc225205528fe681895284930f94375828719fa29e461995a4845705fc8e5822b07ce35dc5948a9b07962bea115c0b3010e523c663817f2396169c8ad8ca126361cf4147966b29da1c7412496370c8e29fca5383c31a4e06ac528822b09d216a45428d5f147e33640cc83431ce12a166178abe94ff4f64b0795a494f30be41418cff0579141626786690ace15243fb90d10fc22134282968314f22a120bfc9c502fe4e0c59d417f851e02cc0bf8b0f166e2e7c37480b5056e15c48bd80970c4a3dcc53f8484966f2cdc98d873d010e0adc1e1892706052cee59d80b31e3d2c3e0bf80b3051e2c3a5cfcd3d18f52c3e5878b418ae22fba587cb370e4e2c3c2408c3c967705fc88b4b378e4e31ea587c7270c59269e334938d25751cb614695ee82ff05fc396817301662ddc9c18f1882ff1cb49c1817e8e5b02cc98d828f0e5a269c0b58173077237fc77186ff1b6d269e0598d408e5b02cc5bb817f02e63c6225fc4730c1505fe059828f02fe1c9c0d1872707821a1c6d98cf3261a13e423f862c85a30b444d3417f81664c6c1478b0f02fe1cb4a5383c30b7105fe58780b302ba2ddc147856b166e32846738ce90b7211ec947817f097d2cde587828f1b6e4c34a684b0f81661c9a4d3c9a7047a25ac5878b12934f2cdc5a09221167512fe4d384bf173e2ed45d292bb099e4d9a587d221161d35de4e28b6716f22ca47358afa9ae750546304d5185f218b269ec4070dfe064a667c657269132e61dc92c895bf443456f417f96520dc45b38b5b1e422a4c0bf4ca196f22ff61d48b288eaf15c476140b3a97a271425c80b2824b31c43ab8c18816714ec29e8bfd01660a3c74d8125030d2ff6059828f0a7a14ec5fe8ca11c763e02650d4c7223a0c025fec53b0a7a02cc1478e9b298e087469f9525198e3a2cb0b4a5394a63eba5f3cbfd17ce35dc0c28d5097ab0f041e1831104420ce25cccbd51dc92c2e70f8d73031a3aba3f1c093193e529a297cf8104c31bfc10ecb0b173102ce4e28261051e02cc8e58da91cb608743178bef0902061a10ec5250b860872130c9c50a7a333c14780b317de061c0f7c4810c5502ce4e2853b0a7a0a3c29280b30e4a148484f8e5b03de170c2f3821d1b4617945c283832a4908765ad8b7b16ce2dd43f18b4c83df1c9431440b3816614f469e862911ee1792059c53d051e06b43688ccf0d7602cc10e91cb165607bc70c8fd883df2cac2748f951ca23c6c7d78fcf1fbe00e421f88f503dd087633c8d3f078654946dc84e5198e39d4a2f8f8081671aec29e8ccf0da219e429d828f1ef2472c1308ca102d605bc14382bf29fe19e44458bb326c602cc2978f45011208744a94ca18356046c0498cf3030213e4977847f1941098635d853d199e1b4433c84e917663874a7f888b197209842aa8d029c3b169ca3f8261210a1974330954a84c33d8c1308f951ca23c6c7e78fd3028638727bcd1cb1ef205741da8e191efb2d6c5bd8b6716f22b4434a92749ef3472c368828f1ef23e0497a8d809ef3472c1ce88fd8ac22d6c5bd8b671652284493c41a3834623f47ee491d923a2372092d45f024a36226acd57b03252c2e5858d7d033635627b3cf1d1ad2394a79dd45f03253c0667581dc9dff0a4418a82109ccb3edc7328e9e9def1b4436994c3274a18ba659c6631965355e6ab93ac9cd70c34928428fa9860a3a732c3451f0d391e6f98fb71f323a7c7c38d2181be3482713c2cb059a) (ReplayFast.packedGroup 6 0x1a767d48f8f1f9238046908eac8ce745149f1459392a22acc00c80b316ca2dc42c987250a420ef422f910713a1164e26785650dca29dc56d8b8f24d6212433985930d392ad6350937f070a236c332495181662acc27f8a7715b60eac48a83c7171e23cc2b48b3324d60c2413e8843209e25441bd4ab389722acc55a45fb8bf64f8a55fca1d057d2ad60599657171e2ccc56d8b650ad20c2455a8b7102ce4f8c82b90d106f6213472f4ab5922a00642b58d2c949b29345c74ab3850e1bbc00c907e956305749f14aaf9c8a365c0d38fc283172abc558819d0316383a558cec91c852abe7578f0d0322387a549c7070c9e561a545d0eb0c4d2a1e6c994e11e112a1620383831dd52a0e5678af906aa2db252cc5670ce2498456e8a5894b7470c41c90df28bd26de2b39211244226da52cc8432026284657b90e9152d1a76582869d142129361d78ada947f19e436d4a1195b6114c5c149f1a29610c24dbc67115ad25ae55183d91605218e95593c0905341249e04673a6c62e0a322c3af1599153e0cd8e6886530f1c3728b6316aa133c8e0869508ba2154865854f02ba4cec58184ab0ce62e020cbcb6316aa133c8e0845d0c32065a111c6e5171e2d8c5aa890d15b2133c8e0869508ba186442b885523ee1e7486585610a9e064458183070ce62e041948683205610448e38b8b04461b3443142038ace19145ab8adb04062d92322c645159620a45a448f382e6235c479494ba57649845704197832e47da194c66d064e0ca41aa821320562c721d2c3a514d524a61ce87068feb2b3c3be8a98832f21540cb87f486ef0e841bb4927847a29621bbc68f06ed244e3438912923b195427b45dba0be57d2120c2410bb654b248dc6950ef922761e9816711391ac633486b0922739b436c490382a24d2247ec30909ce498246ec3cf15f1226658188b3170d20b657b823d16c11d96b468791257519162b38e628bf357b457b45af8ba62da2273c84321fa212437084cf0ace17e21bbc4cf02ce191427340b3938a01060598041023f1c848bd40c18e42427a059cb79008216bc32b80b3073a32841f29227165502ce05985af0c8e1954020869f16ee19a43b2888f06ee047c42580c1105920e6ac890dd2c1d20b657d8b75105a441454d482da14a2f24a7d87d78b86471c5b9437780821d9444785af0d3e0ddc5bb478b8be247523b2c0410b5e1a7c5bb86690caa191c06080b323961b8457d8b2916ce2dd45ad811f061a552208fc6f70ac2474c08f45af808243b48e58041131219a438e941b0792157e5948b671d0a2a6a1bbc6691e422d9c8c8837681832de402086a521da03021bbcb5b0d0a2d32147c3070ec9030602094bd16ee19a465080c1051e0ddc02094bd16ee1a9465080c1051e1c741e4941b10862ca482790fd0f16059c2b389f12aa50dde37a86f70fe618442b385ae851f1a94a7683c90d0e19a4ab384d5126241ac2af91c9060a05742b086f71086413c1bb8b28818301043528ca1297a2ddc33491cb0e3a506c1e480c1051d1e360b385670f1a17bc2a5428f8dee2ae408f40c19092210c82780c10fae0a3c56347d797ba1d92060caed01822a3a101c4cf0406458a3c6c6f5108643f40b385670a9615242fe86430f611e2e5578d8516251d5e32b86d885a32374ad4404180822712101d0d12b7d01060208b7a80b3080c1f0910700b2249a052c60f042e1edc6d485c305de1e2c94f4041808202947e28899014a3d0c020830f0dde1d5c595878d04060a34a8d907f05a11e3654d861b10591d5e7a1921b205a0f243eb870e88b7135c91f40a580821bbc9a880a504060a341f0910720fe016449382d182ba2d6c5a6939910710a962b8951883af1c944e88520814b010447e911926a21b8c37780b315a22a6c5ad8a6d16ce186c13d90b710b202942b0825116ee4e0c16882a5169a117cac9907f0712075a152ca6d1536117487c8b73238e2ae42e189b6814b2d9c85b8855219621643c684cf14da0eac37785472b921a142f7845b02ba2d343ab80a5054a085c0eb957516e5075e2618b67216e215c3f084cf0d2a0a4c0eb838127051d5e261875688db080c11d83e108da441a47ec04112060f1c9a889131c3223f2489c20304760f8488393b500b2230247ec04126a22de47b188fc9207226470c889900823d8c48188fd16f1240e14383e105f246c42dd8ef102ba3df247ecb5b0d2a23f442186f924c217ac56f4899a6a20102284c1730dde080c11d83e1251e11b6b3a846c8957104444c41d7a8be521c0eb84ab0242142247ec69520261c2c30d8aaf099e4822453d1b10b752266341951c90732d9c267854f08b619da236c46f08da016401a482d96ce44345bc48298ace19c4908481582e64eac48147d790aa1cbc5b98b791e42487a147c0c11515010659487d700820a3a3ebc04116ee08f457d45f782ce20a42fb95c88c8b0c2433685fb8dce17ea273c1672a69010602084e7073a1482273c0410e4a427c02088fd04a112768e1882d2c1d0b463298ca68183361441c8abe80832ca4020894b176a2e74059896b16322ddc1e780c112260b442738baf21c6216442a87d7214a408caeb8a8705061274b01891d2215127617c8bb50c2612745ce42d189aa25ac5bb867916320c345da83cf173a1a544a580b312da0b4444c8645175e44f440a861321c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc2b481f5029a3a0c42190fd2c5652f410a80b30ad20a3c1e083af054315ac7ec428f83ea02cc741884321fa58ac1d78569029a0f94447878f042b2db4293839e83eb02945aa80a5016605347418849101a19c4a5e8b531d6e07d20a6c14d159a053456c814d014a02cc2b48adb159636c48e58ace84071174643406980d21cdc3ff8729042a17320cbc5650d0905360a680a501665b740cb8b4916c62d842b486450ec9065e0a696dd014a02cc0cb8b5517164704336852710ae203450b8b02832f15a433892611092210c406901323822d4c2938a1715e9053605280b3032e053410191cb15d9080e68983c104060da4150832910b22154852872f24c22d545c3867912820a3c8534329a24647045a842a186d2344c5ab8b8f1712498442590a51ada429c33c828f8b8608d42b587130457340c4f8414d832e344c0a686ad014a02cc147822b0ad22bb45aa8b8f1216241c59885d320f247045c0859d14e90a3e5b28b63164a19c42fc422b814a472c10141978166065c9a88aec832f05341f0828d014a065c101c22b051e2d645b1864504050a3e1478b552c622dba147c67124c2484442194a1169508ae1948b7083af0f84146819782e614241cb414d814a02cc0cb814d06d20a84689828f0406498411581d686d32d945b18b5f26f64982150c0a50166065c9a881d7065229641504329949a080c5c742a196aa226455141978ac215a45768b6309aa593c147414d829a0f040cb428f971e2a8c48d8b308457210c809904f04562a945999117061256f20cbcd1307d6011c7e5414d829a065a115c69523821c2c30d8a94832f2d945b192cb1421053605280b3029a065c7f8881503ae08ac111c96b171d065e05280b30792065c0eb822304570ebc1014223899e2d5449f8b8e832f065c4798fe1075e24320cbc6a10b1a0dfc423414d814a02cc532814d03ae088c52683af032d088e052820304460ca45c741d796e22c3c5b7414d80aa1a842c6817311ae211a052c0b30542053427f8acf0aca0294150814d159a13fc56781d707422a220ebcabd04562b0c1e5828102ce19cc1be414d814a0da4150828f029a15840eb84e70c8e56e2273d0ed0b51075e0528369054202cc147814d0aca075c27f8b6c851f2d841478a9707431c84988428f95ee0a3c1158b24851f0d541d08d85079620243da828f16bd053605282a1029a139c05282a107ca16a61de938289cf02941b482a109ce075e05282a1078a19b4059868f06d20d9c27f81d706aa1c847e441d795f22b9c1d081d689cf2c0418385a914e60eac1158b2f04fa139c1ba837b079205740b3871d16da195482345a996021bac13f83c5165e0e842738d850faa2a82273c7b921a213fc9f28b6c878b0f9487686572b0d0a8605983c50542139c56642a18ac24d3c15044e7814a0da41e286771ec22b5c56c8abd149e16a495d868f0cd217ec3088ac30caa0c3413e84e70f62569c56746778dd62b5c56c8abd0d1e19a42fd865318662b0c1d4830d2576139c4218acf209e11a46c2928f151117ee55e90ed28362b0c54485938752361489692ba878b0f1405285a91dce470c41c859329d916a605283e521da53b43298a5a878b0f141b480a50dd6117cb0791c30b2653b438e883921ba191c32a86531a1252745d985a9089a17a4043939a8b27344c1e081d3039a3c6c76a81851ca115d629384538cda285a1e2cc3301490e7e3368b6f15f2382c4a54369a97a02920ebc56503ad0a96371861b04f60da2150c5690aca2b8a13cd31b0ae9075e267830902ce17ea052c2a103ae02cc1cf82a5078e3d843938ce719d236a43db907f04ea170c13c8c131ebe40ac33b83c5159a29a40528b5c878b2bb434a84530b2619b41e2912b099e482a33bca7715b602945c1439f89fe0e7a2fbd2e31eda2b0a1cfc2a103ae0f1c7b087271fc10a862fb827f0dd20a840eb80b308be1f54840877d073e117c13f90810dd21f5434a87f50aca19dc13f86e90faa117c84086950fea15942679209106a2274336912b0b864e0c8978bb28feb1fd4593489d96da2cbc55083a102ce410a3bed11d04fe15bc69646779586227454445f78542075c05987271b520be48e585af0bee0e7e5b0839f159916be261911d050e437c49c8c95056e57922c9cacf136e2b62229cb8b136e2db21cfc68b0ef90a86b6e81d78166164c4a891cb03ae0a841de8b2516b22b34290839f02ce15945858b6285430ef429082a1149e2b3c5618ad92cf24344b2242a19ec22bb44e892610ce2210c9ca901314d623bc5939123054216bc5b541d7a396117c33b81d708a62d645668a5916c5114e34a845f0cee075c5768f6108a6293c56c8ae11511114e57686950dc62c3c5518b6f0c36133c85b88571606114c9b18b80961f1a54930867110864e548099647153125462c980b312a2472c3188aed0bee2d645668b2516c62f3c0b38b0b802649d24a8c45f0dd21c94290827f225e36a22fbcaed12a22b3c5618ad9075217dc31b939492a32bb4689895095db15a42b28b6e8c63130c88e86ef050e437c49c8c950c620adc45780ac95c3186c8374ab58cf21bbc2c686a12ac22ad256fd04315112b761ec8af89567344c56183a915b125464a889d196de2cc418485f692a31a54930867110864e548098b270e1e1fd41e480cd229d1df6592877d152d) (ReplayFast.packedGroup 6 0x20dca04879b00ae4a3a04bc0f703fa04ac985864d0e0e146c98981cd073e4b1c1c08ee7290e00b404b895d08550e7e37483bd07d609fc15895f5251e20dc315846126450cde4168475030201a445d86fd17de0e7ca928337077a517c73a857521e50cde04986e904fe327c1dc82b10d52456caa78337025a03bc83f95a50f364c1c1fb862a873f024c37481d30706456c1de86310b9a09fc35495f507ee0e7c31548cf89a613e2466ca830aca1f0a45dc82d08ea4042456ccc11c0a3a4a44ecab32be63d8244cc64d248506860d0819d1a71218628e864d0cc6233a41bd3f3260d20b623a818100d220a64308726900304ac0fe47ff8bbe471a3ecc6ef08ca0a4c3054489a65a1224461839a8f872ddc9f08ad08a572a1ca97852a8f6b17dc1d045098a12066ca9c447580d21f0c30f84750fb21ffc028812b039e070c08185e50fd914162828e448a5714ac78444758f86060403487b50ae21c9c2ea87f50392470c23a47b58f86187c3ec8c95030201a469e81930f6a0f1c1e0847721011ffe03481810ae21fd65cd87268f871f0c31547ed830214bc39347c388fa1f0a3ecc4830f8715c403481810f6b512439347b186823a1a3cdc2eb27b2517a10ac2151fad1df6354842a8ecb1bbcacc414b80c62ee443981991799051e0a581468e73137c18b81168e5300d4465963c8e27146c02a88cc8e0b108406584a7050a1142326c6470c9a147233ec047175919ce1b386670cfa19ca371c68b2c8119de54196dd10521342339ce051519199e7cb8df11f6a3a746908f848c8b039c9a0436582560d92287c4d31b71142e287850a8c631bf464f83bc8aeb04b4a67850d1b72553a0a3c1471b9a0504701433783be0774096954e86330c642ba41058f0a0cdc6a98105090d114646588d308a200d22afc55f1e2d17ee0698295094d17e65918b5305462bd22e9d0ad0e9517362d3915b07d6385a2d4cf131d9a0614724459d96062be457a8e63160915d66838f148abf393476845579e4a151e65f8caf1cdd14ae4f98e1e8a13383c0c48e1e89cf2f4c104951c89c3011c6cd43218b4e10ac22490951cae02be0578c9486330c640c4819b1c290c6675a818f1c49060639091cb064201a4aca94bd0d4e1c740c083c10632259c0e991c2863307348e1418180d2134c353871d07920d9c1e095810dd613840e381d10b4e456ca2e851d089610ac08d818106322e8c33393b709ce2b0c5678a891d0a2b62273cd1309ce2bb47d68f5b1c9d139e2af8b7889c301a426983c10d4e1c744b381cb1a521472190c069297a1a9c2b0832115b217ec56b432180d21a9c2699531297a0d9caca83c10e3a1bac68983212386117c0e681d303aa032c0c988bb1dce5274529432180d2134caca95810d4e1bac19081d10b4e517428e844b09d6139c215432180d252f41b39595064212dc54184e102ce3b52190c0690d4e134ca9894bd06ce56543759313039a072c3e1851d29864e948cf930b09d6355c6e887d9236e495c5418ab917a63afc27083210aad141678781991b2d139e2c6809f25de45fc49085a3154d1386597835515cd134675b8b52896f3b1c72081851e1106061e08181012606aa23ad449212a1fb2236c51b234a14742269354889f135427a43a19daa39440c68d9e827303e409c933c873f11d46ec437789ea11dc27b436987820f1c1f2850486a701fc53e4327829e4d22168c8310dfe3c6a150c6310b5e1c9c6d4428f85060be455f425d80da32620face3f212505961f58ff0829b05cc23640a5a4122002034c04100d2047c0a68069014a12e45b040a582ca05345b280a516925a3442a90cb10ae20343458acd0cda01a433f9351270615c45ac83b90aca11742a38a69099a3b5c9028b5c82cb05345b286ad105a2c920a6c14d023e01a20a6c1650166053403481f515b62b5cb4688552196065c5679351158615bc56d88ad0cfe4e0c88b8929077a05741688ade83eb472c0fa814d04ba2dc45c68377166509760fa80b3029a186434a870b10aa432c0cb8da483eb0534059816526a25b748e0885710aa2034865819716da15d457c414d80d2047c0528acb01662d5c34a814d16961594267816516a619b42939209106a3adc35a4165897201a20a6c069029a19fc2b68bed0e0a05cc6d6414d814a05345a980690cfe15b4383816526a20ef20b2cb57077259420a6c72500d301a4566806915b202cc0b2856900d2053445681f515aa1a6420a825d159e58ac61a90d10a4e213456b921f0cf21ce4569425d80d2053405280b3111e0f0456183a91fa6340c2708431085e40347eb8081010a113c0fe82159faa15e478d41f5816605942b48069029a07d4567962b21a2213490f8ab915a507d644783c115860ea41504165814a01a45654163a2560d4c41b85ef2c1501a6052814d03ea2d240598b6311ca23a42b48671075e08545b092bb1092210c426879d101a43f4398828f16b24df48b1962702ba058c0b284cd0c86134459283e51de2193c57b8a1706aa53c429285290a560c9c192818504ba13dc2bf8403082212dc5ae879b00d10a3e0fa8b63042a2d841d7814d111e0f041b48af6842b52f40a641f5842a02cc0fa814d051e0f0468994bd17162c0c1b4c36706aa3eba147c88f16de065c3fb87e1101a010c5c5866d0fb62cf48958b870826170c2de4215875e)) (q (ReplayFast.packedGroup 6 0x403184030b16255467c8c9113ed1ed605686d30da2189a3d7cc590f925b24537470d80c6100c329865f0cb2162c325826f0662328a14dc0630b162f1c640829b19c91a4e0328c5d01ca2ef22cac06308061644137927e8a0750dc3309085131d04fe66f8960824b270c4e489611382127c4df404b80965acc12c8c7e8003049400094c30159049664a8001261602b2000c11b024a12040928001001a02b4330858b0b221ebc049813f0da2421419fcdef067104fe3cd8626800302b429a8125015a377c2c6858f2c6e1e6c3868d330da21ebc523800100331c8c00c4001a7f204fc08c8063080633ec2c2858b0b1a31c460c8d171996342c6978bf3186e124c13181b5000237ac2818a3114660cfc2ca86928f5f31c49e28c188f3702b43668d328f030ae4b3b477d926e1c72025d6b3195501163bd878100890126025804918511dae330858b0b2259dc7254199980a06645e147699ae6505461d818f17fd1d4ea4e8d6a8e8b04344a14743856a4dca383c07300e24362382cc77183e06140cc8c55261a2f6a09fc70518be04fc6124705827a052461542458e96327412246fd8786258c187951b1a951b8e0b0815f164d01ee3b4807a8d3b28ac5128527144119de9608cf08ce739cc30546678d0e333a326c8bd09e918c65768f208bb305646da45cd8cba044cae345c99432149c50a45b9941a28ac1aa8a12834b50145de8c61034a2ffa2d7c4730ec906860d08eeb037207046ae8e20834333bc0d08d3a8b4300ac011802905121eaa287c16714450d967b3850f06ca38b22cec58d2215153eac8845f21ba3a42284c6471239134616185a1057d12de056933c87ef15942b48a3a811732240b7803480d31a2c97686b4801b01a4006808b073e2e6c1fb85e2883b39640cc8f2487ef04ac9e3439f86ce022a150c6e32db9079e28484b68117022c006917a81170a8404583c7056e01a400681e70256424c6db42a180d2003404581e70256424c150800d09a10a862a78f3e83cf01a400690c7011610749d2931303ce0f041e3851b0542134c1fb926483cf107412e808b274a4f0c07e80690b3a1cb40f3839e8b3b00345598fe0883b0034045841d078e0adc6db441d801a107479f44d1883a3c72250c28724290bae5c58ad906aa2c0a0f3c1c702de4ed41c986570e2502ae1758046811701a4045800d2351022e0068069218e022c1ce81e707820f1c14384d104ba4f0c2ce81c3038a05cc49c80ab1b462494316860b0942146a2cec06926f2022c1e08069078e003486382a1011601a41ce800d218e02aa268c08b078e0f04034839d001a431c2688173054202ae0558fc889a3003463d94d1187902aeb6e84d1119a2a0c7318b8b2c0a1672045c069001a13f40d685af0b72070c0e381c501563d84a54808b1f9902ae2d785b9038a071c0e18069001a431c8a785c9156602ac7e645c9835a53fc2e9896e8b7300342dc8069001a16bc2698fe100d22acc44e828725924c2c1cc81cb2c0d16be00685af0b733d847f045af80d2003486385af15663d8c52694ff0dc616e496492272a4a20540ae88a915da19dc7e445b9956600340d683e10e9616e40e881d30d3916e60068b988b5f00347f04575890213c2287cd69031e3af2278c5b908eb36746bf81a51c591076734819b1fc10fde269864d24b2146a045cfb11bda3a646d08e5301b6022c1a188330ed61da43d787530fde51947af93b91efd0d960c48e1a866f104434184f685d32f8c62e42cd9842315c0c28c78849b37747cd8f6b059a378a0c0d1c3239635e2098c09d01a5025e12285d9049900360348181001a04c404b42cb8da23632098c27306ca0d9c39287f4812f00340348131012e4e940e18899001a04c404b81c300d24e94310864d227606042b88726812f025c7c0800d0262531c15b8097202201a40c08829012f0034310818100d20b2c392809685971fb4098800d00d2060431094c7012e1ba413f81388263003416580fd00d22004034800d02620b2c9d2889885972fbc098c069001a04c407e93a5278609749898089025606043fa86ff073e189464d851b05d20cdc0f087b528661c14165439f8e5a4d74430433787d60be43da42e98272163c2c687430b9210aa098c00d0c42060403481311a7a025a098c00d030201a4174805102560cdc0ee813128be0c0420e960e866f0604006862100d20cdc3778139192e1bfc04b4337801a18840c0806907d60be41de8d89192e025c374946885d340fc0ed81d90262517c2d783ea815702acb6e42cba52650cc8de4131904a502204bc7270d4614d451f4031841655f2006c069105a4534416872506ce11d40348031012e0cdc1cf90110dfa00344668aae801b070c80881c527860d9c27e81ad001a0ef40988fb91c86379c7498f911b2a20cc165888c826307140e1901107120ba49e1825d035a19cc12586a90a1d00361b3914f1a6e19cc3338e431bce3a4c7c881311eea04ec660800c873f00c423a8f80866f025c018882d0dd211d40c08069038e074c0e890110dfa39d41de83eb04fe57d4141954b0e8a0af204bc03108ea2f8202bc4d3150213c4847851a806320b423a818100d20cdc07b9313261607f4095864d0a361c1c02b81c51bfe1f8c8e180310ef9015e07b81fd02564c2c32687070a360974374809703c238c43a182b10e0a) (q (ReplayFast.packedGroup 6 0x9fe3e28b6284e31b8c2878a1a84b72bdc57c849f15fd09664e5824f93620a8c4cf423182361c3a045d3b50115081e0b0923883f7281c1d88a2c83df58c451d41eb824643d473c41bf87ea540a0d2c35d1c5506666fd8f368303000418793af1115052e1358bfa82931a2c4f04145995a38aa0a1c14313ea3aec0df8dd6828727d4792411b92c20f6c4cf4119883a369a084cc49137903263278756817b28b41d78a0c812f0ecc04b40af851a229a056c5631b6102a6143848a80970c1c0254067abc621f2032c64f09cd018e153820680ab0e245d3404b87b23212024c4c512b101164208966807b194467e40198c221e0a003c67917d1001621c87e88003046c00280010e0e015402886530cbe162c2c695310e7a0c2c49a892f280624ca002c005000e4e940564007800a162c022801904fe001c01e8231176e0a6c14c866104fe012a00cc045000a180c2c58049057e00641188bb705360a64330804b84620cec0008109073e07da00cc0490032187c64a40198002001400c862c80931204315800501ee011400086530cbe180c330864b0f5e42149f49067057655cc77380ad04b60e7cac24045800a00043298007007a18a4a26877d03ed00f62ca800480334f0cb4a4007890216543154005800a00f40038045034a012413f96cd17ee012ca1b80010b1616344ca8997133225c400c85c50f91012e13f8bf70c961c0c16580ac809300f402281a5000a001c2b080010cc2162c2c680490b8e4214a1b82c1132a265c4cc8971133600642e2829f0b350126002803d008a06942b080010cc209cc05693fb06be0cea022c0052d3a19840228339007a018c201858b000e3254312870519225a8c4ca4045800a01143da80ac808b325401ec0050b161644974804b000e198419d800100c6100c2c6803d298e1204a2f876908660114a1b8995132e266443385c500c901163b486030cc20e64000827327f6320c0f5403d800a162c2c892e90096198419d856104fe0a74a1b87e3000a162c2c892e90096198419d8481000e0be414e943703f6163430190210002018c2018433052e00f43b4839f1762291c63487950232012463a8c59008a1cda025c00501f2162c2c892e90002194c33082b70902001c31386ff0e4e0f1c1e18339251254f2003c0012da602b2002c063007a180c2c5804b015202bc15f81a50d2608c42c78bb705360a645378007087e03242cb8bbf18020bdc0a18793000a4fda003c299191e30745ec92e704b2001c0a18067017904262c58a6f000216344b8898112fe171497340af809607ba054c04b015e084c69986ff0c5612042b080010ca61c9c38e80a91a7e0422054c271063600043298d330dfe1c9c38e804b015e1c3431584810d261584031803d0b1a164414b83b5044e0da40568455028a506c0e881d328ae093c45c8181009231c4687873710e6052c0548bb8828b084c19686930c56018c01e858b0b1a052462e8efd17fe31d462f82e9028a10fc17a82f11202171447d414980c600f40a481992d3210fc21a80c90f2d10d647a81e511090ba62c682c52ab6371417443699a661bfc02580af042618ac2408561021109c600086531a661bfc393871d009602bc109862b090215844a68109902e0cb2057cd330dfe012c31584810c060af400086530e4e0f0c1e3871d06360e0c40b8bb3015e16b2025cd330c3e3254000858b0b1a012c13885e908b202b2025c04b0212180c33082bb0676419c1cc87691906338a12dc6030cc2042483383990576517c19d85610002018c20185850cb2162c2c6864b096e116431c90d9286e09ac4b8899b132a264c4c6899105ce0e9c44d8984809734cc30f804b1929042600096b48097012c2c585910f01012e69986ff0cc24bc43b58339052e00043298d330dfe1c9c38e861f0c0219649e6894d0782012c1b49289015a509424a8d752816251c21a879a80cb339463a8cd1191e307462980650292096c08447e38002162c2c6899b133226544cb898b0fbe0be44c247c9991e0a7e14f8bd88f6b040422a88de8f5f00042c5858d26320204a364595800216522c7c6030576018c201858b0f5d08c6330858b0b22163c11841eb98c233740f54595a6264f0c86c458f8b2a42120f5cc611812310c0f58bea8a07503c19a435f84260cb6000858b0b1a27244e689c71d8a272a14ec00106cd016e1d3832c8033018c640859719c9000602d80190b1e00042e3850280b700642c8858d277609cc05686d302b21b4400086530c961ed4080805b125a163467c88788033046c2c78521015a0a74031840328921f24259856100310a761af862885330a6414e8bbe86bf163c05686610da642149f4835e886b018c21a843d1a09163e2c7811a8b5b34bc6388cb71a1616b460c479b80c600f46388cb702924fda2c7c58f015a1e6c2b084b30a6a1bfc00cc525000200642c587e30b1a448c4fb89ef13be27fc2bd86950cde200a3f1c85510b61cbc398857b2b55163e329864b0b1e1b5c2e180010cc2162c2c887e327d259dc4e3827f10ee27323f1c58f0cc20ce400096a3131d1e6e2c786610f92171c19c86530c961e6c36b80ad0dfe00041e3853b0a7a21ac1804149828605223e4c79b0c5505260a48c0686bf000435686530cbe19843258bf1183e334cb51835e8b1f16342c780ad0a6a58dc36986d10e1a) (ReplayFast.packedGroup 6 0x564422383f91032209447081d503a622f408b41278816583c88e802708be1bac24f85a10ca60ac409383f91b05049e37580270b42145422f89212c1e102c329849f0562049c3b18bb3089a52f4917946d1a45049e211812711f1102e013845f05961bac24f85fb09a20ac4487840a89a352f41b3960f223a470c013845f05965644ac9844707f220940e681d5078238ec0ad830109a22eca305c5d12a8917ee00694bd02e213b64e58355131d102ea5e83671f5d009e1078721004d083e909840a804f470c065960f0dd6127c88294bd0c2a246c2fd8033041e13b4305953d25fe2ecc6d48825004e0b52305d65d07860cd2276c4ed093a1a9448d800d220a1c741e495190ac2347a276d1c30196583c375849f220a185491a86a72b2a07542fd820f09a6165c28e84ed09d605da229c527099e114c664873e8963506cac083e72622033425886a50c4a32d404293131e0112c691a80cd1962020c258420d8d4a0832258d3c31e01082e006899e82e305c4105840b0e422c0a205d1c308be1bac3db871b1b52431c13a92e10ec620e2124c40b245d082e9098721160605c60b89105151905c648d820b246a0f2425881710492003457c934f0ac221d44c5424995f21bac353839f0622134ca989235269e245c12484e909b905c635384d32a6248d43758aeb2c0605c40b681d1133a1ca40068311073d12c65739235079252f41408b010cd221b2105c91b0b4a2bec1058563297a246c2588b0115ee19a495d868f0a4e210c42690fd0f1a07a2258c56315e22ba495d88490fc21cacb07420ba97a2bec48d86eb04162be4234934f2c0615840b885a51602349425885c3134e149c57b45a595ce0ea44cf44b18cd20b1495d8849101a2bfc57b899f225600342e2868715fa1694937965d0581082e1628af929da484c35286eb08d2580c0e9816d095a12c430f82c1084616fc105860a925357ec37b49258d0e238415d4921850a0b02436c86d133d246e61983e5123524765668af706aa2d8248dd4ed2b2a1272487cab31153273455988a91566263a42fc90f1926217a485c0fd1b45241e232802910320b02481c3671e1d24061f68f1291f7273c4e191c51361102e20588188e0b1d9438248f59d2e06bc78d48ef965247145bd48e9876e4b42472c57128a9237e33f95b891bb0edc9ba48d7a4664b1435381108cef19dc289924e8d871b0ca4748d386360032466c14f168d232614e8b70838704340e1923291770d7ca2f48ab83b60764a0482e1061522a61d189b0914f15e47e047bb8b723f2206dc0e301b6375a12bc25504ae3f1a2fec00d131d147eb09937486fb0f3c34b881d21a2147c2fe85f50f760df244dc6972509223600689ce9113117c6d4843f0ec6362243ed677067121e60c39237043921dead189cc8e8703e43a143d387a62fe2419c53522751ee64b4895e80b719a402d46f38ac60c3414090310c6a158c0b4901b224a210c3dc86f321a217bc8944677822245aa1d6c67710650b7e1d682de90e701448ae48679afa35bc0d98da690c3044409b46e7801a27122ffc6e70bfd13be2b184ee8f5f071ca9b40d7a43a1ebc06b47e5a9a630c4b3e471f8d4619e426982ba8a0f1744b0d41e9a1a21cc43f293e30afa15ec0f485068e331a7c38f8718908f198c842484180c618aa41bc35f07d51bd630886f4905b1a5485b84cf223d01ae0a7889880ab0a4402a822d00d520a60068986904b53b491a842c90330a247a8449388e20b02008c0e10926004240bc1d903b60f9c06948038cd24e3a400c3b511151e563ca8dc28feb475c6a447ef8aa20aea3f6c4151869096e509825b15e91fae34395088a0738fcb4d85028fd3186c00c47e3819242123ecc8dd164d1f566a887c986be46ec8a747c58d46232c24547af813a0b023d5c09929811e866b289608f3728a4509823914111e568f48d648b5f26fc4e088b31391000600085ae8b4300042d045cd80021732339c0010ce5153e000854e8ccf000433344bf800212fa147c001051d1d9600087648a17000428545fb800217ea09cc00102711e4e0008d468f0700043ec432780020c9a3c0c001120511e600084788efb000450e46cb80021b2a3b5c0011b810a2e000828a8ed300047b946c580021b123b1c0011a111d5e00087ea8ea7000472b473d80024eba39bc0011d551c3600087528e0f0004746470580025712381c00119491b8e0008d8a8d2700046fc466580022cd2330c001225d197e0008d308cb30004688465380025272325c0011a0118e6000954a8c1700043b14603800230b2053c001014d18060008c028baf0004ae345c7800220622d6c0010f41166e00085d68b2f00044554595800259ca2c8c0012071163e00087aa8b1b000486f458b8002441a04fc001013d161600095a88a2b00043ea450f8002442a273c00120ed1316000950a894f00048de449f800241fa24ac001296d122e0008888887f0004a3444398002516216bc00105ad10d600092ee88670004253441d800214521cfc00125450446000811086d300049a3435f80024a3a1aec00126790cb600091828617000498342f78002232217ac00120990bc6000884685d3000488442cb80024202160c0010c150aee0008664854f2f044cf42a3879e26b214fc17d00021bac38a8c7c853b2b7454c429b881608b214cc1b91d1d)))) (q (q (ReplayFast.packedGroup 6 0x8c46541a380460bda092c023118d041e01188c48113008c461405580462302028c023117900d60118034809b008c0444037861e1bac01b839f006e1c7409290ed25121bac028872300aa4bcc17a91c320c24bfc026848b0e420c3c34381072a0a10a42e085bd04d21d2c2e186212cce50041c18479037621e44af4125804607e427341078916492c011830f09aa236c26c82c11182084419894fc80db1df4185883080ab013401b92890e3a43b402887210e461bac02a806d0046122c26a88db09b2127c16088c103ee035c53f94f5037654dc3dc821f020e4c6c2728479080d041e011849f01ae06ec512815b1eb220c425b887880db015401b92890e3a0c3c375806d093e0b04a7b874b067101b618783812109015601b830f0dd60e7a026c03721da0c3c34386eb073e218201bc0510e421c8c18786870dd6195435387150d4a486c02a849d006e0134445833900da4c6c8cf8677198e054c37e8f0080db13dc1bb833729262104160404da4364bcc9c3815108824c6478086fd24cd00de02a80510e2a486c35286a70caa1c8c1878687006e4bfc2ec8377066e068c2c5946d276a140c315403780a21c5490d86a50d4e127432a888b0346340c01180510d4e1c8c32a87151116068c98d8037233e22e427480870d4a0c3c19c905f00da158490d849d2396015418d83710dd61c244ab8d43013e529c1c48cbb024a1884181927f058a20fc17681ff035a08ac0268f2917ea3cd47158d7d1df239e40838644809b08ac65d804d1172096c12e83df0f7e1d6c6788be51cce335412b425d9cb2046496142578eb61cec67882571c79096e74f83df0f823a947438ea104ae19ea115c22b04b63a1c74a83411d3d096e12d8e3d1f0e1f1c7bb425b868a0d1c7db422b823214141a187b0824b18ac17285c32b4a08ac12d812503ca155a115ca211452287c3cd880f1445068e011830f0d0e13dc1bb84090eca350a0d0c8a71f7d05e67f585791fd1025e78783431cf101b6028871523961a9c059952303ee289490d872116561a9424e86550e461a1c03693870bb24eec0de8377107e1d943fa406d806e014438a91cb0d4e02cca9181f7144a486c352849d0d12195418786eb00da1a1c1bb888b0b160b041c48073a43a050a036c0b3144a1c8c5bb872116561584292808709d20ce493f85c3134e09fa01bc0510e2a486c35391cb00aa1954391830f00da021c9f3931b00e600dc99380b30672548c116407389424cb201bc0510e461a9c37587210e2a015490d86a5093a1a1c115806d010e4f9c98d919f2396195418783710e120e5c23c9327198e4fbc5fd83390c5608b41819523058a06b401b8ee300e201cc66285771e4901ce66185770a8d01c64d68563134900de02688b9006e01cc45683df00e21efa039cfe71dea3c8a038cfff200e3ce47e180eb0f7901b632a95fc80ab014438a921b0d4a1a9c32a87230dd6130c264842f00aa008c30f830f08fa11cc25f840105260a4401a86b7010e4f9c1a8405589921a9c028861f0e2a486c32a87230dd6471c02a849309750156011868709ea021c05f805480a31bac028806d0e2e1c6c1c082c1092611cc25d406d80a20ed4316862704ea01b407e910f060501b6863862700da11643168051076a1c6c1f18e3f297a14fa036cae500d901be37586a7073d01b6316862704ea01441da871b07ca289486383e307064b8471f81350375014602890c70c5218b422b94bd061e1a1c036906b00de222c19b946c80df1764842406d8caa1c5a028d4bd00460c3cac18051267654dc1cc80971c7e140c304940f0c160cd413683031eb24ec4a49862680a3008c38d86870dd6027c47f80510d4a197a028c0230dd60e3c1608461013e0c3cac18687178a0144a8182ff118a349ca47837680a338fca079084809f22242a740258aea068a011c25d223a013c8e58023004a05eca92804f23960f24036805102ba01c4478886311c501b643591cb00e215a42b3893c80a301b448a404f809e0144039826080db01bc03681fd02f2221c43580712d1e21cc0bc81a10ad252f40278051105e30e448288d1117e164c45141a1808228920bcc04f297a5a3c43980510332241447b852711d501c648680250342008c038817900da01bc0f9804f00a209860dd888680e301c4231900a80e7014402781d880e3013c036806f00e206840398b8500a209740ec41a190d601bc03881a1001a0edc290836d111506860d083b70d0e4dd49c08025004605ec47441a180de01b4038807306de113473e81a12daa15bc1dc8a9283430dbc037806d03e611ec443886b009e014413081a088f7113484f8e7c889b0dbc037886b00da07cc0118cb920ca2e7a1b7c06f10d601b40f9802306de148439292b30706419463d436f80e201bc1b7886b00da07cc374804f00a211340dd85b902fe079c0c5847b0d2511363748e7d071e0e0c16085532021080e30c8202888f1a6429387ec877f18441df898688471a6c30b440b822635ec0bc43c59e1e3a540d78eca818f4a8422c90e104d61aa4ab084d3208a054c04483c5095e544c063887a878b134c822815325421aa4ab0845921c209ac2638088841f05c401394bd0e42147c1e28c1524264c441ce800d130e13b44d888091391049e0938721041d049eb07911d23861bac22f80271242127c2d0840b024e) (ReplayFast.packedGroup 6 0x181c30a44418cba199a21ec0510a890b461688ae4881f0e3c2b743a98f26348a171c6ef0b210b6e55485dd1bed094e29d853d009904f64ce89ad074e25ca09dc40f0aae40f2097c12f0752297a097ca5507622bca087c0c90c9e195c22086d68217485423c40ef8c9e1262076cedd031e397201ec12f026a137c0878596807700ec5f08d2b06d100ee07788cd182e2f84077945f01da003401d921b0d0e042c01e945f28aa36045ea810f00aa04ea01ed45f056200f43c0413b8f26517a085cbe1001a03bc0488687119e490c26984090a2617ea077c03b1fda2f84077800d0076076c076945f056e0c6c98c8ee102163aa2076cbe128be00ec96480ed06d21bb41388c4c81db2f84a2f803b2592259c076813b0dd6011c676413ba812117ca2f800d01de4c6469140ed97c234aca2f800d01da03bc2c3800d06264c6484240eda37e0b6ca81403b97c2517c04880ef0a0e00340e681d52a6e13ec1f58be10a0e07344b38be11dc2141c0e681d50a5603344558de505ba0b8c162945f052e16c47c6803b1cee0614704403b801a0c6c09e8f031e5a3ccc776843d01da00ec09d8e28827b003418d8e0d027a094c7a68fa116fe3e72129c185001a0c6c129906325d638d2295cbe10a0e073460b4507a0da0da227dc127102d10de328865b0a390d6e269859684ab1a8c8d3410b9f4e042c7e1420184aa080418e84fb0f5a0d6a0f9c35303e5004621b801089f302cc51244f580aa121a272c3130669023604692d482b30564282853e899b10442664019935226bc4b986130031133677395908957144c1cf429b80660a6a238c0fb00990f7651283859446158c51641898c8a06240cd8e1283cf079c1ed83d7156d079e54783dd1635062e1ed8afa82ff48d48e5827f297a134c1c282c5144a1a9c4e2817f0316122c0fb83670f86079c2959425012643dca71418b84fe11c20bfc27f239648dc4e294bd09a60e1416286a70dd607dc1f4848b07020d9c3e1817f06ba062a238c81b070b2a6c1c2827f0d4e27149448a25131211c4244856717fa4aea244d1cb16cd11c6421904f15f621945944385823e2de213fc9c5001a560435386eb15362bec9df959513122de459486690752134c1cf892906260c442b0827f0c610a96113804c84f33d944d8408b94f6022a105c9bf082a2722098c3bb0a4104b620485de818f130c5458da88113031c9c2407383ee0944a77812d06ce01cc098896080e72fbc4e287992a32022414680728113094433f86e912ba02241cd827905761aa4105924f262d01ce1c08072825b07dc5f7812c826316e40c5412da9de09441b381f70cfe56e43748961138a04c4146858b093e118c1cd827905761aac0968d1b078909e6269889f041706ec8d98593263620c2098c67f2b72258437483f10ab659d409884ab057601541c282c0826307dc128867f2b721aac09681bc80af4e0c1dc805904f215c4098951900ad02a69d681fc80af04b4354867f0cae1ba4054838100ae14cc1db812d0d5219fc380865507721ba43ac84f90e7210243c18657006a082c152916d17250a9616084710c55082e32b936b29960842096c513262d02a6b3a839b052602a41bf9095025a11ea098c3b7001a271438387090ae2094413c805907721ba4a8c86ab001a261c55c820b010e4c5498d83031b220a9405f838103b204c4160437f83c2076c07880d284f315c4374867f04f2016412884f505760c5427284ab11420dfc15284cd2616530c24444cd862a076c288878308f50a9698a931b017e569213cc6e904f21c1c1db800d00b2261c4e283b909a6096c2b88251093e082ca389315010e0c0caec87830ede3432105c00d13860d9c4a7820b09da3f0c7e08ecb1992150c4bd82a50c1e271a255c4d9062e0aea13cc3b7077219fc38380590dd21ca415d855b0ae20034374867f0576134c4c3894f0792096c2668507138a09448f784ab0056270c24f91c7082226fc310861f2b96535c246945f08f2521c13c4729876e0ee418a84aa8e0f0edc00686fda2f61c844e746d5804e273a34dc45f0b1519ee2ee862a8b434e249278f368a2b168404285148ccb0cb42c9862c8cbf0ac4185464d83523522322ceb3031e388a30bd1fb0bbe08aa0d0c1a11e1d164e07a866485df18b42c98628859f0ec437a40e9a14a4264309827b07b208e45e482cf0b860bbc31540c7884e031a072c0e91e0a03946be461581ea0bd2053c53502a6029a1bac30d06e9161e02a835e82c7158c33481628817161c306963e8047008c2054249804609222fdc0231249179601189068bbf008c40c45c180461f12045c023011516ee01187b48b43008c489459380461f422c7c0230c99122601184888af3008c3ff4451804611422bbc0230e51041601181048aeb008c479456f80462b222adc0231965155e01185de8307008c0c1454780463d722a2c0231915145601186d48a0b008c736450380463d62272c0230e0d13460118e8a8603008c18044c78046349a03ac02300e912de0118dbe88f7008c4a94463804616ea226c0230f4511060118870885f008c2f24401804624c21efc02312550dbe011855a86a3008c2a243478046163a1a1c02312450bde011891e84ff008c48c42758046239a136c02311c10986011945a84bb008c45a425b8046236a12bc02311b108ae01188d483f3)) (q (ReplayFast.packedGroup 6 0x18f2039d1cb1446011451786e90ae24e0c1288a2b12c215940398ee1040605f41c4849f143d01ce0ae80730a7d011608f91cb144628b403a8a2706a228ac0228a21010b04ec2e18162808b01d451380450a6e132c2bc4075808a12cc8e583dd145a149451191712c45011651691cb144601142e18085144e183433796231092203407c8a2122564e4c5158a1f0e461afc03a40f9a39628b40428a270c1a01142e183dd0a4a14d451583cf1005021602285c323960f74516852514460d442e88a2b1452058c3468a21134e134c35383ee808b1bac04281ef1442134c29b86a701f2289c341903d2c4a18ac274854306023534022896081f328b40f78a210a6a28ac334853723960f74042852514462214440860d2c462124421884d101a43f4398850714524a849368a1f08ba42742a5857d0af618ec0ae81e310a212d4401862b0b96099c07c81870ee507be51691cb027628ac39181ef0d3e01d450f413ba396288c0b191c7144e588c2e2884914521f8439585bc810b472c5118081010a14cc22a84590a7604ec5108a251456289c22591fd0e2228a451685c502c5112e4b085331442472c5118a25145e112c2b296312c1e287a03ac5351a6a14f429d8679115e01d49cf854e882f07ec4b043ef92c202f42458c0e879f1a4450943ad811228a20f9c15503e50e9e1d688d307dd0c9634386db0d422fea0cac1950322356a16fc48f08563fe20f9c00d03e50a8e0ee81431449084e37582c08413027c588870482f305e4792410999be04220f6c9cf0b5e261a0b2c04702c907a68e589c280cb183c7a94059878600dc1e3403f8ad6270c226803f006e25dc1518417131e158493588490f3a01644cf898f0ce20c1c27682df064a084c81589c680b30a8c2b0898f089a267c183805906a2271a02cc69f0d66202c2e1834f0e4636ea01fc059138a15c42b081e9140a00fc4e0806514021a3c29381ed12c2009c4ed86850fda30d43fb89ff0826203455c85bd13f6170c335912a83db133c4dd898304fa07b2032c03f1382133c2b881e91376260c13e856100ca25840f6d0311359019602c857103d2281434f803f1382260c3728561004e276c22e86850ff24d8c39189fb297643e44c3403f8ae207a44dd8059140a15ac01f89db004e25840be81f702d239ec75d403f8ae2361c22e84d30ae207a44dd898304fa016450286eb0ac207b430789fb0d0610448e3902b2766165c0328209060a25941898055074e3f8416089610c3e00fcac0870c83db26ec4c1856103da26b21d3d129228a4a320f6c45d03da258489491450eed07b6ac089870c3a17fc1e18ce083d301644d884971406125c4d883cf138a15844bb8611074e16444e084cf0a5a19a495d868f0a4e21340f6830d03d114b64e089c50a5a27622c8c12f12c209f41d386112b02261c2c8863f13b11646ac089870cd24aec494884b2aa22682266c66902c64e4c2e191c71cc1125ea5e844d80b2273a1e7c9b10ac201644bb89c5025e1b544b0412f84fa0e9c0b4905709de0dec8688637109a1bea02cc12f136211344cf83cf138a0a8c2b084970b2225e42668e6100b229ba2c8d0cf26c6398224bc3cf26c615844e282a3133e113430889c700b31a5c337889b24e62f041ed815d00b22582226c56b13850f3e151812f138a15ac2b083cf12e611344c389a50c2245d44ce86ef051a127c4d0444d8c3626ac3348c4f2c510f3e4e282a30ad6158434b83cf12ea25f44c08669203a42ec0ae844d051a1a6c231897907320e74731444d930e2f04874889b10b2398485291c71572170c41343cf8d2e0a8c2b585610c220f3c4c38bc121d22154397921f24f618cc334882113d227e422e84cd13b10f3e2b589c30ac215ac4e2812f054618441e783db12c211344e5869705461584334927302ba0162226c9b522ea44144d943cf938a11341e789b8889b3dbc4f443cfa2ea3dbc34d89d8854715c44e6412f938a15c42b5812f13d6260c2b083cf0546003c42a902329ce26b2151c571025e0a8a1e7c57106e2361a097c3710ae215840978d87077f0f3c18686970fc904be24b89c506e215ac2b88561134a2aac4b089a112e604bc1df92cd09fa210c4e09013089a448c4d444fd8d2a133c90488430df217ac2f791f6892f15ac2b88561092e26941b8812f1cc5125e30c8c2312ed108e34391bf08460a242c74423a37e0afc05880512bf910568918859214a570c21182350f9a261a1c2c05700e507bea5e838503de13f452441ef83de0e14a5e8619082a1644ab184131059105630c8415105907be1c294bd0b3e29240f786190d2a1174ab1841323ee58ec2b984968b3f0e14a5e84fd8ac61a14868884d015a588c9b18a40870b13f424794bd147a470442a872f070a07be2c881ef12c10e1651d956323fe463c51b8385243d07bea5e936303dd0ff633c956308520fde1fe84f683df0fdc2cf81ef1491167e2cf8a3d1482183433787668b3f02b489195e9146d16465228a39015a290a11bc2370b3e46622b7c6870e010b260e281f6827b3e1c7cc82c91be504be097813c8a2b1a1c28a41818dde06020c4c1890b51155e54281aa881f0e04207454589861cda2a1c603167114fe1388c6c82771a0c09d452b8cda1d52283c66b21b5137e37588d680d7055c03540bd801a02f224cc46126c109fe13f80b288f3) (q (ReplayFast.packedGroup 6 0x41ec1a28ef910d210e20d0cc730216017c07282830615017e311810a802f018402f87a70f521f3c3bd821925d607fc00b8ef9083216acb5c410b9ace188479f40eb864638aa071cf1b00ba03640ea87b302a23c9475d84c106e638aa070c10b01c23cd40738d7c81c303ac0718dae81bb037479a80e11bad042e0858d6701b20cec07580dd1a32068219dc10b1ace03646398f3501c2375c0d0d4092a7a0aac24f410b9ace03640d080eb01ce31cc0858d7c83433cd40718daf1ace346406c810b85f2042a0c1c1d912c10346343832b0575008e01182c906a1008e01181f701a1008e04c817b022a430c0be800b0cf213dc21a8377081a51bc011858b02fa0e241ad4023a1860264011817d07264764254921c81a30cec0d0800b06d220c457280d10dfe08746338d1a81a30cec8618099004605f400583691062034410a91d9244e060c95c889d007d0346418809929ea05f40058ae507120d6c24f80d100fe5134a76853086b7002c24f91d6867702640bd81152186008ca7a817d00160da44188ae50b5a0d6c19b833b07121c9c24f805914f2035a19dd1d9244e47a403f807d045a0cec1b5435b801616b437f91d925e647a21a8c17d00160da44188813246e21e4af9803e848f085418c82470336063c75d434b813e2c4416043298da2421216ac1e51d75032e0658576858f11bc01a42a788824212150c845241d0a6e73090ce84e72a948718a9f256a1c3c87d8aa10d2a2a548998a96848f12cc3b641ef80f218b2092c079024a18b209dc30f0dde1c7a092c30f0676421409d8079024a54dc1cc828d03dd0496187833b210a04ec03c81252436422ca8a81ef9c7e018c4a4836c824b01e40f7830f210a091c4098ae5024a07bc03c8ae5061e0cec8d089c50e8613c20f7c1ef061e421409d86870dde134c128c6c3057507be0f7830f210a04ec03c948f0da6189a0f7c30f210a01e457280b315ca091c40981259aca289203cc6ef03de12fc0f7856100f2468409292bd006e094418786ef050e59bc7f0875708ea0a84b6e89cb139a25dc04286692b8101e6022812504e601e40338d6504f31bbc8dd80f50b160bd20f7c07904e600dc0f7819e824b00dc12881250e4d075e0eb803484cf3594133427384a209be187966e80f30c3c343835b00f109a63a6804c84cf105c7f041f99c4e376c1638de083af0a6c93f41258d0e504a03cc88b04a20494a07836d04ee18a413780790e4d0496128830f0d0e020c03e826704d20a4c148828d024a07e435481d7025609cc1c787eb0e5a18a4a49888b02aa103c26e94c103b109ce1878687024a0a3414382510116222c09586a900fa1a1c0aa94012a7a18a4a4984dd2b49075e1348267111605540a8828d08f2075a134c269061e07bc3778899073e11f42844269861e0e6484582471115099e03e81ef061e1a1c37786250c3e222c0a8833b098609a41cc82c1013e099c8d080d105ce081482f81f92501099e3a5926d04cd09a60a88083050e0a44146826924fe49b4b454267a372146a128c25106c6222a128c50306c2222a0f6c1ed133d07ee12881fb16aa2d245ab8b4b18162d3a0fdc1fb16b22d945b18e6122e907ee0fd8267154a2e3c66d8b7084cf0ca442a872f04e6099c54c8a9d2c462a8a139caf915fa588c581426787b222cc5c38b6b16fa3984337889a84a32bec5bd8a9b16ea2d344598b5a83f7292c52b8a7714ce22cc53841ef861e42142dd81ef0da61b4431441ef861e35520ebc0250f4104ee13989d482432b9405940f987863f8205ec279139d021615389ce80eb0034022404f808a2ddc027807504fe3b0203ac9c51f8a0032027c04516ee2de4334827f16f61a2c760804f1536075c5b3807502ba27142b3927280eb01145bb827f1d822de40278a9b2ad21b9a027c04f26a22d9a027cb7b0cd22bec87488550e5e271400685672d06487c536902d16e501160428073008a472c51180f90cf202f45109631143e01d400e8d35009d01d605e8a212396288c03980f9010a1c945128a2d00ea13f205ed1cb144601cc07c8961010a134c35181210e4a28b41f78e630e6a02f450f412181f21a8c2698085008a46a42f18d35235e1b2c2e18a2701de100c2cc917b145903e60398a2b010a01148e58a2301f228849108a2d0d3a15c480140f980e628ac34580850e12472c51180f9145a19a4939815d0a7e04ec3938120827728b44b080732396288c3ee9537145207ec2db40f981f201cc384881f257a04861b387ba81f307dc512808500e61c24022881f1f8a25841b385b91f863c3c0d086ff090254bc7d740bda266448c514408592c2472c5118565144901ce5178073023e28b2039c08500e62882042c0bd143e472c5118a250de20f7435384d3010a2834022896107de3a0c424884322d243f48b1863b0c8603e428e871d02420f2450985b9069503e635384d30cf21c8c3c787031fc10216a5e8a2b144a021451084d30d4e122c07c871c810b472c0428a2281f3286c1e491cb14461a1c1ad830524a2258205ec0731442134c3539235218e011428e851908421c8c0228a250dd6130c24f82d52386233404d81a10bf616e2039ca252396288ca5e80851455011651291cb00e60f745168a23008a28bc4b0807509fa3a0439a8a21143e448c26983ac80eb258460781fb017a54dc90d815d0792) (ReplayFast.packedGroup 6 0x17f40fb9383077205f42b8902b0572101a115c9cb002e0866472898e842f53d40bd810d0e25083e374820e8423159410c420f8cea1a8c15d420ba5e65692100c05715a107fe19580c88317062c50541d580ae31a20c5c18b0363015c56d41a387b6015c55e419d8e7a42120c5c3d51585053691a872682371f645b840df810a55a405e40c18a4a15842b98831039a3fa2034c6872436068ca9b406187960c3414087330f4a0b4c8548349069a037c12f88b080af005c18d805709722ddc5c689cb001a01140308b530c32472c5b6816126fa434442d90551601018627f801709722ddc4e5831b001a01140fb824b16d9015eb1680c100ae1c2400b831b16ee272c006827100e607dc0be82d480af030402b81f70e1201cc00b8721297a2db44e581610a3e1c6c91b82d516ed015e00b831b001a0f943c789ca8097133c34785890e821f6a00bc31b002e00344e280570636005c025800d13821a3c29380c111be1c8410789c30ac226fc61a92130415015e9d0804b80d21a2c030831b002e003433686ad138a346c4e1824f133e015c0ae816b0236215c40686b50a4a149c02589bf04061584100404b8636005c00689c50d5a01a43458d1b0cda0184127899f00ae05ac08d8857101a1ad429389c129e2170c8b492a1139217140258415138e261c20990b31b921f3208dc6e92d1a43a489189bf130e27243e6828d048608aa034c31b111a005a030c31b002e0034356806106ce346c12781730ab20bdc37f8fc880c30c6c00b800d0d5a0964030831b002e00344e085270d5a273c33684ff137e186468d899f029a2f04034406186361b9c00bd1cb27060e7408f801722f61bfc0308385246e07dc4e28a2516ce2dec0c582071fda067472c4061a7060e7408f8017144a23bc5b3401782361ab418d8d1b0636005c0fb87211ba603040d886ad0dd20d9c38d8665246e018476540d981b239bc6e781c11e1506c64b0811b802e1c24039811b03ca07dc18d80171e7206c42b681b6836307940fb86ad0ada147c37f81d50b060e0c38d411b8ac2237c00bc0b9008a005c08d831b03ee17dc1de813f12ee3b4c4d8413f83ca3c6a08dc01703fe0d3c02281f7027e07948f981b70a5e3d1c15c9380802f07fc356831b0236005c1dc93811505005e0ff835906ae011435681f70bda07948f9801703623cdc35785291e7a188430f8f0505a20eac44a88910f2d06c618d81f7069e06c47a38ee300fe51c43ac823283ff0114356831b03ee04fc0f28902836f05f429f8eba827f01140ff89b1027e0c2495a8855204606dcb1088fa836f15b42f981b72c2907fe356831b1a36046c345866d03fe1c2c42b880d0d6a149429389c30ada08020ffc11b0c26186c30c8987051a270c4e4859d137d046e022868b0d5a0c6c0fb81ff042e17d430d86190496046c1088857253a267a08dc561130e0a341b3811b1f92488c37f815d2bca26fa10bc04503ee085c125c56503ca08662b88f38842f58a442b857104231a2c0ff866d101a1ad42938525040319fc92189c083ff07dc1aa899f008a07948f9924703631bfc78d831f1c5504060d88b270202446453541d586ce2a0c787410196da04045b88b69042e0d9c5418af9155a2dac0ea81ff0b861d3a0ffcb5924da0cf47aa41d596ce149c75c81d5008904065b4829716da2a0c57c830703fe171408086a516d507fe390879f073a374a080cb6916da170c2e28b6b112e208c38885bf02020b620d8c37106ce2a0c4e1800d036207dc0be853f1d5d07e64938a6283ab00344e141b7873a40420dac80d0f3a53c4a95852a836301140f28b6683531a643f641838ace05848ea93e281f3361c07c413d836e3cfa085c1d9207e129a03bc6f70df218d431b85f100ee0dea075c4ad08d611a4304800b001a4f0c09e80eb095e109c0858183004e1c9ca2694ef035206c43f3806b212506c6ac593c317f506a6006868700160fac0f081a1a62e18e20c1c3bb0e4e12c4353824b2a061c4a085c00b001a04f4075958b08d6182497d84af084e10849e19313001a242c31686270bd2052c19c82b3044a0c0c22881c705d903ae08580ea827b12bc343841d04ea12b2085c00b001a12b413a871e81d7003425682752cdd039e0de804481c707e409e40e1801a346a06ec3312496084206ccc8d036a0a62048c07d22b101866f481b11e1d017e21f948680bb06ec0c1401780ba037402f8d67002e0ad4a2f401780be017406e80911ace005c03080d918e63bbca2f80b506d20a5c1558f1b01c23c3c18e85fd09ca0cd4188826d0ebe01541f98ef905ae4bac0698779091e10cc3e78f312a1a1062070c0e100bb038c6eb80df00ba3c12071c05f01c6017c639830b00be31cc30488ba81c70244a04854d2c1d017e0728d7d01ce3cd402ec6251e7d005e00b805f1e0a039406f945f1bad005e08580171bae037c3118f04802f0a5c085805d18e6017c07281a12812509425186530f263bbc78d80e3002e38ac24081a91e71038e78d8f0504d609dc77c8f0f04020d141a08e7903aa3c9200bcc7300be039408581a12812128c3c98f1b0ca63bbc048854d1e6250940d6829708ae1fc407580e31cf2005c6088f37083638aa00bc05f01ca042c0d0940918e6128c3298793284a0a5c22b87f101c639e42478eef012215347988f1b01d6005c782805d1e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x507414b8d86820331bc0a181ad06d2064c00b88771ec24b244d840f99f963b540d98f1a816b005c05a82b7012a258a075c3ff09c60b1a074c53d0a0502e600b8d868153005c5bc407b802e2e2a00ac62d012a5962008c011002a01ea052c017078d01d60ca8e1b034e35c202ed2cd243e4aec537936314b900c690d9537076a071c092401f80ea162c232828d09ce224c23186ef0616007c1f08593002e0f8414686ef03ee00c4a7e8399252600d408682668063005c0fb9237080e01744e28f490cee45ac343802f046e0f1a00fc017051a132c2c584e708c605dc1cd91d9014a08ec02a801f263252ac8a782ed040a201200fc0170b160a3427384c90dde0c2c231839b23b2029411d80550996007c31482e5268a09ac0188205078e4c942f485050295007e00b81770996118c146839b09924764273858b0dde0c2c052823b00aa007c8e781ad05f218041e384b706360cc47c08f8f1f9239a449d8eac803f005c146914f03be0bb411f83c7003e090c5fd40a58b161bbc3e480172a460f1c08384bb0915022600b8c4113ba158c4f14075890a12343168d512c9501ae00b80f880cb005c00683c111523f8202bc62d2126053c4ad93a5262601ac0e683e100ca38fc25684af2a6e189c23380570baa46ac216406ba78603f4396895b07360c3c087805680cb07841f283e11c7e54dc0068057273e46940f6405781c23f22024c01703f500ee07f862a804f445c00b95370dde0c3c38f80272ad202cc2b0803f0076015c1118b5516de2e3c53a8aa3001e09ec30d88592132012426185d50d423c9a02bc6ef061e1c7c01380b32a6e55a42b0803f00760124350848b04ae096cabc839d16ae2d2c27e8b488093005c9b186ef061e1c7c0fd849f00920a4412d873d0d8a2eccb4d833880774d8c00b803b00ae2dbc5b88a6b16d21a5430c83b100c9015e00b819721a2213402b8b8f170629dc337968280af005c0568223103900ee00b8b6316ca0a6c5ac4027aa6e00fc377830f0e3e15840fb8045004e015c01d8b5b0b062d62013c6ef061e1c7ca9b8ee7004e064a02bcb4b0b062d3201dc01700762dbc5b88a6b0d2a1864914403b82c258c416a8b7a804f2ad424e4017823e01d402b86ad00d606b40278027001a00ec2b886810ade53bc29780272396456c0068687002e1ba4a938093294e4bd4aa7883100fe04541289327067d01ae8e5806b03aa01d47e2817c80eb009c01d8b4080d7472c01d8075036e01ac7e2810080eb00ec8e582011f8a06da035c027042200ee01d80b900ad00ee01381f700d600347e281e300ae1ab400b91cb00ea29845938565014a2c942698ae7011214940548b2d2246216442d87310afe12cc01d8b2301d603a40668a908077009c8e581f7001a3f1459385650d0e4c4c01d82028153015c01381f700d601d40068fc503c6472c5938565014a2c9426980890a4a1ba4354939d241a14641898311025624240fe84650ae24eb2044c027239607dc0068fc5164e15940f1902f1db2184c0448b22814b1a2c2678527014900ee0ae857108b600ec16f408981122cb203ac1f7035a015c356804e80d7015c01381f700ea005c8e5800d1f8a15c4a8c8b0700d6009c00b85712a324c4c0fb800d0d0e015c356931508b610a41a18075004e07dc11e81312d1a216c39886190d5a4c5400b91cb074a00347e281e303f22bf408d8b0d04fa183c29386410b0212447fb406b804e005c2b8951903ee00341a191cb00ea0e9402b823d1f8a1ab403581f9172a2bf408d80a904fa186430787468263472c589407580ae009c0fb800d1f8a06b435680170ae25464027802702ce1ab42b282030bf1015e03a84b900ae1c845c6405780ae15c42b740c78d4614d428a408180fa02041e4804709a249f2024cda90092031a03ac4b900ae01d47e28b2e80eb2ddc8e58b6d004e0df4580405780ae01d401340578262015c0d894bd15ad04c6013800d03aa07dc8e5805702022b5c290839d0346081a013c6fd00ae1c2401380171382263c2698c63041e096401f94ee8203472c02b8ace804f009c02b898f02024e0c1db80bc804f1c848e589c300ae263c08083c9138a005c2b792bd0ac226c4098914313921a640af89cb0a4e1fb44df8027188d057e1e487188263015c4c78101257a02f2080d1cb1386040402b898f18c604c40af89b129de0edc1ca85611561057e0af837122f61c9412c415f80ae263c3438017007e56e2098c13100ae263c34389c50ffa434489c881d139e4dd41ce83b713620dd44cf4131802e25dc02b898f04fa09ec4d88c3f130e0edc8ec4101802e040402b898f12ee00fc9c194ef073a26c43c3899e8203472c4e18101139e015c4c7868711ba015c4c78687002e133c8e589b10a7e009c1f389bf130e267c098856122c61ff489c8d85073a4dd2098c057131e1a1cadc41018202158446f89ce8203040426785490ffa44e400b89b112ee2f444cf4101939e015cb36898e802f04040fb801700ae04c42fe410180ae040410c88e5001a075411583b902be062c792422b8a42005a0afc00d02024f4a073c1db01cd0406b168017a39608ac00b938307760ee400681f703aa05f408091cb27060ee411583bb001a05f40ea81f713ca3aea080c00d239608440808ac5141e057c75d401791ca005c02b8ad6802f239411591cb002e) (ReplayFast.packedGroup 6 0x25e03987230113273c05c89b1133e1e1c4bb407b85064a4c2ea95630efe112418580fb0cba14148424061832a01ec14b86ad1362267c04483a303f6186c34b90e910ba018411a82390aaa2722044cd852272213c42e87f321d24d8c4fe407b817a26c405c807b011226bc3f489728113361489c885d21d2273a03dc167034e068c30d95d480e701aca5e8297136201cc4c382810d5a0f4c0ca899f139e1a5c874861b163e216442e909900c2426c11c89c880e734d403582f91aa20d7c14182a709660c2c949811b0c06088407580532bea4f6405b8439079252f41354071817621541d19091225a409a02bc0b300e2015c377931327863f24039828704f60e6c68d864f0cae0324193815717bd01ce40a803f04964022038c00d243607e414994871ba9015e0aa81fd01fe015a02ec0292511012e189831104da0fe423d403d951618b2014c6a7009613e40d6804b0d4e195c32381f700ba01c401e813721ea01f401492b7019e0a8a038c04b00ba01c40448afb024606b40fb86eb1d3e39e41eb81b91536371c1b48a7900b10176044804b15f6048c3528b75035a07dc4e2805d0a4a1a9c38a83e3153608e403991770f2a3a2483a8ea280e71954323811d273631ea038c6a500962dd457d81ad01121a9c32b9583072649740da8a9a80bb017434f804b16ee0224352868900e202a457d8b7524aa1f4c41a86b10a0e1f5a038c04b0911017602586a709f1012e04486a5009601cc02e807b012e25844d4888f123601c44d281a91341025e04b804b00e601740bb407b835a05da02ec04b00f6295c044869f0d4e149c4d5815f076215a402e884321fa05c48e58b1482e3149c0af8569032e4f8c584816102e2172203dc04b01121a7c03d8527160101ee025807300f605de4cf81f7248a284a03dc0890d4a1a7c447891b056a01c44d289a11352111c4d5407380960224352852500f601cc447891b056a01c44d289a1035226a2039c65700f61a7c353931b233e01cc2ec82870a4a012c044924f059605dc38a921b0736284c4cf856903ca3ce4787855320962a0a0bbc71b07c61e54509407b8096295c34f808900e601ec5098b01133e15a415092ce80f7012c039852501121a94447891b1e962bfc57c81a915e901ce0db804b80961b8404486a50d3e1a9c03d852702ee01cc0c1888f07ca246c90d836709da263c2298fc113ce274c6818fbc830701cc044807b0a4e1a9434f86a712c20adc09185d9010e493c7568e950e2a346c74f834117f63a1a0bbc08900f6149c02586a700e605dc4b082b7249e472c01f8f4b274505de039808900f6149c02586a50d4e195444783e512363d2c01f90031a06016424c808a80e7022403d86a70e12025c29381f700e607942d0407b835e05dc0c585610096022434f8a73259e210c87e807b111e246c5b6962b16a501ee0d7817700961a7c53983b10c2201ec04486a703ee28ac0f581e503063cfc5b6871507bd06be044869f0d4e195c14389cb056a07dc51581eb03ca3cfc38a839a8317062c025869f139615a415a81f7105628aa0c5c04b0d3e05dc2b48a73076201647ec41778d3e272a03dc04b0cd21a7c338803715ad012e04486a50d3e1a9c161871500f6223c48d81b1006e0d9c2fe800d047a0c1c336818b035e05dc666804a83631a7c0d88097806e003203dc1f703c63c9403d85271e6e1764927809685871c6c1f281f703c63cfa15bc6a70c8e258409190051d4e1c5426f90f50ea23b7a15ac3e5243600320f5c1e503d506d6b068e7e811302243538b5a8263288454b83d715ed022635382b50cae022454b80592b05022609886a7056a29a434f8b610cd21a945af8af70c8e02241ce86f51096212485294fb16ba06d401b8acc81131a9c15a813105861a9c57b86a516be08e416282b514d204c432b87150726583415b8045111e246c0448b590c7e2d2215bc3d7056e3dea161ca691fc20ade1d889c0856b04c4353869f16c21a945af8af70cae191c14382b5152e08e415b92270e2a3cac7c742b7873a0ed456689c11d0615a442487df036a2d7215ac6a70dd60f8c90d89c1001a453c1b48a7882631a9c09842a78506354418591988537461c48042998ad24b3a14ac313022d09f684282a702a6559213dc7af243509de0ea8fe080eb01d46cc4271858618b49ef862908ae11c20e0cd6303823512135c99f137e270c4e7869708ba126a133c4d909ae177c16042578d921b442b5844e84a30fb42c583f0849f06f405c8214829b23d476a402f805600bc0df4017802e053202cc01700b1092e00b8f4e80e3005c0384243802e21da11fc017121d08f600b82ea846f005c2d94233802e2f52115c0170c61088e00b8f608433005c6c04211802e25b2107c0171a7d081e00b8ef08407005c4a64201802e20120fdc0172cad07e600b839683c7005c73d41d5802e1c9a0dec017078506de00b8b028367005c55141b1802e28020d7c01713d5069e00b89828347005c4d64195802e27320c5c01713fd05de00b89da82cf005c502415f802e2c82098c01716c5047e6be8d63035e35ba08dc0170781043e18b803482130c0426882948023140400841018886111421d40f98d9e18aa033c0f9037a06b40808109246a019a084c01718de050c0d6836910ce03e408092670636064c0848f251db639642ae875d0e92)) (q (ReplayFast.packedGroup 6 0x36617c919927b219ec19e40d781b20694075898e813b027425194c080d301a406b800d03ee01a406b805d86ce00a400680451e1e078c09881e5075e3ebc02e8fb704063b2c0c28e4480bb2bec1eb83db15360174b6e40d78b1a035c08d81518176075208dc06902270d9c0148fc881af07dc022806906ce00a43778fc91e1e075402e811301ae57c44c34113937e07945a640eb8c9a37d2034c0eb076a044c8df806903a9044e0758287076a422c17c811307ca0752089c287076a422c01b83f081d70ed4075827b022616d44454113876a07ba075c3b50249019e4d1883d1df500861c1807880270da410e40038236019c11f8f1b02a2008402281e503c612240898211004201140a881610026000c0bf856701d604c45dd8b5b0ce223f2075c0210a8205f4022815102c203aa089c151004201140f2854102fa058411f80eb823607dc758400382a2159c010804502c2000c07581132a02201c868929d109a3a0c55d411382a20084022800301d605841088ac70ce2159c00992728007000c0a88237004201145a181e5023607dc14d400382a208dc2b38021008a000c08983cd1581000e0a882370ace008402281610ce2000c82b922d0f1613ba001c021000600840228151046e159c0894151803226c44c781950746046c1b380291f5d019e01081f6803300640304021801a17f411f89b100c2019cac089870042267a033c00d032a26c42fe89cf163e267a010c1950ce20084494860d0ac2019c4e340198d46006209fc9670cbe101a070c6ef093e125429c825b17661b140ea403d87f251bc51f4029827e346c0d687c301c21bac11e856903ca07dc79f8f390ad62a0c014858309a61a9c00b809f053e13ac10b4029835a07dc3e180e11506160c01e802902f9038607085b91a361f0c0ea81f723e504fe07085b8805316e43e180291a3607dc38e813f0706160a01ec23d123a00f456b8abd01c216e43e185630a4e220c68d403d847a0ebc68d4031953600c402181b30dde261c0068569061e057c421901304e60f240a88a4b076200f438f8a9682bf2a6c0d989870ad2003414c921f149640b454e403d8062010c55281b309fa205454c400f8ac6003a018c03101762a92018c0310e12261c00681d502be01e4092862d01fa00f20afc15f0e120f2440a814703aa06cc55086690d1600c414e927302ba07e40a389872012596c6ea415f8062261c0d987091542292c33482cf0f2209ca018c709130e00340ea803082a3486c414410f862a043a0a3c9871532159c0d941458456092c4e2413d840e156c2454137a9ea08ba089c169022502d698680b4826317f4634412f89b20a52091c1ad074d047626b84988227415c1bc85f120b102ae1e480aa805b00b42f241018d4611b207dc5631e2103ae0b0856724ed03a6403929681b713ac33b4077a056089420886830ea613d471b831309b2044408b406789a61d62011c06703b61e3c38e865700460544979836725fe09a2011c71d0cae019c91a8023210a01da033c067008903666a494e3063e0692067c19300c102f6288924e817700a487640b7851a08ec377834681531b4c63540979dee562a044c60905cd00e61598338801306b40be8009004700a438e4009835a00240ea8096801302a40d688b7001247341a540098046470c33c86ad035a430c0be88b70ac2044c08684d9086a16b438f86c5028e00240a28199134613dc9cd83770d42036421884050072070423e858b04c6040406d885f0262232425e85cf1caa543440740238cf206b40be88b7013209e40bd8023011210d2054c1ad012f21bc09e809921ed02264e286790caa4e6c1bb81190b16079a03dc1bd0916029203bc00d00c101ce26b84d9037e0142030c061138101966fe8f3880c301844d88195139e01944c38073184e25da039c065130e26c40ca8061139e1a544eb885520461dd44c7872f10ae2034039921f138e49bc2e189c500f644ac03b407b832a19a403bc945139501ce2b08073138601944c389b100c2273c26a903702ba214c4cf407380ca261c4d8819500c2273c34a89d710aa408c3ba898f0e5e40b44e3962313890196030808905f2271403080651386273c0ca89b104964e5427e866f00e5019603085850111018603b806500c21614035406180c2258403b8065032a26c439189cb0cd216144bb9135133d01de032819500c225844d889c30a7e271412593e3025e43444bb884d05f2487c03b8073938e0e749ad824280cb01844c391cb138a270c4b089b107a20654379899e80c301ec03089cb138a472c4e1807b024e26fc0ca807302c613340329547138d01ee0ca89c50e46272c3478527024e26fc8e589c30496058c0d48c350b86594c4e440738cd218349c981e880e30be46a886b90c55018634f8072803301cc39189b1017a065403d801900c216944d789a9195201c457e8945131d01860398723032a01ec00c8061130e27144d880a9163e45044c78855128a1cbc4e3921f0b0a092a00cc0bd138a26c405c8019012e158c0f44097877e273a03dc0730e4601844c385d5012e0be45d980a92ac601cc3918061130e175404b877f089209042aa8195017a26c4038898f00f602dc32e80bb01f6141410c40bb8efe466419880e9064902de343877f08920a0c1af830b07f646642148331106502a60398723139d) (q (ReplayFast.packedGroup 6 0x640fb805b001e021406a815d138a011462d803f1e7259944e088070d2a08c2051c6ef00a502162a081e88033021400c80850c22028c33489ca8147271402d80a3001e0184042870903aa044c1878149272a270cad789870c364e5c1ce85748147003c4e04085801e270402d89c50146270c9ca866f0109028e007806102e61dc4051805b0e1225dc4df91c110aa1cbc814898f061e55a417886a103d9028e0078061098a003c0308287138a1bbc051849f137d028e02d80ad13850066007806100d225da007c1e900b61c2400c80a3138a158c00786ad0d1619a403481d524e625dc089815d0c22037c942400f80321bbc02d899f13961c7c18a80b70d2e003a05bc9c510aa1cbcb118085a6c6271a007c9c50032028c02d8709001e58ec04280b7137d028e02d80fb014608c4403815d0051028e02d8697133d006602d80191b79016e05e91cb014602f400c89cf2396270c0a280611362000c4e286e1024e56044cf89bf130e312c186845d0c3a0a0402d902d0816271a05ec9cf006e273ca5e91cb028a01a4052803f04463f62057c0030b9a421204ecfe1024a088a04dc11300d6083c092408f8f9627b4317408d807259ba029c283054e0be46a887d50b260b9c1f6805300d100f601e80bb23961bac0018687011e1a94a76941b013606f411994e50cb2076404e8339062602f430b808d02090276343832f0e96192c2e3850b29ed026e001868723964214199866306260c443a5820d2a8a182c31096770b9a097421280ce811f02ec001868704fe52f48e586eb0136421419983050cae1c74a0d83c9011e016c31c819280b726c4125819512ee016c4e5408f80060c4418986630cae08a42e68193019e076429180cb049606544e3821b0216023a04dc0bb000600f4a5e91cb0dd606f404e919906720c4c2e681d9017a0af4057809b024e034c03f824927dd02f63308275094d02be0ec82bd0c56026c07a84fa813b02ec0de80030d0e52f48e586eb044e192c159822927de18ac057871507ce196404e81d8815f077c53c809c807b02eca5e90c70e2e484c32b8003210a0ce40de82b3045218a4767803c814705f4014408d813a530404d82c0810f12046db4065ab160ce202bc1f7038e1c7201ec0870bd1005e0768fe0800b00a40f08017000a02cc01e845f2c1e12940058e9f1db63fac7f4814100ae3f8c2418e59011a369a02bc017000a02cc7f580e71d3e3b6c0f080f12632050420180ef1cb202346d3877d0d2612848428002807b005c0738e9f1fd600f47f285010246396201ed1ff2626028c214867907ed00160028017802e2e6c051400580ca011407381e11d3e015c05986ad1db63fb40789319233e4c4c9e18feb018239640c89417000a01847328fe52cea524483984a5007a0ff202bcedb1fda015c0c88e58814707547f8405781ce019402280610176075402b4017ab3a2e6c00b4065835a00a605781f701aa02fc06c80bd00ca000c34381f7005202bc022814301ca134c36f839f27360fa4051804a81cb1dac00140d580ca018405e8029015e000c34380d90222035492140db837a421206ac06100061a1c01f84d309ee4e6c1bb847d01a9036603280030d0e195c32a80db01b2195405e806500061a1c0fb939b18f61c541f640d98caa195c03280030d0e036406dc0610d46165c12c40d9815e07dc0228143017f0da40c340bd80ca000c3438029015e19da032c0af0052019405f80db026a19dc05e813d01ca0b8406c40db815e01941b481f701b6101c4e280bf220204b409e40db805202bc06d80af00ca046c1b481f7030e047c01f40bf815e01941b481f7030e00a4057811b017e036c3238377059600fa05fc647262e22840a9851305c602fa09ac64f0ced04b62c98830823704b40144065805202bc03280db023600fc08f812d89a6227a08fc0690cf20ddc165411b80ca01140fb81430052046c09a889f00fa047c1c084a10325047e057802901b607dc08f411b815e019401480db03ee134c08d811f81ca4e6c0c3411b815e019401480db008a07dc0a183810716455c0c984f3048e05fa072c64f0d0e19e408d839880cb445c0fb8045028a0192057c6ef222e14fc62840298052000c097804503ee039c0dd80af0dd60da4196859301c206f405c814c81c3035402a82210f090356243812d058102be1f680e6805301140fb8029026e1bbc0dd80e70b2602bc187802701c22fbc06a89c50c5618b43668830815f07dc37780450376039c0148369023e0fc412882c505ba02bc719883b01ca455c1a980a5078a0a5c0c3825f1c5e0bca014c037297a00a41b383c4826f07546e1411b80d2029206cc609243a11e425440d7808e391a053c3e7252101c63778071070607dc06c80a701ae043404f817a81af019c02240a780e2036403481f70706011437780d7014e019a06bc17500d201c437782090f1101c60508071021a13140bd4071814201a40fb86ef00e21aec36886c7086a035c0bd40a1850e1bbc05082c081af0a1c44580450dde143c2c291d700ce035c1c687ee80e301a40fb8723050e1bbc08d819f00e205d41a5407180d207dc3918045050e1bbca7e84bf00120e34098807107e104c633c843505760ba402a8811090d046e5cd806881b30e0c1da8069050e1bbc13c836901b20bd495c91d700fe19ec15e850f026d) (ReplayFast.packedGroup 6 0x23b42559315274a0062014d4790056001c00a801703ee003401480ad057d00a60118015005a00ac003801703ee0034343827b007208cc014930b0b1d00a600a801703ee003413d8007005600e411980230582015401481cb025d00a600b81f7001a4f0c0138007002a00ac01c824504f608cc01182c100aa00a4a5e9313246a1c749879316805300ac00a801703ee003413d802707d6011c0148d8f028e04cc0e4812e80730cc4ad882bc8057005c0fb800d002a4f0c013895b048a540c9d28687004600b42c74029802a005c0fb800d04f6009c1f5867c804f008c00a835f002e07dc98993c3001a09ec232846104da009c130808502aa4212013c01703ee00340118015000e0be415e8027044207f42c3814f025d009e00a82f9000e0af400b81f701e203fc17380a70c5a18ac82f85d503a9008e37780030dd6197400b801500460be469a81d5007642140428bd71836063462840238dd619743778017008e0fac6068c45031e063466b80851795005e0138023002e07541664017804e197400b8029001a005469a80950672421415c8186804f008c00b801500520034a9b800705821194230826d004e259c20382190dc602540ea4027800e0d740c34023802e0054014800d2a6e001c3758213007e008c3be8186804700a4006846508c209b400a9537000e259c203813f00da0864054862a802f001c00a8029001a54dc17c8017042652f437582ff024e1194230810b04da4c0401c8d58802f00549e48051008e02d40c440158052003400a81bd002e010c011802717c1008e0148017002a003401194872b6200ac0de93c3061e0ce49b1822c80472fbc00a8017001a06f40218026802f005401181bd002e00540de804b03aa3752025c0bb0051008e00a81bd005202ec0ea8b98802b001c00a92710046259c0c984810096016c005835c8097008c0c9896709020c64003801524e202e402583650d5a1b442af8e551e35012e011819312ce120400a90850666197402587690c55012e2ee85e0804700549e18023009603dc9859319210a2aa42ee95648097008ca5e93c3000e005493880d1009601648428aa90bba559402fd3a52986006202cc95b0075012e01193c3002a1a1c00382db012e256c98c801d01e21d841734023800e005493880b904ee59bc37583130622015416040178dde017a00ac00d0051001e30380170046001c0258967032604e43ab9215002a18ac33d807f0d9e00a4554800c8097001c05280070046005c0258723037a0a4418780bd00b2009c20340598c0e1d5c2ca862a8097001c303804b0eae0052025c02318f5001e01180170c12181c165835f0006012c15882a9080e0144391862d0c52132c23e8547000e179c129405187d6011c5f3404b8c120b2c0018023002e181c4b3819305560abc1d4848106c603e41384023802e18243038029001a4f0c011828910d21554025807700ca099c01d84c7081204740ce83a92892564468180ee8097008c30480170052181c00682b10c960aa4028803b0095008e00b802927864c4c0068059037a0a44149828d061e008c0fa80bd0c5603fca6188ed0a0a4d5408b81d7067102f636785dd10f9016600b8029001a02f402c94bd00ca033c068888b00f203e2068c3eb01721382067c029001a55a405c83a0817b256c0fa93a5210a0ccc783956480774c64367803a812b151c07c407792b6496a032c62d05de530c3f140518c120b2c00186070c960aa431682ef298607fc19c402385220a3418793c303ea520417787fa802f18243038051002e008c032806906be000c023958b0752025403ac06900061824303864b2b660ce2032c02300b201940de8077005202ec0ea807480ef01940de828d0526008c02880770179032e3e58302817b06f401481fd03ea02ec0a7944d1b520dfa03bc02301fa03fc316815100510196014802300a2003493380b9001a59bc32b871d04ed016607b92148047014401180590326517c0ee802880b3008c30381bd00ca1d5c02c81d50029019601480bb03aa31ea011c051002e1824303806905120d7c00180470052077438e80230cae192c19c92f3024e034a028c6090c0e0194014800d0d0e01dc14280cb017a259c0c98365055612041d480511a9e18aa05ec289001a182430382b118f61c5413380d1024e02f42fd803d0a2e0472065c0770052003430486072b160ea4065864b0552012e02583388197181c3048029001a01dcac583a9012b59bc199859b00970c4c144860700960384a6180ee80ef019401480bb07ce00348e581bd00d61c5404a81932b164f0c554884700ee530c19b4095837a485404a92f31ee101960ea811300c601941b2826f00d50196304860700d220da031c38107d60a0c0de4017802e182430381d500c600a438e80bb001a195c0de82b10c9601945f34063802e07540c481f72b164f0c0069235210a0ccc4238687262a0c4c188939b066e13dc031822d0812097200bc0170196596c6d540cb9ac23fba060c24d006102fe375835e817b1a1c15d804b09ed02de33c939a81630e1c38f4051a73602c4028402f806600ba056d30b0845028e07581a4810b56c410c4061804a2b9202dcd41007f09fc01491cb02f9006631586cd0c59003e0ca805b0e12003c0308019008a02144e280d502ba00fc03880a31386092c0748986807f)))) (q (q (ReplayFast.packedGroup 6 0xc00280090016004c00b80fd059207dc9e1800d04f61cb4181830f06720bb482f936d210d005e004800b0c59004e0058009000a000c0f98155012e07dc343830f2686023c920801d2126477c01886dd01c5002e07f931900061bbc00280130c46027c00540138012000c00282c903ee4f0c856800d048a0302004c00912b6001400186ef013e1884005c1f701fa000c002800d04f605ac0e2830f1116032c19c87cb07120bb410281d68013000c002800903ee00340e290af00620c3c19c85d301c500260fb8003017601640ea4003802e0094009800900061a1c002801900461814328865b0dda34d48ad86d10d9e009c014800b0c5602cc21b8519039e12b41908555083e13441d94027802e006400480231a6a1b4432d80b68047005c00c80270052004c00480050046027c12b84e7051618b49e781088053005c00c80090a8e000a013c017003200240018547004e005c00c800904ae0592013c0170032008e00480030d0e00142eb86390b5a1b04313401980120064013802301921884ab240238006008c06d4027801200640168555004a009c0148041000a004c001802b005e00e421786492aca0ce4842862b037a0ab49ec84390f5500e607a808102f100be0128019004e00a4020802b000a004c675402b805a00140e9802a805b0024001802d0bce0994ab28338805b00240018bfb0baa0c92015c3eb0012000c17395f500d6018c12790850c3e5592014c00900061a1c00286a322761b642ea814b0c4200a41f581d103a60224488402980061a1c004913b0d461b6430f86210baa004c217800524fa00a408681cf0206553c37684db08021c341d48201066500a60018687001244ec009842f0baa077c0628100804f00640128013000a070c5a282c92786424c0fe81ad0012000c01390852aca17540a580811c8d009e0de8233229e07c406b40198012017c0128009003214d4002801328f606f41198003004e086497a82b10cba195c3318313068e10041af83eb2812077a013c025003200140de8f81004e1bb42a9835f008e0fac08c40278012009400c85351f020014009947b037a169c71d947f0a76558c18080271c22074c2ed9198804f004c001966b023209b404082a5067100960fb80068033002400c802500be06aa012c003210a0c44189800506de553a00cc003210a00142b585cc80270024001808306c6004c0de8aa9210a177429e95648027005c00982f9008e4f24004800306c61a1c00280190c4234d401281570d7e008c31c866308020ea43308a50804b002400980190c42000c1b180c900450066009800900060d8c00c956500470ce41599084803314f40044013802e002400183630d0e004c2ea86a10a7a1b6a00bd4bd0011004e004853d0026001c004800306c6020c00280170082006408681cf03a2477c023816502f23da430f85a30c92559413e864b06710066004800306c6056a00bc00900061a1c00286a302562bbc21b8638802700240018363010600140e18b45059207dc5fd800900060d8c0d6878f0156391a004c0030d0e001400980170dd6472c02b93132786562c8ad86570d4e1a9498a83392cde06f41598229013e175c2f4862b0012163a00bc1d5000a004c16481f700d6071c8a780471fe1004e00981d500b601ac00b8f491a6a059417c82830ce5005e00981d50032005c0018687004636cc23f88ce8047004c0ea8087003301ac6a88164802f004c2ec81d500d6001c00280250466005c376816d06de168c1af8164802f00146db92f50431004e00180050dd6472c0be80170bae1734086806f0026120426584c90012056401e40138006472c00285cd00de00fc00981bd049e176405740138006472c00285cd00de1bac2eb8115021a1a1c31c817d024e0064009812106ee1c5410980bf041601d200cc003002e472c00285cd00de1bac2eb810d0d0e18e40be8127007e02bc14785d925e6569438a8060802f00148e585a70dd6000c34385d7013e173431c810d0d4e005c2ec8013098d005e001868723961bac0d08004802700148e5817d0bb2086401e400988fa1ada003c00707da00240038005116e011403383690025002600280070e8a0024009d187023100261f680078026001c0ea800500e222dc022800900ce456487a807d294e02c410e40098026001c0ea8005116e011404c836904f23e0400b94f52186043c00486bb0261005e13c8005116e15442a98017058218ac1c886c4802f001445b82d72571004e0028383116e004c002838f0706001c03888b7002e0d7410e4017800a0e0c1e480450aae028c049809120c9001e00288b7002e001c00280170706027200bc005116e011443783691b6d0056187808f146a18b2003c05307e1001600b81f7001a1a1c00284610812135c9268128800b00a400a801703ee003413d80270046001c00283eb039a072ca5e8213294604bc1ae958b08e609b404680e0800b00a400a801703ee003413d93c32626009c0038005008e52f410992352b16119423b8f2f048a540c00c4005800e008c24f801703ee0034989802d000a00ac136842b273a10a2016c02909063bca015c015002e07dc006827b000e00141368019005e0884042823312b60af2002c01703ee005400384652946084c92681c9233e001200cc01703ee00349e19313004609b401a843d0d6e) (ReplayFast.packedGroup 4 0xbf40614013800a000c0048011024a0e0c1c4800b0026531c00b82fb05fa006c31180191e02077c176836302a60c9200cc2fb05fa006c001800502de006200dc00904a6048200cc009000615147c040178016000c0028009024a0e0c1878e3f1e0203cc0654013800600140048011024a0e24316801300061bbc3398493003d004e005800900060044092800507121bbc3398003016600240028f491c72331c73a87ab094a21fa008c003001600140b5816f0022005c24580190036008400193b5002500863108003061e0024010853d0a761b4419c8d151e010086002800309161d9408383890d0e002437786db06c60cc47808eff2af2180200dc13b00050066001830f0dde1c7c00580030176005c2458011000a05cc00c86cf0bce17742ea825b2af22fec17280488033002c00b80110c56000c2458005001201e43b28107003214f4368821f00363c0200cc6870a8e1b6a00bc6bb0d721af432a80110006002c00280170712000c377868706ee0b0200bc00301164ed403c935f08123d5c31540118006001418783830652004432a81808023001400180210016074c0e88383001205ac0b781ad0916004c0198b9b0166470c3b683f5042a15540cd8dd71cf23cdc79a843100223cc2009c4d70069002e0048003006e001a004c005168a)) (q (ReplayFast.packedGroup 3 0x5e00880050012000c00580bb03aa026c09281df002e1434703807a802f000c377830f0d0e002c0048011000a02ec0ea809b03be10744528001024a0e240b5816f035a1f7423d80dd043e140c00d400180060014004800b017600440ea81250712026c00b82fd05f6000445282ed009a0db420f8bfa803700240ea801995ca013a000c017000a531c001800b017600440ea8687039e0334000851b0fba425436f4001801236cc0018009024a001429b85330002005200bc0110006002c05d90af0027517c00481d51b6d00460018005001605bc18786870012004409283890706004c2e080c704aa14d403f801d01ba) (q (ReplayFast.packedGroup 2 0x1a400280a100e61cf2000c00900060014005816f017600440ea809b0002004c780807d20ca0052009c00b000602ec0088012802b00246db400180060014004800b017600440ea816f035a000400b81cf002a146c2a68018802b005ca2f80050016000c00480bb002207540b78db3000614dc29985450029) (ReplayFast.packedGroup 1 0x780050012000402e8002800b0024000800d297a001a000c0030002200400186ef001200041da8125061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33477 : (runProg 6 (evenMask 217) (s33477,get4 s33477 0) p33477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h118 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R (R Z7841 u47 47) u64 64) u111 111),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4901 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z6114 u74 74),Z1706,Z1706⟩,⟨(R u117 Z2747 117),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4069 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z5163,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1965 102),Z6362,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2979 121),Z7220,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4451 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,Z6622,Z2198,Z2198⟩,⟨(R Z3205 u118 118),Z7429,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4765 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1475,(R (R Z5641 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R Z2479 u47 47) u64 64),Z6795,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3498,Z7597,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R (R Z4982 u32 32) u96 96),Z895,Z895⟩,⟨Z1802,(R (R Z6168 u64 64) u74 74),Z1802,Z1802⟩,⟨(R u120 Z2903 120),(R Z7072 u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4202 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,(R (R Z5244 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨(R u121 Z3027 121),(R (R Z7275 u47 47) u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z493,Z4534,Z493,Z493⟩,⟨Z1302,(R Z5506 u91 91),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R (R Z6678 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u120 Z3292 120),Z7455,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z667,(R (R Z4802 u78 78) u91 91),Z667,Z667⟩,⟨Z1506,(R Z5817 u112 112),Z1506,Z1506⟩,⟨Z2602,(R Z6847 u64 64),Z2602,Z2602⟩,⟨Z3575,Z7674,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z950,Z5046,Z950,Z950⟩,⟨(R u4 Z1836 4),Z6250,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2927 57),(R Z7118 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z306,(R Z4326 u91 91),Z306,Z306⟩,⟨(R Z1127 u118 118),(R Z5326 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6494,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3087,Z7323,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z555 4),Z4632,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,(R Z5570 u112 112),Z1346,Z1346⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨Z3359,(R Z7488 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z722,(R (R (R Z4829 u32 32) u78 78) u96 96),Z722,Z722⟩,⟨(R (R Z1549 u78 78) u96 96),Z5978,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2665 u119 119),(R (R (R Z6898 u47 47) u74 74) u111 111),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3610,(R (R Z7724 u47 47) u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3931,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z5102 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6310,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2943 121),(R (R (R Z7164 u47 47) u74 74) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4426 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,Z5394,Z1169,Z1169⟩,⟨(R u121 Z2126 121),(R (R Z6557 u47 47) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7392 u47 47) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z603,(R (R (R Z4738 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1435,(R (R Z5622 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2348,Z6757,Z2348,Z2348⟩,⟨Z3420,(R Z7538 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z757 u111 111),(R Z4873 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,Z6038,Z1593,Z1593⟩,⟨(R u120 Z2705 120),(R (R Z6979 u47 47) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3719,(R (R (R Z7767 u47 47) u64 64) u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R (R (R Z7850 u47 47) u64 64) u111 111),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4924 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6130 u74 74),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u117 Z2751 117),(R Z7049 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4102,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R Z5195 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6382,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2999,(R Z7226 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4462 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5461 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),Z6638,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨Z655,(R Z4773 u78 78),Z655,Z655⟩,⟨Z1481,(R (R Z5646 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6808,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R Z7604 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R Z4986 u32 32) u96 96),Z908,Z908⟩,⟨Z1813,Z6182,Z1813,Z1813⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z7078 u74 74),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4226 u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1104,Z5263,Z1104,Z1104⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6446 u64 64),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u121 Z3039 121),(R (R Z7287 u47 47) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨Z1313,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2259,(R (R Z6690 u47 47) u111 111),Z2259,Z2259⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z671,(R (R Z4808 u78 78) u91 91),Z671,Z671⟩,⟨Z1510,(R Z5838 u112 112),Z1510,Z1510⟩,⟨(R Z2611 u118 118),Z6854,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3582,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),Z5056,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z6270,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2931 121),(R Z7128 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z321,(R Z4350 u91 91),Z321,Z321⟩,⟨Z1135,Z5339,Z1135,Z1135⟩,⟨(R u120 (R u102 Z2068 102) 120),(R (R Z6521 u47 47) u111 111),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3091,Z7349,Z3091,Z3091⟩⟩,⟨⟨(R u4 Z563 4),(R Z4666 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R (R Z5599 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2318 u47 47),(R Z6733 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩,⟨⟨Z736,(R (R (R Z4833 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨Z2670,Z6919,Z2670,Z2670⟩,⟨Z3633,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),Z6326,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4435 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1179 u119 119),(R Z5422 u91 91),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u106 Z2173 106),(R Z6568 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7401,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z615,(R Z4745 u78 78),Z615,Z615⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2364,Z6769,Z2364,Z2364⟩,⟨Z3427,Z7576,Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4880 u78 78),Z780,Z780⟩,⟨(R (R Z1600 u91 91) u96 96),Z6058,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2716,(R (R Z6989 u47 47) u111 111),Z2716,Z2716⟩,⟨Z3726,(R (R Z7784 u47 47) u111 111),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z4951,Z859,Z859⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6146 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2762 53),(R Z7058 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4137 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1978,(R Z6398 u64 64),Z1978,Z1978⟩,⟨(R u57 Z3003 57),Z7242,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4466 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5479 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z6650 u64 64),Z2224,Z2224⟩,⟨(R (R Z3235 u47 47) u64 64),Z7442,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z659,(R Z4788 u78 78),Z659,Z659⟩,⟨Z1490,Z5717,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6826 u47 47) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7639,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,Z5006,Z915,Z915⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨(R u57 Z2914 57),(R Z7085 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u102 Z264 102),Z4272,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1110,(R Z5292 u112 112),Z1110,Z1110⟩,⟨(R (R Z2029 u111 111) u119 119),Z6466,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3073 u64 64),Z7297,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z541,Z4602,Z541,Z541⟩,⟨Z1325,(R (R Z5519 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2268 u42 42),(R (R Z6704 u47 47) u111 111),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3337,(R (R Z7471 u47 47) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z707,(R (R (R Z4813 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1520,(R Z5846 u112 112),Z1520,Z1520⟩,⟨Z2635,(R (R Z6878 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3589,(R Z7696 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),Z5082,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R (R Z6284 u47 47) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2935 121),(R (R (R Z7134 u47 47) u74 74) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z329,(R (R Z4372 u32 32) u96 96),Z329,Z329⟩,⟨Z1154,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1154,Z1154⟩,⟨(R u57 Z2100 57),Z6526,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3097,Z7357,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z580 68),Z4682,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R (R Z5603 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2328,(R Z6739 u74 74),Z2328,Z2328⟩,⟨Z3385,(R Z7511 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z743,(R Z4850 u78 78),Z743,Z743⟩,⟨Z1567,Z6010,Z1567,Z1567⟩,⟨(R u120 Z2693 120),Z6940,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3645,Z7750,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4014 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1951 102),(R (R Z6338 u47 47) u111 111),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2953 57),Z7192,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4440 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z5428 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2183 106),(R (R Z6592 u47 47) u111 111),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3158,(R Z7410 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z640,(R Z4752 u78 78),Z640,Z640⟩,⟨Z1447,(R (R Z5631 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6778 u64 64),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3471,Z7580,Z3471,Z3471⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4886 u78 78) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6086,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z7005,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R (R (R Z7795 u47 47) u64 64) u111 111),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R Z4963 u91 91),Z885,Z885⟩,⟨Z1788,(R (R (R Z6158 u47 47) u74 74) u111 111),Z1788,Z1788⟩,⟨(R u53 Z2820 53),(R (R (R Z7065 u47 47) u74 74) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4158,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1087,(R (R Z5239 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1999 u47 47),Z6414,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7256 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z461,Z4522,Z461,Z461⟩,⟨(R Z1282 u91 91),(R (R Z5492 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R (R Z6664 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3259 u119 119),Z7449,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z663,(R Z4796 u78 78),Z663,Z663⟩,⟨Z1498,(R Z5789 u112 112),Z1498,Z1498⟩,⟨Z2581,(R Z6838 u64 64),Z2581,Z2581⟩,⟨Z3563,(R (R Z7657 u47 47) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z5031,Z935,Z935⟩,⟨(R u4 Z1827 4),(R (R Z6224 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2920 57),(R Z7097 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z301,Z4306,Z301,Z301⟩,⟨Z1119,Z5305,Z1119,Z1119⟩,⟨(R (R Z2051 u38 38) u56 56),(R (R Z6484 u47 47) u111 111),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨Z3083,Z7303,Z3083,Z3083⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R Z1338 u74 74),Z5553,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2278,(R Z6713 u74 74),Z2278,Z2278⟩,⟨Z3352,(R (R Z7483 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z4823 u78 78),Z713,Z713⟩,⟨Z1535,(R Z5958 u74 74),Z1535,Z1535⟩,⟨Z2649,(R Z6886 u74 74),Z2649,Z2649⟩,⟨Z3595,(R Z7704 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R Z5094 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6294,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2939 121),(R (R (R Z7142 u47 47) u74 74) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R Z4394 u112 112),Z334,Z334⟩,⟨Z1160,(R (R Z5350 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6542,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3101,Z7366,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z592 68),Z4704,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R (R Z5617 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2344 u111 111),(R (R (R Z6745 u47 47) u74 74) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3413,(R Z7521 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z753 u111 111),(R Z4856 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1571,Z6022,Z1571,Z1571⟩,⟨(R u120 Z2699 120),Z6967,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3686,(R (R Z7763 u47 47) u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4032 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R Z5141 u112 112),Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R Z6348 u64 64),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7199 u47 47) u111 111),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4446 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1212 120),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6602,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z3182 u64 64),(R (R Z7420 u47 47) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4757 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1471,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1471,Z1471⟩,⟨Z2472,Z6788,Z2472,Z2472⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4891 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1689 65),(R Z6098 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R (R Z7024 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R (R Z7827 u47 47) u111 111),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R (R Z7843 u47 47) u111 111),(R u1 Z5 1)⟩,⟨Z833,(R Z4902 u78 78),Z833,Z833⟩,⟨Z1712,(R Z6118 u74 74),Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z7038 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4070 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z5165 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1968 102),Z6366,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7221,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z384,(R (R Z4458 u32 32) u96 96),Z384,Z384⟩,⟨(R Z1229 u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2204,(R Z6626 u64 64),Z2204,Z2204⟩,⟨(R Z3206 u118 118),Z7430,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z651,(R Z4766 u78 78),Z651,Z651⟩,⟨Z1476,(R (R Z5642 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2480 u64 64),Z6796,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,Z7599,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z4983 u32 32) u96 96),Z897,Z897⟩,⟨Z1803,Z6170,Z1803,Z1803⟩,⟨(R u120 Z2904 120),(R Z7073 u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z225,(R (R Z4204 u32 32) u96 96),Z225,Z225⟩,⟨Z1100,(R (R Z5245 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨(R u121 Z3028 121),(R Z7277 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨Z1305,(R (R Z5510 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2241 u111 111),(R (R Z6680 u47 47) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u120 Z3295 120),Z7457,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z668,(R (R Z4804 u78 78) u91 91),Z668,Z668⟩,⟨Z1507,(R Z5821 u112 112),Z1507,Z1507⟩,⟨(R Z2607 u118 118),Z6848,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3577,(R (R Z7675 u47 47) u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z5049,Z956,Z956⟩,⟨(R u4 Z1837 4),Z6254,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2928 57),(R Z7124 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,(R Z4327 u91 91),Z315,Z315⟩,⟨(R Z1128 u118 118),(R (R Z5327 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6498,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3088,Z7334,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z557 4),Z4638,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,(R Z5571 u112 112),Z1347,Z1347⟩,⟨Z2304,Z6727,Z2304,Z2304⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨Z732,(R (R (R Z4830 u32 32) u78 78) u96 96),Z732,Z732⟩,⟨(R (R Z1550 u78 78) u96 96),Z5982,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2666,Z6906,Z2666,Z2666⟩,⟨Z3613,(R (R Z7727 u47 47) u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3971,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z5107,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6314,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2944 121),(R (R (R Z7167 u47 47) u74 74) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4428 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,Z5395,Z1172,Z1172⟩,⟨(R u121 Z2128 121),(R (R Z6558 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7394 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z606,(R Z4742 u78 78),Z606,Z606⟩,⟨Z1436,(R (R Z5623 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2351,(R (R Z6761 u47 47) u111 111),Z2351,Z2351⟩,⟨Z3422,Z7567,Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z4874 u78 78),Z758,Z758⟩,⟨Z1594,Z6042,Z1594,Z1594⟩,⟨Z2706,(R Z6981 u64 64),Z2706,Z2706⟩,⟨Z3721,(R (R Z7773 u47 47) u111 111),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4938,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),(R Z6134 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R Z7050 u47 47) u74 74) u111 111),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨(R u1 Z176 1),Z4114,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z5201 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6386,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3000 57),(R (R Z7235 u47 47) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4463 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5462 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R (R Z6642 u47 47) u111 111),Z2217,Z2217⟩,⟨(R (R Z3232 u47 47) u64 64),Z7435,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z656,(R (R Z4784 u78 78) u91 91),Z656,Z656⟩,⟨Z1484,(R (R Z5650 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z7618,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z911,(R (R Z4988 u32 32) u96 96),Z911,Z911⟩,⟨Z1814,Z6190,Z1814,Z1814⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z251 u38 38),(R (R Z4262 u32 32) u96 96),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R Z2026 u119 119),Z6450,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3050 u91 91),(R (R Z7290 u47 47) u111 111),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z526,Z4590,Z526,Z526⟩,⟨Z1315,(R (R Z5515 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2261,(R (R Z6692 u47 47) u111 111),Z2261,Z2261⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨Z672,(R (R Z4810 u78 78) u91 91),Z672,Z672⟩,⟨Z1517,(R Z5841 u112 112),Z1517,Z1517⟩,⟨Z2613,(R Z6855 u64 64),Z2613,Z2613⟩,⟨Z3583,Z7688,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z5060 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),Z6278,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2932 121),(R Z7131 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z322,(R Z4359 u91 91),Z322,Z322⟩,⟨Z1137,(R (R Z5341 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u120 (R u102 Z2072 102) 120),(R (R Z6522 u47 47) u111 111),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3093,(R (R Z7350 u47 47) u111 111),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z564 4),(R Z4668 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5600 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2319 u47 47),(R Z6734 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3378,Z7502,Z3378,Z3378⟩⟩,⟨⟨Z737,(R (R (R Z4835 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨Z1564,Z5996,Z1564,Z1564⟩,⟨Z2681,Z6923,Z2681,Z2681⟩,⟨Z3637,(R (R Z7738 u47 47) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z6330,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2948 57),(R (R Z7185 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4436 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1180 u119 119),(R Z5423 u91 91),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u106 Z2174 106),Z6578,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7402,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z637,(R Z4746 u78 78),Z637,Z637⟩,⟨(R Z1444 u91 91),(R (R Z5627 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6770,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3428,(R Z7577 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z781 u32 32),(R Z4881 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6062,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z6998 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3727,(R (R Z7788 u47 47) u111 111),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z4953 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨Z1765,(R Z6150 u74 74),Z1765,Z1765⟩,⟨(R u53 Z2817 53),(R Z7059 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4138 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),(R Z5228 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u57 Z3010 57),Z7244,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4467 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5481 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6654,Z2225,Z2225⟩,⟨(R Z3237 u47 47),Z7444,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z660,(R Z4791 u78 78),Z660,Z660⟩,⟨Z1495,Z5723,Z1495,Z1495⟩,⟨Z2560,Z6829,Z2560,Z2560⟩,⟨Z3546,Z7641,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z5007,Z916,Z916⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u57 Z2916 57),(R Z7086 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u102 Z270 102),Z4282,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1113,(R Z5293 u112 112),Z1113,Z1113⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R Z3074 u64 64),Z7298,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4604,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1335 u74 74),(R (R Z5520 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u106 Z2270 106),(R (R (R Z6706 u47 47) u64 64) u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3339,Z7475,Z3339,Z3339⟩⟩,⟨⟨Z708,(R Z4815 u78 78),Z708,Z708⟩,⟨(R Z1521 u32 32),(R Z5851 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2639,Z6879,Z2639,Z2639⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),Z5086,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6286,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2936 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z330,Z4378,Z330,Z330⟩,⟨Z1155,(R (R Z5346 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3098,Z7358,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1397,(R (R Z5605 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2330,(R Z6740 u74 74),Z2330,Z2330⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨Z745,(R Z4851 u78 78),Z745,Z745⟩,⟨Z1568,Z6014,Z1568,Z1568⟩,⟨Z2694,Z6941,Z2694,Z2694⟩,⟨Z3647,(R (R Z7751 u47 47) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4018 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1952 102),(R (R Z6340 u47 47) u111 111),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z2955 57),Z7196,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1205 u56 56),(R Z5429 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6594,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z3179 u64 64),Z7412,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z641,(R (R Z4753 u78 78) u91 91),Z641,Z641⟩,⟨Z1450,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1450,Z1450⟩,⟨Z2465,Z6782,Z2465,Z2465⟩,⟨Z3472,Z7582,Z3472,Z3472⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4887 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1659,(R (R Z6090 u47 47) u111 111),Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R (R Z7006 u47 47) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,Z7797,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z4966 u32 32) u96 96),Z887,Z887⟩,⟨Z1790,(R (R (R Z6160 u47 47) u74 74) u111 111),Z1790,Z1790⟩,⟨(R u53 Z2821 53),(R (R Z7067 u64 64) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4162 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1088,Z1088⟩,⟨(R Z2001 u47 47),Z6418,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3014 57),Z7259,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4526 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,(R (R Z5493 u91 91) u112 112),Z1288,Z1288⟩,⟨(R Z2237 u111 111),Z6666,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z7450 u47 47) u111 111),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z664,(R Z4797 u78 78),Z664,Z664⟩,⟨Z1499,Z5794,Z1499,Z1499⟩,⟨Z2582,Z6839,Z2582,Z2582⟩,⟨Z3564,(R Z7659 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,Z5034,Z938,Z938⟩,⟨(R u4 Z1828 4),Z6234,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2921 57),(R Z7098 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,Z4310,Z302,Z302⟩,⟨(R Z1124 u118 118),(R Z5313 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2052 u38 38),Z6486,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3084,(R (R Z7304 u47 47) u111 111),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z548 4),(R Z4622 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1339 u74 74),(R Z5559 u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2282 106),Z6716,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3353,(R Z7485 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z716,(R Z4824 u78 78),Z716,Z716⟩,⟨Z1544,Z5966,Z1544,Z1544⟩,⟨Z2659,(R Z6888 u74 74),Z2659,Z2659⟩,⟨Z3596,(R Z7711 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R (R Z5095 u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨(R u121 Z2940 121),(R Z7143 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4398,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R (R Z5351 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3102,(R (R Z7367 u47 47) u111 111),Z3102,Z3102⟩⟩,⟨⟨(R Z595 u74 74),Z4708,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1415 u32 32),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u111 111),(R (R Z6747 u64 64) u74 74),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3415,Z7527,Z3415,Z3415⟩⟩,⟨⟨(R Z754 u111 111),(R Z4857 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1572,(R Z6026 u64 64),Z1572,Z1572⟩,⟨Z2701,(R (R Z6968 u47 47) u111 111),Z2701,Z2701⟩,⟨Z3691,Z7764,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4038 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z5157,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1959 102),Z6350,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2976 121),Z7202,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4447 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1215 120),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6606,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z3183,Z7421,Z3183,Z3183⟩⟩,⟨⟨(R Z647 u78 78),(R Z4759 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1472,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1472,Z1472⟩,⟨(R (R Z2475 u47 47) u64 64),Z6789,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3489,Z7588,Z3489,Z3489⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4892 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R Z6102 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R Z7028 u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3739,(R (R (R Z7831 u47 47) u64 64) u111 111),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R (R (R Z7847 u47 47) u64 64) u111 111),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z4903 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6122 u74 74),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2749 117),(R Z7042 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4071 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z5173 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6374,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2981 121),Z7223,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z387,(R (R Z4460 u32 32) u96 96),Z387,Z387⟩,⟨Z1235,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨(R Z2210 u47 47),Z6630,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3207,(R (R Z7431 u47 47) u111 111),Z3207,Z3207⟩⟩,⟨⟨Z653,(R Z4768 u78 78),Z653,Z653⟩,⟨Z1478,(R (R Z5644 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2507,Z6797,Z2507,Z2507⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R (R Z4984 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨Z1805,Z6174,Z1805,Z1805⟩,⟨(R u120 Z2905 120),(R Z7076 u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z228,Z4210,Z228,Z228⟩,⟨Z1101,(R (R Z5246 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2010,(R (R Z6440 u47 47) u111 111),Z2010,Z2010⟩,⟨(R u121 Z3036 121),(R (R Z7280 u47 47) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z514,Z4546,Z514,Z514⟩,⟨Z1310,(R (R Z5512 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨(R u120 Z3301 120),(R (R Z7458 u47 47) u111 111),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z669,(R (R Z4805 u78 78) u91 91),Z669,Z669⟩,⟨Z1508,(R Z5822 u112 112),Z1508,Z1508⟩,⟨(R Z2608 u118 118),Z6852,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3579,Z7678,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R Z964 u91 91),Z5050,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),Z6260,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2929 57),(R (R (R Z7125 u47 47) u74 74) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z316,(R Z4334 u91 91),Z316,Z316⟩,⟨Z1129,Z5332,Z1129,Z1129⟩,⟨(R u102 Z2060 102),Z6506,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3089,(R (R Z7340 u47 47) u111 111),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z560 4),Z4642,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,Z5585,Z1349,Z1349⟩,⟨Z2313,(R (R Z6728 u47 47) u111 111),Z2313,Z2313⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩,⟨⟨Z733,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z733,Z733⟩,⟨(R Z1551 u78 78),Z5986,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2668,Z6911,Z2668,Z2668⟩,⟨Z3620,(R Z7729 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3982 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z5108 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6318,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u121 Z2945 121),(R (R Z7169 u64 64) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4433 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1177 u119 119),Z5417,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u106 Z2163 106),Z6562,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z608,(R Z4743 u78 78),Z608,Z608⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5624 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2352,Z6764,Z2352,Z2352⟩,⟨Z3424,Z7574,Z3424,Z3424⟩⟩,⟨⟨Z762,(R (R Z4876 u78 78) u112 112),Z762,Z762⟩,⟨Z1595,Z6046,Z1595,Z1595⟩,⟨(R u120 Z2709 120),Z6983,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3722,(R (R Z7779 u47 47) u111 111),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4939 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6136 u74 74),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u53 Z2758 53),(R Z7053 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4130 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z6390 u47 47) u111 111),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4464 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5473 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R (R Z6644 u47 47) u111 111),Z2219,Z2219⟩,⟨(R Z3233 u64 64),Z7440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4785 u78 78),Z657,Z657⟩,⟨Z1485,(R (R Z5651 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6814,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,(R (R Z7627 u47 47) u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z913,(R (R Z4989 u32 32) u96 96),Z913,Z913⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),(R (R Z7081 u64 64) u74 74),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩⟩,⟨⟨(R Z253 u38 38),(R (R Z4264 u32 32) u96 96),(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨(R (R Z2027 u111 111) u119 119),Z6454,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3052,(R (R (R Z7291 u47 47) u64 64) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z532,(R Z4596 u112 112),Z532,Z532⟩,⟨Z1316,(R (R Z5516 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2264 u42 42),Z6694,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,Z7464,Z3323,Z3323⟩⟩,⟨⟨Z705,(R (R Z4811 u78 78) u91 91),Z705,Z705⟩,⟨Z1518,(R Z5842 u112 112),Z1518,Z1518⟩,⟨Z2623,Z6865,Z2623,Z2623⟩,⟨Z3585,Z7693,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),(R Z5066 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),Z6280,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2933 121),(R Z7132 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z327,(R Z4362 u91 91),Z327,Z327⟩,⟨Z1146,(R (R Z5343 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2083,(R (R Z6523 u47 47) u111 111),Z2083,Z2083⟩,⟨Z3095,Z7353,Z3095,Z3095⟩⟩,⟨⟨(R u4 Z566 4),(R Z4669 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1367,Z1367⟩,⟨Z2320,(R Z6737 u74 74),Z2320,Z2320⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨Z739,(R (R (R Z4836 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1565,Z6002,Z1565,Z1565⟩,⟨(R Z2689 u56 56),(R (R Z6929 u47 47) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3641,(R Z7740 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4006 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6334,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2950 57),Z7189,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4438 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1181 u119 119),(R (R Z5424 u91 91) u112 112),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u106 Z2176 106),Z6588,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7407,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z638,(R Z4748 u78 78),Z638,Z638⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2380 106),Z6775,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3469,Z7578,Z3469,Z3469⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4883 u78 78) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6074,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z7000 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,(R (R Z7791 u47 47) u111 111),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R Z4957 u91 91),Z873,Z873⟩,⟨Z1782,(R Z6154 u74 74),Z1782,Z1782⟩,⟨(R u53 Z2818 53),(R Z7062 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4139 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1070,(R (R Z5236 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1990,Z6406,Z1990,Z1990⟩,⟨(R u57 Z3011 57),(R (R Z7245 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4468 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5485 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,⟨Z3244,Z7447,Z3244,Z3244⟩⟩,⟨⟨Z661,(R Z4793 u78 78),Z661,Z661⟩,⟨Z1496,Z5729,Z1496,Z1496⟩,⟨Z2574,Z6835,Z2574,Z2574⟩,⟨Z3547,(R (R Z7649 u47 47) u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5029 u112 112),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6218,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2917 57),(R Z7091 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4286 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1114,(R Z5296 u112 112),Z1114,Z1114⟩,⟨Z2035,Z6474,Z2035,Z2035⟩,⟨(R Z3075 u64 64),Z7301,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4612,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1336,Z5534,Z1336,Z1336⟩,⟨(R u106 Z2271 106),(R (R (R Z6708 u47 47) u64 64) u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3341,(R (R Z7476 u47 47) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z710,(R Z4818 u78 78),Z710,Z710⟩,⟨Z1531,(R Z5852 u112 112),Z1531,Z1531⟩,⟨Z2647,(R Z6880 u64 64),Z2647,Z2647⟩,⟨Z3593,Z7701,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R Z5088 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z6290 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2937 121),(R Z7137 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z332,Z4379,Z332,Z332⟩,⟨Z1157,(R (R Z5347 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6534,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3099,(R (R Z7359 u47 47) u111 111),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z589 68),Z4690,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1398,(R (R Z5606 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2339,(R Z6742 u74 74),Z2339,Z2339⟩,⟨Z3390,(R (R Z7519 u47 47) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z748,(R Z4853 u78 78),Z748,Z748⟩,⟨Z1569,(R (R Z6018 u47 47) u111 111),Z1569,Z1569⟩,⟨(R u120 Z2697 120),Z6942,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3651,(R (R Z7756 u47 47) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4023 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1954 102),Z6342,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2973 121),Z7197,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6598 u64 64),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z3180 u64 64),Z7417,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z644,(R Z4754 u78 78),Z644,Z644⟩,⟨Z1469,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨Z2467,Z6783,Z2467,Z2467⟩,⟨Z3475,Z7584,Z3475,Z3475⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4888 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u1 Z1663 1),(R (R Z6092 u47 47) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z7008 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7818,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,(R Z4972 u112 112),Z891,Z891⟩,⟨Z1796,(R Z6162 u74 74),Z1796,Z1796⟩,⟨(R u53 Z2822 53),(R Z7068 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4166,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1090,(R (R Z5241 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2002 u47 47),Z6422,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3015 57),Z7261,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4528 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1299,(R Z5497 u91 91),Z1299,Z1299⟩,⟨(R Z2238 u111 111),(R Z6670 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7452 u64 64),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z665,(R (R Z4799 u78 78) u91 91),Z665,Z665⟩,⟨Z1500,(R Z5800 u112 112),Z1500,Z1500⟩,⟨Z2585,Z6844,Z2585,Z2585⟩,⟨Z3566,Z7663,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z5035,Z940,Z940⟩,⟨(R u4 Z1831 4),Z6238,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2922 57),(R (R (R Z7104 u47 47) u74 74) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,(R (R (R Z4318 u32 32) u91 91) u96 96),Z303,Z303⟩,⟨(R Z1125 u118 118),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6490 u64 64),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3085,(R Z7306 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z551 4),(R Z4624 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1340 u74 74),Z5564,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2284 106),Z6718,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3355,(R (R Z7486 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z717,(R Z4825 u78 78),Z717,Z717⟩,⟨(R (R Z1547 u78 78) u96 96),Z5970,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2660 u119 119),(R Z6892 u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3603,(R (R Z7715 u47 47) u111 111),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z5099 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z6302,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2941 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4402,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,Z5368,Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6550,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3103,(R Z7369 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z599,Z4722,Z599,Z599⟩,⟨(R Z1419 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z6749,Z2346,Z2346⟩,⟨Z3417,(R (R Z7528 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z755 u111 111),(R Z4868 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1573,(R Z6030 u74 74),Z1573,Z1573⟩,⟨(R u120 Z2703 120),(R Z6970 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3696,(R Z7765 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4042 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z5158 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1961 102),Z6354,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2977 121),Z7208,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4449 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2189,(R (R Z6618 u47 47) u111 111),Z2189,Z2189⟩,⟨Z3197,Z7423,Z3197,Z3197⟩⟩,⟨⟨(R Z648 u78 78),(R Z4760 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1473,(R (R Z5638 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6790 u47 47) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3493,Z7593,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4893 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1700 65),(R Z6106 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R (R Z7031 u47 47) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R (R Z7834 u47 47) u111 111),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R (R Z7849 u47 47) u111 111),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R Z4908 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),(R Z6126 u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2750 117),(R Z7048 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4072 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z5176 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6378,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7224 u47 47) u111 111),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4461 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5456 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),Z6634,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3209 u118 118),Z7432,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z654,(R (R (R Z4771 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1479,(R (R Z5645 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R (R Z7602 u47 47) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R Z4985 u32 32) u96 96),Z901,Z901⟩,⟨Z1808,Z6178,Z1808,Z1808⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z7077 u74 74),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩⟩,⟨⟨Z249,Z4222,Z249,Z249⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,⟨(R u121 Z3037 121),(R (R Z7284 u47 47) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z515,Z4551,Z515,Z515⟩,⟨Z1311,(R (R Z5513 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2248,(R Z6686 u64 64),Z2248,Z2248⟩,⟨(R (R Z3313 u96 96) u112 112),Z7459,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z670,(R (R (R Z4806 u78 78) u91 91) u112 112),Z670,Z670⟩,⟨Z1509,Z5836,Z1509,Z1509⟩,⟨Z2610,(R (R Z6853 u47 47) u111 111),Z2610,Z2610⟩,⟨Z3581,(R (R Z7682 u47 47) u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z5055,Z966,Z966⟩,⟨(R u68 Z1848 68),Z6266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2930 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z317,(R Z4346 u91 91),Z317,Z317⟩,⟨Z1134,(R Z5333 u112 112),Z1134,Z1134⟩,⟨(R u120 Z2066 120),Z6510,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3090,Z7343,Z3090,Z3090⟩⟩,⟨⟨(R u4 Z561 4),(R Z4656 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z5586,Z1358,Z1358⟩,⟨(R Z2316 u47 47),(R Z6732 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3375,(R Z7500 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z734,(R (R (R Z4832 u32 32) u78 78) u96 96),Z734,Z734⟩,⟨(R (R Z1552 u78 78) u96 96),Z5990,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2669,(R (R Z6914 u47 47) u111 111),Z2669,Z2669⟩,⟨Z3632,(R (R Z7730 u47 47) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3987 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z6322,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2946,(R (R (R Z7170 u47 47) u74 74) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4434 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1178 u119 119),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 Z2167 106),(R Z6566 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7400,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z609,(R (R Z4744 u78 78) u112 112),Z609,Z609⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2358,Z6768,Z2358,Z2358⟩,⟨Z3425,(R (R Z7575 u47 47) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u32 32),(R Z4878 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1599,Z6050,Z1599,Z1599⟩,⟨(R u120 Z2710 120),Z6988,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3725,Z7783,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4944,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),(R Z6142 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2760 53),(R Z7057 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4134,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R (R Z5215 u91 91) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4465 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5474 u91 91) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6646,Z2223,Z2223⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7441 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z658,(R (R (R Z4786 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1487,(R (R Z5652 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6820,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,(R (R Z4990 u32 32) u96 96),Z914,Z914⟩,⟨Z1816,Z6206,Z1816,Z1816⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z7083 u74 74),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R Z254 u38 38),Z4270,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1108,(R Z5285 u112 112),Z1108,Z1108⟩,⟨(R (R Z2028 u111 111) u119 119),Z6458,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3072,Z7296,Z3072,Z3072⟩⟩,⟨⟨(R Z540 u91 91),Z4600,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1319,(R (R Z5518 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2266 u42 42),(R (R Z6702 u47 47) u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3331,Z7468,Z3331,Z3331⟩⟩,⟨⟨Z706,(R (R Z4812 u78 78) u91 91),Z706,Z706⟩,⟨Z1519,(R Z5845 u112 112),Z1519,Z1519⟩,⟨Z2634,(R (R Z6871 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3586,(R (R Z7694 u47 47) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R (R Z5075 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1857 68),(R (R Z6282 u47 47) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2934 121),(R Z7133 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z328,(R (R Z4370 u32 32) u96 96),Z328,Z328⟩,⟨Z1151,(R (R Z5344 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R (R Z6524 u47 47) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3096,Z7356,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z577 68),(R Z4671 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5602 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2321 u47 47),(R Z6738 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩,⟨⟨Z742,(R (R (R Z4837 u32 32) u78 78) u96 96),Z742,Z742⟩,⟨Z1566,Z6006,Z1566,Z1566⟩,⟨(R Z2691 u56 56),Z6935,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3642,(R (R Z7745 u47 47) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4008 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6336,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4439 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R Z5426 u91 91),Z1182,Z1182⟩,⟨(R u106 Z2179 106),(R (R Z6590 u47 47) u111 111),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7408 u47 47) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z639,(R Z4749 u78 78),Z639,Z639⟩,⟨(R Z1446 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u102 Z2382 102),(R (R Z6776 u47 47) u111 111),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3470,Z7579,Z3470,Z3470⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4884 u78 78) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1603 u96 96),Z6078,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2724 53),Z7003,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,(R Z7793 u64 64),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z4959 u91 91) u112 112),Z882,Z882⟩,⟨Z1787,(R Z6156 u74 74),Z1787,Z1787⟩,⟨(R u53 Z2819 53),(R Z7064 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4146,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1076,(R (R Z5238 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1998 u47 47),Z6410,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3012 57),(R (R Z7254 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4518,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1280 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R (R Z6662 u47 47) u111 111),Z2235,Z2235⟩,⟨(R (R Z3258 u111 111) u119 119),Z7448,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z662,(R Z4794 u78 78),Z662,Z662⟩,⟨Z1497,(R Z5736 u112 112),Z1497,Z1497⟩,⟨Z2576,(R (R Z6836 u47 47) u111 111),Z2576,Z2576⟩,⟨Z3550,Z7656,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z930,Z5030,Z930,Z930⟩,⟨(R u4 Z1825 4),(R (R Z6222 u47 47) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2918 57),(R (R Z7094 u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,Z4296,Z281,Z281⟩,⟨Z1116,(R Z5297 u112 112),Z1116,Z1116⟩,⟨Z2039,(R (R Z6482 u47 47) u111 111),Z2039,Z2039⟩,⟨(R Z3078 u64 64),Z7302,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4614,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1337 u74 74),(R Z5552 u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2272 106),(R Z6710 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3351,(R (R Z7480 u47 47) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z711,(R (R Z4819 u78 78) u112 112),Z711,Z711⟩,⟨Z1533,Z5903,Z1533,Z1533⟩,⟨Z2648,(R (R (R Z6882 u47 47) u64 64) u111 111),Z2648,Z2648⟩,⟨Z3594,(R (R Z7702 u47 47) u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3883,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6292 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2938 121),(R Z7141 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z333,Z4390,Z333,Z333⟩,⟨Z1158,(R (R Z5349 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6536,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3100,(R Z7361 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u68 Z590 68),Z4692,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R (R Z5607 u32 32) u96 96),Z1409,Z1409⟩,⟨(R Z2342 u111 111),(R Z6744 u74 74),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩,⟨⟨Z752,(R Z4854 u78 78),Z752,Z752⟩,⟨Z1570,(R (R Z6020 u47 47) u111 111),Z1570,Z1570⟩,⟨(R u120 Z2698 120),(R (R Z6943 u47 47) u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3684,(R (R Z7760 u47 47) u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4026 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),(R Z6346 u64 64),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2974 121),Z7198,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6600 u64 64),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3181 u64 64),Z7418,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z645,(R (R (R Z4755 u32 32) u78 78) u96 96),Z645,Z645⟩,⟨Z1470,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1470,Z1470⟩,⟨Z2469,Z6784,Z2469,Z2469⟩,⟨Z3486,(R (R Z7585 u47 47) u111 111),Z3486,Z3486⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4889 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u1 Z1674 1),Z6094,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2729 53),Z7022,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R (R Z7824 u47 47) u111 111),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R (R Z4980 u32 32) u96 96),Z892,Z892⟩,⟨Z1799,(R (R Z6166 u64 64) u74 74),Z1799,Z1799⟩,⟨(R u120 Z2902 120),(R Z7071 u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4182,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1093,(R (R Z5242 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2003 u47 47),Z6426,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z3026 121),(R (R Z7262 u47 47) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4530,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1300,(R Z5501 u91 91),Z1300,Z1300⟩,⟨Z2239,Z6674,Z2239,Z2239⟩,⟨Z3291,Z7453,Z3291,Z3291⟩⟩,⟨⟨Z666,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z666,Z666⟩,⟨Z1505,(R Z5801 u112 112),Z1505,Z1505⟩,⟨Z2601,(R (R Z6845 u47 47) u111 111),Z2601,Z2601⟩,⟨Z3568,Z7673,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R Z5041 u112 112),Z944,Z944⟩,⟨(R u4 Z1834 4),Z6242,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2926 57),(R Z7109 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,(R (R (R Z4320 u32 32) u91 91) u96 96),Z304,Z304⟩,⟨(R Z1126 u118 118),(R (R Z5320 u91 91) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6492 u64 64),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3086,Z7310,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z554 4),Z4626,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1344,(R Z5566 u112 112),Z1344,Z1344⟩,⟨(R Z2293 u112 112),Z6720,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3357,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z719,(R (R (R Z4827 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨(R Z1548 u96 96),Z5974,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2661 u119 119),(R Z6897 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3609,(R (R Z7720 u47 47) u111 111),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3915 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z5100 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6306,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2942 121),(R (R (R Z7160 u47 47) u74 74) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4414,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R Z5390 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2125 121),Z6554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3104,(R (R Z7389 u47 47) u111 111),Z3104,Z3104⟩⟩,⟨⟨Z602,(R Z4733 u78 78),Z602,Z602⟩,⟨(R Z1420 u32 32),(R (R Z5620 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2347 u111 111),Z6754,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3418,(R Z7530 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z756 u111 111),(R Z4871 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1579,Z6034,Z1579,Z1579⟩,⟨(R u120 Z2704 120),Z6978,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3716,(R (R Z7766 u47 47) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4047 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),Z5159,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1963 102),Z6358,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7218,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4450 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1221 120),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2193,(R (R Z6620 u47 47) u111 111),Z2193,Z2193⟩,⟨Z3200,Z7428,Z3200,Z3200⟩⟩,⟨⟨(R Z649 u78 78),(R Z4763 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1474,(R (R Z5640 u32 32) u96 96),Z1474,Z1474⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6792 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3495,(R Z7596 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4896 u78 78),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z6110 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),(R (R Z7034 u47 47) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3756,(R (R Z7837 u47 47) u111 111),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33477 ok33477)
