import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s31878 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7674728336952530599984) (lf 286725)) (node (lf 15637749927) (lf 963882476215304220) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 8855473095452583051340) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 828750301762093068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 102258473926661) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 8486340038001930223660) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 1144040757645852772) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 6493992582353198022670) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 102260621656069) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1022425977399590938) (lf 135804116066455) (lf 135804116066455)) (node (lf 16711884985) (lf 6493947550754970746902) (lf 16711884985) (lf 16711884985))) (node (node (lf 1279072873654468628) (lf 139647037456484) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138551150198956) (lf 9298194940028278063156) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 124809335242844) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 828753601639153702) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3424613) (lf 8117540274411494113342) (lf 1597575)) (node (lf 11611234443) (lf 117653784674332) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 1080977167783510094) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 7674638245168773726220) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 139647037456412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 8855401020266358947884) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 1022395190134030348) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 8117423154432903200782) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 1080976069681348684) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405079) (lf 1116988373153382446) (lf 16577405079) (lf 16577405079)) (node (lf 1777879) (lf 138001461280830) (lf 1777879) (lf 1777879)) (node (lf 16980549821) (lf 1044923084547358742) (lf 16980549821) (lf 16980549821))) (node (node (lf 3422855203) (lf 1144052852273938437) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866543) (lf 9150512904345811009594) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805189808295) (lf 5534662810227242549260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162411) (lf 104466222415934) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 138546787418140) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 9372081009808703979598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 8117459182130410602508) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 1116987274514333740) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 9298239971626505338924) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 828750302298963988) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 117654455762949) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 8855274923874838855732) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 1022435873675477028) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072817) (lf 792721505682587674) (lf 2072817) (lf 2072817))) (node (node (lf 99517413499043) (lf 837765192095219740) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 1144016568390025274) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642281) (lf 846758103201513484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326265) (lf 990900780410830918) (lf 3326265) (lf 3326265)))) (node (node (node (lf 335897) (lf 3416479) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 783720899873718316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 9372062999808240975958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 720660612304289806) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473615) (lf 1135002772535476270) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 837765194242801710) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691524) (lf 1022401787874983958) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66528305946681) (lf 846777894947979284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139161) (lf 138547391594586) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 963869282344288308) (lf 105016045559963) (lf 105016045559963)) (node (lf 1040463) (lf 1022425978875985968) (lf 1040463) (lf 1040463)) (node (lf 3195149) (lf 882808891392950298) (lf 3195149) (lf 3195149))) (node (node (lf 15503581351) (lf 1035926877187244060) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 963882476483821644) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7674521151578461880332) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 846773498109362214) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 8560280138883256778800) (lf 155659)) (node (lf 12416589993) (lf 1080976068271767580) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 9298276018015710412876) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 936836692819181580) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 113258757996572) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9371783753541599313964) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1135043453861691492) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 7674593210272011567118) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 102263507681338) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 8855401021365870575662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1022438072027676698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7674539171474529533974) (lf 1040507) (lf 1040507))) (node (node (lf 4228079639) (lf 1117019160351539302) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 9372026952319524274228) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 1044959920871243838) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490077) (lf 855780696961564720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3408231) (lf 8560262135479863541828) (lf 1335443)) (node (lf 12550758563) (lf 1117010363385823260) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1035941170838798414) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 846777894411108364) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 837764092583575557) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 1035922479141044268) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 1130485979237498892) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389599349) (lf 846759203250028564) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 963883578881130574) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454247) (lf 9150620984139798331438) (lf 16577454247) (lf 16577454247)) (node (lf 16711885015) (lf 138002669240400) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 846773497035620374) (lf 2089087) (lf 2089087))) (node (node (lf 12013838499) (lf 783720896249823260) (lf 12013838499) (lf 12013838499)) (node (lf 175926021652528) (lf 963872581550260282) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870067985174806694) (lf 6789041407241773760524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 118759873577048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1135033558256893980) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1117010363385856086) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 5682263785514463297550) (lf 17114718383) (lf 17114718383))) (node (node (lf 5301985295) (lf 837765197128482862) (lf 5301985295) (lf 5301985295)) (node (lf 1080961228892078224) (lf 6862999539014284247086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832787653) (lf 1130507969604599822) (lf 14832787653) (lf 14832787653)) (node (lf 8523800663) (lf 972865490375082004) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1117010364258517078) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 918833286070501428) (lf 16711622837) (lf 16711622837)) (node (lf 2072797) (lf 1022418281623388198) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 882793498230161434) (lf 3195139) (lf 3195139))) (node (node (lf 810740302977712260) (lf 95663551791132) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940561512800755716) (lf 9371981919621785370682) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1117024664621465800) (lf 7969660049559096819724) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473723) (lf 1044949473497514064) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1080990361923141722) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175145169) (lf 7010456380421731205134) (lf 16175145169) (lf 16175145169))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 9150422825756193669166) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269451923604) (lf 138001326981142) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543863466033208) (lf 936852086518841364) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738724379) (lf 139647037456474) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 98962758123572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810641) (lf 1022435874480783408) (lf 1810641) (lf 1810641)) (node (lf 3326221) (lf 8117450182627737239578) (lf 3326221) (lf 3326221))) (node (node (lf 3288670247) (lf 1144013269854748700) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 9150548943038434689100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 720660612170072076) (lf 2056429) (lf 2056429)) (node (lf 3227975) (lf 7231952435987167510576) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 936856487249707076) (lf 548899)) (node (lf 3154485291) (lf 963883575726948380) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 963883576666538062) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 6493992581253686394892) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 6711115781) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 9371864818334892130348) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226540220488) (lf 9372026979807314968678) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056439) (lf 8117360104038119899150) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 95664223240238) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 124805711134758) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 792721505414152214) (lf 2089211) (lf 2089211))) (node (node (lf 516123) (lf 1144040758115811430) (lf 516123) (lf 516123)) (node (lf 8523341871) (lf 7600977394952135344186) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798918) (lf 1022438074980466758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 1044931881311469616) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 126450683035676) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140427) (lf 8855473096552094679118) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927727) (lf 936852085981970444) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 94564711235589) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 1035922479141126188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948497) (lf 1022413881831981068) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 6789095454835348815892) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957909) (lf 1080977169192976462) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270038) (lf 9298239972726016966702) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2040025) (lf 138003474546780) (lf 2040025) (lf 2040025)) (node (lf 17114718399) (lf 891816090379272214) (lf 17114718399) (lf 17114718399))) (node (node (lf 55528357404707) (lf 963864884028997660) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 7674485122781442850828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 972881983854805054) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1144046255204073500) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1144031961552814166) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 846758103335731214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198697611) (lf 963865983540641799) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 810743597149618222) (lf 12550840499) (lf 12550840499)) (node (lf 16443482329) (lf 1130524462279262222) (lf 16443482329) (lf 16443482329)) (node (lf 2040055) (lf 846766899831537684) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 6711623685) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 9298077846437966217268) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523571287) (lf 1022431475763118118) (lf 8523571287) (lf 8523571287)) (node (lf 3383707) (lf 1044923084815794202) (lf 3383707) (lf 3383707))) (node (node (lf 10846892702916925472774) (lf 1116988373152940060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 9372062984415078187066) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 6051207673089068548108) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375425) (lf 6789194542823244169252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187973) (lf 3441023) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 8486313016404165951532) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1117024657037197402) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8892402629997261095088) (lf 792721504877281294) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940559) (lf 1035926877187244037) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 918829987535618094) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401671) (lf 1022435872735952918) (lf 5973401671) (lf 5973401671)) (node (lf 136905775456473) (lf 7969849205141493235732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12483518610) (lf 131950321729636) (lf 12483518610) (lf 12483518610)) (node (lf 9224227823600260169882) (lf 1135006070466101300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564335777) (lf 936849884207251512) (lf 14564335777) (lf 14564335777)) (node (lf 3195157) (lf 8117540254620284813338) (lf 3195157) (lf 3195157))) (node (node (lf 3825541157) (lf 102260621656092) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1117004865827717196) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 7231817308207136849932) (lf 2056431) (lf 2056431)) (node (lf 3375437) (lf 882808892869345328) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 990910677894529112) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1080977167783411740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143177) (lf 9298122896727891165262) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 7674593209172499939340) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476787339) (lf 131950321729564) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9150512896649229615148) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540187664) (lf 9298276037806919712880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056419) (lf 990895281644732430) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 112159112249420) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 1135002771931217966) (lf 12819308695) (lf 12819308695)) (node (lf 1549304248486510616) (lf 138001058627640) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1711436586065756268) (lf 882793497961725974) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 516111) (lf 1135043453861691397) (lf 516111) (lf 516111)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 1022438076188426328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 936849888300892216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 11068532859376786292748) (lf 139646433181724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388872717) (lf 9150666037728258162766) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 7969849200743446724620) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 1035922481221517356) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 1144008871808630828) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107586627) (lf 1044959917515800588) (lf 6107586627) (lf 6107586627)) (node (lf 2072821) (lf 8117261028144852451348) (lf 2072821) (lf 2072821))) (node (node (lf 118207768879251) (lf 1144027563506122759) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 9372080992216517935150) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 1022418281489170468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089209) (lf 8117423158830949711894) (lf 2089209) (lf 2089209))) (node (node (lf 55528894341157) (lf 1116987273641295900) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1116994970223067194) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 720657313635139596) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473717) (lf 972885282389688388) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598021) (lf 3187075) (lf 598021) (lf 598021)) (node (lf 130304812884133) (lf 6641611587432091074604) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 9371981935014948159574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 720658413281001486) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927837190414786694) (lf 95666437914670) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466531) (lf 9371756733043346669614) (lf 1466531) (lf 1466531)) (node (lf 16443449493) (lf 137999447916564) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 131950321729626) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 8855364995867386429492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040475) (lf 1022418282294476848) (lf 1040475) (lf 1040475)) (node (lf 3260681) (lf 7010555466210603302938) (lf 3260681) (lf 3260681))) (node (node (lf 11745435815) (lf 927840484519739420) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 8486430127586663841868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 846759202713157644) (lf 892971) (lf 892971)) (node (lf 3522881) (lf 990895283121127460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253521) (lf 95666437472284) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 7600896322462261133356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1144050653250650202) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 936836692953399310) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 1116991672560844852) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8486430111093989425198) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1022418280818081818) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 8117459186528457113620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 138547391594596) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971885) (lf 1116991671688265780) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 124807724630084) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 828752502127525924) (lf 3326229) (lf 3326229))) (node (node (lf 7046897705) (lf 1116994970222805020) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1080976068271964236) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 8117261023746805940236) (lf 1859755) (lf 1859755)) (node (lf 3178833) (lf 990895283926433840) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 8117450194722365145136) (lf 548869)) (node (lf 11879653541) (lf 112156226453532) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 9371981929517390020684) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 103364831576076) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 102258473926663) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 8855274919476792344620) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656526) (lf 1117024657037197412) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 679987) (lf 846766899428884494) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 102263507599418) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 963865983809404974) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 1022431474957811738) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136904835801273) (lf 6789095455934860443670) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279072873654468620) (lf 1080990361923141637) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1135011022429913260) (lf 9371981916323250487348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 138003474776156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375389) (lf 103365234393126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3457381) (lf 7674737355146901635140) (lf 1204363)) (node (lf 11745452195) (lf 117654455762972) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1117005965339344974) (lf 13893214411) (lf 13893214411)) (node (lf 1135039063399170220) (lf 7969786150348663422988) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1155085) (lf 783720902088310828) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 9298122878036193493036) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 675616916563476492) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 7305793436785970806798) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1117004866700378188) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259559) (lf 1135002771931299886) (lf 12819259559) (lf 12819259559)) (node (lf 14564384969) (lf 124807724400708) (lf 14564384969) (lf 14564384969)) (node (lf 16980484285) (lf 7010501420816051503126) (lf 16980484285) (lf 16980484285))) (node (node (lf 2886000675) (lf 1144052852743716988) (lf 2886000675) (lf 2886000675)) (node (lf 17114325167) (lf 9298086856935755857978) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 5682236762817187397644) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 107764757299268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3539313) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 139646433263644) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 117654455795798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 8117504218126684389388) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 1135001673023848492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855234388183685070992) (lf 9372026947921477763116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 1022408384407977998) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 103364831641620) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 117656670470230) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 9150422829054728552500) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 1130524463755657252) (lf 68725718491165) (lf 68725718491165)) (node (lf 2040049) (lf 828750302701617178) (lf 2040049) (lf 2040049))) (node (node (lf 99517413531813) (lf 918829986595848220) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 8855473085556978401338) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803303) (lf 7010429357724455305228) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 1044943975939375174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3441021) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 8855220876281263800364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177961) (lf 6493947546356924235790) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435957263) (lf 1144009971319816197) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 837765194913890350) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679371776148) (lf 1130488178931875862) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 139646433181701) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9150548929844295155764) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832836817) (lf 936845486160740400) (lf 14832836817) (lf 14832836817)) (node (lf 3244301) (lf 972880883940524058) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 1080962874132037660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 963882477154910284) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 7969669056758351577100) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 990895284463304760) (lf 286731)) (node (lf 15637815465) (lf 1117004865827602460) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 9372062994310682837068) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 972865489838211084) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 6040027141) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 7896125292435443646508) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434573) (lf 1144050653250650212) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 846773496498749454) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1080966174076698682) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 9150548926545760272430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270018969750) (lf 1130524463084568602) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007707) (lf 7969687076654419230742) (lf 1007707) (lf 1007707))) (node (node (lf 221207) (lf 1135033558256893957) (lf 221207) (lf 221207)) (node (lf 516155) (lf 9298276004821570879540) (lf 516155) (lf 516155)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359007) (lf 891809493980594224) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8117540278809540624454) (lf 1597587)) (node (lf 12550758539) (lf 1135024762163740700) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1080977167783592014) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 7010591487311040937996) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 918828890909671468) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 1080958476085837868) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 1022401787203895308) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 7010438369321756573716) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836931263069331460) (lf 963883579015348302) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16577454231) (lf 9298194936729743179822) (lf 16577454231) (lf 16577454231)) (node (lf 14564384921) (lf 124809066578008) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7010591492808599076886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 837764092583575580) (lf 11476983971) (lf 11476983971)) (node (lf 21475344440) (lf 8486466146488078221370) (lf 21475344440) (lf 21475344440)) (node (lf 1908841) (lf 846754804666581004) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 120958896832604) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 1144040757645852700) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1135024762163773526) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 720657313769357326) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 918829990421299246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 7600869301964008489006) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 936826794463068174) (lf 14832787605) (lf 14832787605)) (node (lf 7986798679) (lf 990879888884596756) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1135024762768031830) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 918833286741590068) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 1022424878693253158) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 936836693758705690) (lf 3416479) (lf 3416479))) (node (node (lf 810742502000967812) (lf 95664222879772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758931139) (lf 9150666026733141884986) (lf 13758931139) (lf 13758931139)) (node (lf 1117024664621465768) (lf 8117234002149041668108) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506491) (lf 990910676015480920) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3359103) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 6862999537914772619308) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465167) (lf 1117019159478976602) (lf 5436465167) (lf 5436465167)) (node (lf 16175145137) (lf 7674539167076483022862) (lf 16175145137) (lf 16175145137))) (node (node (lf 9731956877) (lf 963869285229969460) (lf 9731956877) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 9297996778346138517550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098999269854576788) (lf 1130507970141470742) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13872496542763149099064) (lf 972880883537870868) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6107127819) (lf 126450683117573) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 1035926877187555380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832771233) (lf 1044959919931719728) (lf 14832771233) (lf 14832771233)) (node (lf 3162383) (lf 8560172040397571784730) (lf 3162383) (lf 3162383))) (node (node (lf 3825541159) (lf 918836583665713180) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 6493947545257412608012) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 7674674293757002055728) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 972885284268736580) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 113255738097692) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 8486466157483194499150) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 846766899294666764) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 8926298140) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 7896134299634698403884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 9298276032309361573990) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 8560081961807954444302) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1144016568860000314) (lf 10403111059) (lf 10403111059)) (node (lf 12819308723) (lf 1035923578652672046) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882073) (lf 137999850668070) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056379) (lf 828750302433181718) (lf 2056379) (lf 2056379))) (node (node (lf 4228046863) (lf 1135039056419192944) (lf 4228046863) (lf 4228046863)) (node (lf 1040447) (lf 7896125300132025040954) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 103366442352696) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3441003) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 131948912263196) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 9150621001731984375886) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 972880883000999948) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136196747268) (lf 94566926286892) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524526761) (lf 1080958476085919788) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855378520966094717072) (lf 1022418279878557708) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852564533) (lf 846761402273316884) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 1117005966212005966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 9372026949020989390894) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777817) (lf 127558583844968) (lf 1777817) (lf 1777817)) (node (lf 1148555360443678910) (lf 972880883672088598) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528894275619) (lf 94564040146972) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 8117206980551277395980) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 990896382364319806) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 130304812916909) (lf 1135043453861691420) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 8855473100950141190230) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 7010429358823966933006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 95663551791109) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 8486313017503677579310) (lf 12148170915) (lf 12148170915)) (node (lf 14832836757) (lf 1044959917650018318) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 8117306064141126238228) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 8926298202) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 745559) (lf 1022435873809694758) (lf 745559) (lf 745559)) (node (lf 3178761) (lf 8117306067439661121562) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1135002771930857500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 7896134317226884448332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621220008) (lf 6124994649384040972300) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3408193) (lf 846773497975144484) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253509) (lf 3473791) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 9150395803058917769260) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 1135039055815114842) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 828750301896310798) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 9371864819434403758126) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401623) (lf 1022438071759241238) (lf 5973401623) (lf 5973401623)) (node (lf 136905775456441) (lf 8117423157731438084116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12483518602) (lf 136347495727109) (lf 12483518602) (lf 12483518602)) (node (lf 103916399665325) (lf 1144013269855060020) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777825) (lf 1022431476971077688) (lf 1777825) (lf 1777825)) (node (lf 3227925) (lf 8560262112390119358490) (lf 3227925) (lf 3227925))) (node (node (lf 7046766629) (lf 102261292744732) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1135019264605634636) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7305604284502109274124) (lf 1958091) (lf 1958091)) (node (lf 3457357) (lf 891816092124102704) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1044956072446328924) (lf 1597573)) (node (lf 11745468587) (lf 1117005965339246620) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9371909873022863589454) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 6789194529629104635916) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624270987) (lf 136347495137285) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9371873825534146887724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 9372063014101892137072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056403) (lf 7231979438893234110478) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 112159112331340) (lf 14161240211) (lf 14161240211)) (node (lf 16577454265) (lf 1144009971320176686) (lf 16577454265) (lf 16577454265)) (node (lf 12691900403601495359512) (lf 15235252384) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756252) (lf 936836693490270230) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1288063580033433614) (lf 1135043454465704056) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8523341871) (lf 927843783860142138) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288199) (lf 1044959922616074328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227943) (lf 972878685319921720) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 126450683117596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59929625501773) (lf 9298239990318203011150) (lf 59929625501773) (lf 59929625501773)) (node (lf 17114734831) (lf 8117423153333391573004) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 1080958477495304236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8855473077860397006892) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761491) (lf 1130488178395004942) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 8559982885914686996500) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 1144027564110495822) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 7600896326860307644468) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 124807187562532) (lf 1810525) (lf 1810525)) (node (lf 2089201) (lf 8117459187627968741398) (lf 2089201) (lf 2089201))) (node (node (lf 88253503491431971867082756) (lf 1135001672419213340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1135009369000984634) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 6051198665889813790732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178809) (lf 990899680899203140) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 6862972516317008347180) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 9298239994716249522262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 846759202847375374) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927837190347636870) (lf 1035923580733145134) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466515) (lf 7527109347266800336942) (lf 1466515) (lf 1466515)) (node (lf 16443482309) (lf 124807187431444) (lf 16443482309) (lf 16443482309)) (node (lf 2023655) (lf 7969786154746709934100) (lf 2023655) (lf 2023655))) (node (node (lf 14563877013) (lf 136347495645189) (lf 14563877013) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 9150512901047276126260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523538511) (lf 124807187660848) (lf 8523538511) (lf 8523538511)) (node (lf 3293449) (lf 8117360110635189665818) (lf 3293449) (lf 3293449))) (node (node (lf 15503532199) (lf 963869282075574300) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848774) (lf 9150512914241415659596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 7010438364923710062604) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 95666571690012) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 7896044227642150830124) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 1144052852273938522) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 972865489972428814) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 8855364992568851546158) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 124807187480602) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 8117504222524730900500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 139646433263621) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916332548268) (lf 1144013269855141940) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 124807858847814) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 103365100175396) (lf 3162391) (lf 3162391))) (node (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1117004865827799116) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 8559982881516640485388) (lf 2056395) (lf 2056395)) (node (lf 3211601) (lf 1044938479454978096) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 8117504237917893689392) (lf 90119)) (node (lf 12416524453) (lf 112156897542172) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 9298239989218691383372) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 855771899526365196) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 113254932381701) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 9150422824656682041388) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416623758) (lf 1135039055815114852) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395718072385586) (lf 7674584203072756809742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422724115) (lf 102260621656071) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 963865984480493614) (lf 134702322458773) (lf 134702322458773)) (node (lf 972895731106496662) (lf 1130517866014703642) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9187586568371679461560) (lf 846761402407534614) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164980977407000588) (lf 1080990363332509798) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551150149804) (lf 9150666023434607001652) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280644) (lf 127558584074344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391773) (lf 828759099197292592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539301) (lf 7969930296323065118788) (lf 1335435)) (node (lf 12550791339) (lf 1035945568885194780) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1135020364117262414) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 8117360102938608271372) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143932939) (lf 810742494416699397) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703087) (lf 9371909854331165917228) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1022399588180606988) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056518695862450) (lf 7674728318260832927758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 1135019265209892940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259543) (lf 1144009971320258606) (lf 12819259543) (lf 12819259543)) (node (lf 16711885015) (lf 124807858618438) (lf 16711885015) (lf 16711885015)) (node (lf 16980353213) (lf 7674584207470803320854) (lf 16980353213) (lf 16980353213))) (node (node (lf 3422871587) (lf 1144052852273938439) (lf 3422871587) (lf 3422871587)) (node (lf 139650796044462) (lf 9371873833230728282170) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 720654015100207116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391789) (lf 108864268927046) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1080990361923141660) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1035945568885227606) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8560226075896518934540) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1144008872278605868) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 9372062976718496792620) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564352197) (lf 1022418280012775438) (lf 14564352197) (lf 14564352197)) (node (lf 8121147479) (lf 855771900063236116) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 1035945568885194757) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 9371783757939645825076) (lf 12416622761) (lf 12416622761)) (node (lf 1567303803656044572) (lf 1044959919126413348) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 139654890193136) (lf 103364831690778) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 6641602578041397330052) (lf 927837185984806940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 9150620990736868098106) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803273) (lf 7231790286609372577804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391803) (lf 972891879459455056) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3473789) (lf 598057) (lf 598057)) (node (lf 8707709974640019669132) (lf 9150368781461153497132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 131948912345178) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 6789095451536813932558) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 64324987297813) (lf 8486340039101441851438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691476) (lf 124805308399638) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13872496543863466164312) (lf 7674674278363839266836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959660571) (lf 139646903238746) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 9298122882434240004148) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810649) (lf 1022431476434206768) (lf 1810649) (lf 1810649)) (node (lf 3260685) (lf 990895282450038810) (lf 3260685) (lf 3260685))) (node (node (lf 1384489) (lf 1116991671687872540) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 8486466156383682871372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125)) (node (lf 3162439) (lf 8560118003799113007142) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 8117423177522647384120) (lf 548875)) (node (lf 15637881001) (lf 1135019264605519900) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 9372081008709192351820) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 990879888347725836) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 8926216220) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9150503889449974857772) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 1144052852273938532) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 7010555459613533536270) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1116994970222804997) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 9298122879135705120814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1044959918455324698) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 8117261029244364079126) (lf 1007675) (lf 1007675))) (node (node (lf 4228079631) (lf 1135033558861054054) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 9372062981116543303732) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1022431477910601798) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 936845490254381104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3457383) (lf 8560262142076933308496) (lf 1597603)) (node (lf 6862972516324592599178) (lf 1144031961552699420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1117005965339426894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 7674674273965792755724) (lf 8523735143) (lf 8523735143))) (node (node (lf 80999653353768227677749252) (lf 963864887183458348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 1116987273641672748) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 124805308317708) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131061) (lf 8117243013746342936596) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876947) (lf 113258623877198) (lf 10268876947) (lf 10268876947)) (node (lf 855785096216887446) (lf 9371981913024715604014) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136903762043081) (lf 138003206111320) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783983) (lf 8117396137233185439766) (lf 17114783983) (lf 17114783983))) (node (node (lf 8338730055520019054755) (lf 918828887084204060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 21475344432) (lf 8855401027962940342330) (lf 21475344432) (lf 21475344432)) (node (lf 62129454243941) (lf 7010402336126691033100) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 127555966599272) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1117024657037197340) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1144031961552732246) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 6493920524759159963662) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 927837189676056622) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959857203) (lf 7896017207143898185774) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 1022431474152505358) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 1044923084413141012) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 1144031962022789206) (lf 5973155865) (lf 5973155865)) (node (lf 16711622809) (lf 8486421107193269551156) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1022425978204897318) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 972865490777735194) (lf 3514795) (lf 3514795))) (node (node (lf 810742502202318980) (lf 1035923578652311580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13758963909) (lf 9372026955618059157562) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110232232) (lf 5682272791614206427148) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522875) (lf 1044956070567280732) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1384583) (lf 1384583)) (node (lf 34637904994347) (lf 810742496966901804) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302214727) (lf 1135033558256894042) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 8117261024846317568014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715087) (lf 98964972716084) (lf 10805715087) (lf 10805715087)) (node (lf 11363716797751741415444) (lf 9371783754641110941742) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1761367) (lf 1022425977131155478) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 990895282047385620) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 126452897726564) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 1080962874132348980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810593) (lf 124807187726392) (lf 1810593) (lf 1810593)) (node (lf 3211535) (lf 8117459189826991996954) (lf 3211535) (lf 3211535))) (node (node (lf 7046766631) (lf 927843783054671900) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 9371909871923351961676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 6789095450437302304780) (lf 1941675) (lf 1941675)) (node (lf 3293511) (lf 8560118009296671146032) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 972886383780364358) (lf 1138821)) (node (lf 3959808043) (lf 113256409186332) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 8855401038958056620110) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 7674584201973245181964) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 126450682527749) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 927836087278747692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 9372063008604333998182) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 846777894545326094) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 927853682350473292) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 1080959575597465646) (lf 12416606359) (lf 12416606359)) (node (lf 1549304248486510664) (lf 124806382223408) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 103364831658006) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 1144046255673950320) (lf 188431) (lf 188431)) (node (lf 4228341807) (lf 918836584605384762) (lf 4228341807) (lf 4228341807)) (node (lf 108202919607636519910162470) (lf 1022435876628267088) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3309861) (lf 855785095008075832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 11068262641749675245580) (lf 136347495645212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 9298194954321929224270) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 990895281510514700) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136398098436) (lf 94564711235591) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849709) (lf 1116987273641754668) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 124807187365900) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7674539170375017906196) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1135020364721520718) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 9298276001523035996206) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241869899) (lf 1022408385884373028) (lf 6241869899) (lf 6241869899)) (node (lf 17114833145) (lf 7674701301061115166742) (lf 17114833145) (lf 17114833145))) (node (node (lf 55528357437477) (lf 1035922479140667420) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 1035930175722438714) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 5534689831825006821388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 1044939577892864062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598023) (lf 3473785) (lf 598023) (lf 598023)) (node (lf 130304007577741) (lf 1144050653250650140) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9150621006130030886998) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 8117234003248553295886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927820697673220230) (lf 95666437832750) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 9150395804158429397038) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 1022401787740766228) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 6494001592850987663380) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 126450683035653) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 927840485325258804) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523571279) (lf 1130524463889874982) (lf 8523571279) (lf 8523571279)) (node (lf 3211529) (lf 8560027925209495666714) (lf 3211529) (lf 3211529))) (node (node (lf 10847144904496058220550) (lf 1144009971319816220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 927853679464792140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 6493929530858903093260) (lf 909421) (lf 909421)) (node (lf 3440961) (lf 7010555471708161441828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384581) (lf 3539327) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 9297969755648862617644) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1144046255204073562) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 103364831592462) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 1080962875541815348) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 7896134300734210031662) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 124805308432410) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114409) (lf 7674728321559367811092) (lf 16712114409) (lf 16712114409))) (node (node (lf 102264984453258) (lf 136348368306276) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021045) (lf 1035926877187637300) (lf 139100906021045) (lf 139100906021045)) (node (lf 1712289) (lf 1022435875017654328) (lf 1712289) (lf 1712289)) (node (lf 3277077) (lf 8560280126788628873242) (lf 3277077) (lf 3277077))) (node (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1144026463994593356) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 7674539165976971395084) (lf 1958059) (lf 1958059)) (node (lf 3539277) (lf 936852088397889584) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 7674737351848366751806) (lf 1138823)) (node (lf 11611234467) (lf 1135020364117164060) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 113256409284686) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 846773496364531724) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 138547391594524) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 963864884297777196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 2056371) (lf 7305766415188206534670) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1035940071326973957) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 1035923578652753966) (lf 12416508055) (lf 12416508055)) (node (lf 12691900403601495359512) (lf 16845865120) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065690716) (lf 972865490509299734) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10805772432) (lf 1144050653250650117) (lf 10805772432) (lf 10805772432)) (node (lf 12819325103) (lf 8486430117691059191866) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 1044959922884509788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 990893083829436472) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786243596) (lf 131948912345116) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132727140365) (lf 9298276019115222040654) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 8117450174931155845132) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 1080958476085460999) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 124805308334094) (lf 1728707) (lf 1728707)) (node (lf 2007221) (lf 747685509006147604) (lf 2007221) (lf 2007221))) (node (node (lf 14429642899) (lf 117656670388310) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 837768492777685044) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605901) (lf 936838889090973732) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980582641) (lf 8117540252421261557782) (lf 16980582641) (lf 16980582641))) (node (node (lf 88255274414891845003001860) (lf 1144008871808172060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1144016568389943354) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 6493920523659648335884) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 1044942876427747396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 7895990184446622285868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 9372026971011221946454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194345) (lf 7010438366023221690382) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 7600896323561772761134) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 936830092997951508) (lf 14832672917) (lf 14832672917)) (node (lf 2023639) (lf 8117360107336654782484) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 136348368306266) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 9298086853637220974644) (lf 105016045559987) (lf 105016045559987)) (node (lf 712783) (lf 138001327194160) (lf 712783) (lf 712783)) (node (lf 3326217) (lf 8560081968405024210970) (lf 3326217) (lf 3326217))) (node (node (lf 11745419427) (lf 98962086723612) (lf 11745419427) (lf 11745419427)) (node (lf 118211393167559) (lf 9298086866831360507980) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 7231799293808627335180) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 7674737337554715590692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 98964972404764) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 837764094731173932) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 1117019159478976612) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974931) (lf 990879888481943566) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 9150512897748741242926) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 138001327013914) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016089) (lf 8117540251321749930004) (lf 16712016089) (lf 16712016089))) (node (node (lf 51129237069837) (lf 139646903238756) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 8855473082258443518004) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 124808529936464) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1044925284241702948) (lf 3211543) (lf 3211543))) (node (node (lf 11879653543) (lf 1144016568389681180) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1135019264605716556) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 747685508469276684) (lf 2056363) (lf 2056363)) (node (lf 3244369) (lf 8117423173124600873008) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548871) (lf 3227993) (lf 8560226095687728234544) (lf 548871)) (node (lf 15637749925) (lf 1035940071326973980) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 9372026965513663807564) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 882793497290637324) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 113258623778844) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 9297996777246626889772) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 1144046255204073572) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 846767998940528654) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 102261292744709) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 8486466139891008454702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068054) (lf 1022435873004388378) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 7010456384819777716246) (lf 1024123) (lf 1024123))) (node (node (lf 1812127759) (lf 1117019159478976517) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 936853182742134846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473693) (lf 103365905481776) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3359079) (lf 8560226106682844512324) (lf 1597579)) (node (lf 11745452171) (lf 1080981565829988380) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1144027563506221134) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 8560081960708442816524) (lf 8523751535) (lf 8523751535))) (node (node (lf 24740957921293) (lf 810742494416699399) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 94564711612460) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 675616918174089228) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 720658413683654676) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 1144026464464650316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819161239) (lf 8855473078959908634670) (lf 12819161239) (lf 12819161239)) (node (lf 14564384921) (lf 124808529707088) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 7305658333195195957270) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 1144052852877934716) (lf 11208532131) (lf 11208532131)) (node (lf 4228325425) (lf 963872580879171642) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 6493893502061884063756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440941) (lf 114361827065936) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1117019159478976540) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1080981565830021206) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 8117540246923703418892) (lf 17114718415) (lf 17114718415))) (node (node (lf 5301739535) (lf 810743599364210734) (lf 5301739535) (lf 5301739535)) (node (lf 1080961229026295952) (lf 9372080991117006307372) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564352149) (lf 124807187382286) (lf 14564352149) (lf 14564352149)) (node (lf 8523800679) (lf 936836693356052500) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1080981567239487574) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 7896125296833490157620) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 1022413883576811558) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 855771900465889306) (lf 3162371) (lf 3162371))) (node (node (lf 774711505958748292) (lf 963865983540641820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11953940559313576148996) (lf 9298194943326812946490) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803241) (lf 7674512144379207122956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 990906277968969808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 139646433263706) (lf 5436465223) (lf 5436465223)) (node (lf 16175177905) (lf 846761401870663694) (lf 16175177905) (lf 16175177905))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 8855274920576303972398) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1098997070428668052) (lf 124807187447830) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466164280) (lf 8117396136133673811988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 139646433181703) (lf 6107144219) (lf 6107144219)) (node (lf 105015911276699) (lf 9371909858729212428340) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832836769) (lf 936845487771353136) (lf 14832836769) (lf 14832836769)) (node (lf 3293453) (lf 8117423161029972967450) (lf 3293453) (lf 3293453))) (node (node (lf 2751782949) (lf 1135006070465789980) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 8855401037858544992332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 8559964867118130970636) (lf 1941731) (lf 1941731)) (node (lf 3211591) (lf 846777896827027504) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 7674728341350577111096) (lf 286739)) (node (lf 1400875) (lf 1144026463994478620) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 963883575995449422) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 1044923083876270092) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 6040027143) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9298077842039919706156) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 9298240003512342544486) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 7674638246268285353998) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1116994971095728186) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 9371909855430677545006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 124805576917028) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 747685509140365334) (lf 2072827) (lf 2072827))) (node (node (lf 221199) (lf 1144040757645852677) (lf 221199) (lf 221199)) (node (lf 516143) (lf 9372080995515052818484) (lf 516143) (lf 516143)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 990888685782925360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 6711623708) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1144027563506303054) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 8117396131735627300876) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 94566926204972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 1144008871808548908) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 137999447851020) (lf 16174948553) (lf 16174948553)) (node (lf 8389566565) (lf 720660612706942996) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147925139) (lf 113258623959118) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287270054) (lf 9150666020136072118318) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777865) (lf 124809335013468) (lf 1777865) (lf 1777865)) (node (lf 17114783935) (lf 882808891124514838) (lf 17114783935) (lf 17114783935))) (node (node (lf 1351717) (lf 927836086473162780) (lf 1351717) (lf 1351717)) (node (lf 21475295280) (lf 9150548933142830039098) (lf 21475295280) (lf 21475295280)) (node (lf 66527500755045) (lf 7305550241306580729868) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 936853186835775550) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1135039055815114780) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 1035945568885309526) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 6789068429939049660430) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113811198713999) (lf 963865986695086126) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482931) (lf 810743596478529582) (lf 1482931) (lf 1482931)) (node (lf 14832836805) (lf 1022435872199081998) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 6493992585651732906004) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 1144031962157006934) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280873) (lf 8855355988668131672116) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107619407) (lf 936839988602601510) (lf 6107619407) (lf 6107619407)) (node (lf 3547567) (lf 990879889287249946) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080959575597105180) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 9298276008120105762874) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129196200) (lf 720658413146783756) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3408255) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 810742497637990444) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302181903) (lf 1144040757645852762) (lf 5302181903) (lf 5302181903)) (node (lf 16174948529) (lf 8559982882616152113166) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456911) (lf 98964972798004) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 7896125293534955274286) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 1022431474689376278) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130745) (lf 7674701299961603538964) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403070090) (lf 131948912345093) (lf 10403070090) (lf 10403070090)) (node (lf 9224218816401005428890) (lf 1116991671688183860) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777873) (lf 1022424879901212728) (lf 1777873) (lf 1777873)) (node (lf 3178773) (lf 8117504225823265783834) (lf 3178773) (lf 3178773))) (node (node (lf 3288670245) (lf 963872580610506780) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1080976068271882316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 846761401736445964) (lf 1958115) (lf 1958115)) (node (lf 3342663) (lf 855787295105073200) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 990906279848018000) (lf 1204357)) (node (lf 3959775267) (lf 1035941170838618140) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 9150548944137946316878) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 6494001588452941152268) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 131948911755269) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 927836087949836332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540220432) (lf 9372081023002843512934) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023603) (lf 8117396132835138928654) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 963882479369502796) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 1116988373153300526) (lf 12819308711) (lf 12819308711)) (node (lf 1549287205854838808) (lf 124806919094328) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347548) (lf 855771900197453846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 516119) (lf 1144046255808168048) (lf 516119) (lf 516119)) (node (lf 69823216705583) (lf 9371864826031473524794) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214755541699262988326) (lf 1044959922079203408) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326245) (lf 882806692772347960) (lf 3326245) (lf 3326245)))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 11068532859376786292772) (lf 138546787336220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140421) (lf 9371981930616901648462) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 7674701295563557027852) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 1035922479140667397) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 1135001672419672108) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 1022431474018287628) (lf 6107619411) (lf 6107619411)) (node (lf 16712114357) (lf 7969687075554907602964) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 1144027563976278094) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989973884518550) (lf 9372062977818008420398) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6241869851) (lf 1022413883442593828) (lf 6241869851) (lf 6241869851)) (node (lf 2089213) (lf 7969849206241004863510) (lf 2089213) (lf 2089213))) (node (node (lf 55528894308389) (lf 1080958476085461020) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1080966172667232314) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 5682263784414951669772) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 936856485370658884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335877) (lf 3539321) (lf 335877) (lf 335877)) (node (lf 103915460010125) (lf 1144052852273938460) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 9298194958719975735382) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 5682272792713718054926) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 95663551791111) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1532083) (lf 9297969756748374245422) (lf 1532083) (lf 1532083)) (node (lf 14564237461) (lf 124805308383252) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 846773496901402644) (lf 2089207) (lf 2089207))) (node (node (lf 10805780629) (lf 126452763508826) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 8486430114392524308532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 745551) (lf 1044959919260631078) (lf 745551) (lf 745551)) (node (lf 3227913) (lf 846773497304055834) (lf 3227913) (lf 3227913))) (node (node (lf 10847144907794660253702) (lf 837768490630152220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217785703672605851654) (lf 927853680135880780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 6789077436038792790028) (lf 893003) (lf 893003)) (node (lf 3473729) (lf 7674638258362913259556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646725) (lf 139646903238663) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 9371756731943835041836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 1135043453861691482) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 855771899660582926) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 1116991671687872517) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 927837186790375470) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839052823) (lf 137999447965722) (lf 5839052823) (lf 5839052823)) (node (lf 16712114361) (lf 8117450179329202356244) (lf 16712114361) (lf 16712114361))) (node (node (lf 102264984453258) (lf 136347495727111) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 1080962874132430900) (lf 139100906021037) (lf 139100906021037)) (node (lf 120960776274080) (lf 1044959920468590648) (lf 120960776274080) (lf 120960776274080)) (node (lf 3293461) (lf 792723705108496420) (lf 3293461) (lf 3293461))) (node (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1035940071327170636) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 7969687071156861091852) (lf 1859787) (lf 1859787)) (node (lf 3457359) (lf 972880885416919088) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 8117504245614475083838) (lf 1204359)) (node (lf 12550774955) (lf 1144027563506122780) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1035941170838716494) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 7231916387398939181068) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 139646903238684) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 963864884968865836) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 9372081032898448162936) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7674701296663068655630) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1035940073407561804) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 1080959575597547566) (lf 16577405095) (lf 16577405095)) (node (lf 1549304248486395928) (lf 124807321747518) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14020088513050675347548) (lf 990879889018814486) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 1144050653720461432) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 5460875833932270125068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 1044936279357980728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 136347495727132) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 9372062995410194464846) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 7674737324360576057356) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 1116987273641295877) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 9371981911925203976236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728659) (lf 137999447867406) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 792721505279934484) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 117656804606038) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639529) (lf 8486340042399976734772) (lf 8120639529) (lf 8120639529)) (node (lf 51133398229021) (lf 1022431475628900388) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072825) (lf 747685509408800794) (lf 2072825) (lf 2072825))) (node (node (lf 88255274414894044227608580) (lf 810743593928343580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1116994970223149114) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 6789068428839538032652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 936857584882286662) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 783720899202629676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9298276023513268551766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 8117243010447808053262) (lf 16175194321) (lf 16175194321))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 7896044228741662457902) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 1044959918052671508) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 8560081965106489327636) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 138546787336197) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 9371873829932193398836) (lf 105016045559979) (lf 105016045559979)) (node (lf 1040471) (lf 855780692867924016) (lf 1040471) (lf 1040471)) (node (lf 3178765) (lf 8117396139432208695322) (lf 3178765) (lf 3178765))) (node (node (lf 15503515811) (lf 98962757812252) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 9371873843126332932172) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 7305586270103599759372) (lf 811051) (lf 811051)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 98965106622492) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 837764095402262572) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 1135033558256894052) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974899) (lf 1044923084010487822) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 918836587491065914) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9298086850338686091310) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1130507970409906202) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712016057) (lf 720660612841160726) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237020685) (lf 139646433263623) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198964) (lf 9150620987438333214772) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 124809066807384) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 792724804620124198) (lf 3277079) (lf 3277079))) (node (node (lf 12416524455) (lf 927853678659469340) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1144026463994675276) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 792721504743063564) (lf 1663147) (lf 1663147)) (node (lf 3260753) (lf 8560145030894435418160) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p31878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2c04251839c0a3b140bf8fb29ed339846d281791c953bde00e801f02dd38f677b8f6902f238f23e6c7cd0fb6460a8d1c21523330e5c8cc51a18a761f0a8ccc63510d71c1c43547c3807a01048cc47518ea21f0a8cfc6af0c1a1c663838718a31f15f48c7519d843e09828cdc7b90f5321043d451998a62138a8cbc03b008212ac231519599ae32b48c9c17919e94646357860d21b541467a08ebf02f237fa81ec63d094a121279fd03d07551c6e383871a9d7b08548284dfd9e7e37f40bc8ebca31f170c3668f96a31b090430050ab839e0a7c13b486b8e3242ac43547f790821fda8c5c391071a23228c4c39321b5461e70181791e894616434874f0751436e38390db0e3145f60dc917ca30721d486c518185ce208e41188410f7145fe1c0830ea2fb1acc2bc860f054208442c382371042214c3d3517b91f645d635b9174a2cb0a848b251798e1a08541aa82790f621f228bbc37f04c945d601e803f059e45d23d6c86d0f5945d61a4830ca2e706e469d517183ce355a8a6d14d00cd45be13e828506e145b6033914d016945ae31f8225073a0a728b4c07100ea0afa7cbc6390b493de601f80411ef23e7c2c18f96a2cf419c3e85165842209da8b1c2d7065d45862928502a2bf2104411515d8a62139a8adc7110e260a141d2515980860e6c06551578c5a16423abc84b0eae019a899c4992266019a89dc067227606ea8aac3110665454e357860d0af20c340d785870e324546410885310c5453e0a9808484ff09fc0f1480390061dee42c877aa28705748a1484590c221143424805900a1dc642d8770a29b1d843aa514b87d6121a8a4c04d009e0cda423c853108e1a128a3c4b101091ed643087b4900f212c403476b90b21daa895d1472256312a8a3c5510ab630928a2c7fb0ec3216c3b0514381f202128a0c387065d44fe026804f066544f607d8084a2771e3c3aa51398d361a2427250a980ce42a4404513785fa0dfa899d1330ead44d6403913390961ff23acc0670eb220dc404851e8f23212c3c8513192fa2604042512fa07a0ea2896c161010905ce292850682e305cc0118170a257155460c5129856a449e31f829889d70cdc197811302a604fa271c4e30d1a13aa892c3bb07661382891c6130e39085e1098217037544863ed87cc905b2104416511f854209e288ec3e50b4521ae43587c30e571c24395867f06a9446e833885ca233195414f8294a22f2174407c86d0f86203c834c70d071605b488a83570bc241a288ac38b2081444e0f08296a22303bc06a510f87a61642886c5ad0ca9442e2e5910984120d42883c49f0901441615083aca207108c22c51018826021287fd0a900cd43f610385d08f7f20643df50f78a4243da42fc59d0b9d1d463a887a2906b20d42f1474b8e96217a87dc48b0cad43e61128600a1e71cdc87950f78976141a87ac68f0d461392879d0d3171543c6436880ea1df0f9481950ed8e0e184c150871d21d70eb4874c85f10c21f4a827c713209d439e089816ea1cb1ae427242c5897a12fc01742c1858a01ec16050e38e260e7c81850e18e260e7c399450b8a42141628586950a09437e31e8600a1bb10ac214802e8e2f1c2438b90dba166436638486c70c5a1caa86bc57d0c860f9436c85a8a1ab15f42c081e2905f1d4441785e29027178c42e886d105d1d363a68812a1a715044f2481190c22042212c427084a00ba868c42d219f00ac0b743bd813e0ef408d802ea19b0ddc30f825ea1970aac32a50c9905621c2863c57f0b0200ba3f9c8410fe543162448482a1871954860c85f10c220ea85fd03b107142f63109086a177189c85cc7090e5542de1558656a16b089414c50b3a15621aa415c853105520c641885e2a16303d416350af82c20d42856c80f215721b442e47b190821ec2854c8370eb1429e1d983e8862300fc0fd81a703910c1e183868f062102ee01d825101754296088810f0d49428e1688368a1431b7409f509f859e0cc284ec03d059e0b6c09950338db640ca84dd09b1f0a07e47c8509b83ea07dc7cf5099807a0564042459f8afa167c3005097834e071a84ac6bd0615424e02883b908460f9a848c04f043608740f1508f83fa07ec12f508ba1163ef41fd8fc8a11b34941fa8d26a117100c1ff8fb6a113101c2048458a10f1c4c10f8600a0fb086c83e5085809e07fc0425083821a04ca840c10d02b204ca83fc15d033941f63228296a0f701442068084a0f309441645077823605ba83ac57d0e221b4c3525073a0d602f4838c62104bd41be079819ca0db105c37f86690ba141ae01d80ba8f1f216c3c747e590b21f92834c6830a7114b6367852d0a05419e43687c2a0a71854829504d8af21acc307904ca0cb0b4418750638dba1a92830c7090732059482fc21306b11f6643a83ad0e9f1d3c3ec505d85ae1a9282dc71d0bb20d5282cc6b10c261c6282bc71305ae0da2824c3570cf2412282ac86f0f8b21843e25053815608ea828c2cd06a9413e16b822506d141360dc858aa0970cf41d5504986b2176438c50478bc621bc418c8611061411635486110e31410e356833d0dd14106385816d06b140fe150863507220ea4395903d8fa240ee436886aa0731ae439350378156380a81ac0ab030540ce2be864503c216a2818c6d70e6540be31286291851172e03c807f059117262e480830b95) (ReplayFast.packedGroup 6 0x4a468a88584a51f03847c6528d82b20bf41a8449781c639c2248c49100be125a945c6db0b514a2631a821510d5354e6c78d530b1e366a943c4130b9d456e077828522b62182942c6ff0ce14a0e8e18506a1931b1c86c90c910694a063518506a08b101c822527f8d8e43648e8927d900221c293dc19f037549e612681c6a4ef0a1407782bea4eb18343098a9ea4e7009c83552718e260b5c831526f8d1e0dba859d0b30e39494616b9250a4db42cc38d526b81e6030a934c0ed01b1499e32181df0b5149963218600a4c702440b75261812e05ba92fc0eb018549763db82e88f4b1e943e9525b85ae0cc292cc6a90e35495e3b28774a4ab10e47a4525380f20b1a928c39d249f08941b8451ba1fe202428d524d81ce126c8a280b0a497184438e5249822604fa42cc85903c600940b750ed871e43b28abc34922ad491e10a9114a48b1af435252438c861b641f285a2a48310642e9523f83721acc2c35157859e455a91ec6c3108d48ee1678349061148e610d8262a46f086c14c523584361802919c60d0c262aca918c64907421cca917d0dd0c0148b624e842323ef190c8fb522b811e00ba914c6cd0b51489e36c85a4a44b16ac2d25223819218dc13c52218bfe098a90fc07d079d48761e784e2a43712ec27252198796138290bc16506ad4856168830aa4270d840b8521184b21802907c3750e4d48363258600a417087c1b4520985a21a92903c38b23d1481630686af0e3d480e04c80daa403087c85151ff845247f611582c4a3f7024c83551f98872219c3c48182a3ef0f9423e51f58c261c628f9c7db0ff947c68af8584a3df42cc38c51ed835207128f5c3b307cd47a638c91e7a2360d5a8f2c6410da6102c20c85a2a3c7190436985a90b46478610085d2a3bf0efc8eec4bb09c1476e1e784e0a3b30f143f18066909b1ffc42651d786720c228eac09701a5474e3a5884ea3a31aac2d786e6a39f152427251cd8c920a5414d822701a9472e0ac8132a37b08941b451a7859a0d5a8b7c09701b545b68528132a2af1adc1855153826e1dec3a4514b812e03528a1c49d084611f2891c6110e3d443e10a871f20f3446c1ac507381e2036282fc20b0b99416e10585d0a09303bc06c447f8be611fa822c3b307d51d1e3a38748a07f00cc8b64ebd8e0e454a436c70720b5218602591ca90b700748a5485985b6469a275d14909d5214e01d907290a31c1c824484b8e1240fa424c6cb221d21062bd91bc907f1c4c8b748378e1a3af241ac57b22ad09fe027827e906708248a14217806e085a413c70d20bd20863839122903f024483b481b81ea41e22cbc57b0b2d16562bd859486b31c341ac45858af21612092c035024916462bd8590837b00dc0de41bb806e06ea1e2c03907890f1e01c83c6816300cc05840b3806602ca056c033015902be01980ae816b00cc05a4137808a04da094c0350251032e02180ca83a7011c0e941d5808e07520e8c04703a104ae01a812a879300e41e441bf806e06fa0ebc04703ad049e01a812687af01241eb43d980920f621eac04907a90f6e02483da8b2715ec2c947a590c21e923c2c8610f092066430881e8fff21b4413478b90da1e2a3f0c8370fc11e4e41b87928ecb20dc3b247eb906e1ffa3f4c8370fd51e6e425879a8ee7212c3b947db90961fa23d5c7db0f551e2640d8788902f210441a480d908220fa400c85310a11ede42987b68fdf214c41047cf8f9e205a3f1c7cf0fc51f7e3e7880c8f671f3c40047a18f9e1fba3cec8190f651e6640c879c8f2b20643ca401390b6004a3aec85b0fbd086642c82188e8f21643a3475b90b21e62342c8490d09178e41985e284331e8410c40678eba019a3aac75b00cd1d4e3aa80668e931d4c03340138e92004a1aac70d06a90d5e386835686b71c341ad471f8e0e1c7a38ec7070e391c2e38390448a731c2c29c45878af2161a2c4c5790b11162e2bc858aa373012c8dc5111809644427cbc57d1f2d46ae24f91aaa32f18648cb5129843644a2850c04d214102ee07a80baa0731c3c81c50a780a2429a866c21f2199428e38990a2a12f07ec84b5081807a4202841c03d210541b6106906c83c7013c0f143eb80a20faa1f7c05107dd0fa602883e887cf01441f343ed80a20fb2399c7110e6540c63889030838f00fc0e343718e260dc2060c03b018102f601d80bc835b16040d64133807a04ca06bc04b01ad036e02580da8b5315f42d4413f809a04fa06cc04b01b1034e02580d281ab012c06a40bf807602fa061c03b0185169e2be85a68b4b15f42d245a38afa168a0e2c03f0389073601f81cc839300fc0e441cb807e072a1e7c041079d0da6389836886d71c4c1b5436d8e260db21b7c71306dd416638390588e4f1c3c39351bb809646ea8d9c7072365435602790d48e8f1d1c00951cb81a6026404d860095832b0415282ab14cd2b0659882a1158147261f5857f07761a928e3cdcf1d4e05e477f51c58bf208ac11486a523871304261802ea38317e42fb80a1218d46fe0158023085946f63168592a37703c423991b9813603528dbc225073a0a628dac60f037208da8d9c70b0e1231ea88ec6cf0c7a15f42e1911ca363014428251af8b0217e40e48260a34b0d348d2514b804e10ac8a551ad8976139a8aec6b522b946ae31e91a98846120a8d3d1490052044c0f18336a34b)) (q (ReplayFast.packedGroup 6 0x15f410685cf01020d426b7c581274532ce6b98d6f087232ca9e1c69f0d1613829e0c02301794efe2c18d22a77b0cf49d653bb8fc21dfa9dcc049008a33b29dbc57d169b29142d78a3c9697349c69785f708b2348c21b833d0afa2d342d78b4aa76b160443fc207039121f643e887f010921ee43c887b0109112e22593b3881e0f3a9d8ccf5275f05945dc513f8d261a8489f539d807a4e7266fcd4519be0b8c6bb4a4d8afa28fe51f8a4d0b5a291a9d6c57d13c627842d689dea757173420984e0a75334bc656817d02fe33d49a58cd6a74f05840428209274b081413053a3840a07229d0cd171a1e0b8c66b539f8d3e1a2c272539d821a0244863539b8afa4e66040807f0b994e5e03d80f901e646ba9cad16707594e4e31386c12171217e206885ea72342a428b51f38802119c1ea91f309254e3e3f48808a71b042c099497786861f043ef851e90bf080442f40558dc6160c4bb4053800e014c02a8517078e1f8440444ff89fe1404352538b834e07129c2c0f520d54dee16b86db06614d860e48311040e16929adc2dd04520da29a5c15b21054c663559318a66b1bbc37b86a4a1c3186425689d381e6117a4e5c0ed23a9270e35a935c8c774dec4ea863b0abe271a31dc63b13864e144e4463ba66a274c9a5933513a64cbc414935b138a4d844e7863d094a108c23e83d10c76275487089cd0e86274436088350b5e272a9c2c63b13aa4d844e7935b138a4cd44e9932f0c2214f438f886310024e144e6938987261c5a9c2c4bb27094e1e10692f982ba4be29adc63b26b627529c2d32f223a490c9af89d10b56143c36086e4a1c3108c24f91f68c774d844e7863b0daa43820e6c20503994e0e2be86d924894e06273845309c9491625d9244a6fb1b44198537ba6c21cec4e748498af621229b0d36113914d8e0a8813ea6c34dec9b1936113aa191c4e2854f26f94dfe8568538a6fb12ec4e3537ba6c61a549b090e113a94d8e9b19379938e154c4e453558da64d529bbd1f52182432a9bac71f26e7474c37253718c8e43829b6c6d720b94d8e9b089d50e724d844ea86d5265e27449b1936d139a18942da82d7073e1ccc2fa85ef06d249c439089d30c0e1c644328863105a20049b7c5910dca0f442878502a6db4d844ea86d526a94d8e3619362a6d73e347d783a71f314da61e8848908f94d9e3ff885ca6cb21944068652a6c74d544e653618ab227229afc3e50db2140a9aec6d120b94d6e2aa89c8905320a43a58718a6b316f437253578c3a153481c5355873e1e729a9c6b526a312ec938534f877e161282ec71320b94d36890887521714d2e30689caa6931af418453478b5a18948655345a66a274a9a1c6dd06614d06372884d0b214cfe85c85dd06a94cd699a89c8a67b1b9c99dc80110794ce61c39056a197182c86553378a921c9a99ac737266715644ea5331905e1e8a422c33d059a211442786e6a65f272c35786ab13a61cfc4e8532d88260f3a995c627071a4a9a994d16707514c9e38886d725954c9615583a8a6471b6c35246f98c4e1b042de86f9217147f6351930723fa0dba990c49d2205475e439887122be20042c386e7035e475a989d31310e54c7e1c987d921714c76303871c9033206441d5299a53221c298dc5bd0b0e4c5c37353198b7a161298bc819109d47c68f88854a62b16b42c25313901a1952988c6950e094c3e3688349213d1be685f86528de31be437886a4a4cb0b8c0dd509387d60f9c8499264a61b045c08a86a4a617023c075906b017a4aac06992f38846192c97950a1829e04cc35e90a1213a1a92984c64505294bfe076819ca4534bfc3a44463820204a222dc5cd2452174a22bc4630bd6116a224c45708921802983c2dd04520dba3f1c3f30762049c3f183c4a60b163c0e953038b1e074c1ed93018f421e7a97fc75b03a209a406952fd8066039c3a444fb8b3613ec1f552fb8bda17fc22f52f98dfe0d42242c3b1078911fe23f84848f3b190439942b18eaa1e74158525380fe494a8d4c64723514bde343869509c94bd62f285f308bd4bce31092348fc71f8c3bc52f1a0ce4bbe3e883aaa5db1d6c0e852eb8e061742861c60721854ba630392e78d621c62972c2cf25354b8e36d864503c21692970c3af0caa4b7e40687d6a5bb17ac2ff825ea5b7187c35d872688a311142288600866b013c0a781d901090cb619a869706594b6610684190e06174a96bc14b020213d409b405d80b601743718342a5ab0d0c2d781bca5a7131426a86a4a5a34af478b52cf82321a92966c101024d4b2e16786a48ecf06a40e442f985f204ca182c2070052429418281c8815b018c02f806503761e543bb8767024a0024056525780c6017c005800f24ad4b262cd85ce862b0c8418a86a4a4af02b492b8126a58f040c0bc8126a58b0ecc1e752c3812202f2960c3b307ce12ec272844b079d4afe1d986b5079e12ac2e952bd832a39da95dc09d02dd4ae60ea92b78eb61e3295ac76f0eb60752959c77b026d4ac616d802ea55f022406552ad8f32075a955c08f01d60352395d03b20ce1caa954c6a10d260cca953c70d0cf6205c3e488730e5519ee33d8681254b42e4951d05506a94a8604980f701794a7e10181c8a187430c38f529da1ba499294dc6d1065d44060209100a533200437352978d7a0b1427352958baa42e2949c7a50751) (ReplayFast.packedGroup 6 0x105c7f98ff50fc6039c2179438a83b052c3ee53bb805601240238ff31fc204f4991c40d0b3a0faa379c3291e523e1c0a886f11dae018407f801f1ab6357437991011fe6037402493d48de3356c6ae86f126450ca66ad8d5d06524c8e3798ff2a593057c07d9416a52f008c00f801700524a5a379c40d0046007c00b8029058a072416a86bd212a1a9437992c89fdf039c7fa4321828600d401483b10642200e27a804500c2008c3b787750fca43fc1ea80dd08ca031ca2046f187ee0fcc7fb86f11fe10ca676b83290fbb50947fb46f18832008c00f80170052356c6ae82c503920b5496986f10db6173a194c14301fe00a496b877d0ee2072417081288643118c17081c8860b050c02280610046105c2098ff51fe24bf43ee8e1c80c301847f381f91ff607c47e981eb1fc20c847948d5b1aba200c08683051eae0ca40c48fee878f0ec496b93bb078d470e0af93f89007018440182d52129200e01480611fce07c47e981e503911bee01481e305b64c8a178c2db0d4901960b0941c80c335746ad82f11fa6079c7f0831f05b6008c0148017003e00ac0f98ffb00c21674a2491c30d4a1bec42f4061a84a3fcc1908f2900ca018407f8ff709ea200c09b543382f250ca178c3211e52018407f802b05e21b6c18f86dd1fc207b47fd94251fee51247f984f5026e1df43b8944b05c20bfc0948ed6a897079401481c8a89310341f542f183ca00a46ad8d5d097e0bc2a23c1791c3a03cca1ec453017950dea218e1c864307946ad8d5d287a3f9c18e8321286d50f6a1e81eb03e23f841888fd2a88b007c00b840f2279510e217943f81e602f2a1ec10b287a045484a543da87a07946ad8d5d063a1b6ca1bcfe1286e079c7e9543da87a3fec0f681f91fc20c747f3543d85c2042c76b806500c2079407f80231ab63574a1f930d0d6e50f42e7544181aa3a2aa1fc10b022a1a1c190830aa87b01f4206841708263fcc7fa8ff102521dd43f08485287710bc21c9439817a3872a1bc11700520bc617881c8a86b039c21c80aea867022c05754318daa4fdaa0dc7fd0ff61f6c3b0941b285f0fd41ea542da61a04faa15c32506561a92a14c40b07cd509e9858e8aa84b15cc7c35423811e03ac05e5421821604fa189c31b06261a92a0fc10d24c550761068350a837003405754198122214aa0bc017003e0212180c015003a0212178c30105e21a92a0ac3f508ce124aa09c3b5079d504609986b52149503e36786cd07d5476602483b123b1503617881c8a81708342e75409876641141f394078c861692a02c2fd239505d608d8174a8070bf4840409381260254300538b83f64e2a9eac03527a9500601a814b08024f529ffc089087202c29fec15524914fee075906aa7f300ec079808488e711cc23b8600a7ef191c39953f5871220da96dc6a90e311cae1c682130e5511ee1bc92da851311e423d860084fb09f41448600a7e7040c0bd87e28fbb0fc403e87dd090a10bc05e444581ee111404a80be847b040c1718124846b08d42ec823ca7e3104c2e953ef833e1e643ca93ee8f1f067c02387530eaa1e3c3cc93ef83760a840e853ed808e0fe42c787550f3207529f5c127100b201428b53e983c6009406941bd83ce067c0de53e78976149435a84e68fd31fa487f800307a94f9601c83fd21fd4f8e12f826501ea02f2847d08f04fe0cc29f0c0b7218d4f7e04b90c6a7bb03bc163828505024a6a66dccdb1ad94f6e3288d26a7b30d246b753c58d3e1a2c1df84e6a2e34f148b88d44a7af19ac2e453d5a1fe1dd409353d381d64f4604780d2a79f00fc01d8264a79717e435085810d16098c12f939d27954a7e2c0929ea79b15341e753cb8616072266dccdb05c634ea9e4c44f01794f160f981ed1a6944ee0cf913aa77b03bc14282c6a76f0c5c91b53b1803a01a405e4cc385fe35ba5a5c61f16961a2c99b4c4f8d3e1a2c2734b85808e010c6614b4b8afa15fc1bc8b4b170a313c0b087010e8215bc9d1939706a208240ff93b10a420faa9d8c5f70bde11f46928d331a2a349c328857d1a22119c2c78c30a3e701ec03c8350989f2e145a5837706f21a4c34f857d0afe1c9439f87412746313c9cb83eb23e6141a9cbc08101060d42627c37916962e14392873f0e824e8c1bb86930d3e313c28491f3a71a31560b88cd719ea34bc699817b1499313e9d18d2b0d3e1a2c6998d2518aa34442c78c4f09ea47cc6724c558d3e1a2c62a51f3a71a139262ac1ff251a1392627c57d189e31542de8c528df3181437c4a4d8afa29325c2cb4b06f2187c0ae8b8503392dfe0a3939096972d2c2b98b7e977f05440ce4b8580e24e5a5bfcb4b06f21a7c345861f0e4a138402093970d3e1a2c2728b7d82ae0672401c8030a2d2de627891f296972d2c68b4a4d949a4edc51dc5b50b7a28ea5a5cb4b278a0de42be8cd70e4a1cfc3a08d2f277a05fc656825704a24e8468a8b7d16fe2de42d68b8496fb15f43718d2b0ade349c3288b770b5e2df25a5d3c506ee0de430f87250e7e1d049e48bbf0dc634ac2b784d716952efe67a93bd0afa4ec40b48bc5177e16b45e553c9a71a33940a28045007a07e4841810d279201ac0ad90c7195a34ac04b8033080a1b8c28f8cbd1012037c87f53c9a10601ac9ce53bda77a29329e2d3c51a654e360a7938ca78f07f419953c58afa1cfc3a085c8a747))) (q (q (ReplayFast.packedGroup 6 0x38720eac0071e52042c0ea47e181aa034c232826926051e0616d811c800f001c3ee477d87ce501c1f546f382364b3a003c4f3000d13ee21e817f079302241e44007800e15d47c341d784ea075a1e4c0df015d001e7fa8007028e1f72003c3c9000e3b5a242c467285d0f2601a8045000a018407f84fb090a0f2487f877d08061dc47fd8207041a1bca3aec2e324f608bc83546f39fce3f4c171812889f71dfc1e4c0ff026d0f1e3bf8136878b067c0e843058046035209cc4510179029e1f8840307ea3fec7f98d5b1aba0fec2008ff11fee135427d86a4800b00140858f29000f04340c58f56800b018407f8023003e005c76b8035014e3fec0ea81391fee101418281131eae0f1c7c38151000a3fd407d9445010a3fc42048ff3009247649ea842f02f250e2002cf87078e0c140898f57014e3fec09c8ff7080a075476b803500c203fc01180291ab6357400286f302f205ec03e8e1d1ff250fc985943d085e3a2c7f8804321fe1d4c3ba875d079204a2002c3051f0e05441e380a71ff604e47fb840503aa3b5c03080ff0046007c00b93d5024e01240218005000e1dd47f98e8b0eca1f840768085080e3fc4a1a943707890f1e06e8305003e005c1e3808502a23e1a1e3c08101ba06747c343298dc6147a190c40908ea0f9a182c1391fee075476b80ff1e520c14279812725661dba182cf29008a029c7fd81391fee10140ea8ed7006a018407f83051fe613d47c383211fe20ca406e9152864304e47fb80a71ff6101476b83211fa6160c1e343299dae008c1948ff508c638740bf877b8ad63fe2231c44d01790ca60538ffb02723fdc0ea8ed7080a018419443059e52008c182807d0812101c7fa8ff12876121409c8ff71dae01140538ffb080a075401a8061005243fc3a987750eba118c1e4c3c905c2160c0e48fd28653011401a8d5b1aba0ca49c844859ab63574194c0e709090c16794830502723fdc0ea80ff09e604da182c045014e3fec09c8ff7080a075476b803500c2007c00b877f0f0243fc3ef80dd010a13cc7c3851d02ba1b8c7f3413982723e1a178c0f72791075e2c781d682730ca47f982f11e5201140538ffb02723fd4201815f03aa3b5c01a80611ab6357427b8467060a10447f883b107aa1f943a492fd090b038ca138e1c860b007c00b830486530bc4794815f003e005c2058305810a03b440142f182be007c00b81131eae0bc47f9840b010a03b40c78e8a85e3029c7fd81391fea100c0af81d51dae018407f801f002e01241788ff108221bcc04280dd27a90bc602481131eae100c01a806105e238740bc808b01ce4534a1a42f182263d5c011944327e6159c7fc41d5a83a3b5a09cc4152591029e76b801f0272029c0a58f87060a3fda053c7dd05e204e40538ed700c203fc093876f0eea1d6c3f08329085e1dec7f883fd090a0f147f98011081a217c2e78fe10b1a0752194ced7014e0ca409c93c100c203fc06e80f728023fd23bdc0ff024e1de43ef832900c2007c2268ff52802100406e851722023e1c0a884f31e510bc617886fd1fed0bc605380ff1dae049c3bc87df0dbe04e401582f11fe2104c28f84011fea12b622683ce85e33b5c05380ff024e1bd4287877502720ca403093e501ba008c00f8017005202f4162938082730bc437a8ed7014e0ca470e94251fee052c3bd80ff024e1dd4030802b095a04e442993d528024f941fb8ff51fe23fcc1f385d3093e0f3a429d4171fee039c06f8f871fea214c745477b80c203fc1f884171fde4f5209cc4ed014e03fc76b94251fee052c093876f0ef612b4a0b8139026e3ca2256c0ff0296049c3ba832900c200ac06e940127ca3fd47f885d3095a0f3a178ced7283a38740538ed701fe007c00b812705e2037407380df1f0e3fd47458417259202147fb885382a242444298ff2a1233ca43b7877b25ad214e011859b88ea0352178c0a701fe3b5c19480610046007c00b80290056356c6ae93d507e21f74a0083f71fea3fcc16282f11ab6357434b859b07d60fa427f84751e52200e0ca8e8a8fc710bc1f883c3079e3fc2194c04527763ca2182c4192385099e07b844f2542214a053cf871dae0c143798f2906523f4c3f18e1d02fe3fe4053941704ce159c7fb426781f63fd406e8143008a00d403080ff080243fc3ba812905c20b8c97c8fe6814f3b5c19483050de63ca43f18e1d02fe3fe40a180451fa600d403080ff02be05747fb8fe705c604a43ba87770f261efc05381bb24f600447f082671fe6217c36f834284cf0fdc40140a780c2029c87f84010ad63fd212ec25d0bda099a3f1c1431fa6018407f8023003e4fe4079906b02be0574429822f1fee3f9c17181290ede1dd43bd879324f63f84848859d25ae3fca379c01f02263d5c0bc8f871c3a05449fc430580fa0fc420684170832104c7f98ff51fee3fc40a583050de23ca2182c4191fee104c7f8840d1fe60ec420b8ff507e201f401184f5060a1f94a17846508d25102378c03500c2008c6ad8d5d02263d5c0bc8e1d261602f4745842f0fc50ca676b803500c2008c00f8d5b1aba0ca479481131eae1bc47c38151283a1bcc0bc817b1c3a3fe49fc80f3261602f42279447081a3a2c2178ff51fe23fcc3f1c0e323b11bce76b83291e5250749dd8f8702a21bc403080ff0046007c00b86f327aa3fc406e808520f6) (ReplayFast.packedGroup 6 0x467c42e906720761abc30691e906b219fc2ee90b8a89718343578586a52b1b0435487d30fa21d2c81d92950e311f9e31587e6a88f077c0d654458c421182a21c1c10359510630d821f04bd50eea0a9306a87316f494cd299272550de10685d2a627189c30293930b7a4c4aa1ac2a1042246d2a19c64525c607842d59118a60721742ee9302a85f087c82b54278436186c3005425a0664b8ca10c40d07cd4436152910ca83b18c42d687e6a8370b5c1b75415804a00a40b7533da67a1952709c0ab1c2549f693e9392a81f08441519059281b46d4a04c7ab10d147be8f790b8a28f12bc8a353efa5ce446c41b5217859a485a960c40925814a762be929ca08f1c2482353ed83e24fba003c0e7000d47661f991d8a79707b49f652bf8bce4f2a3f4c0490fd1471638991c4a39301448e45209880248228e1c4052385200e30388028fcf181c3f341d783da075a37dd0d50df5428608590a08cf7102495f45db8bb619ea19ac03d066946be2f391aea5930fdc9644329880a0ca27fdc1491ff5008620780209e5301347945401880e50229ffc0e327fd4c160f69304a4cb07c493252eb841a4baa8e8c6c323a1093607a824ca7f7081c94346bb86ea1aea94bc12f252d4fce102940ca7e3053ca1053eb840e4fc293dc1e724f54c663029318a5cb0d2497248498c5e2122933c6db24cd4abe06f92aea4f3080c93c528f81c64a3a24bc0e9092d48ce303923290831b1c42048358d8e20d213fc1fd04fd206e104881a938318ec4e052d581d64b529e4c08f27f51e76369879ca3d7101c8f550a7880e429a84bc03f212d411e2bd904721b14eee1529328a71f0a948c292e8a69b0e7c82b4fe785aa3f9a994c38926524fd291cc2b524714c5689088690e354c0e8338354a5fb0e340b4934d06b14be62ea85d9254944b6104912c849b080c12682c88a33080c0e245158416174a031c51500c6146296bc40101d21d2226fc0f70185133626684df0d494b5604792ab0c96034a967c4f125924b369c78516a59313c423383d4a56b020c03e82c6a56701140a38756a55b18f433892a18bd6120a92bc5290a09040e081814b02f6049a904c46b0925470e0fc814d0ead44f630d867086530534194509181ea0352835c0ef23a902b692b80ac9ff70b8c095444f81ee113c9614ff7a3c617227f8c28b0c01008602080f7089a021401083ce813b027c04e86009fdf027c216446381ee118a7f3c2d3005d3f8601681c69eaf18f421186190c011106308841f0a7a1102794c15122793a3638992089abb0cf48cf91d323a12be616982d521b9214e0778860900b10742204803855647d43f6d0c10cad1f9e15286548fcb15fc2be869f0d26140c3f1c40907d10a6e14d8c1b0aae313214dc55d0aa6309a149c29b0bea0a4a13cc62b04f11f7632386490c822be23bdc57b0c4a20ba35dd0a30d761d762f68726811b023422c46f181923a321edc86522be162a133c605262908f6076914a83b71a3c19841d581e60356048906a814f1864105866d22021162046c62120d6115a030c1b91fa5004e0a192cc80234e0c0994007a82a119ca0d40058fba004400284f11fe50016008802b000e001404184ed07d6076c00280830056004427683eb0db61df2003c02b000e3ca40028083002213b41f5858d03aa042c76b806101fe0804103820d1fc23f4c7f3819f05c64ad4094401183aa001c794810b1dae001407f801300223fec103820d284a3f4c7f38ff705c62014094401180223fc404694251fee004c0ea80071e52042c76b80ff27d502360038f2902163b5c0898f57000a01ec011817b02f23fe4a1e8e1c8023001c794813d284a001c794810b077e16ac0088ff3022e0014041802b011a029c3be80bf8d0e139a053d4251fee001c794810b1dae00140ff81fb1fce3f4c18386e305c62d8a046c02b000a020c0088ff3000e3ca46ad8d5d281e1ad4986401380263fec20287dc802700ac0038f29022e04540538ff500be07540858ed702263d5c002807b00c203fc0118201040e08347f08fd31fce0b8ca128ff702521dd43b2879324f606f411787e328660ff470e8ff1089a02fa008c01107ee1f72008c1d5000e3ca40858ed702263d5c002807b0046004c7f081fb002205ec0bc8f871ff23874a2382671fe21bc47fa4011800e3ca40858ed7000a004c7f081ff1fce07ec7e982e304023fec0ea81131eae018411e876f0eea1ddc3f287930f7e0044002807b00461194237944080230f6c1ea801125a9004e0468fe703aa001c794810b1dae001407f80d5040e3f4c1718129000a03541038fd3033e004c745807b0046034c134806125da1dba06ac0131d16001403d802301aa034c134846500c23fec2c783db255a1fb2046c0131d16008c002807b01a609a406a846500c208141068fd31ff6067c981401388de001c794804903aa042c76b803500c203fc009801107aa1f9c3f287710e92038c7c38ff5024e001c794810b1dae044c7ab817b0ef5004e02481d5000e3ca40858ed7006a044c7ab800500f60184011801307b60f542c783b11ff63fc4103820d1fa63f9c04690ff0eaa1dd43ca823d0eba05e470e408d800a01ec01180e301be200a009c0071e52044c7ab808d009207540858ed7006a001403d806101fe008c3f387e500261d241d880e301be3fc4401cff508c6)) (q (ReplayFast.packedGroup 6 0x56860b494998a7e5262acfc21b052d08fe11f824f0c01169e31c85a6a987084415194c2ab3b087c15f559ba5f247ba91ac64b2469566630691e8903316f440c5483a90616a2acbc6070e3d56561049098ab27010401d8460a4bb49744315591a8460982ac7c2152b0d52f620e94bcab1b16d42c8558ba12e0ccaa1fc091287d208e0dc923f05d7208c17552a5872e18d410a92a4ab13419c40e55878c6e107441755858bea098aac1c61b04c14cfe81d9067267d560630d8262a333084c3099198a0f341e438d557f872a4fba958c2d9256155f60b29500aaf71cac3d15579867a1b04425557785ea1a92abac681106155ce360956aaae300fc01e830eaadf08b4300556d8c565252ab5c3912acd48de10d861b056a48daab4c63d093e19c22edc7090bb542de30590b6aacf18d485c5565867a4a5694a83aaa5271d2c8fa47c78c4e181c8f74685a86a0a8494945df8f8e177a2edc5db0d0a211c89085df90e24cfa2edc5df0bb5558e0b28f46a62b4c5441b55618d8249b631a839124da42e287cc63f21f1509e04480df0161130631f94268447141c282869b0d3e130c26080510445557e3a794c4a71f0cf49c7553daa7a0dc2a2dc49f28b555761c583588447088c300555b8c32127ca665559893e108c22e555782ca3d12905c2d7073e0ddc9055181867a46021d0c3a12379168e32085a2a46b187c5a59234aaab0a94a45533b8c4a16d4361933aaaa70e24421874f25d955461529550a7770cf49dd55518c56195aaa7c6d50a05553607688609f47380c7d384391f45552e3718facaa93069c130531b8c2647d415082112636219291ec57b2479551e0a99108aa8b084415094c29fb338d41198fd8aa8705940c15541880a146aa9fc49d0aed54f610f83848d03177c3408354aa7705b40b28a388d6f1b4435b83490e090db61b8836d05a20e12a9cc38f16354c463469310aa6f100c3ab553582f23832a99c64b090554c61fe851aaa5f1b342d1552d8d1e1a5c382552ba9b62c52a94c41d102d549e32883acaa4b0aac1d655238b564b8aa90c04f00a216a2a8fc5ff04c14bb615283ac834b069497692d6a94f1894a53551d8daa48c2a8dcaab05422c52a8cc16324a1488e1c79222a28b4514249551782ce0602a8ac1a703c5544e31285b50d86164aa88c2a52989543e1cf9200a64b47d48749324aa1b16d436186e6aa170e3c9c7549f85ae527aa84c5b50fcd51961cf9464aa0f0e1c3ce5505870e40c29a6c21f2699540e424947b0ca9077616c81dc8447089c111802e900b122c402523b8d6e48eaa80c389042a0d62a7fc60f22be1ea4a7f8239077e028c22b54ff8c1e1612a7ec57b0c5e205aa6ac2150712535299dd33b219553ee9718c6e8bc314e42f08358a9f318a4a3054f78db6078419948258b7a209214cd3c9052e0c5c14c54f5823e0602a79c64b08f953c633f82e8a9df020403f85d2904b182c2c388250fde1eac41e823729db177432a531b8f5208e28c0c60b037216f498d85870cfe4602a30c48b0ca5206698c88190ca5489641382ab272909de3d8880d04ee19540e79224a23318942de860523a2518442a81cf101a4462a75c1cf06720cbaa21c2d3288553a632086d30b49539e32394a4a9cb1b4c9fb54e39cfe06547905443843a510aa70c5eb0bfe0992a52c4232949537ea4a83bf08ad3fc62118ff12949537601f803b04b9536e32483a3206153560b294d5298953660b2816d146d535e241841b102d10ce2198656a9ab1f4c3e28358a997009ca6554d3882215daa68c6090c0a2ff2a67c49d299b108c22f54cb805605daa64c373209d1e163c28182a98f47cc83f54c5871e0eb2a61c0ab0c2a08e2a60c07f00f20afaa5fcf4103163c42a5ec615102d52ee10482be9cf73c740ca8e7aa97339d40ca8f14a96f05fc7d554b599320a9459a54b39cfa065478f54b19e26065473954af9e86062c78954ad9d4e065472554ab9b4a06546e754a9843e0b441b9836ea4030dcc90050fb8c5243eaa53c5b50ca9529624e8482a947191c87154a18b7a324aa4fc39f06e252762fa90e29dbb3b747ad81791c49115622384550c01493e1d0924ea937494ca3b531b8c0a4c6aa4cc41f0a71525e04980bca7c74f8c0488264a92b18142de931910321952a49c0f5018552462f285f308b1523e82782c0a91b1874990475d8eba0dbaa39d4731f1d522e3158654a9131b342d2504f873a413a867c027219d521e20d86008f671004033c0670f66124aa42c07d01020672a39cebf02f63d02a35cb73067a31e2773d47328d62b0a717cee71ebe05e4717548380a20f8c017548183fe078a06ac0f701a951fe84b8295053a080ca2e547d8c0a16b49a38819247d51ee3ff8838a8f3055409f45cb8b9651de07c819ca6130784984547584160b22a39c2ab05422ccaa38c5b5190151be04f809108bd48de1319423246d51b663c8c3f0a9e3182a35c2a514d151a66378c590a9e30da888c29522220a72a33c2dd282a0dc2a32d05728c717d481854618d8618942da8593109a1b9aa2fc60b04714cee99d86e4a8bb03bc164545b884618648d593c908bd516604880c0a8af432c4178838a15716f4302915f0f52203498c82390872196a7cbc6390ce242ac7cb5455859e07040ee545382a604faa28c2a52625513e2de87e683bb088c0ee81aca89b) (ReplayFast.packedGroup 6 0xd4c643917306922e24b21919b859a1acc10981b9236a466c17356458d3e1a2cb20c41109c945ce1048c870afa32442e48b2f0b5e1d145a582c901f234ca14cc353190e15f464891732c82172459785af053159068b9835306920dec1a996408533321c14c8d6f171235140dc9643958659065a5837e853335ac2f785f906920bec6a2874516962b0c7738233053232e28b9cc870afa32448b9963f86924f7e59785af0b9236128b9cc870bf2179c6b78b8904be45cc5614cdb82264f7a411c5ab190e1604561961f0c1e48ec5c486b319b60b3408f8822894717bc2fc81d9052d0f762f785f70102128c09f83dd090118be3898a55137a0b3c827839d06ea427c1978a57039e078430992db14962194416951314a218fc3179245114328e42a98a2c8c5f295452586c3039e044c44f88a10bee431cb1c80970b26165c31783d1090e287a972c39d24021af492882d7113e22843688349261e4b9408981e103b258fc2f790c7212e025c18691b727e21494382866b0b9a01f4164563f873a4b94928930f02260d2490086bd05ae4d7484b830d026212ec09f563d882e588a8e7c4bb0a421ae48e7563b971a2dec2d78b82ac73295452185af149558de5258a550b6a2942b1ac63f236d54f607c94baa5431aa4936525d8c264b6a1b5d53d06d5418e2f292a0950f0a8415588dc950b12ec8724a83a4ba1c7a53dd2b120c529e630886a90b6a4d948914829905258d453c482994fa15642a98a8914f61cec39b873915062a1c54286070d52569425d852113ea553c2da86250d860f444148590ac6b155c53e45c78b8a171c04253758d524dd2883c63d00a2012c2119106ac1f19043699520abf7181c35495fb25b554be152960f2aa1170e2e1952e9c33386471b83171c59447e108911eac67127422b56318c424c82addc0bd0186186c04955938bfe17b4ac94c9b8c3e1c9a638c2cd2b7530e60a992488ea34fd43a89434965f31c42ac8b2e9797108c24e8480965f326c5978bcb073e30e2641c1c12c212cbe64d8c390746320c597562f872e58b631a886aa4df187c1bb821f24de1c9a923c53d224532661b0833099071cdc64c8c711906491a61cc7290dae30e2641d12110d2467c6414c3999364fdc61c855718e154ce2119532ac5719cc85c562988120faab13c6790e3158960ef928aa8af182ca2b48138af21834409919eac4715f42e752a3871a21ae43596230cf24a8ab11d0b90ce621aa90bc38b242d58863038718a84316a42d283b92841587e10381c6ac3b1e2443353518d724d42b0dc23319595866152955faabe21a2b0bd03b21755856048802eab371a0c33e867726070e3497cd2f92b364c0c38c56138d7a00fc01e830cac23425c2d495e90b49583e96f83acab8f108cae35071843e0dcc83852b9833e4ae493d560d8b5e212288dc8272236467a9a0c6c507a618bc9a0560ba3ea43a488254618c525182b04c40d07d1581e3188590a473186c91c558f8e1a563a9b7c6c326dd58168e992daac074b8c4fa527d8d8249f2b00c3d10b5e20d2affc38d23dd49f693e9358a68316bc9a055fd9606156c57b55fb8c4e1b04432886310ba2034400903b0caa1b9c1d39392a8c316f4a3055f98c7a11f2afbc6c9145157d60b892c3043e098aaf9c0f5258557c61cc83588f7b1e4c3de55ef82ca47bc33f91e8abdb0a8c13c4a819502448aae1c5ad2b8557aea80911b25b553ae431880110ca20b436186a70d1e1a1c2c994eb0dcd57a620682070ba5579e87483aaa6eb1b0c30385b526e93226303951326ce1c7a5e4c0ed01a52f1e15294d4978b219440687e6978716d42d68c88976b191c23e4bab88160faa5cec2a521f52cfe1df84e095034304aa849f5abce2f0c4fa8bc70a921cdc39f8bc9178a0e4c360939310ea1d3c5728a8108f6412c59f4ae58c4e0aac98f49f5976a579c5e185590aa6155c5e48bab173a50c44fa83870c0e150438e88690e9e0eb415283a315c9579e39d8bc90ab22ed2af2c33d0d5a1b9aaf1c6d10e0905ce25d8172abc30e4c4fe513b83ce44ea848c2512121577e2088041009603bc89651f1a3a216bc8f855dd86ee5722aedc1572105576606080c328b2524c935802300f204cca3955d78c3212ac338449f8846127c22c55d581825164115836ea59f0fdc96755d390c61c62ae8c44d0aed573e31490c2a41b089490655cda2a24812ac8c63f04360ad4ac88296aab3138c25e83cea8cf04049ea50f98e2643e2114c22928cd51461c89450a413038c90454d18c325562a23c60729a10b6616c9446a47f183c91f52eb88324baa9f9c1a927e548a60239228a3af1aac8eb47e183da1f823c7c0370f1d572e03d85d2ab93187c81c53178c1e16bc91f931723a1168e36985a2ab8f127c23e55c58912117a602c0812b892dde2da85af16ed2ff660285bd17f9571603c84b2ab87189432955c1842a0d5287dc60921f5479e8f3871aab7f454438f55bd856a44f2547c609151d4d3e33884590b564d3a917c63d245d56c635e84e109ca0f34ad855bb82d20d5aadcc4e509d214bc1e755b7834e21faa94c6112a511e5e3ef8796ab6b4c649ac83bf0a1e13829acc6ab26b156ce40085dea46b1c3c91a55b182620212ad7c55f189556b610d863f056a0a52ad5c5070db2429aad4d0a709cd569e2da8848ab4b12ecad1c52126bd)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc22f93c926751ef614c87451696208c0d883390afa322c64a8ac50c0a1894164c2ab25c106c63e082c90afa172436f939b0dfa06c439f856d1a2a15b42b487bd1a4e345c695840103ea05344bb47bd8ada0b849da93a11a364e34841837f255249443ccc20121a906c63e081b10afa1cfc2e444a38afa01f403d85cc836315f43e085c90dfa0b2436f85ab053216043de961f036215f42e486fd0d3e1a2c27092330b02587c2be85c90dfa1b7c2d5913f05321a4c2fb869f0d42179c2bf868b0082104c1e784e50b9a079410083330216431c3cc8ee70946023c06893f10fca117a3cccd691ab234dc6a3814d033e314428f880b0f321efc0e883432aaa43049744c518afa10041fb8d651ac21eee24e90a683631a7c2be868b191a325c56386050c4a51f49a382ab107a210c6b48d591a6e1fbc415874f09c205340f881b1077e0d0c2c287bb0ce61d6ca6281d10b251ef62be87c10b921bf4164913f05321a4c34f85f90d42179c2c0857f0d1640bc3de8c5113460a948d78b3898a30a643e082c9205e1ef42be87c10b921bf4164913f05321a4c34f85f90d42179c2c0857f0d160a94628897d164a46be27284e108261734103820109460984199808f021600ba628c6070b561a7c3458c50a05f15f42e486fd0b561a7c3458c81192e1814628c6af09c20efc2c287ef10c6467a3decd590afa172437e8d69029a08bc36f85ab0d3e1a2c3128c51191a181432a883d09c21fbc41583bf0b0a162433986b303e2164c1a187bd24f531463128d590afa172437e8d690b56181c32a883d107620ac3a596210ce616441fb814d0afa172437e86df0d3e1a2c974851f10161efc1a181e5275514b62be857f2c110b262be87c10b9216ac14c85ef0bee1a7c345829f0416417c8d7807d082e10342098419059212045a584e10d3e15f429d852d247e32046468c2f205e31443039502a47f48fc64b8c370d5e573a91fc6050c4a195441e883b10561d2c9028c411092318a411c57d28e11f0614c92bf0afa590c9ed93df1aee1f046b583a71dce0aac6c4839d105205c4557816d1a191f0691f8549053e0a6495f96432c8e4f6c34f857d0d161f0455f964915891f06b2192bf058209a42be82991046591c9ed93df1aee366c0a68d4503e206e40d8963f192a0d0c31293470f761f0441e875b0fbe20ac0e8851f07ee1652b1fc57d0532590c95f964727b64f7cb1f829f0bde17dc34f868b2c9613841df94950c5234cc61b85750905592eb218299257e1a2cb2393db0d3e59263128b3f29294f6e34986a10afa2ae46458c8127b61894865883d108620ac3a79513039e4504a925647ac864afc14c85ef0bee143c2b9856f1d7a58fc241933b27b630bc6cb846b19a54cee2f785f7090615f49ef8d9719a611ac61b8a9b187e1aac99d56438e7e48fab1fc9970581574e8419250a8e34f6c9efc5bd0b5a32529edc57d28e2322a99bc0f316f9208e2c0882303964afe5a5923f9b021d128d7c0ef058e265e34986a1050a0a0419748238d16265c41151738d261a7c2b98502a0d316041258c558406071a4cbc303132e16046c0874516961c940e3807f00f6067462a4ebd9a664f6c68a4d818d261a2c8b949978d261a2c4cb837522e61d124cbc68b10471a4c8b985e70d164cdc3a242998d26179c3458299179a208c5c4923f132e360438291ae9b03179c3458ebd06ea48542698726932f41a491f882317120a645e689970afa1604b0f82071b0252a42e6904f256a4afa834d23f10462e2414c8bcd190e1a843458309061a0dcc1ba811f158629443078c87193a1abc349869f0d161d1475e87190e0a219443385ab22be1e242c283bf09c214ec834523f90462e2414c8bcd0bce1a2c1a491af8e8a0dd499b519b83722b0a411c823067246bc380919aa35f321c2be8c91165e1d1498b8b4b1585466e17088231ade321c1a5919b158606e469d873f0709466e4118339190e1acc170899505322f342f7869f0bf21a843458b4b193a183438c88690e9e0ebc1d5829f070e0e3c8d783711666423e84091b72702508a411cc870d661a4c34f868b104632743a28ebd0c1a1c64382886510ce16ac8af87890b0a0efc270915d14a214ec08f9069aa2e31d2411c2e1190e16045a58ac3039606e469c833d0e7e2cba14ccc8710461acc170829906a61a4c34f85f90d42179c2be85810d1641a464e87451d7a183438c870510ca16ac9da915f247e161456183bf22ba0dfc9c6825f211e4aa2834c2e106a6321c2c08b4b1586072c0dc837b1a753af6298874490470a64349868b1712208c75e906922e714c43825069990e265c4ca857d19221a7c2f3868b165e1d142d7872514a2367469985730aea13940978c75218e05a429f8d0d28de301a75ec57d0b921bf42be85c90e7e1a2c2d58c870d3e327430686af0e32219442e915f21e2419c2c283bf09c214ec8348c749b0316ac64386a10b021a2c181961f16963af464e48238532321c2be8c910d421a2c18481af1b0245cc2d588231696327430686af28961fbcae951738d260a642be8c91190e360434587050ae6346a6c0c57d27bd0a66643857d192245cc14c963f17110a668b98299053e0ce4643919b15862d2c64e8a512c8636042a08c74ac870b846b785f90bce590c2a393e2ac87294467d816918e945ce14c829f0672) (ReplayFast.packedGroup 6 0xa6a374c1b10e861a84349833302a206c4184819d00fa01ecb1145b983e207d469b44fd810e06c427e929f276a1ba227ec1b10d42160434585b9061613f410181c7057a2df468d44fd8b7225dc04381b11b0a081c27e8d1a8b73021c0d8858120d216e4b0f86e9861234ca2dcd06912ee021c0d881c309fa34cc0e183030d3e15f4345962327f616c620c84e689fb0c24a429622861317bc2f385750ce1021e0d88743010d0b2634f868b09d10afe2be857f09fa0faa11bcd350b06352a043c5ab0bce06c42f780870ce212bc2d581b1010e179c2f786710d3e15fc34595d71301021e402808719161ba416485b1010e1ba46458581038e0c241c288050dd2021c64585810b62071c2be8c810b7216ec11b86a9157247d415f87bd0d421a2c186908f029e1b8c0ce8d2a8b630afc04381b10dd2322c3de85b10dc635b483486cb06e644322d8c1b10afa35d46bf833d20d21b2c1b9963a846f06c434986a1046d0afe0438c8b0afa06c437487bd190216ec2dc88050d261a840aa82c90a5e44c411bc2b9057a43548a0857d19022c94318829f0d5225fc4bd8ab9057e184c8fa821101ba40e44328341067a1ea43d88755046e45943ca81bc85931aa40d886930d420aec15b81fd15722c9419783872c15021e37488050d261a842be860d1ad60a7c0438c9525b621a43a782c903fa16c419742c98afa06c437489911ad6021c89f87bd0d2617bc2fb86a10d321a2c33782c902aa14bc2908085239203bc2409468859315f40d886e91ad6021c64a866f100a183489f87bd05920c2496d88670f121a4c2fc86a10b02362c08f9119065e078c15a963907020dc40b18c6f0a82060288cc60d25b621a43a7829f0b630e1c1d643098d4215f434583092c760cf46b642c98afa32544c886a10b021a2c94f906904060c2c0e3814f057a02146b686e30a5e35fa043c6e91ad61ef42be8991100a1abc306913f0362193435085810d1616c488c82c9253e41a493c82030616071c085814f045e431c8a38087196a35f48cf924d08720f6a164d1191a761ba44028d6b0b5e1ef40d882c9221b15f4b1d910d07090b263de86a10d160c34164814f077e51dc3cf5119900a1ba46b585af0f7a06c40d78583059206bc2be963b03722b14886c2bd271a2efc9d042c98f7a1a842be868b061a58e40a794771a4613741648d2e8d971a4c35082b50576094486a86cb065d35ae6b581b0932326442d7899e9ad716ac2f385ef1ad540be34f868b0a761382374c5ab0bce06c42f786e91ad719c434f857f0d16575c25789818ad215bc8ed46e992ee082419c880503621a7c2be902f12fa26046408c8b0d521b0c6b586e92072423c38d870b0a7656c45ff508f853e1f0281cc29f03620ae415e8b25157247d4434874f071e0ea2374c6a9130225f419c850f0a5e44b437482bd109e4a4c55c502f853e0ce43e0919e9b171a4c2f785f70d3e15f42bf868b09ca139c2a383cf080e140c23e946d0b5e51a26b5c69f0afe1a2c884939702c2056427384e50a8e0f3a6a3c70109cd2e0e34986a113022cfe8a48387150746148cf49778e8606c2411d1f5281250d2402c1b1191a15f464b85af0e86327a3dec6930d4215f42c0833104fe4aa23cfd3bf1a1d1b2e2fc85e704c20ad41d2467f8bf2179c13082b5057643522c9c6cb0b2516566ce85ef0bee1a7c2be857f0d1613846c585210a5e15bc1f58d9708fa364c21b846717bd0b262a08c78853356fc2c241b18afa06c414c86ff0b910a660d882c906920ce414c857d0f7a1c0439f85950b5a2e0c64b92e910ca218c3f987b70cfe542c596467f869215f42d68b830d6618141a683390d3e1a2c33f84e5023e0ba416695d313e919fe39f857d192e0d245c185ef0bee1a7c2bf853b0ad2151c601867f22ba0efc1e78805080e11f461b467f8a760ce408f90811506494416689f48b2b1a2c3de87010e7e18141a4869f0afa16545c18c970d664ba459f8d8510ca1f9c8af8b2d0b0a0efc273908124a244da2cad3d91a8a00dc3de87011b361cfc3028349067217e42f386250f3e351c9a3910d0ca61954200829f055e0ab44bb86af10461894974886510c620b43db85910b2a011c33f4d478e7e1a4c34f883d167e1fbc4158b8f0b221acc365858518c60efc9f38c51a71a141a3cfc6250d161a4c3de87010e7e18141a485ef0bee1a7c2be83d10f3e195441e87ef167e2e3c3598585077e138429d85690a0611f491f4b3f90761d2c41e87ef0d3e1a2c35792050b0a14ec59f479fa7b235143de87010e7e0d2419c85f90bce0a7c15282ab12ee1e7c411ca7710462b623cfc03703661e7a4bbd3d9069217e42f38ac71672208e12f897704c11e7e35982ad054a0abc6cd83f70092189430292e910ca218c8af882d101a1edc2c286530cfe0ec42c981d10f3e1e84964467f8cfe1b2c174814b27211ef61a483390e7e1ef441185310bce1cfc9ec83490bf20a7c152825f04c22c944bbc5ef0d3e1a2c1bf908f24a1208e5bd8c8d25d21f06434874f075d1ef65bd8c8d25d221a43a78ab905560eba164c1b106720a642be88230e8a2d2c3de8c811572189430582c88f7b1ef435582990e8a2d2c41181b1067217bc2fc85e70afa152481c87c1221635ac1558ee7157e44641ce837a8f83179c2a49039169617dc34f857f0d160bf427295b90a1e)) (q (ReplayFast.packedGroup 6 0x1d3c0d8825f134e031c04385ef0bce15fc15b82ff272e0ae433895d70ad20f3c2ca42ff80760ce42f785e7068a0d1c8a38671053e0eba15bc52304bf008406380a70afa4f5c106857d0b9e106403e862f27461a7c2fc85e70d16139c270928d05fe151c12f80c28043029c37f80a706920d341a580c7010e06c42f7869f0bce1a2c15b8d85057219c40108d46856f029c1a4834d0696031c04381b10bde179c6c294050572008c33882b701ee505a15bc07d095202f2041c0c7014e021c0d882b701060d242e285b1082a0fc415c8d84882b103c20a902f1b3a0bc401191ca8b630d241a58159036217bc34f85e70d1616c42e3867100421c0427045c780760ce414f80f5170646922e2c0a70362021c06382b701060d241a5815900761a7c2bf868b0b8a1c0c2d884e100420f3c1f880f50572171c83d804b220e24ec6be8d7b08d2331a2d8c1592396008ca0b82f101ea0fc2041c57d010608349d185cf0c5e4a3417f807d08324f5c34f85f90bce1a2c12f84e10a8e030a041c5ef0d3e179c34580830b620824338856f0ad21382041c0830b634a346c240838bde15fc04182092bae0f3a15bc0c7014e06c42f7857f056e16c431785230d960f3c33f82092bad1b2e2f785e7081e19c412883cd292519fe05382b70b6218bc063803b067206c434985ef0d3e1a842bf868b079e4e04aeb8161053e03d48968b3f226118be2be820d250d16c615b80c7014e06c434f857f0d160d2c1a4834d00420fc415c852308261c0c27ed381079d0fc62f785e725090ae607a825121220ae41be42b7856e148c06380a703620fc407a8251212252ec928838087e317bc34f85e70d1619c42b784e6856f029c15b8703189d0ae692894ba856f029c10684fc818f029c2be80c7056e0fc41a282b905fe16c49fd84fc8b63029c06382b707e20ae417d8523810e361227ec69f0afa1a2c2d885ce8573029c06382b707e20d14043857d057213f49468d850b9e58f420985f70bce11742be8d3b196a35e46be8439152208cc9eb8d5a89fb0ae406382b707e21a84345917e8573029c06382b707e20d1434f85f90bce15f4345826505fa0ae40d885f90bce098415a80c7056e0fc4053867f045e0b840438d451aae45c493d819f0f1a1d6c0e884fd06320e3c6c444fd8d261a841d2833687e3029c04385f90bce35bc9d1917706fa361215bc0c7014e0d242f385f927b245dc0538349010e0df437f8d84818f029c04381b1018e49448279403056e41fc05380870d3e15f43458d33041a1bfc15cc62f0b9d0ade2be807d057258d407684fd1a65031e0538087036215f4063822f056e01f41f884fd8dfe502a1f8c5ef0bce34cca9e80fb0ce10ade11794bb056e0e1417d907f061332b468a82331a1d0ade83f8d1a818f029c2fc85e70b020adc18480c71ade08140e382fb04c50c260ae9476818f029c2fc86a10bce0984063905706de0c644e58ce7032a331a15bc0a7010e17e42f385811a66346c10680c706e60adc0e48260856f021c699866b0361031e0538339010e15f41c28ab9157e2b1c1a4860d0d5e2b1436196050dcd029e2fc85e709fa0c240538d1b018e09841c08d171a2a0e9c15b8d1f137a0d8467a8167155d031e18480a709fa346c1f88cf50a46031c117838124a23454150863b02ce2c6a291c4fd0612346c1f880871a6606c434986a105c20dfc928879906664e34291869f0d161d0cb11862f882616c2291c2e10d261a8404383091a6613f468d83f106fe49443cc8333036219a4041807b00fe148c011808f027e1a4c2f785f70d3e15f42bf848307d2148428145238d261a843cc8333007644fc2f7857d0b0215fc01780d3017a04f4a248bcb05350fc601d913f0d261a842c0857f0d164e74048830d005e0dfc0898c98818f0c240538d1b010e17e435083f107024f241b8925114d2031c68a8cbd064e09c468843f18612029c67a84fd227e06c41f883091a36148c0b389e906e605b44fe45238a76028c1848d1b18ce31ec5b98a39233e0dcc4338bbd0f12550a1f8c5ef0bee1a842f3868b1a5e0f7418683f118ce31ec51c860d0d5e467c2a1886517ea457c255934e87e300ec1f88a570a7e04bc9f08c0c87e300ec2a0853d141e04bc9f043dd971e27a42a08b72866b1b0c6ae42b7ac36343a0dac20103c5031e34986a10afa160419892a9073a078c1008d32814f021c0d888050f7a0c2427e808703621a4c35080a704a219fc19780c706e60d849c681b5232a27a2118d19319ad06d63358cde818f06c405384fd0d95029e1c087bd061213f489f808703621a4c350868b018e0e1418680a706c20cbc0fe90d4814f042c8b494c10bf21a841b88231036a17dc07a9493014e34ca118c10b0462151ca494231a2d206d68e09277041634ca063d25121221ef408981630362265c8b582b9056e0c2427e913f0d261a8434583852c260c3408f93f1066a13b429183f107ba46cc3178231191a26844d28ac71882343c68b8cbd1a5606d4063885f829a4e42118c69f10be08c455c8aaf0c1a1abca8b961d0e3d217e29d85430a8256c45fa42318c2615f442f8c81185e319c6878cad0302108411894fd0f0d217e30986af0e3e219c3c481808c5f4b9431748058cd63612184c3090f7a0544a3b46e9852e0e92184c1b10bde17dc37483090aea1d0c42f917308fa) (ReplayFast.packedGroup 6 0x3142f785f7090232dc22987e511124fe410582010a6a35941388d5081130f44062866d0ebe02bc044879a815f03141e8875f0cda15fc20983cf085e032c3b68761015e1e6e2ba85358afe104c1e785ef0bee17e42408cb708a622243f289c50a6a4fe23afc4130cfd19b620982690f3215d46a882710cfe3592284c57d0a11075e2be857f1a4e103c1a68463079e32b421780330112037c05787630ebe1dac065826903ae1e6468882711a2a1426336905e83af1dcc0218d3307f2075c69584d719ae004c67285091a2e05240fc87568a130c7468882750632347a0ebc3f90f36010c34f868b0a1e470c2728d171986343c0f992b319ca0c6418e8d1f03ae344224ac3d1001a03142f785f70912120424a87e9134a34bc26783d10afe28542848a930b56104c9e68b7985322872284cd2b07a21a4c34f8ce50a1213d45084a938afa285c50a86930d1634cc17f85af14360c7438247e9892a17dc1e885ef018a1224240800d0ada1fa4549852114212a4e2a98a128fd30f44349869f1b32140c2788a10892b0f441fa800d134a063c3f4849492571a7c2bf868b2c820f3a3f4c53b0bee0f442f780c5091212044d285e70afa15fc50a8a170fd2117c1e789ff082610f465c88858b5a16bc50c874314351fa64d2853b0bee0f442f780c5091212041fa80e3008603cc3f48a1315261f9444483cd27f2079421788850afa285c50a869f0d16124c3fe87571256335427281490a6233e450d862f0b5e3432495c4d71256341a549c9ff018614f45a58a1c925710bc1e6849327f21ff40f28757256605346708cf9271a0bf467d47e98bee0f442f780c50902222429d869f0d164e742d9c57309c912562fb85ef018a122424080e3008615f42bf8cf512561fa46728a15142e22249ce899719ae03fc0a18a9308220f3c217801327aa1dd40f285b30fd634cc24a864d0b992a4e29d939e9257038c6568089087a4514057453584020a5a1e3c53d142500361e3800d031e33d2243c0c500df17bc2fb857d0ff100361e38535134a15b406280410afa121c853892b00de103c20896452382042c5498d011a0611a40064a93952605f40c38ca49527061c679492b8bce17dc2bf83cf0aea117a3f2c0410d3e15fc040807f00d601e40af87e5079d121e2fb85ef018a121c2fb85e70afe101c1e7849d08bd14d606289a50bde17dc2be84630a6a1fe624190a68a6b0f1c29a47e5ab621a7c34583cd09ca055ca0b81328a6b269423187e51256135c26e818f001b1a7c34985030bee17bc06284810afa341c6808d031a1213c40718c111826303c29f85410a6a2de49048c19001a1fe45a587370e821dac5498021182a032c30782110c4e4564823492b81e615b49cf815f03391f9623184ad8afa11948538c1c88c715fc20784ac878f03144d285ef0bee15f43f283c7183e02442318483214e30743498c1f0fd21a7c2be89a50bde17dc062809108c6120c853850d125607545a58c5517ba32060af906e98ab17bc2fb80c50906303c60c8541032a33ca60fc9a50bee1a7c2f3857f0d1615b4b2283cf09ca15c422f42998d5e183414c4bdd97ba13c42798cec97bb363c27b8cf08b0b054492443c78fca010c06289a50d2617bc2fb869f0afa335c01a844d0906349c85380e308d6349484683c70a76133c6958503029613c46088c131a361c9460c860d0d5e4814432915f0b0a16b42d99132925715fc0488453243e50f21e3c57d214e349466b844d1a5e05fc6568d1b21221fa467284f729a615f4853908d1a4a335c34f868b09ca14c41e347e9809a044c4cb444d8afe103c1a683cf1a5e11340bf8cac8cff15f433f43c78202050c2bf83cf085e0f1c693857d0fd61fa424a81e50b9e3af240cc69f0afe1a2c20984fc8fcb269426e87e51a5e15d42fb84dd018a17bc2be8483214e307426b869f0d2615f48538503021a01042f3857f1a5e36646c8815709e2420c6088c131256431ca3783cf082636742d78c17069236023f2c7e51dee4e723f2c53b134a135c2f3857d0afe2f74244840f079e533c25590a70fca15d46958d2508de13c46078c11182630542a086050c4a306440c873f182d2f762fb853b134a135c06285ef0bce15f4241845f214e307434f86930afa2694853850317b93076235846f1b192f762be8bdd17aa307c60e8543184a2d2c39b873f0e822a540108c2318420aac316949497bb14fc2a08bd317ba154439b8020934b26942b98d22989f102c15f49a5934a4f0a5e5c04d00a214225c1c04b24552cfe08590c6957f0b849c643db80960f6a4d3c57d0afe58a24d2c56d1a45265e2c0857f007658524c0c1fd050243524bfc28523a925de34f868b0ada13a249dc0f320fd2016076907e8e070834381963c8fb3011c0f6875286171a84345906906164a7a3c6c28527a11b2e12b93c88cff082c33585cc8b8f1f6486c45c58b5e16b459745b18caa165686096208a4720fc1c044a9ac2623f2225c07f033910560768b7c87e333940c38cbc87b700f42c0857f012e043401742ff85fe34921a6c57f08950bfe688858f1a650ae630686af07b6481215bc79f1a65097e8e58547278106c6643919b1711031e20c820b2c45029e2c08c54810f17dc2f3857f279a117c1e74083867a4ca2010c0210e8206c2010c0a7067215f40418c970042327c64691d110ae))) (q (q (ReplayFast.packedGroup 6 0x52469380350afe002c20983cf085e16ac34f857d0d16345407481f50112588c2e686fd0e7a34ac40c84e5080232b4093853b0116343c9da82e1014e344402387530ec21dc405880090251029e68b8d150f320a341d38d1e811717e435085e70d1606bc171830d04c229d414c8a6e8113345c68a8d2719ae05242bf8413079e012c02085f70bce160410082071a22343c9d080891a56133c22f808f005e03fc09493ed0eed02260238d1501d2335c01a850f08022064093913a80df15fc0058413079e012c02085f70bce160426b84dd1a5601bc693845f080203ac047802f021604b40978ce522024ed40a381e50402082c6878d111a2a00dc0cf80e9245101be2bf800b09ba34bc1ed8cf509ae34ac20983cf085e15f4231866900de41b42848cad0b9a349468b8d15024e05f40f2804907ee0534059400b8096022420780f10016022caca8463195a0d3469783db19ea05f426b8d2b0afa01bc005898105fe34cc349868b1a2e1c143718a468117029c044800b0cde34cc1a6869f0d421a2c66b84e5089a577c9d0830d2759002e20780f108c60d340538d0f0d3e1a2c184808b19ae1394226800a8117118c2fc85e7014e09841848d330afa01bc207834d1a5e03c402084d707b6022c67a8d1702b2421417f85371551022669980a71a1e07cc01b804b0082349c201808909ae34ac05a8d151d7a04ac07481250f224acc672810b218e023c184831d1a222afc93d412581d21ff426e8d2f093610bc21e9423195902d60448d27009601042c0857f016a039c656808f005e042c3de8089009615fc2c080411a4e02d40738cad011e00bc0858ce509ae34ac0538d0f130234440cf80ef1a66100c1049099080e349427a87e0816b029c68789811a22067c077808909ae34ac1ed8d331a4e100c0f98037009601042c0857f016a32b4047802f021633940a39228816b344402384d71a5634cc69384031a1e07cc01b80b521fe202409283291a2d04966998d0f1a2200dc05a819f0412426420393cb1a4902d626b8d2b029a345c1049099080e0bfc1e68cf50afa1374697843d02fa281a044cd331a4e100c66b8089195a039c05a81250292052c68b95df1a5504960538d0f130234440cf80471a6607cc01b87530ee204949638cf4824b260468880ef012e48a205acd27011232b40738cd71a66100c0538d0f03e600dc02580410d2617bc2fc85e70afa16043458d151d7a19c41848261156622f455d85c5016a336c6728143056209a4057817f1a5e346c26787250e0a0e14170834f2276078c68840b5995a08c44db408999ae012c02085ef0bce16042bf80eb011e00bc07f80b50292050c0a58d1719ca34ac66d84112bbe33d41e78d151d7a19c42298088816b012c2bf85810082023c01780ff01d6335c6938d33014e343c0f9869f0d421a2c05a80e91a2a2604688819f27a609a4142830b19b633d441f845306fa04943b787750eb61e4c98281bb1a4a08bc20382bf2702497a1bec2e12742346c104881b02a609441a8873d06f9114e0bd943d1a5d0c2e4c086930d420cda05ad4231a66029c68781f3006e349c20180b50eae1ff43a98771009615fc2c08041011e00bc07f8cd7085e114c9cf81292742577c75e849a816b1a7c2bf868b009201146928ce5080e0afc27e40a79a6617dc2f380a7061602d4495845f2792095c68d412b9a2e34cc349868b0a1e1b8c382812a816b02d468b8d33014e1a4c34584d71a561c14371812b20d2346a185cd33016a345c05386930d16133c69587050dc604ac26e830a825717bc2f38ebd0ce22cba05acd6f05f6346a053c04b00821a7c2bf840f069a03c41e780a7040a35bc04281612b61029e2be806f1a4a0fe42318cad0066160468b80b5045e029c0e590971a2a0b8468880e51a360c0c66b844d029204ac3b887d8816b345c0fc857d00de34941fc80490afe103c1e7842f08c632b404584d719ae0c2c22681491a2a02ce072903e811715fc20783cf085e118c656834d1a5e1a7c3458d2b09ca0f6c67a817d011602cc3b188070651002e26b8cd70afe0f3c2178cad008212043ba87650f2602d405980e50016345493295df1a2d120666b804b0bf2179c2be80131ff6339468b82bf02aa4e9c84282ff136907fe18193b483af118c2078509024e32b468a80e50afe0f3c21784d70e06335c68b844d029202d43b1877302560b849da93a0824f1604117961f061102262178d271a66100c2be80e909361ff43b98127002605040a48ce5010a345c15f81ff05fe2912043c3cf0bee179c07d89d280df11d4853400d934a003403789a50aea12b2037c57d08ca429c2378d24801b00344d2808900de34940438486819717bc2fb8482810f15fc0438d2480df15d40374087881e0f3c2be87ba80df03144d285ef0bee15f43fc80c50bde17dc2408a150bee17bc06284810afe26940378413079e032c04385470fc9021e4d284130afa1734444857f079e16ac2fb910127f24384043853b16f1032e06285ef0bf2082c1008d611a9a0a5c13889c480df03142f785f700de12046c9857d0ebd022600680c5134a17bc2fb857d07a212540eb8089019612046cb875f942e221450a40cb8d3e1a2c1a680cb0cdb055c29ac0fb0339032e2b884e4815f050ca33408987a2104c04480df01c202bc2318509196102be2bf8413079e) (ReplayFast.packedGroup 6 0xce4018857111b20e4c317d5e7233d15c616896130672101c2b888b31126212c0558673263515c61c8863505a2584c19c8713080e18443579191150647bc15086c911724e0c456454f807a00fc2a786bd0ae20dcc83245718a9e101c30880310ae22324484863507221abc8f786c122ea243a2b8c4070c2200c48c585c511b221e4a26816911a9153e20386110726153c2b892890ae2153c31a8393080e184438c91ef10d21b043a7862f0e86243a317c61b007600fc10f8261053e53122b8c6af0d6223ba2a7c393080e184401888c70d6223648cf90db10ba236c81d850d217218cc46688d50aa25694467450d806200f402086c10d92237c9f388ce880f00c4286862f080e232c4738391123618343588031119618d48cf91ef10ba1b04364903b0ae2153c48b45c38c72170a317c50d0b6700f402088f512e2183431785b30d821b2459793e7128d18be018839111b916ce358803111ba18d48f7450d8a1a00c42d984071196246c45583910d5e18341648373251223fa2e2c2152c5916ce286803100e201d449088bb058e00fc4b886af079a00c446e90712346242a286c0310b66171446e89710d5e466448582d12c260a841c8850c8b8b00c42e282d12c260ce420388cb12360a841c88a828b8b171420388fe8b8b184c109962f006200ec02088cb231653444358633119916ce2d985c5080e239a2e2c0310b8a101c46545c58d62101c411891a8b6700c446e88f504224164150940d12e115c620389228acf1aa435888f88a9f153c363956a8a9f15642b08957223a24b2286c3391505142e31386548a1308941ce930889fb189c86544f5a3421c72267c21b286512b62a487c2815f011405742f18e520bc42af893c89530e147094495807a010425d852109cd121e4bc85bd132512062ac895c88c715444ae40a58e520292229c6ab007a0104271853b0a92246449285510c1a1c7c48b855510ca12ec48a882d09ce5694343891f2c02140a227c04522a5113692882d721de078436d84ea881f249c01e803b0082151c271856f08ad101e2a39196806301cc038807500ee00c21ecc1b91c250f36306860712e10f267648e0b02f23d321e1c18b1cb10f0601e80410d7a584c1bec6a309d10d3e343869509d10d3616691e886533b2ca9a8f4e857f0e0416442b7928615444a941b3922e154448c41218af220bc3d191b4814b02940904177a3a61baa090c93d0ab624b2052c0a50aa2153c49b40a5929a15544944031856e021401e803b006200fc02094db0602505c15f817705e215642ab8877126e43bc9f3852109760c2c27385470d7a249c0b7889f11fa173c4be816713223dac6fd8ebb1eaa3dcc1e083c3015202940a58121036e06cc3a3430b807a0104184c52109c50bc62ac8553129905dea6d896505e20d4c1cc8177111a0674ab142f1920605bc92842bf856e0214a6d8387057e25942af8561127a24b4877895705e225848c8895285e300f48e742c98d7a0b3cab842bf857e0adc0428559073a0e1c01e804129b6244c2a9816d129a1b7429091cf21ee139c27189a306320c94353853b23ce0b3425442bf856e0214a6d82bf0ab2157c25d893c857f25942a984bb12990adea6d804d00a20adc4b485530a16253a15bc051009a142c2af8559127d07ce100840d0b3a17320ebc407258904b61c9838b15d904ae387871306fd049e26384d90d49049612191fa80bf11bc235902280b7017c02d80bb825a002202dc05f00b600241df869f0d16159c273405f80b6055c06e819c80b7016c06e86930d42049c092805f0012016c05d8d1501c232f401182f101ba02f41df85e726424aaa05dc0230176346a02fc05b19ea017c1f8412580b600241df857d0b0204ac69381d7132e017c0278051197a038468a9279024a0adc17f896c83af002402d812b1a4e113c086812d877e0b22095c0dd01c603a465e8d1512fe0c2a093cd2701c603a465e8d15130204aa02fc03b0b0215fc5c1405b825a039406f80e700120efc2fb85e70afa016c093805f0ae2269c2b18ce5197a34546928d2f024a260427b843f05fe11845f2405f81ce017a093c05f0d261a7c2b88cbd024e143202fc5731a4d016e349869f0a0e04b407280df00120efc34f868b03ae07cc02f830900b60afc6724309801215f46958ccf1ad215ac092898117ba36646a9843f17c9017e00483bf0bee179c2b4846080b7039406f805b00be00241848cbd1a2a34940928981076213d417f92cd07b10c2600483bf0d3e1a2c15fc56b09c107ce0eb812d01be039c2f785f719de333423e81f2846300241df93c283e703740c5914b1a05075e09680df01ce00241df869f0d16269c6778ccd0316340c1ed84e6825b04b46568009077e25da0cfd3c5001104b6652812d196e038c65083db031632aa096ccad0ad600241df869f0d1615c4270412b8f1a0cda093c4750afa15fc3f14125882e142205ac0ef12fd02ce6cd81f31a8102c60fc81f31ae6330c69f40a7809a2cfa045c401092644d428b40898d5647c2043c43d079101be0f290d522e1003634986a10afa16040f1828d0661002e6838d0d0dc633e2004c9a5001215b4005869f0d1616ca005c4dd16fa15fc03e8086801300344d2869f0d1632f4005841300de19fc0448009069a075c27240898dfe18ba004c9a5001a32f40378cd71a2e)) (q (ReplayFast.packedGroup 6 0x1c403b843508c610bc25980150062035c01f848b04de14342a7c0c91d09143621a850d006201c401e8075058e0a9476c450d861610d4018807100ea0b8c28682c7054a3faa286c50d086a0294018807300e201d41638351054a25e437f8583200d143621a803100e2010403a82c7054a4002137c60906161c1c358826f0e3111c601d80411d4a10fc6d8426f8916182431b841d00e201dc21a8463085e12cc26880150062035c185801900ea219442e87f7101a195c32985ab04de11c466583d12b0e168c13581e31d1109be2458609007a00fc139826f04e2561c6a78d8719ba34f418b82e31ae11346041843509a1118e041843508c613464ca80a5134600c4472830b054a557c97444ad873e0dfa231c463095a134439c8031054a237a27ac6072afd134618586df095a118c21a807300ea0a9419e8351006201cc038807500ee06742e98f7911b112b6231829f061610d4052803113261ce459784ad150e0cf445d84d1121608ec49095e70e1513461858435014a264c358803111ba00ec01f93ef262a180c308853b04c2564c49044ad886a00c41c788dc8953064c7884463886a02942318993006223840388075058e191c18580730076005402080d3071e1ce4a5283511336249419e86091fd2386c21c952e88c71ce4231448185c63dda231c30b006210d43238463165e237419e932921c6242a231c30b0d6200c4974886310d220043a7846311be0cf4a8683a911b60e1ca72446386164ba442e906727ea542c185833d2946243a185c30b11d2155c476430b861623ac2a988ec8617020c47e843511ea00c446382a50c56029447d87390616569447c85670a7623cc5bb90c288c30dfca6e4435886a020c39d88fc886b01cc03a874306a21cec21a445d896e14e221ac083133e25f4052808313460cf401888e5086a467c462885d0c36419c9fa891308ba0a7c1c78a8288bb00ec01f919c88a71b5c1cf9162886b00c401f822f054206e48b48fd086f300c454382a511450bc61f391e285930b5c19b42bf807a00ec82840a5895a029202fc05f1d4a119c751422d8d7a4c9a052c083006201c401e803b00ea01dc39b874111ca25f44cf889f132a0b1c2e982a50b7a389c76f854902fe4022041c2bf014a020c17884810d8210d443a874f0722114c164822d06f2441445d42c988a61204018807100ea020c16380a505e200fc86688bb2af20b2447a4453890200c4038807501060b1c05282f1007e51442298909219a22ccabc82c911dd114e178848128a20e44360843510ea1d3c0528083277623bc1bc9525116510d6ab582f085930dd4164422d8d82020c178890b045a23d2052c0a50106264c17882a507221ca43a2803d00820eb43e8903b21761b249f3894a880f10f4800422d859a4a92090d56b10ea1d3c15094c481070bc41c8808302421b04116412185e2020c1c88121045b55ac43a874f2209048609080a5045a45ec4cd422d8d8e1cf430b870f02420bc41c88083042208bc31a8031002a00644ba898911f2183c2be863905920dd4487822d290e4a9a090c083045e00c48b482f105420e441088635014a1c2401f9579080e1b1c21a870f0c2e1cf44ba89890c1e1d440dc857d0c7204844878fd31faa106c1af8600886b266c4c68979231e50d40e787a30f5a4592203c2f1010655e4052956b10e61ea4a1a89790e7a25d2041c407014a0bc421a87411186266ca6e861b053e4f3c164821f11f6020c4884435880e029439e88c329ba186c9e7866b0cde10d410f8910886b1cf4052917b05e208541cb8635014a0b349fa92a50f921afc36387b11f2e2632203c0a50e82230c20387431335101e30d82f1014a00ec01f86c1080e244410f837304c223ec1c8956b053e0cf489744078d820bc40528397042a559c43787c506b2059444e42f1880e0bc401880a511c2236446e8379114610d41ba88c9071a2a1c989917511bd10d616482f086f300c4038807506f20b1ca6e42f180620bc446e8407814a00c43a088e085e300c446380310c9a01c403a82c70062029447088d50a1a189c0398071007600fc03a807705e2228c30f90cd10f60984464820f25f90bc601888d90d66460439f88de856f1884303803b007e010412e94e1053e118422e853b09121fb4acb423b806201c401d803f00ea188410f82c704c106ce1cb85c4814b06cc178823b092a02920d9c23b092a0bc42a381b284770bc435a823b0a8e13444918453123508ee35a86a7047600f402084e30616143c15b9620814b00ec02081b32c66029215bc23b10c6200420386c126b20ada203c46312910bc611d82f1080e1a9cacb92470951101e178823b0c0e101c2a884352b2e12a62a1888c886b1aa427a895c880f125449e853d0e390bc615f855910ba40ec01888d52ae6257215fc03d00824f9c178423b847616cc11d86bd092a251c2a8895884770afc2a78407006208ec46388a311b206e401888a30e2a00ec01f84a910f108ee2a7823b1166467c42e903b086a22b42a888ae886b00f402093e72ae6230211dc2bf007a010411d88ef20b2217481d956b0d821b244ba93e7128508ee1088635080e1c24039807100ea01dc8cf881310ca457c11d80ab086a413443e423ba33e21943d48407042218d43848813083e184411d81b911d90afe2a785710e2a0afa2b8c2d12c26) (q (ReplayFast.packedGroup 6 0x5486e4425802a1092162c015058918de00a90848c5f005483d402f802a00ba042c0150109185e3898170880f185c20390050872400a203c43f080d185e7128e21086e387a2e2c9af0b67155c4d9459b9fea3fcc2348e8a8b330d841bf42dd802a1a7416f82dd043e48ba2c9c6490c82078a2c7c5850b0712ec85045718c222a022b3c60528c1153e35593408a4b186cac8450d8e264832275c5f32841079e0f392b889a31aa464443158d560c52259c0f10b3501c62158070889b0e7422643c583ce0f1224ac54b2919121e35e921488e31af4746430f8d7a0c3a231c6bd10fd0e561ca92ec88c31af48eb44358c963fc2207c1ef0f1d0f36355882487831ab48c043798d824a6218ac6c128710c3601c91d886171af418842e58d924c0a163c2d70e260cdc19784eb022e0c542fc8370822f0cdc197811728a50b0e1ba904e857f12ec29280a4856f38347e384391f7509d62a1912284e712748a1847f25aa4bd2138c259048a0a2201ec01500a20f9c86e803c84df0e041c2836304db1af4186423b859e08ea132c53702fa10f4501423b8dba491200cc01914a631dc29f8c08803300642a1853d1469089e01980df0e9106e625d86cf22c1035e03e807b0ba1034636086c718d5029635a84e4810700d40198db880ef16bc318859280eb025c42d40738c42088405b826080e3089c06880a080c31f2c890874d10d214e42eb871c80bf0e7431f803f844a0a5201ec3e70efa0fac2cc848280770cc413f833280630054026914e8033282c2a08bf0802f17942fa8264802b00ec018801700320b3cb098339002a18bc46c4015802a00c400b838b1191005e01e873b002d00f601d8019079a45d401f803d165e57ac44c816912b100f601e803f803245d401d83cd002a242c48792db12122194406944e807b0a941c4803b042a00641e6803d0e3a1c6429d86792b82419c3e883a906720f0201ec01910ba21a4833874f06aa0ea416583392c25005e01d80170c22020c01888e5002a244c1c4807300e201d403b91310d5e227c2a1910f02d2259200bc083081d005601d80190d7a020c018807300e200f401f807500ee0b44832961306e60ce400a88e5118a227c30982a112ca150489886af0f821c7a00ac0a5003201c403986bd007a00fc832819d00c200c41b99169002e005402f40a58dae0e7c9fb8015006201c4069806100321af401e803f20ca0dcc8b4807300ea01dc43d8887071e1bc2030c0190d7a00f401f906506e61cec0188a8706f222ea02fc16f057d00ee0528083134600ec39d89928077029401888e1054a02944bc860500622384315864d00321af401d899b0d56121c16796130672125499e86c5129500ee8ba8019814a00c40388015007e01d421a830b08c6035c00c82c7007623844c98935124a017c1528979118606e40648e8080770064030891b0032018421a8921007613442de87391245018601d843509a2017c03088bb116616f439c88c080c300ec018843509a2018446e88d90b7a1ce446f406186160184151821108c64ba4432940f0f62488c497406180be00c40388075086a0b1c18580a5007e25c4543838500c100ee21a8019061600ec11d892100be22ec8be8970847700ec00c830b014a0104492805f118645f44bc405f806201c403a8435058e029411d846080832f14974403b806210d400c84630616029447088dd119a232c358862926ee228c11d837f056d006e7498fff04ea3f8a00cc4630062006446684351262029449a84d106164ba4432880d0e7224cca27892e803300c421a826d11ba122c038807708c610bc25984d1061601cc01e803f008201d400c879d00363f6c77a82e3201e0d4437f831729d1006e26880190f3a00c421a826d11ba122c31480a511c21844038807708c610bc259801501ae0c2c01f803b10ca203432985ab003653a47428327032a3c9201dc61125cd006e018826e803300c421a826d11ba122c314830b00e201dc231842f0966005406b80190036010403a81e307d2236c02f803b08de00c421a826d11ba122c31480a511c2184418586b100e201dc231842f0966005406b84711d121c7c2c793648077029401888e10c221ac401d803f1c7e3f7421f871f10ca2034329826f8b062362136c26f0c2a084420e84d1061610d4052803104da122c4c9870720b2219443494fd0e9e26143ce83870e722cbc19e8a87075109b60388435006201d413682c300ee118c21784b3002a035c185803b04e6153c11982711b6109ce30a821100e210d4018807504da0b0c31b841d00ee118c21784b30616029401e803f1ace3b647eb8d6305ca20c4a5e883b10ca195c38c899284df09b421a80a5117609bc4614271807a00ec01f8dc71c2a3884171827304e23862136c26d0a1a0e1c064807100ee10d4231842f0966134400a803101ae00ec00d80410f3a0fa402f843908ce36ba286c50d086a09b405289930c220c2c9f7890b01920054038803108c6035c21a80750ace0b1c21a801500e200c423180d700e600f401d94dd11320d840ce8f688acf00ec0208e9b087236b2136c435014a14344c9861106161ac4383863700e201dc231842f0966134400a803101ae01d40648ccb08e2448c432885d2a52563c163890b1d1e0e7c1368e9e8a9f10d4038807708c610bc25980150062035c01f854e8a1b) (ReplayFast.packedGroup 6 0x4cb21f9c58327e10f5e1f983b108d24ffc1eb87a10ed11fa6986936285cb0b3435882e48fcb1af490742b987120ae221fcfb7087e38223f0c1791d891f7607780848fb3011c3ac47cd809a013c19647c3809e080404241a98352072a16fc36905be05ba253c4a7094202123ddc5590ac2284a0b9c6cf02e51eb653e816713550a2e14591bb0c011eae19e8f3f27251e8e35e82d106ea1d722c8c5910f462ae22c8c739156a1cec55987bb156216d436187c10e6e2adc45888b50f5a2194431882d101a200436b93f7152e18a4a8995a70f5616423ddc7bb154d1f06553839f14fe05b41cf8a7f0e6e2adc39c8ab50d521cec919871910ba419ca8083a314c11eee2ab8a972b4a154c54f4359842a0e5c1ac47b9859a0d523d6d23325b51eae32692330d52195432986e50dce0abc0f483f510bd1e9e35284e1077e00223d1c559154d13be362882b100248f42c884ef0dc91e6e086816e8f331aac3f788010b0e1b9c0d7833926911e4e217822f1ef649ac70944338c4e084c155838d0e56077c953883908651e4642e871c8f1f1914112839d03c249442269111012e0a723c6c21325451e1e103820d04d91cf61c690b920aa469a39ac6dd0db64112123c2fd271904e607b8247012604e2359c11f09c91626167934886af1a0c1ab434d948e286c51490ef13a1077e1098627055655eca2f400b8aae16241a681df0aa61cd400590e30c8e1cdc61a400b93ea05b44fa873b29b6002c359873716564eec64747358e6e315a359c7371701002e36b90f70a421cec36f8711047617bc0b885c90e660c6400545898e720d340ef873719250d360ef94db0aae0d3439d8739165230cc597864721c60a944fa94d5148d0d3639d85570aa6077ca6d858918262c1c1a68c528b13536c25d858921c617bc32387dd185208b461885bd00822d5a2c4c9f50d520e2c2c48b27042a0bb4522458982da1aa430396212bd62174407854113990d36323834d21c627d21a6c6072bd614dc11a41df869a16242a981de8baf46ac9e9955a85db05a42a0907883bf583c3ce81df05d9162e20f92470a7a4dfa0efd0d707ca568c26181df064e1414334856f23ed0bb639d87390f3a0e1c32090e329b61b5c176858b15be0a9432090e30e722ebc35494db15be18ac2eb8b930a7a430c2de8ba88baf2b7c3158547093a52945d493d329bd162e30383d516164b6c42e880f0a82271a176cbad161205b41768541144d16261a685530e6e1cec2c495a518b5162639c87370c82438ca6d85892b4a2ec462f8b0d27762d922c4c7370c82438c2be94db0e221624152858b29aa5694515458b84762ec22c4c23b16190d36320834d21c615f4a6d85530aae1c4439b87390e76306457f8c3b174630f49dd823b16b90d363ce83870c82438c2be94db0e22154c2ab834d17322b7439c873b17422e7c11d938f16750d362be86d70e2205b42c48af50e721cec57e8afb0d5208ec303834d159516260b686412a020f548908869233e1cec61543d5842a18ac152860704ee1f2443295c10cf258821cac1fb2a290bb6a80912100c221a43cd42b9875a459c41b42358c0e1c740c2c8690e9e0e5202cc2a32915000611a82b90002162202bc61105d90006000874312de225c02b85412b99015e01b80390c1a1e42000c6070002207442e87931122000e2a0871c8003061439c80010aa2000a000c00100071e644bd4001a07600e400490d900020e342d6890726a62502000c7ff2076000c000805900ae1b1c2aa85512ad6210441a83d5260207422c4c2350f3225422b8c38d217221bc3e2874b0e3619e44364443891615c215cc23512b6226c2a089730c1a1e3c9024235830a110c39f895b0e822cbc2c488bf055600cc01b82350f4e1fbc15c89728b131524aee847b0e6e226c48688f7133a0e343e68c708887110c4cc42b98c0a0ae2221c739134215644af42ed806600e420f853d08850bae01b8035114a22c445486b3059a0bac2c542b9806e00e42d68588830b25540c282b913160bb49ab891d0a7e2252176c2b91316061429d82ed11e20dd423d89f5112a22dc0b487370e82263c4c1838d24490bb615c898b0f460ae44c58037006a175c176833d0f19175e3dc915f12d60ae44c5858b0c0a1e1a0c2c1851129162e01b80390d66162a1adc54908f5061601980350e6a17642eb873d13ea05a40c2878321e2419c29c868306b51cf639a82b913161cf445b860b0f0f1d044c1473d8e7a263c2a889450572262c01c800926a11cf615c920b13151cd63c386770572262c01980390e6a247420f84430fe21fd487887ab0a7256840b189f50e7a23c43d1c6ad0f1b1cfc4c3473d8572262c01b837529520b4445b836f041e414a39ac6730572262c9ab854d12d61acc35588f1130e0dd423d873d0e6a27d445b8983131e084c31392fc8f0f00cc01b8039006a059c0c2878722be1e323cdc6770e351e66306919f0f1f45443c942b992aa1e3c01c8037057225aa3c9c03700721e46357858a8f1f150444a478d8b1625aa053c14702963ab200ac015014d1dde00a8a7a8ee70054ad84771802a48ba3b7c01529051db600a92b084470054111475f802a3ca23a9c01515f11d4600a8fe68e9300548964747802a47fa384c01523f91c0e00a929c8de3005494146eb802a47121dec015077919be00a88328cd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e39b85330ade15cc00984d9098e02b412880db112608b206dc13321060dfc087836b11260d72056c013098e1934056830301b608b42f385f904c1036e009864d015a136426382f720ea17242b7852f07da04bc17e85730a6608bc3888253045a16042f786930e6604fc13f889100120bfc65e8d271a4a0f5c65640ad898e13642b985330266420c1bf8023021e493c1b5907506ba036c9d485c9149a334c0c78d0c802702ec009825b015a101c1778373017614bc3888175105e0c320bac6bd0ae614cc27492ab097e03f40488174880f15bc388837f23e61b5c871949f05ae17cc96183f9a5a61162056c0ad0026092412d80bb0a5e1c4432683f90da6190430091e109d50fe632685c8815b004c12b82d50a5e004c12d824904b202ec388837f015a131426a830d0e5a4172186c24908aa0fe212cc71129d2168c3b5859e815b004c1bf825704b60944a4f852f07da0d3c955837d017615cc2b788b301221ccc2f98459017a03742db85bf26d621b443e8149015a19447de8fc3086e0c32056cf8b1f2239c4240846f0a9d004e297864d002650dc00980bb0a660964180837305f602b41fac4c504590cbe310845e815b15cc2b786bd09d212fc29788250b460b8429985bf02e20cbc09f88790ca221f47a8817b01590cbe22b9473080e3e4451d8a0a86030dfc1a8821f21c6081445a4259802602ec2b9852f0a6644241048373045a1f7425f817101fb04fc1e1409b8ae60f0a009c013065e1cbc39880bb0ae614bc2b785330e220fd412282590c0222bc3b481c3097a131422b842d013603f418043f5915e0b56167826c8483039443c83f5112e1944a394013865e1cc400980bb0ae614bc29987110496094c1208601115e02ec35e826d04660b54169837d2826109402583c2916f21e44448651112d22d62f28260865f0cbc26280bb045a22be0098363a93e0dfa197c01306fa0d3c39985f506e20dfc13681c10386164c19740138a5e004c2f282590c4240c42cc836104da532c1e7837c802702ec297864d06c60df41a788b30f3a004c37e88ae91671c442cc873106c209b43b4809d02e9004e1b1834f0ade15cc29785330f3a1ccc2fa88b327fa0acc009454f8a9e2d6a459c34f06fa09840b8837306220cba457c79d20b6518c1304363898a02ec38888af06c61b5c96940138cb652aca5694b302fe004a458c17f1bfd22be05d822d06fd225e2df88971f9a05fc70748ad8ca2406a455c39f24b5226e15582a514b120fe2f5951e8a9f19345bb85bd16e90ae615282b882ef0a9441f854f02ee22aa08ac115065d1bf637e889a8a9f2cd457f8b23161a153c59544fb89f63b0a455c83f15a22b2c569854f1599120675f84811f0922a63288f86914b181c3058a8e9147181c9b292e8913f2f0ca508c7e913b3c84003c43d000d226e20c90fc913300d401c80331b89225e07283f4856703bc3ee82b301a60364013809b112b0fac5da40878cd211f2009c013010d001e27b8006912719342be85c91d79224614287bd10a5217e02380451e1d039642f80e901ca3822057c0df1122004c7e48f9903f202ba448c0871d8d223601a8037006636ea444cf89032e3c42443c18b1e351d8e04b848286fb1a3c1be465b8ec639e22dbc64d0b92196c2db8f9e910b536c9e9418983123d1243ecf8f0ca23f32425c5bf2116426c42580ae90f7191c43bc48308fe10a41f54765808a1d923fcc6070b7a20d22dfc8771d8d01b6036876c892f1fe424b43f587ea16fa43ccf1b03163d2a1fcc3bf0012096c12494130c010d76388872f06ba1a921fac3f51f7e3c6c76383f91f9120be39692d287eb19441fa47f981d220ba2e8c20b0ba10fd63fc83f51f8521de75f86511d99212e24487f90ca2212a436cf850ca23e7a3b5c3b907cd089e113876b255d02be84580af1e3521ae0eb83b321251d9602480471e4d196e0f881f91ef9013e02781fd010913ee7c982e31ef5021e0438ecb0106392c7538db91d82196c766408781c6392a009c48901be13ec00987750eca21b44358f9d1c02021c739486d9f9a39fc0438e0e89f7122406f84fb1cb117060218e5e8827104c0eb845a8b7f3afc7bf8f9103da212a2dbc5c10b7e16dc63e47dd80961f72435c40303f202ba42fcdff01ce3e3206fc0df01ce038c6d240df9c12037c73c45458a6e151242dce4b031e3aba425cf8d1f223c4420180ae8ec7065478d44fb808600d46e78f211e3e3c4c27d81490ec5196e0438403008a05140fc914c892f4a3c24b8e8e8cb339c40ca8f108bab196c2ea8658907f2bf42ab8b168b63181c35485b0906f0aac1528a5e906b467c357929090671a54b078c83058920c60e082c4905f038473c45d18ba2583c04242338e2204fc397930c815b08cc0568ecc846703a47e440ad9efa3c8470781ef046602b405743f987f202ba412d1eb07ce0eec27447c185561f020a1c14b02863c72411c55314b91fe676680af1e41127e30c849e8ec71fe43b1481b8d3a1a4419848198d361a44409c15102be141a0fbc813103207dc0f48fe49033204c7ef81ed1fd9204e0f581f903ea3f8a3fcc1f92a6d05de354833d02ee4b6a3fbce751e8a061c78a47f5a30e3b0a1e1c7f5031e0f0a3face61032a3bfa3f8c2130c26589c1aa47a18d7a15f436d92ca8ed31af4abb45838296053476044699fc2) (ReplayFast.packedGroup 6 0x51940b8400780ca1cc42b280130e6e02ec29987110c9a090c003813f0052008ca6d91bf01ad001ea6d85650ae6004c39b8385047e019412187310c9a15bc3888177000e3e9a121c38528c905de05d9429004e00b41dc80d78c4655ba032c5650ae6004c39b8385047e229429785330c9a14c42b7850f0f3a09fc06b806523e642bc885863729b651940f28171116e04fc00282ef02ed035e009864d0416035a003cfab1c063e940038f1484833d147d582651c05035e2b985310ade004c39b83850a5e14cc3ce864d04821bf406b87c3239a090a126c5e70bee1162121c30709f6226c7c34241849a3eb2105d4db058107de1b0838082eb0b3c84a41158ea24252057cf2103163d4201dc2532319004e2b28012802f055401d40138e22004c323856f0a5e005c26c84c709ae02bcb1893b1284621ec241857d0da641d43a980ac815f005c26384d90e2204540ba857d0da641d405780ad05e616220bac1150026005c29984c70a5e15bc43d81f702ea2ed41f5802b045a04ca08ac533002e131c9f884d709b2004c39b85310a5e15bc2b98711038621ec0fb80cd0e5e0acc08a40cd819a049a0fbc57f0bee225208ac1150c8e1ccc34b804f05fa0dcc181883f176a0faca65864d0b924dac20386511111070e388857d0da641d4066c2f70159005e0098017019a2214a7340cd802e004c298852f0ade191c32693b1284621ec23f84830da60f8421580bd01ea033496e95e9280e069c16293610d7a56e2066c017002615bc3239423090610ac05e807b0a5e14c432682570ba615bc297887b0f3a1b4c3238483280e504c1be831704da1cdc25640178026005c31094ce802f14bc2b78533002615cc121801702ea2ed406686d3208a0d3a066c64d0a6614bc2988175176a070c9fb80cd027e00ac193877c8387070caf4825c8387082c3ee40cd82ea2ed402586470e2219340eb837d03ee1af418781c309d2472404280cd106507de11f81f70fba44249e341f784ba0c44a7483d682eb11e40ba835c802f02ec39b8533002607dc09f80170d0e00ea00bc6470e224c3435e801683ef1b5c12180bb0e6e14c4297856f0026191c388864d03ee17241208bb5048a0f849b8837f265a4b641be826c848311e48f141f780264fdc12180bb0e6e1c440fb85a307c2501c138937106fe1af4adc86a3062e09b20fbc01327ee1cdc297856f0e2207dc5da904506fa09648e441f78486012c297856f0a66004c2b9847903ee0acc41f41f7885602ec39b871103ee0dfc418876883ef15bc12593f70e6e14c4299837306c20c4418081f70481090e00985310a5e15bc323864d10f611fc24186d32c1e1e74215824329c257a4a0381a7062e19a41628327115605c43c042438ade14bc009887b0e6e14c412142598d7a12b2121c647090610ac2ff960f0c9a090c35e875320ea0b1441982d8848712b43ce4175976a11fca7082030fb904562119444802714c400940db9f1e22c475f408d86060982027d08306d60dfa00bd0e306fd004e0468013002e1364388804f2556097406d86d7015d036e2f385f904c502be0ad90a505f2049a046c01702b6131c26c808d213a41d2046c52f0ade005c0ad82b3009f15cc00b801327e20f0c9a6817080771c4409f86d72619005e00b85730a5e15bc29980bb0026193401d804f01b6478c41291eb07ce1a34013802b077204fc046807b01ba0b7c2e980af1095023604680bc81b700ec955804f002e15cc2b780130c9a172405c82ef01b502e632685c9015f0934178404f8076090c326852f0a2a095412c80170e6e15cc29980bb00263eb444f804f25560f0a027c0f5009e0a7c0268749015e40c41c381750d4e43acb1040af8e5a1cc408a813e807715cc297856f0a66004c326823f00761b4c32091e3104a47ac1f386bd005600b49b0813f04ba145488494e903fa1f74057403b8ae6004c11f856f0a66193413f85c905de096c12e80b905fe00ec03d8305027d101e7a88e0f1f9209947e642ff847e0c3201dc0bb0075096e297856f0a660acc05cc573002608fc177864d0b92005c06d406d869e1cca01dc13f005212fc11681c8802f14cc009801700da4ff401d852f0176096c05c840725ba111c1be834f05fe08140fd8332880f42f40b8425b8026005c01d92c30a5e15cc2b7825a85bf08b48f9425b849a193403d85d31f5909367c386511f4d01b604885f50e620b7c0b8403b802e14bc29980bb00261c4432680f5049a090c12a804f0ba24b0c12c806d27fa11541be834f061e06b4884803a80db03d496180910ade1c442f9872d0c92023485892d3079601b200bc52f0026193400b934d04b5005e00980170ae6097432686fd047e0f5e1778fac86bb17ac910430d9c1e3f247e6889d1f850bfe77b8084849f1794ac240178a5e193400b91e3219e0f9a11fce03296e3b0a00bc56f0176005c11f8457098a08b41019415039108fe00b8203049e02ec38882ff047e1c4404e90d085ff1cc40b894152402072200bc52f0c9a416c39b85730ade14cc009801729c20cbc9fe82ff061a433c1e7430d86fa0d3c1878733221202d405742ff9f5a227c7d580190a8616f42da8bf685df193417742f18b7e3d440bd8fcc85df28ec51f427f88160fb212dd4cb05e109161229210846705e4704417582aa08ca06dcf51031e39fa056c15b22d9)) (q (ReplayFast.packedGroup 6 0x12ac30c845e91632c3c5f69545154922be1c891049043208492c924b151922ae5b08be118922c0c35885432ac11e9e35a87a690fb21f418048a58d9247ba44fc6a9171a1ac464f489d81ce019a151c60b0546084411c4897a6625512426c84d2a19195e99586570146106cae24397842a0e5c95341778c7a56eca118176912b1aa43724061ab360e340308851215a0d5a449c6c12acd2246ad393672c41221e80a84f31e61221696d8bb890fb15a411943d587120f5243dd47b294d211635688448bc313cc2788f3a86af0d5c2f04879896a1ace35982e890db190ca444359872e0d62425c4bd24310cdea408336906b12dcad047538d261d4a419d423107d20c68cf87190c261642417c2a50b6a16c2412d61710b9175624485d48fe30efc21947ed844a56723f0c3010e4a1fd23eec377193515362a680648f9b3d1c3f08e0485a70dfc1c082d3038209b23e1cec11c0205e47a14359aace41541ac42278086089a3e0c2d726f91e9e162935c8f1b1cb41bf47818be205de2fd8482809f013c04681768edf3d140c58f148ddf1bbc7a381971dfd10fe3e6843e8edb050c764476b85ae1d1c1b84769aab24392102c20506591d8e01a80331b811d4e34586a10d3e1e9a3a8c3b32659045624394cb02291d2634586930e0906360c68e728e5f17ac2f986708e5b1b4422d46fd84f60e92190c4b3004e0c8237bc24f22791bbe0c581911e2d06367a1818d1f29054e37786f702a650b2230c5bd08c1026e04d8fb289bf380c0be8f4488a3051c37e43b7876e4eca07bc0f708a2137a37ec14d1e2511468fd84508d131a2434887048d2f1a5427041db8d0e076a32fc6f50dda1a9231bc07d2b95188e0f0832c88b71af496541ad835a116a26ac61309a9180e99693b30ce11746167834924761b44ac545c58c0e189c3c645bf8c261e322dbc7c50e961fc210ec21d005d16a6a9686d10d6e45522d1c6b52431099632f82648b3f186c86f4095a792030426f80950905156e7798f6702f238ea2a7c3911e7e55aa27dc45f0cbe1802275c6c1071a0b34ad9904285930b5c198816123e64e5c31b82c884cb1994300401f803e0074025804d02de099215ec04b00a211fa15dc2bb057a0212274c6192ad113661c495c089ab18342c844d38c0a4cf213ed1b904f909ee13d82870c0113160c78e76895b19a4a7944a9884646e2240ccf7031e32fa234ccf703223482223c11324c510fe3b68330860f0c1c328888685bb1a8416e41178d46045a219c60d106901663058058885b1824219442b8dae22aa212c20708d1102e31e95c684ef18ac13b4407808a2dfa1fcc3992bdd0fd63128a7887e31b643b743e19f1212a4738412d871e04b21ebc38b2bc106b610381ac87733be47b681791c810df605c846b05f10db63549620869f373c0bf8ea6865336940bf8e4a86474aac9e994232792108c91a430fa8da0c3c2aa8551182d0c3e611855b18910ade85d90bf0a150a1614282b6861b508cb1893c8850b0a1421f43079e823d443288f4a860b0a941558a5c84ff3b0c13f8faa86030ca41808de902fe3aba180c17d02f636e217fc6050c16164217cce551b6605e4736425b82f6096a17acf4f03163c7a179cde90316373a178c0f123a90b7e1c0837f04ae09b2163c6070fda5882119cf4b04663b1a159c47102e10a1621e84371c0d09fe0bd8f4484cb0fc467a425b82fe37ba12cc62104c5090e1429048848304cc087804e84170944a4941c39e8239c40c38f1082ef0db41c040b99df6390c0bc8f6e80270bd48f640078026001c32390e302e101b6a0a8ef7002f05bc334876280271cdc009864d0416004c003856f00da15942b986470c9a02e41c080172286533c22b8603077e135426290450f3a41d40bb85ab1f0e536c56088350f8105de82286d30646500200bc5730026001c2b7806d01720e042b2801682b7167419940b9a946001a04dcf1f032639f2036d3c90c8e120c8d4842b01810196211861d08bd001e0038065283e01949f88013000e4f2404d4065817201b403240b98a5e001c3268531002602e40ad924123c601ec939942882b702e42b98013000e4f242d194290056056a05cc06d0ae61594009800727921934298856f0b9202e40bb9384817302e417785c505563e420bbc02302b751e41e140cd85a25752036c56501761cdc003856f00261c441c0838505a203340ad81f706ca05dc22a806c82ef1c442f285f30e5a0fe20adc7370026527c1c040cd8e6e004c1c0800728b2527a00bc2411f4d001e00b80cd098e15cc0038d1b0459033636b80130e6e0e042978017098e001c35e81c304fe1934298856f0ae61c44066923105823fdc75e401782ee005c3268531000e1e742b286410da6479435e88250b4616a418b815a802f14c42b78573000e1af413f85650176005c0bb81750c9a4bac2b2823f05de0bfa0bbc177000e004c39b83810d7a090c34a839f068a438c16382290b25090e0038565017608b20bbc00700261cdc1c086bd0aca02ec00b8177069e22aa0bbc0070aca02ec1fa415b860e42549f5837c800f14c400987110c9a001c269815b026600ac08794290ae614bc39b838502ee1b5c0934177a75229347fb8d8481af4b8c17740078e6e14c42b98007002619341c285650ade14bc05d823f08ae13548f580171fee478c177830c80cb) (ReplayFast.packedGroup 6 0x11c0f58758818f1f0c1e485830dbe0ccc1e1820127ba031c27991c6819710340ad91c8818f08cc20080e520a207d428d82a511a102fe004942a816700249ae40b184aa524a050c23513d901be5798b53180e01046064063893a0c3202ec521017d016e31a839680ab0af42564053897a168a010c61b05b9007e34a8116802b0534477400d89e6101a004c01f0ae6007c2b7801f0afa15fc02a802100b6005400483bf049a00342f785f70afa34cc6938d25086e11f42338bd917ae16bc5ed402180b6005400483bf049a007c00680390bde17dc2be80c70b921064120864d0e76502cb11802103ca08046938d1107f610dc02980470ffa1f6c3ab88cf189e11f469283b108ce12142a88bd480b7005469740558a422eaa029c4370935007e11880158ada007c00a404f8b5e319200ac5690aca15242b68d1b00c600342be8257033e016c123938d037e0c0c00a83db01be013c9eb93f109da014c03780b329b6145c3a288090c9a1fac6998009077e02c40fc8cb30935014e0df8063001200e402983e9001a00240218ccf198a01546604053801200e46cd8cd300864e42027c303048e07cc1ed8247037e0ff200ad38d06060b840df801500c600342fb85f90afa028402793d7130234ac0f693f109da145c029880b0f7e34cc02e8d1680a7002401c83bf2722011c11b8052809f4e3418181bf03e617e42f38241029e018c350804f27e213b41938009007234ac9c880471a21016e0cf825704be500c3de825f001a1a4c2f785f90bce016c33887450e66166404681f680b715fc2be869f0d26141c1ed80cb07de2f749dc9403028e016c0318009007207fc0f983e884bf33d40c58ce484af067c9ce82570a8e082a12bc00d04be06fc12b81f30686005404783fd81960904031800d001200e434985ef0d3e179c9f884ed0a0614b433887450e660c9c5c283e9a72234aa1a1c54728460f0a12fc2fd23e6097a11bc2371aad07b61a181f903da35221a1cd7703d6355a12bc58104ae0c0c0e542419a4e03a468a41f387d216e40f78d38837f0d0c695406380120fec1fe8d94801b14c434c87530ad21a643a9856d12361a7c349800d0a0e13ec170814f0a0613b43a181bf0dbe346c695824700c61d2440584a30a5a07cc20687bf0c5e119433f81e501ca09041a1c14d1a2d090600483bf0a3a0d0c659400d8e72008448d857d0afe4fc400683db01960fbc5ee80cb0ac21564607400d8e861cfc0df85e712361a4c2fc857d0afe1a2c68d800d0e0a056466182fd04820e141308209277a032c1f7891c801b002469583fd12364fc402d86df007215f42bf86ff289211449dc891d0eb2079400692a887d316e46ac41bf8a621a640df891b273a4ec42a38752837f1a640df856d0ea506fe34c8753123615a40df87490a8e508c065852d123906fe2b4891b0dbe00241df857d0afe1bfc66185472846032c48e83ef07d213b40b984fb00fa0c7417080c322e208bc6958d330f3e343c0318797037d247634f86930a064fc41e141479a56051c672451d801200e4a98851d008e354248dc009077e1a7c8ae4405880a1c9a48cc1712576428a467cd17028a33923c3c2cf213e233c19641c78f0e071c1364917870209bc9bd83950659233e36d951504d9198e16284e48cbb391c4678f708127197433180928fdb1b04950472f8392097219bc3370661118e397846304c1180638987ed0cce180248ac32d26f6078a0c9c3292306064c1a7809a86530ca473e41899f42062478a401d804a007401182210ee122b64568ff884b7096c6e0817d1d65115636e8332817702ec22a48ad915a405a489c5411ec91bae37583708a97152c30e94ce92230d841bd490f88d6038c21c8066921b0894893490ba02e11ac74c4125897623e49c040f581ea0492484c1d709c104960929496835706acaa44907a27a575ca2c49038b3a06d247fcee302fe38aa47ecee11c5205fc80548fb91f2486a27dd38d02e5109e30c8713084e08ac27d48f783ea23da378c87f04c1056e0ad95e280a3141402886f0861b115ca48830d294923e6343868d0a0d237671a88dd1ec91db6717876d02fa05ec6df476d9bda05fc75844df89be3eaa202c61f0c3a51620a1c1430eda051c75344038dc655021ffc403080a40b41ff9024817f12ec05f90f691ef07a47c048f191e23f141fe8fb691e310041fd8fb88807100420145838b0623c247ac035006e3b42476c40111d90a1e07a8287292d23ce200875891e33e6c477c1491d91100e1fd8403205110161fe8405204d14762008493226a1472476c3fd202123ae761814b1f5123a620083fb2025239e02380431d0d23967548f0502f23762224cb4b0891238625d95a92a9d237e20093908a3b100428e4449843e187c127835d0c01049607a8125089123760bc8eec8ab70e9c2ad48db82ae45b246cc1572821115622a84e291ab18fc91b48cf82f23bf2466c6c1067a0b341c6933f25dd232e1bb93569193494458148c78d524dca45bc8b7155d231627884f71e65230e7a08f8f02fa37fa460cb5307822ffa45fd5fd0aa2155457a48bd85422a8245dca5f162a2b3c58b83c1162122e618083612305225e2a495c88c2b46cc5638c7b192e303459c841f0c2a15ec1088631112d025631e93c92356025245bc0ab17e922d62a0937f1041021e25380869167))) (q (q (ReplayFast.packedGroup 6 0x46b435386bd16e20cf411b8c6d26be1e74612831909163e62119cc4b0dae536c58c82a529aa2eec1cf93f70aba30920cfc00902a608cc3a28711033e095425d86d52a9e43dc1e883f309ce1a9c35e8b51288e2ff419e82470c560a9497042558aa62faa0cfc00902a61d1411987110c12154c0cf84bb0daa553c87b83d107e6139c35386bd048e0a94005824d8d8616d443d9606848f536c56b833d001608de4268240833f1b5ca6d8b0d071e0a94a6a8bb1073e4fdc0cf8fae846700240a98c090c1204fc388855318be1b5487b83f3235a1af45c594db166a0e3c15c952f179e122c1cf94311879054e0a987450a7608cc354959710d21d3ca88823729b62bc211bc6a92b2e21a43a7951110ca203441682370976553c1e8824129b62c4c588935f0ace2bda11bc6a92b2e21a43a7951110ce1e24a6d8b0311a6235c0d28b130c82438c0b88ae102ca550c92a8f4a834b1aa4acb88631002219440686070e0e18942da937509a20fd4a53950d09de144c0f581a4846714ec98e88690e9e5444a6d8b1682a714ec0a982330e890866354959710c62004432880d10ba181c38386250b6a4dd426883f52a12529ca86877b26ee053402381eb0346086496b42338d52565c42e8865105a155c11984bb2a9e0f4411b8241101e091c5ec93551721091ea18935f073e27d2120c6c301e908deaa783d10d52565c42e90f102ce219441694990cfa03d400542338d52565c42e85570aa608cc5e98647101e438c5c942338d52565c42e90f102ce52640ffc67d0972002c354959710c62004432882d26ea0fd407a950d029a4b3a0a9c53b0e8a0024388816702a61b5487b83f3235a1a9c35e81ff02e208261bf8f4483ff5474acb855710ca20341cf800b286230b4a0e8afc82a7181c0a98553175e07ce407879082a7154c2ab94a3182d04fe2ac8c9e80bb0434089805c822f3d247a584391bd1031e0a688de80e30434930400180021ad406391ad015e1ad406391ad0e7201c2063c739018e03be51980cb8ab22942063c00909961ce406386cf09f605cc23882b307e6032c2ac8bb702ca33da065cc7502ce33da063c739017b01c4057c5590abe311a038cc750aa63172000c7390012000426586df0a7601c40dc84fb0d9e43dc1e8847105660fcc1a486b70b5602bc2fd8469070e02c42b085592192284c8fb8a308163295c51c89fd222e4c72057c00907e611a41938cf702ca059c68c8d1311e234b46948b95120a24040a681eb091e1d62038c4cb00e205c49f883c30da21bbc1d2828d0ede44dc1bf82f7066501c600489c280df373c78d84391e31000635a91ad00021ce402ac8a1007b15642af8a208077412400480ef04f9000605887390d6a46b4000801f98f6154c63140018012457405887390d361ad48d6853b00024c440a9803d282a41dc1de809729c6196c3288659001208240b886950d360d24a5c8361070a007c01d828310b2190c14d403d801202bc1e1930b04661bbc32881f304124142000c73922ba12fc25e86950d461a6c35a91ad0dfe00040b89077012e01bc01e929b00e21e3ca24805480e350544818054807b04fc0409415064e00f402a406f8196015623f829a8003002437f873922ba12fc351869b0d6a46b40378055027e0004040807f029e0794038930b025a1f3202ac0090dfe0f0c98587f50dde0a6c16983a501960152037c5ab22ba12fc25e86950d461a6c35a91ad0ed64c74432880d018e04fc1939251010201e4929806f1132039408b406f8c0e508c06180bd29520094037803d29f211fc0f6cc270aa6306a063c00907864c2c44c9251018d051e3259423041611fc99182968163457435a91ad0a7602c40c4800922ba1a6c35a91ad02a64c442d584bf027e1ca40f681710002053c98583930f9900068ae93110d6a46b425f813f028201e403f80810d361b7c19383a500e21fd47d39423028e030c47488e71f52125c83e8f870a3e000447b90a880e312f435182d305be0b1403894250b9907b630386270d461d1c0ff881f046e4a6c0e7931d10ca20b440688410ab2157c622943303d908dea0a807f073a484c92991570e5e3e1c118c559106d07fe928931d10ca20342ac855f03db1f9c58141898ab256ba058c0b103fe4c4435b834b03da05c41bf81f3031107b6004931106961adc34a86a30d361ad48d687470482505483b83bd012e196ca7186510cb207b41b4801f070a00ec14183370c8644aa0f6c4bd0d2a0c5c0f6839d256a1df20ffc6950d461a6c35a91ad0dfe032c9be833303da08dc0ff41eda0ee025c23f912a81630024394869b0d6a46b411893110d6e0d2c0f6817106fe02c43fa8fa71f5a17942f986511f0e1bf48588283003d07b61a5853b048241dc04b94b906c24c74434874f03d909060f9876a84631ca434a86a30dfe4df4199823102e20e9411bc28d078508c6351937d0d2a1a6c35a91ad073a07fc83b9213012e52e20ffc00907864c2c44c80c681eb1894ac640b19f5a3e9c3fa80f50ca202c47c341f3815e0f0c9de8307297d03d600487f51f4e3eb407a88a883db0e4c7d795271f69051e004814683cb1fd4a11814e837f1b04afb419f97d6122c60c414f829e06440cc8e60829f13147a34147a926095414340cb8dda1bfc37a80ca822f08cc1e484010dfe1f0c2c186ed0dbe494406383271bfa) (ReplayFast.packedGroup 6 0x17440789fc80bb015c00080c714721d0c25d8557143e18f49af805d24a2292c4168a55097618ec31886dd2c724dba063c05700a902a61c689f0812b113431d408ba4b2492c605406f8d860cfc2dd86e680af015c00080c700de14ec25d808b072602542ac8bf3015205945dd871301fa0eac3e885612076309486c935f18d903f6004833d04762dc2054c5590152158461240a9897618f49af805d18da3d2c7a490d908721e144374095827e31da045c8f101164964902924b17f5022e1c984bb10ba219c434903b0f161e243a785590ac243641d583ad053e07d4045889320960d0436e90f7026a02540b280a926be2bdc2848b9a815300245b5847113e902560c182270335022e611935f18d5015e0048001018e01bc29d84bb0116015c63d8c7917ea496443388690f121d3c36e809502c654ec5de821f05ae11c41b880fd16e5025663d81830302028c08f8fa3235a1af45b9837f18ce412c19a838f18de1e3c58d4057818e01bc29d809500ae155c620405791e2015c2ab8bde80af059c276924b10ca218c42e88670fe61edc40090f10f12015ca4c85572a2e060c33b867d0d0630fc49c811f015246b435e8b5f185e0cf4821812305ce06dc9c840958012059c29d8001018e01bc25d863d26be017404a8c0d1e8a3d2c7a484391bd2508c0bb820b255a01f403d85ce812b11940b384ed0c9a23c47a68f4b1e920254605849124b21ff443388070f12145c0a59516812b47e4925408b8116303463d8ac70156059c2ab8c410c7a02546f4805d80ba005a045c82110ce1e240a381670aae022c54d903517bd022e0a3882110ce1e2404a808a828f2084433878918f222dc55786a92a864c6c5de8b1b2a32060a045c46509da059ca8b8183023e46b435e83851f523e9c7d188eb01ce022a090c6c1028e2c340908aa2828f1b0441086a924da219c52e8aef0f1240d207ec3872095030e0f481ef1f9d01be0cf8001018e030c037853b01f9023630d821b056a023491c40fd88ca19340a3816b06fe03f41c388d5025905ae004861b0d7a4a5c0b584e70d361a8c25e801d005e510c0e0826d063a0c5c377416ba7e21dbc1e183030dde0e941468524828f119432694a900420dac1c380fd81fa06242ac855f189255945b040fd803e227c07e871b006a047c42e886710d21e2c3c4874f07560eb40fa829f028e23c400a816b0146508c0c18497031e44cc73c416b90fa03948994147808a010c4b38167033503f644f871b10ce21a43c4874f2a2e51ac1d5406f8a76433c30b806f01bf002414d830f1fde44ac36086a9098249b445f406f801205c410f8617282a186c00e877120ee043494b811309ce00240b8821f0c2e167c31e8465219e505403794232be64b0c48394b900f647cc0a39213122901be00481430c36193423182b50cd6214c1ff8e7b01be196c24c87fd100e145c2af855309e601bc5fa40c38002031c29d80c301fa0a6c89585611042217483385591736418454a40fd870205c404a87f527e21dba061c001018e14ec0b580c301960a6a061c64d08ca025406180cb8312208443287a90ab2157c5f08a9d2a8a2322061c01f104221a43a788670f12032c478819102ce0eac1d68c79155e259c45b896306820aa415391331c110306a1180c10186008c03c80fc82d714eca2c816b033f0a6c2b085590abe303a0b5d41502c618f400b9297070a072c0a985590abe2f846218a9d07b22d8200bd415002d054e00f882110ce1e24065c183116e154c552903517d9031e3a18000809f1aa4acb886310022194406860726ea13441fa94a72a1a011c0f4848f018d0006004800102a62cbc0278c730ab23274388855318b61b5487b83f3235a1af45c38c85067a536c598838f07561f5440091d10015013e004800102a62cbc0278a3301961c442a98a2709761b5487b83f3235a1af44f18a3d066a29149af85571431013e0008153165e1aa40b58bef009e31d413a886510ba21a43d490670e9e54ac1c7957d2a8a412c5db8aab2a1e2db2027cb2f0d5209d44328863105a20042b08c210abe311c25d935f18d218b436e804f26dd05ae000815302d600243888b2f0a76067c25d86d521ee0fcc8d686bd03fe4d7c0d28b4f17f20cd460041a582ce2cbc35492470b1621a4341874f034907fe2ab8b2f18562d6419a800a834b002438886d521ee0fcc8d686bd165e1aa4a1883872096479c1cf8b40833f1aa42a98557182a1c6c323885d101e438c5d6416b80021d120a9c0090002054c0b58a3714a61d143888553145612ec36a954f21ee0f441f991ad0d4e1af44f3833d046e29249af8557143905ae29d816b146a280c0cf86a91472565c432882d101a069451084bb2a9e0f441208a3126be28bc2b38a12834b1aa4acb8865101a222c44781a514621904a6d90e3139208d44f8416b8e8a05ac11941a5aa1206920b5c53b0d52565c432882d02d6154c50084bb2a9e0f441208a0726be155c4ff416b8a761aa4acb885d21e221943f98057083e07fc29c816b02da0864005423380121c4429d855314521b5487b83f3235a1a9cacb885d10d21d3c40789f92a3a544431d419f801228d4354959710ba40ec31386c1272655ac01e83870732270425d89f10f1e49c451882ef29d5054e004800102a6067c5f98c770e8a1c4411984bb0daa553c87b83d107e6)) (q (ReplayFast.packedGroup 6 0xc9445993d32355088614c831f06a6151c24e842306862c940b6839714d258c4197817113aa0efc2a0822108663dbc12886511eb50e5e0b68353025a446a1a5c553161d0d0e2ac831e864b15645994299863e151c24e84230c8e1ce4a73847d27a60f44197845711660efc14c8325163e05b4a82911a864b084c1928b2102da10cc88d85ad070e1e7459443258d5220c4432885d22be20b4833931904822c74a8390408533298c2c88a650b7a0a642a089a8863f0c6c58d8b110d5e183418f8b150c7a108c2a388b327a6529218fc62707f2272218dcb110a8e1274211873929ce2c5c9e9845711660efc3fc8b14844305a4489421d84420872189c5570ab230fa187d53b13fa059c5de430d8c7a120a183c53105790bde31e887685cf2bcc5a98bff286a2a42058c61b01610b760da91bb22510b4e32191f726be0f94b1284c30cd10b1641b951a857b152400042b9a25e4e4a159d48f1c39080e03d82032be90a9e4628886853b2c641528c72811b0dfc0468380853712ecaa7401da0e60a4411940018ad20002004c0090039024e0048092852f0024aa6428b80121802144c00911b10a1e00488da850700242134177801205da140c00922d909f600487a684f7002439642718012197a07bc00901ed0996004826484bf00242cf42578012116a12ac0092669091e004827a848b0024a16423b801221aa11ac009048902b600480ac84670024145422d80121fa210cc00907e504e600481388417002411d4209801209c20ffc0090b1d07be004850c824f002409341e980121dda0f2c00926a1072e0048770838f002487c409d801202720e0c009086906de00492f2836b002426041a5801213320c4c0091ead05ae004847082a700242394147801250420a1c0090de504d60048288824700241894121801213fa08cc00924890456004930a81ff002411640e5801249c206fc00922b5032e00488608187002485e40b18012421a045c0090d4901f600493528003151c0004061ac324c72028c13d00a1005635e82d10dd5000600480610e22000426e84c909b6005436a807d285643da00ac0010992018400a853b011602c439d80090186283451b8a2b13f6536420f845d0716205489091a7045a279a061c0c3144228a44f7911724b1030e2a98a3313e208d4a6d89c881631ce4030408b8002136c2648061011300249b64061802a022404580b10186018409140c38a76295c5078a3914aa27f430886a9222e1c7a058c01500a9022e04480010992005405887430116048c29d83d70f7604d49af8611010642cc86c408b8a76022a058c015011200f429d8743011702c452840898012000426d84c9002a49c402a40838ab228c203ec79d2862238200ac0090002136c26484dd002a01f40b8822d06fe1fd4a1181e500121c4436b86a5064a0f0a03ec0090002136c264936d0029015e31f95bc802f0c9c2824015802a1d0c00084dd0992005c0b8805700fa0ad431f913d03ae020ca1183c3029e0c9cacf408380fa0ad410d861b04c240cc9fd407d874a04b40d2405787021fd402e86dd0043075c28140178012000426d84c9002a14ec389801700ae008403e863f056a130489e83b5265901f600484db099249c4a5487430536007c2ac855f11550086004821f0e2600842cf86a508524944004861b0c7a1cd481e88530c05015e3a19251001249c400f80cb0116051c43285530229005e00084db0992137400a853b219e015c00b863f056a4cb489e40178012005429d800109ba132426d80570e86005c93890cf0e2614ec06f40178012087c38987430c7a167c00b86f30c7a1b6c39a903d20d644f49fd883280af00249388009219e1d0c02b8fef010643e433383cf00fa452cb1a408382c6054c187855f0241015e004941502c61c4c3a183bf0c7a005c08c86f30226015c11280830bd6030c822903d073a413c1c280890ce2017c18f81c681130a04196833902a6007c2ac855f1886312462292750111030e2f5863d219e180c33580c301ca11e414085a681cb18f481e85a10539030e90980b52971015e31e80170226050c08c80ff00465164a0a8743010617ac20d85ff0db61cd481e906b23aa19c40728057084a06d41c291f311ea3e0c7d38fa91e2a3e4c0f5840109e6113a02bc6db02865164a0a816300ae0da448b82fb29021d940b58393111a03947d78fb11f12157c06188de82d718540a3808b116a219425b81158f5222c2041c63d03ae11f202bd2130636045200ac001002a015c3a28009099205c40608cf70e5a082200fc189003d00560048057000205ac3a2853b0992136c0b88015017a06e40b98083017e0c643a88688802b4c7487480090dbe00541c3808388d21e340f2401587560eb400a82af055a020c0d2c14f28461f32041c3a5010602fc1938cd91a5234b4689803508021f62041c3c328460a341e4887d0106217c47940578012000402b874482d71374000405789b613249ae400180021cec02b40c182ce53645dd405da8b2030202bc05700ba04fe52b81238ab228da063c62d0b5e4dba02ec0c700021d0c02b813f00b9018629d80fd0246280c4f5816d00c1048e09187ba827f03f43dd8123026b156450141238c221aa425d853b26be15649c48a3081fb156451a405d80021d0c02b853b14aa283c51c86a922462194431885d1002) (ReplayFast.packedGroup 6 0x12c331427d809609f2242c04b0ed50aee02582ba88c7012c253441b80961dca0e5c04b03950fee02593f8877b012c384435780961c0a0e8c04b0779068e0258668805f012c0174085809602120b4c6a90c0e1c7c431880110ca2034416857b0c4a16d426893750d86529ca86816907f6194c0a6841b25ae205c3ad826b034607420b4c6250b6a03d49b4865280d305a4303854100062174878906706ad0136315882e809701a4025804d08c511e6200913288e71814ae143c58c3a077a163c6a9054a0b1a0dec1bd256e0f12238c72b107213f2231cef70785117631c928a840318cc2df4021a5ee00842714087a486435c10086d90c86548493395a3098614ac0434397a486435c10083970276129c16942a1854226da22dc8bd16111146152816c864b047c15f4279854a181c386862b042a0e2413c87190cea19e419284d9018a1f2440688172aa2106c8624279842a18ac386886510ba1ec4406906704f2554434080c50912535a21cc2cf023109c63b38270886b2dbc2ac8b8d08a210d45a18439241629ca228cb8b171a10d45a18b6f0e762cbc4f2854100c2116c56a443988a210e439b8b8b08ba43b456a445d886a2d0c5b7845baa3a154c5b1445196de43cc21c4435886a2e2c39b8439971a15645b7443596de15645c6873b165e181c86981f283bf189c30582ab04261cac0ef88390cad109e21c889c884b141447c84bb2b56477220fcf391bb605fc755440da1de020a203c6dd239e1c3c10c90f6815b0864056850687ff31e41fec561184507a625d86b90e1e079410581e9016e0dea1fdc1f503f219521f9ca350ab229520f4c6dd179607a21f7c74101dd0fa625d86dd01150f6e1e1821910b50b2e36082ca87b3183496d43c98d0e1a5a1dac401029a1d521d8c7bb1472155c50f43af96c2157c5b9414b8296145a016c02d10fd002630d8008847704ec36e85270a0d01ae2a9823a80d301ac034819c830b0614b10434186820eaa1acc6c114da27740b28359159e06dc2b08b548743231c92e4397809a46c21a1c4bb0372148402683430d6a24221a1c56d05790c961c49178852719140f085a52516188c106840d0cde057431780ed05250c7e389820a859713ac28782cd0bbe1edc356833d10f2176a142c28505962fb2142c23b0e6e2faa11dc28505962fb438a94db04750a161658bed050a1cec5f3428585962fb418f8285168e4ba44318801064a0cf4a868be50f1e542c577428585962fb414294a317a50a1631482d10c0e0c941658bed2c422194434880d0e9e544457783a106e61ce45458be905564ddca5385ab05090c961658bed0d520c7e39c8be886371aa436087c6859715645f04299857a15da142d2e317c909061c7960a84772e4c5778beb17c6183411d8be903661ce45f6423b8c1a085496d885d20ce44545f042398d9e1ad425d808a82db4de44e49333047227249a287110e761b544e7860702da0b2c08c423993824d144df82cd139215644ea873b139e181c0b6c9c1265e05b490340018e4a159400041bf85560e4c1d6405d80ba1cdc2908054825b06fc51686c514a9017611c87370ae615bc3a085490a621484096823b0a1e2fd463a8c4d18f21b141208b7308f62abc02e9037050a0dd426b81710fc1090619e9043109e215c3e2874f242e0ebc5de82ab2bba2aba11dc2390e6e1d042a485310a42143c2af80bd18920e4c360939315ca21c454e880108f6410c5b0412d8e6e1484096819e84731cdc2b985490a42059c0cf85590aa604b45f6853f1e9e05c4aee805d154a2fb4055853f1c1904b63878521093a153408a8220824b151c09685212a7e08e407981248473151c09685212a7e083c24e94cf25fe418a107c15702a223ea092d337033a0544092412d84761cec107812d064a18f421180c314be29742a88a68841f08ec39d831b0a8e08ec24f83bf084622cc051873b025a183c120919f086621942d587a909d20a7c11c820f03121c4c192424184761cec3a082988477090411d831f16622c341a1873916721b245724343825a2baca518744863f0c7c11d432586862bb218fc49d0a9a08bc9e48220847709042a3831f0e6e08ec533431f863e04b42a3874526ae0c941a183752bba22ec2a88a5c86872b842a88ade864b2bb4aee8a68863f090439f873905332c64586855116710906120873905320c6e5888b250aa22c1214cc60d053215641a5429996222c5458d8b030d5e189c1c988a484831c540968547093a1d14a73823b06361c543a293d30582208c1208007055615dc4e080ed139606742a081571db909062a98b088477539c24e842327a60cba110c547093a108c139848320c642242f885f504765242096c547093a108c110829904260c940968b2316322cc418f873929ce2cd45da93d307a2115c1df9319103a1ffc83382412082541c595412d864a0a641178353093a1534051873705820e941a18b1b1dce04b40b681711eb10d0e2ac81df16290c7e18f8b18864b08843a08b190e760c7e2ac8b38853308842a3831f27a646ac14c431f893a108c197854b14cd0a669e994e70532297c2ac8a6885334f4ca73822106a6151cb189345077e0a6459c8b1b164a2ccc39f847b166e2b6409693192b1231c214cc5470ab22c645888b1507321cfc23d8b17159e0cf418a422185320c7c2a384230442)))) (q (q (q (ReplayFast.packedGroup 6 0xade16982b70f750b4eab582c38d92137215bc55907220f12054c2c301520adc41d80ad0e520e4c2ac939321b20b4c0b695510c12181c21042d38abe119413484dd00fa0d32161c2b71076189c16983cb07260b0a169c6070c1202b439483d48153189c05482d3071a0adc41d80ad0e520b0c1e586090c0e0f561ea8555084326cc50181e9146d0f564d789ff03d228721e5c6532aa2128a169c56113d902a6054855905a60f1686c9393146228d404383e5072e495a054c627049a1b2405442d38e520f5a161d0d9142e155451842b78ac215642af8a2114260e4c86c84890106095e04382d2837f14c435b40d7946a1cfc51b40a98aa202a485c40ad815a189c3948393037e1f4415b903b2172157c096873f145502b61c980ad0556171a056c3930ac202b42d582ab04ae035c1d682b78c4e1f4c3e8874b207658ac8fa4257815a16ac04a85610e7e286c9218a4681af28749218a48815b15841c980ad0c160aac2858839207611c415b90d90d92137420689ed0f1e285a056c60b0556142c421874f115e05b204ac0ad01ae16f436f82930129035e32687290dbe1d12056c6c10c160aac1c982b6812b02544f9842d078a281204ac6c10c160aac117870f012a0ce419e89df05ae0dd435d81750b120e1c10c9097056e0ccc36d82ee812b1b0430582ab0c4e02544ef86ad2af24cf40b685ab01ad025636086270fca1aec30e8387140a0adc85c85ab05de21cc40690fb142a490c5118551145d016604a873f0e6e1d0414980ad14a20f2c4de860b14aa0cf44f4825713fa0b0c521816d0b7a0f8c02c42578e6e1cfc3a08293079626f452a8a511486084c386870f067a27a41058a2d059e0ce430582ab0af216f41e681af04da095c50783d514961b6c0d28a39092a287c314842128ad0f5631294a7292a20f41df882b092a583450f425784260aac85587c90426445451c40958e6e1cfc3a08a5105260f2c4de82ab0c1602b41ea8095099102b635c805d0e1e1afc0968a850976095c05643d58e7e1cdc52a86ab14850f2e35c8a5514a2225c1ad83770969025652a8a510796290c2de809526790f2e38783cb13d2082c02a43cb94aa27f452882e107960f54af2933d109e17743e283d70f710256314862b012a287a264ca5514a258dc5258625267912d64f4833d0d5a01744fe83cb0e1a0b341ea84c9149615eca8686c3108a213c25a87b50d65132602e80550db613221eac5ab25c658da126c4dd145a093439d8a26849b139c26e8a2d13de13bc51483d506da09344d843d589ba0f52277c4dd0e7228b2273c4dd0e6e28b21b6ca2b145a139c4f7836d07ab536c516436d86da1d2c41d816d2a120f5451244eba9b605b2273ca2b06da1d2c41d886310021aa4303821f2a1e0e7ca5189db14220cf4314950d144a50cc236d50b02d90f5632086d307aa05b2126c6d702da08541c4870d0c9a08bc160824d08da28941eac3d50e6e28aa236c60b054a554ca53424d8c160a9431586470c821cc45088a251abe16d4126846d28ad13762ac8a2089b712ec212938d004113662b582bc890b186c299852f0ade0aec33842e78d8a2a920f2d43b0391016641e8058815f16f42d840898d72022492887412bba02bc24282c4815f1d040f282e7015e189c98f873f0d821b242ac8c4885cf1d040f286b901120154aee80bd09a21ae4044925103ca1e8caee834b071e18aca6287d70f521ec4a61911f05ce031411044d1955e154c552434b86962c6a0e1d47311864e349e481c2890b156477342218442067a044c39f090a022221cd4c128ed080e10f93e32876080c0e443f18b7a0aac30283cd035e4d2419c83a90fae2034a7690aa83df108c0f743e386ea0b443cc43df8ab20eba11bc9d7087227ba102c5531775031e29e804e80e701cc56f855315c101ce0398aeb09a21cdc576407389b2031c57380732bf616f4571407389b2031c57386a915da12ec290954f07a2137411b89f500e6569456e4073818e2b9c26c86a915da12ec26e85212a9e0f4436f823713ea1e741c3932514b60f8c1ef86410daa43dc38886290f4204f41938ac9043a53a410285ab0a2a0b6445183f1091601cc56d40c789b21cec25d8ae307b22194431882d1002136457684db0d5256944fa86dd018d137626c833d01fe2b2226cc4d915d1136e2b08adc89b31ce457684d18ab22b82266c4bb0d6a02fc0b943ff91720ca60cc832886b31b748e78313a71a43da0f4d35706ee0d6c39f842f099a07a411783130ab21c3c25c835916790c4e18983fe899b07a446583b10e7e0d6c2668bbd16e612b463c44cd8e7e1334268855716bd13462568312899b155c5d244c9950a12ec62841e983d213221e5c9d513fa29549dd89e883d34d5c387854b022a125402e83cb03d20882265c15d20fe51dc07693b72b3d132626484cb06b615645a444cb899212e42ac873f17e11326507873f18160d6c5a9889706ee12b45cb42058c8253a4af4928a83f707ec10244c58dba095a260c1652aba0e2c9ca44b987261eaa25bc38f0d0911c63138470895b0cf41c592f1242d129e3548890894716ac971816c810f0f94043449b8bea17b407880ca892f53dc9cc42938ad215b42b282988097012c149429980960a62000c04b00010876025821c85a7012c16942bd80960af2183c04b060d005602580148923) (ReplayFast.packedGroup 6 0xe9432594f706660f1c43b406580ca031462540cf87261f1a062c0c50e8202f2062c73f189a312436080c506b62b941ea40c5989a12e4191406580aa031405e8065050a31340cf8543019e31143638393104a4c72067c5430c12189c1c9931d00c22174581903b217619cc22683f9174d03160328285189a067c3a08743003e312430886c10d520e4c02a85430fda09d438b91ef16062174622844d0bba419c5d381652be101960cf80650e82007c149840b0bae127c1df904525c616ac2198c4280cb31341c9819f052609cc62680bd093a108c0ef8643019e529458193d3018a0194197801f07aa084462195ed0d5e4a4c3d741df87a2311486485ad1885033e3c780bd05262e9c0cf849d2a66033c2118c4d03be0f5419781b7246a01540b8869d02ca33dc67e933720fe0b7a0efc5c503be187462543df9e5e062c7b043d589a215642af8a9c878f0a349f44063878e26f4031873b136d018e1e389bd0a8e1cdc4dd85b3135e1ce403189b9077e1fe42c843c78ab202be1ef8a39015e1cdc51b40af87aa28cc1f28a3513660f1c15580af145d0f1e1ea8a3307be0f1c51c43e587aa28cc39c81b887bf0f5451980ad13650f562a3945b0e760ec21e9c20b078903d607a8172879742cc15b43c593ba0f142ac89e8878b0f144ed855313b90f1636a87370e721cec189829313ce278c29083c509c61fc44ef43c5886a16f44ef43b9854a55b2123c24705810df66f884371be90db6a42805d0ed1084e10984c0854305b422882a081b31af409181748197036431e80ca86471ca41ef4305860a116a17cc8b9047d0b6e00982f880971b6c025420f82be083a14ac7130891096e2fe849a847712ec11d408785b600a40898336802f435c1f28087002d056e366815a8273004c1be40bba27202ea07bc13901ed094630c845884931a3434d86a30d2a12ec11683308467096c46e42239b5a06546ed41e182ce4eba0dec6210e22539c08a8293299d05e60098d0b031e3342009c01328464f243108179037a092412893d325aa4aac14a8223264209cc0f090448447004c08a93c925aa4f4c348942301d612a43108233044615cc6984233802604541698d30837b004c0de82d303cf347408a41bd82f2004c9e4811527a64b5468e84cb103505e60098179070e4f24117811527a60c8c389871104d20a3418780c11aaa360c365837f1a860b840f39191037905e60098d0b0229042629084248027004c0848d3104320bd20a9c4770466126c0a9413782ce05945db4109882a004a080c1650f59039e84e9342814f3ab40bc8de480270c04169810101da04dc6e58ead0066042446e85730cba029c0ce907f06861db42ba80b909e6039c200844f03e207d476980131db904de080817906020b4c0c58de482030c04076819d060237e41dc815d0eda237409b836d02010ee6180815f0cba05442798f0c86db01fc0fa81f11eb6004c7a9413781ce15d47b7410182820c040a88f0d1d7237e408081370efe01140af865d02ba1db403f8033089e100c9f2840107ee3dd471e8f6f077219ec23a92c08027092c009945d29821d04291434d9e1a028c08f819505f10d0e03d844a8513531c368828885a7054497f402189760082163cf171c0a065408a8e7685370a6c0c7818b1cb90a6e73481951e0d09de13c84ea81eb1b3c25d82bf02d64e32045c6db05b6022a04ac6a90c0e0252050c8010fde1af4ada86a30f3102562ca865280b7182405080950c52016c06b80f504ee0a6c52a8a390d5214f492383f510ca0b4c525429b8aaa28d4afd85bd145d09de52b8555146d03d606b80f5085e2284367834321ed03d62b0809481af1ce402d80950142035c13b8a530d8603d41e883d31456148414d42778142025402d80d70e2210bc13b855d14521b5429084bb0a0e0864149802084ef1ca431486090b6a1b0c35480f529f20f441e9883d10022254287880305360db44d840f58c1216d407a947b29f1035e06b9355148e292435484eb088614f451840d781ae13ac3148277148e0b1c52442778da619043ce8387054a0854386841d0c52182487d827710761f24aba40d793f627e4a6d86a902da110c29e89f080b71ae42a4805b00b21c542ac80d680b7025420e8629014218241a68059056e016c439816d101a194c2d585b5078a0d6c46692e313c10f1615b8873101a02b41e589b4869b025405080590c52182405682b710e620345ce90fb0ca605b414f85ab0b6a0d344d5850913690d363ee96028587158c26c41b9936602b451c4095837228741ea82c3143e025416181b9143a287c1ad83c513b10b0e0dc8a1d0e5201620dcc1b914360b0c50f834d078f18ac275434d8372286c1a680a10372286c304865310761d2c38542d3901a0f2a161c34d2bf506e616185290e72287c21780a913b21af425d81b905262422161c739143e0b0c50840a18916284c24580a10aa62842050c48b078e287c169842f0daa1484509853d0526536c25d84db02da05ac05040a981524ba21e3c48b05a6182415b886f0e960f1c38e42d38916287416983d58e7e286a169c48b143a0b4c4ec8059078b1b0415b8871100257941a6c5bd14290b4e2458a1d00b2122c50e835b012b02544d742c38aa2284a054c85d0e9640ec05442b7856e0e4c31382c321710ade1c990d9056e05b4394840d0761)) (q (ReplayFast.packedGroup 6 0x1d5c9c887590ffa13b43718de7219e13c46ef83e708ca124c21784370ea23772024cca90092011c0218ddf1ba636849c582090479022e0c5856d02a2055c0af8db51bc6022c6f281030ef21f7c3e785450aea37842178401086e052c6ee84f103ae377a045cde502f636d2022c46b08ce3a72014cb3901923102002c19d01da0014aed938d005200ce14d81970332064472b4005800a067407d948506860fec03a9477006601146e38e2d1c4205ec6fa81e524260e9c71b404582fa05fc7748eb51db23b9490983a71ddd00ce002856d0ae6067407680dd290a0d0c1fd807528ee0114045817d02fe10f405c80331d6e3bac76d9213074e3bc2019c03308d6010c0a684012412019c3fd81f503d607c43b08ed51d9e509c117938a811751dc03a948506860fec0ce80dd01da00140228573011636fc087818f1b6d043e6e4814d1b7a07d4021810f09da237c0cc8dc324261d8a087d249032a36d2045d47700ea52141a183fb033a03b400280450ada022c05cc76d11fa484c0cc88fe811700140bd803528ee01d4a42834307f6067406e80ed01f6011423580430ae605240458deb1bee07d4200939100ce13c4217837d258a37ca045d477290a0d0c1fd808b03f207d40f581f11c2e389cadb8e1081170524002803528ee01d4a42834307f6067406e80ed0262011423580430ae6022c92480b9080200343ac91330dc6193431b8de6817315b42b98e332426076c12484e48117010c27688df1c66388c90983a71c7101160228da91b3e369c0bd8da31b56484c1d38dac808b05f40bf8e511c92393c7269213074e394a002c56d0ae600140ce80fb01da0374a42834307f601d4a3b80450116576c05c84ed021e3bcc810900d1d42407c7fe80350292010c0fa88de821f51dc03a819d01da15b40878199074e3a42087c1991d2d039e36e9281066102e692480b90332065c72f40b99e720654750408b82f2039c0cf847f01724e34099811100560fac0ed808a81cf02e49c680e681731db42ad8edc808b15b42b980050262067407d80ed01ba52141a183fb00ea51dc022813900521db432e82db1dba02e4103804303ea1004087819f004210bc03380350066372a087c56d017215cc32e847f20c653340eb840105b6010c44c8e3d084e063c6fc40298ada15cc0028131033a03ec076948506860feca3b938d0266043c0158029028a11fc0c3805107d5061e2b683430c86120c2ff818701120dbc3a283850392560a0c3d11307490516212819e8273119409c938d0212067a022c56d0ae603ec07694852bb6484c48588fd219e037410380450c9a1d8c0d690171d3240640fa804308f101163a284e326ae0f3a002c005068601d40b894150073438c2c98452800b1cec39b856d0ae604c40ce80fb01da52141a183fb00ea51dc0c3938d0266001401c804502fa527c1bf818f1b5501169c680451b4606546e64045a71a037401980451e02395c7858f0903ea010c235814d087a1eca022c145008a0654735414586c63d8a022c145008a00cc06e84f311be06540fc86371cdd00e607680391cca0654781403982fa063c6d44005a71a00147af818b1e5900169c681df021e1c44a4f86d706fe069400283df203238d480b8e9911da07d401c814d121d084673681951e19061ea4f818682631ce409841e59c6205fc77441ad83ca3fe2098c6d1033a03ec07681ad271a04cc08881470a6217c42fd85070261081e0a681491df906b60ce80ed00ea15b42b986b509c6029415f84bd04424cb4af140758ada01d40ce80fb01da52141a183fb06a206b414484fb0be217ec3888130835b1cfc0c382d706d60c5ca4f8713290a4e1c12a84cd033e11fc43683bb07d5061e1bf8232814f0b6c0d68187014d06b66fc834d1d7101d61a1835100ea067407d948507f651dc0d69415219e0d0ca42856d0e7e0e140e48272835b0d0c1a895db0e0215b4271407582e251dc1a18351290a0fec0ce86ff00e9050e5608541058901d682780fb00ea0c5c18c95db0e861b44a4281430ada1c0400890cf115a06b43be82a7060a079670e817f1dad06b630b84cc8287413c07680fb00ea0c5c18c86170e861b44a4287010022433c266877d08fe0a9c182859b182901d60b8935b20ae08ac13e4017843e506c10f8011287e50bc079819d02be24eca0f8bbf06ce005c19986870d2a4e0200bc48706225062008c0110a620a52008c01100ea097414a8349002d0046008829880eb004414c8011052a4d341ae824f0e2601d4a54848703fe01c40b981318906067a03ac25d002f0d0c0f240118aea004414a8713002e54b411c82950022097403a86b7062101d614a8011002e087c09884a104ba093ca96836f291201d487385a88263087c0088295002e54b41b7958104b2097460292490b51005e10f825d27e60da41b78319209e0bc4a5c40118e260a5412e8207082e087cac085cd0d9a09649a686f504221a8c1b7814306d21bfc0d684870d4604c400b8c05002104c60988463033d06b6389829504ba081c20b821f2b02173436682590aea0af437a82110d461bfc12783110e5e104c0d6833302424fc42714211840e1c4c0b5827080d708440358bf4852b4d3410f9581052a1d12177c2ef169a2cba13ad54b1f5109ce41f832f079d08462af828483bf01142e04051804600a436e8050818b) (ReplayFast.packedGroup 6 0x1f1453588a70b0e0ed43ca8217037606841aa40af8e4201fc3a082930fba0e4c057859101834e4c43a874f10e22004439882d22be1b0435586050b7a4c4c37c927d068257942c3829f055e1004207889b0a12544c53840af8ab22aaa03fc07f014f1d040264073ac0601ca03fc6c115c901a60038744809345bc73b83611ce9000e1e2807f02ce0a4c0038069009257745c783dd0c0e000c43387890aa606041928b6680d3001c1e28167168a05c41c58069171e07a45a9853f101e004c7a78783000a060c0ab81510146029a04dc55900ff0a4c0038b7316da02bc437809b0e962cf4024873f00fe2dc2057c3930ac243645aa83232b4a2daa04dc3c502ca001c5b9839310de1f143a5885116e2101c1d7407fa33e2da2024c74503d2012202dd0d90ac231a4ad28c20809b001c36f87450e1e01348e7820b0dba0c4a026c007017900c689283ea803714f40f9400b87163d1a003c04d001600c439d87390716001c10a94d52afa0a948908b2f10d21aa41ec82ed18c9001e39d800b00620134a6d838b003605c414987390e22016c3038069162e12b496d8acf10ce21a410587890e9e001c58183ab075a0d040fa807f0a862bc4092855d15ed01fe0b280131cda550c7b8855d0a22089a02dc38b165e54ac3548541020e0bb2026c03100161cec39b87390e22536c026805b166a082c2568ad680b7535415294b5095a082c5c3404d8e761cdc0268b0d178e316a026c7370e760134a6a8553053901362a98b188063002c00d873700621c440b880c1009a082c11d837f000a3d12026c205176100c6005801b0e72013401894db00e50136026801b0e762eb400d873b0aa62eda026c00b00361cec39b8711009a082c11d837f000a05c409b8f44809b006ca6d807300161ce4018c60700c254442a087d30e962212005c6d700361cec39b87390e22002c27694db02da0e3c01889fb13f227dc9c782368063002ca6d816d071e1cec39b87390e2200c402684f507a5013610583c527de00e63068a3c8063294c527820b27760f12005c01b0e6e09340058553146d002e00d800b049a1cec39c8039074600c40b640398dae4fdc2a98a351466129c50940318aa600c2005c7370e761ce400d824d007201340058a36809b013432394db02da09e40058a32809b013450c85571465013602680d713fe155c02d404d809a1aa450d85571469013630381852c4205b443283a3101a154c50980af146218a426740398036093401c801b001627c201cc01b0e6e27ec39c89f90d521c1c441873b13ee220431284a70b6a27b49bb8647135605a40de8110806328cc0268a3480370e7c3ce8737073e006c19c803108a610ac36b94db293e492403f88588063114c21587112a3a04f410c82290f3a438ca4f9465257600e41ca85e5088e07f4130826e803700c4168839f00361e7438886d701fe536ca4f809b066e009483b409b85a204642c2403180361cec39b873929b6438ca4f94650bca0d0ca63949b070a00e42158453088e06aa00dc09b073e1e74018801b29b604c410f86d708a6438c1ca85e5027e07f442c413fa962111c130409b8062006c1cf818c8063026ca4f401b803604c439c839f206217d42f2879d29b6527c16b86d7010e47cc9cb816f282a024419b9547274a00c2098c01b28ca1cdc1c2401b827e006c04dd4db294645ba00dc141027e0b441cf873b05261cdc388809b00360864136401b873e1e74900873b05261ce43888c39063a536ca32810f05820bf414c844720da0ffc00d409ba9b64804160809b02620f820a0c39f24021cec39c81410c821b4cb084141873e05041ca949d21460bec2294141873e480439d82250c9251fa00dc16d05420bbc00d413f873e0b441b8924f029e528c90141398316063c72f4133802639f2098c14305410446088813f022228dc4fd87110e761ce4527801929b605b49dd83c50416154c1264111822214f44f581310e761ce450480190d5206142754131822214f42ac8a0e8223280c4f88611022228e40d9816d02621d0c00c86c10d524624aff8a310c66284c8778054826328e451982b710de04a63a5919f145d044639d8a3300b6191c13b410f89f2131202dca0300b628ca083c5d903e504162a081f281bb15d4332831f01ba121c9f894b902071c4c8dd80f1038e032a06ec4b1095e037207dc09709661412074c45501bb0d141a38084817316f4269408b8e52022c05c833907561f4481d93930e520fba05cc72901160ce436083ab252a153c3ea8a4102da2004355927f0dce548c524408b870e0f5c04583b102ba192ca3b907f01da42d2045c38f02d90206107800480eb08ec00240498c3e49bc1bb8202808f12ec072403582ba01d2016c02d2659003e007815d02a2375c0ab8db50116373417082e31bb2374412594150a31003e2b681511baa05746eb808b1b9a003c02380431ba636844e5828d074e376a007c04902be05446f181571b6a37946ea85751bc203a4200815d1bae07d401a8ca71946022c6e6814101024b5c87f875727221d643ad87750ffa13b436286e10dc604a46f3800f020a041c42390cf09e2377c1f3944908ca16342ce84930932374c21d84310c9e074c13585e2809305440a081571b6a05746eb8dd502be378c2ba8de1080203a40408de51bb207d401a808b1b9a0b841718dd10092))) (q (q (ReplayFast.packedGroup 6 0x150c81a4153955e309c252864d12c6259c14f82a909d244cc93588b71c89012e034803180ea52141a180d50a621ad43a18c750c0e1b440a98547009616ac0b0822d00622c6caaa92df2a2105862f485fb22724cdc336845e8063151c298803120661732025d5e30d6e00d2018c6b51096035401883e700961e3c0db8c67070e2ef4187911b155d054e62680d517ea150c925806110ce2c6c3c482930da21ad429880ab045a054c01891250f1e0f3c18794f509c5054e0a985e11e79054e2f084f7205501d603a86bd097608ec29a819d01da082c07286170f020c3c6138cbb08d63412035c06b003d053611292028223025c0b7810d05260be2042c41902c20212001c003022100a60018028811b000c046401f8006007a0a5c00305bd052600181f68287000c1b5401980060062034c00300d105060018380827f000c58c413d800628da09bc003137504c60018c76824f000c52b41198006327a083c0031671038e0018c9681b7000c60640d78006327206ac00318f503360018c728183000c1c140bd80062e3a05cc00316e1022e001837e80870c649f88174806f3ce404580431e2e02e4aed810d00e22464a0183031e5619b479180371e6902e6867841f01e6024483f8c8125ee10fa045cf170172001c2b98f3700aa141447d842502e612ecad183d1017a15640418a352192022c3718f2a817b000c79c8a3914ae14dc29e8f07141e507c03892f5294902e62ba8f1680cf001c02a404399d600cc783811502fa376a01bc1f1006e3974071846b05363c5c021857305263cdc79c814d0802019c217843d287e088a057ccf702fa32ba055c61702f1029e33086670139028616b839d0661022625d86cf1026001203fc2cf0dba049a039c80d0baa53fa02ec063135900760a9801c80b307443cd80d8808b011474f846f203901360018384808f138c1e48286801f297c3c78aa8801b283c05689ac80071d04007804d00e60034003805d00060d645d98073000e00342a98bbc8007001c0398059001e0034023805d00fe1d04256800280ff2a242568a7680bb001c1ad80470e1e02e2023c2ab045e01cc02c800d001e1d04003873f01422f042de830f02e2011ca4283430b96174c7ae40479e823d4431b9474801b01cc044837506ee003c3a08007001a2b0c5c4833d190e4c5c648878f096e2cca006c00d01121c840038047033d00363a08073001e0224390872306ee0dd402e800d00fe0aac0f7854b024a028ca6287a5054501fe1498007155e29dc19e859100fe07bc2ab8a9a801b0174039808906ea0ddc00787410526001c0068c8715862e2419e9317192202f4ad284da801b0174039805901120dd41bb800f0e820a4c003873f014e0aac46095d9015602bc29f80c116f625ec19e800d1c02442c6ff40c187822dca057ce0d0b963892053c07300b202241ba800706ee0174390800f0e820a4c39f859114ee16f419e807f155e0b5c1128a771522059c29f80af20960e1c1b8878f014e17247e640af8faa1f4c40088112bca19f4a4c4089800e1c3c057835b011202e610583d48113001c039800f00b21d04149808926ae02bc1ad86bb070e0bfc06682ab01722ffc05582b281730aac168870f0b7a0fc41e681af26920ce41d487d507c61afc3628119050902be03980590e7e4d5c3a08293001e017416b95dd0d721d74aea80a7047e420484194ef04ea3e4a053d5db06d902263a0829300e6016400780072bba4d5c5618c07015602245c481b1067a1e4c0d481cd2baa38a2044c07300b21d0400382932bba2b0c9ab8c070156033471a853f18e901fe3558ac31dce29a41dc862b077e02e48ee82e6801f1d0439f8b2f000e01cc14986b900fe1f7456282ab00ba1c3c02c80af014e1c8c0078089279215dc06a84450386091c0a7408985261ae403f87dd001e0754044400f8e7e001c3a0829300e61ae403f87dd00b202bc053805d0e1e003c605854b018200140a8814481832cbc0038ac505560a4c06081c301b6244410c8888818310d40038ac5165e0b04645947d0f1e3252007c435165e001c56282ab133a0a4c055800d1c1a14fc63c400d8aea172ca6380051c42386c711800f091a123c19d800c814f2b1459782ab26ae302caec80a6815f1ae43ee8ac5165e0aac1ba87a326ae101460580a7815640dc2e58e1c80ff01cc39f800718f21cfc039800717a21d04597838b052601fc562847b0006016463881e90f96302c3a6883506b2318203fc7410e7e2cbc03980a100b101ce2b083930e821cfc0398b2f00fe0aac3138ae5075a1f5c40690b70ab212243648c231892095c068407f80fe01cc39f8559155901962af855900c90286155821280ff1d0439f8073165e0a4c23d84350c4e225c1bb807f03c215645dc855f0e7a312406885612b4a308a03fc73f01fa01ce3a0804d052601cc03f80a7015e0e349c985910b7a0bfc43883530d82028406b40af852601ccae440a7852601ccae4807f0b22029c1c980c101ad029e149807300fe164417f86bd0e4e17b436082cf08c24e4c99c8828813715644d9407380e61c3c1058073000e0d6c03f83d480e7029c05787210526026c1c986ad067a0ae41bc82a50b5616d416580728137041c3a0809a820f02bc1bd40d78b220bfc35585bd05d60e4c9c993130df249f418a887310de0abc156833d22be) (ReplayFast.packedGroup 6 0xcb40ed86fa816b0b8c741409b8f0e07ec16a4011816a0042044c5f10bfa1ba203bc28d08aa53dc1f5407581e605da039c64d00d101b62a0803080971c4c82781b70099005600a8142801f1b7403684c3022601440b582c88007001c1ea84bb001e1af436e820b01ca01bc30b8003020233f2007c00700ee1a3c026807500e61a9c41888690e9e217481d84d50d0e148425d80890ac246240078559105229b40258506811329dc8258ac480eb0e1c1c9838f00ea46f4534400f801e2a64ad28abc801f224c2ac800e80ef1b7429084bb0526314490d407380fa01ca03ac39307162a22039c0c1000605c408080891e8901be0a0816b0099014e09c821080833d3c0c78e7c807b001c00181270ab204f2001c073007a1b7c001800700ee01ba01cc6df000e0102001c0e1000600e42aa8a328073026c15b400381c201d40018a19056e21bc3a5919f1429000e06a8075071a038400183c501520b3435882e525f2093436395a51489000e01e807501c201cc06a8531052600e40d980ef02da000c10d864b28aa1884a678053016e02ec097802e8073181c01c40ef80ea1ca407083cb01dd01d6070803d0e7201d2070c743007b00f4041855914261584041403d807a020e003801a807b03ec03980e101aa0e3418d80fd0c36129402b82930b5600f40019103077e15642198a2e807b035407d86c10ae218b401e95a5010503f639480ee81f7001c1f940e1800e03540b680e114aa290c306830f2bd503860b680fd01aa0e24449809b90de15640944073800e01cc04d89bc80e701cc06a83d70b6e21bc3a1801b0ab208042af90d9049a284c06ed5a5146101ce30980d501de17140dc81f300e6000a06ac00713fa15644f8403f905a2034a8994a7039e0a7c01f405d936604dc29e805c81470194a6d8c6080cb1ca403240938786018e1b094b880bf05348b7837080370a4c09388a10a42290c02f83c50d7a47741df8433003658e202fc8a11486049c52a83351496006e02f80930035017e02f89fd07160f1416681270d62290c187959880bf028c1e281270f1e01f4521816d14aa0e3c9c7833d15062944342829f0c72575c02f806281470f1409380a313fa1e3c03e8a4302da29548cf838f067a579a051c3c507160b341a98127141e1844358830f23d1024e91683b0803712ec35e8127148618340498a0f024e006c51c409381ca27f2039c2ab024e14ec0498865101a290c35780a300e6177486540a3948616ac2de806e8127049c8cf8a4280ef290c02fc07700e90106020805e80ef1d0c52a81270d5e16ac149919f0866218c1df87b7100201dc29091dd09c61af408f83c52bca0cf4a78407794aa16ac093919f10c62004432915f289606bc4168433077e19ac516812d112a579428783c5252e1af4270869b097a0874ac18093005e510c16c81dd039e292c03b816c80eb01a436f805f09762282037ca5500be06fc020c4bf0a621d0c5288293078a010498883392396138c1df8a43024e4ba4432915f0d62099c52592e308d9010652881270d2a1a8c34d86b50b561bfc020816d148610cc1df84e3271a125c140405f824e29543a18a510a621ad414980a509c2047c1df805f078a1ac497488630f6e1b4405989fd059a0ba419c806f0e09017e52a82930a621ad427083bf024e017c037c5ab0866290a02fc1bf14a9012e166839925f20344360839707f900c651c800b8062035400582bd00960a6402f8bf50042150c698821905ea03eca59405f80620a642558c6718ea01a435a91df00bd012e06a804b0a862fd4018800b053212740cf405f81aa467c434874f2a222c6c432915f0d5e10cc13385ab29f5012e018800b057a3f2c6268299033e13cc278849d1e3e3f049f881d709c5002e2988031052615bc03485210a66012c005871300be4924037934b09ae01c4a0f920108ae22dca55406f80161c4c02f806f2972064c0519091058e2434a9c406f8e26017c06a8115022208fc1b2819f032e062478f854317e9017e0a786ef022a4fc4180400b977a05c4187800a809700c406a804b177a05c418783a52aae3d3c67b8141033e150c0db8bf480970354389804b1f56150c0cf8bf50c3207042eb404b8e260354909835f033e06245fa85430266063c7a740318ae601d4626803118f21b1406a86a9009601bc2d580dd16360384557925d07422194431885d105a200483395e50dce2dcc35e866b067218fc02f8387071609245de9251236e0a4c03884e480bf054c284805f18de073c278859682a72ef4187882681c3037458d8075189a00c463c804b00de16ac32686c501aa1aa44b18967045e054c431885d10d220043c5874f0dca579437385110a262dcc19f94c9177a0c3c1c583ad05620384279819a82a700c40b08c7881bb01d4626803118f2012c03785ab0d8a03543548241155e186c0a980d50d52218c42e88691002419c3a795e50dce55f4a628b7306722ef414f83732952087c0ba941f04c501be06a86a902c2217443490670e9e01bc58d838f298a0904abe904b07560a7c5578bbd16e60ce41b994a901ba05d4a0f86f680df058443192e318de01bc2d78c6682c303540a9c3d918cd01be9718c6f0d8a0354354882b1002212403786e5184e144428984a500ae2abc92e886710d21e243a78153075a0e2c5de8713044a49440c4816317ea)) (q (ReplayFast.packedGroup 6 0xaac02e4037852604541808066805b03fc35e80bf064e0222014c5f50bfe0534112825b08f9006e0dd92d0800b0414000c00500020e1c003805905260ec40cf86dd0626020417c85210362574426d4017834a005a007c00b0a8214fc06d400580e6035c00782990a5e001c03980d7001e0a64077821f0e2604bc000839d000a0554193829301d205e405881292426006c02080cb026a01ec0d485ce8037148400cc0550023007c2a1806a800b001c14c829301d200041ce8059043e1c4c00881150196001406f91f305ea52bc17981a1025200640168521003605f408b806a80370cf41e2401180020f0c1b081c30161003e02c82d700020e74039821f0e2604bc14980d701de03a4a63829700b615cc23f800f034204b43a884e3008e0f249c6830b0665003e039821f0e2605ec2b99485085251dc0ab82930e2604bc90e400586c21c4c08a8010800300a4007826905ae087c1b8871300021b74ad2808702de01cc0044001800a00a416b821f06e200049fe8075053100060028029001e006c16b821f06e2415c02c871300e6000400480d7219e05bc2bb810d05921b6c5d58163022a0e3c8c14005801e09a400d8059298e0d0c0028151007500a602c821f001e00a401b801a807708a448a4037a0ae0b5c1b8806507360b5c134805f0dba00fc189800107fe111c01b402985ae003c00d821f06e2415c0038059007600fc134838f00920004014806d1f6500fe36e94c7000a04ec198403b801e087c16b8371000e01641c781ed05ae09a402f80c91cee531ca4285850aea4dec1f68044801f00fc007803b0ab204fa01dc03f0ab2003c02c8393162e5594567400f80b21e3c02580c7001e00ec30383932312158418d8c32801f012c2ac8059018e1e3c06880cf001d012e2ac808500b2012c007c64b05ae087c1b88713030e003c032404b817212e4098403f80360b5c10f8371000e0164a0a800b0096015c01f808580e600ee16b821f06e2505438980e9022203cc09c809d007605ba01fc0070232016405e86ad067a1e3c071821f0e2606dc32580db007e04440a180e5022a07640e481a0807f5434304803f10a9015e00d8007001601642ab878f00ae30fc61b8b5f066a30ba02bc01b000e002c02c80c70a821c6c2a9886310021e3c389808516ce028c62c833d0d86543437381870b56015a042c64b0e2606dc10f8059018e006c003800b0a821c6c43387892a2e047c432880d0fe61e3c16b8371001e12240c38085012a11cc64540858912300c22083bf05860c22025cad9020e2cdc2ab855316022c3cad28b2d066a2c9200dc2d7043e0dc4867905700b2006caed9485010a272c11e92ff0096057c000921c810b006c1a18059298e0b5c10f8371282a001c389807301d2044405b808480370b5c10f8371282a001c82b871301ee01cc000801b01d204440b68391006e044c042c153076100de042803681ef0b5c10f8371282a415c02c8713022a01cc00080e9020615dc07b85f301d2070c378819a807717cc0748713022a016410f91bf0076098443f816081ef087c389817b0272017a058d43b0e2603a4099821f030603dc094887f00b3087c1b9807300b2060c05884872952087c1b990a30d7a1c4c40f8122816301641b98073043e060ca0f94a880b301cca54871301f6029c058821f06e6428ca548713282a01620e3c7130632086424341c38a5e14cc0bc40958c4a16d404a408b82e2022a0e0c34f1e3d06fe1949182837702140cc8e588117022c0df81bb007a4e343fb829303ce137a0dfc1bb007a0a4c13f41bb811600f40dd81b5037b054400241bb807a06ec67e8e67022a06f40ab856d046506f60dd92ff1ccd06ee01e818b000a05440ab8e5b19d2045447241b5831e065478241b382be0012015c021243a00ac9b141b18a4247741e484e30d7a0c4a0d7c531053102ae2a080aa80eb01cc06b404f8c9a013a02dc07500b506ae128805a814f029c02d405780ae016a0d4c45d00b50696326949a8207040c02d40cb8196016a0d0d58300b5066e242805a816302c402d408d811a016a0c9c2f700b50636afc805a83130c3402d418785ba016a004c00900b50616145805a8307560402d41818506016a0bfc26500b505ee12f805a82f30aec02d41778c9a3b9a0b4c5c300b5058e81e805a82c3575c02d41538396016a0a1d5ad00b504e60da805a8267510402d412f8312016a096d2ad00b504a689e805a824b19349294111a252016a082c74300b50406335805a81fb199402d40fb8cc2016a079c63f00b503be31e805a81d3186c02d40e5856a016a070c4ab00b5035e252805a818f1aa43588434809f016c06a80c70ab2158457b81252b4a2bc4589816d027e234c2768543009e01f458b40c781aa13b4003805b020e238c06b8b371636155c58081252b4a2bcc0638b2c81af01f406ac00700ca0d2a066c39f01830b5c0a140bb859e03a2000c56d000102160cb92bc80d30834042405b800e01a4066805b01762f3452880d5020901a6066805b0176001c0608a5110ce15040b387890aa6060462e811f0a4201a4149802080d3151c07a806881ab033405d860d190d03362ac805a818302ec8cf8c8680b70334060886f000e016c63a40cd988e001c2af8c74818302ec3a5919f18c9016e1c9805a81770334003855901ad02de089811b1036) (q (ReplayFast.packedGroup 6 0x400280090c2e05c4005800703fe576c98783610ba1001e0048001001600143688007009a052403783490491001e00494150526000400581d5068600143688171000e0b5c8279157087206cc01a81bd035a0ccc0f1800d001e05a2006c6b502b5002e00283070012001436880010016025c9e4816f02360434037823e801700240b8800d001205c430b82190015003e000823102ed0016004861702e20a4c002800b021a08640b78097001b024c00d400b801600342238063003500361ff823e8017000404b93c902de0be4089800e800b05c41498573000a0b4c04b8071100a2f2497b80a0800b15cc2ba8001290a0d0c0b8829300e6433c30b8005014e040407d843901f205bc9718185209e046c02881931fde106c0264005800a15cc2ba800103aa0d0c0b88007052601cc0058361001a05bc04f81890022071c0de40118ae6001c1498144801b505430b80010236014406c81c5035a00747ec83d4801700142b9857500020754a4281710526433c16b800b06d24bec90e400b800a05c414980730002013435e857303aa5214a0a90cf0922060490e40058ae615d430b8073021a05bc04f8189000e0a4c10c8144800300240008009001605c4827800d002e0012006c00902e214c415e86b50012185c005942f0166207c83b823f012e0864049400b8012002c000c00102e1002e008800b001200341b0858506e600d43e040118022022c09586d10026051c9c681590f820d8400440138012022c1b080150122025c0094015a82a09f2009c293037d002e005801186e60032007c1970381000e00180130279000e033800f007a004c00887290002000c3098a350d52462406e83b080271564008c011020a020a008c00700aa01cc007c07d007900360b88008801701f40454009801201cc0068173000e002a006c00900e6003400781bd078a00e42ac80a90279003e0068011052615cc00a40098022003400486bd0ae60a4c00782192436004a007c009001e0a4c008805304160062007c007001a03b40ce815f082a0b4c005829311f5002e005800e80130414007818b031e0044006801f05a6002200fc08b0686531c000804d1cb64c1c74a8219037a071472880b50789002e02a806502ce002a001c003026d0066003801d00a9003e0068343290a0044007821902a20b4c3af83fb0ae60a4c0038019037a0ec483194cd00550066149800d0ae6003c00880158416004e35e800d0022086497b822c801f00342b68019002a00341a19485001e03b4003801300aa0ec405d95a5078d004e00680ed033a001c009820f003b007c032806c801f006400782cf0d7a00441f48066801f014c00c82cf0d7a00441f48065003a001c007401d800e088200cc08b001200640009251003a06540068105034a013c1528f00803b003408281a5009e0a947314019809a06d4733400981160b5c92880cd002a00341a1801101da201493480d3004a008c04c836f009a000400486d1009e0ccc1e395a506ae1884032801f00aa003c0304015802a03040454015801a00cc40280ed033a057c073832d082a001c00882cf02ea0b5404d909f034e494414786950282047411a81a3033d004600a801100321c4434e86910e260034a428343003a01e440c815102ba067c00f8065018a00c416180aa803b1c4c045869b28ee0674076802d19760654671401580321c4c388800d061e059c0b2871300ca158440c8b9b0a6a06740768780802300340088191031e062c67582d3199100460068cff032e066467182d31975003600682931a6212042f884690bd2037c008871301161a742fd801d015e347400a808f01d64f249e992ab0d9603840d5812928aa063414c841100d20ecc1368077021600ba00ec00d00331c4c01e4015801a0a4c6988481002202bc955849d035e01ca008c2930902508c3898d31015e00f2006c011057a0a6400683db023e005401082bf00e6038200ac011057a00341ed811f0786053c00a80a50032010c1de808a803300340a783c306320f6c08f8011057a43d400c814b060200f200cc0150d6a004415e800d07b6047c97b83c3048a0414928812500ce51cc15280d4802b0044003829900e6035c0cf4011801a0f6c08f83c3029e00440458565000e14c42908001009a09fc02a401182aa1af4087832b048900360068521001a005410c82bd0532141423a8108801b009c00a8219001a131c008804102d61b5c00a8219001a045426b856f0aca115c00c82f4802314c4000400d804e0a6419080292836005410c8299057a1bbc00e80fd000e0bd401b819f093a0044006805d037214f40568126806f005410c8299057a1bbc00e80fd000e0bd4013862104a652fc008839d08a1009e00a82190dde009c01e876f028200dc15e829905ea00740038621002100de00a82190ede022c3778115098e001c1d2827b00e60232013c01504321bbc045821900fe022c14c8505000e03c420483a5051a02ea00ac037002a022c35e8027057a486a013c521006d0056022803705860054377801d2376179401f856f0a0a11d407e82430075005601b8045058646ec16b8015005205fc07a8072802b46ec2808121096611d400a8027013241cc14682910fc605fc91386f500e5011601b852105310106026876e807f0b0c00080c30a62138c1db80a48077045418082f5297e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31878 : (runProg 6 (evenMask 217) (s31878,get4 s31878 0) p31878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5963 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h47 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31878 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7661,(R u1 Z6 1)⟩,⟨(R u68 Z1006 68),(R Z4840 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5698,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z6782 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3993 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5110,Z1161,Z1161⟩,⟨Z2026,(R Z5856 u114 114),Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z6947,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4389 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,Z5267,Z1329,Z1329⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨(R u128 Z3097 128),Z7176,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4692 u114 114),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5410,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7412 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z7787,(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R Z5728 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z6823,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z225,(R Z4048 u78 78),Z225,Z225⟩,⟨(R u32 Z1184 32),Z5161,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2061 112),Z5954,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2943 121),Z7005,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z446,Z4498,Z446,Z446⟩,⟨(R u91 Z1377 91),(R Z5300 u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6316 u16 16),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u128 Z3197 128),(R Z7200 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4729,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1594,Z5539,Z1594,Z1594⟩,⟨Z2659,Z6714,Z2659,Z2659⟩,⟨Z3517,(R (R Z7444 u16 16) u30 30),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R (R Z4892 u78 78) u114 114),Z1104,Z1104⟩,⟨Z1945,Z5752,Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z6865,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4178,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1230 u96 96),Z5188,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R Z7071 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,(R Z4597 u114 114),Z546,Z546⟩,⟨(R u32 Z1413 32),Z5336,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2358,Z6382,Z2358,Z2358⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7295 u16 16),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨Z895,(R Z4770 u78 78),Z895,Z895⟩,⟨Z1718,(R Z5576 u114 114),Z1718,Z1718⟩,⟨Z2684,(R Z6738 u30 30),Z2684,Z2684⟩,⟨Z3587,(R Z7470 u16 16),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R Z5067 u114 114),Z1125,Z1125⟩,⟨Z1975,Z5815,Z1975,Z1975⟩,⟨(R u128 Z2894 128),(R Z6917 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4246,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5227 u109 109),Z1288,Z1288⟩,⟨(R u106 Z2183 106),Z6170,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3068,(R Z7118 u30 30),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z592 68),(R Z4642 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z5382 u109 109),Z1476,Z1476⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6466,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3373,(R Z7354 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z961 91),(R Z4794 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1803,(R Z5672 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z6758,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,(R Z7568 u30 30),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7683,(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z4845 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z5705,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R Z6787 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4008 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5114,Z1165,Z1165⟩,⟨Z2030,(R Z5860 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2931 121),Z6965,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4398 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z5281,Z1336,Z1336⟩,⟨Z2239,Z6278,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7182,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4698,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1555 32),Z5414,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2583,Z6594,Z2583,Z2583⟩,⟨Z3456,(R Z7425 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7810,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z4873 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5738 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z6829 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z243,Z4133,Z243,Z243⟩,⟨(R u32 Z1196 32),(R Z5167 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,Z5964,Z2068,Z2068⟩,⟨(R u57 Z2947 57),(R Z7043 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4518,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1385 91),Z5304,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 Z2274 112),(R Z6328 u16 16),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R Z7228 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z845 65),(R Z4751 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5553 u114 114),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2665,Z6720,Z2665,Z2665⟩,⟨Z3531,(R (R Z7448 u16 16) u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z4896 u78 78),Z1110,Z1110⟩,⟨Z1959,(R Z5793 u109 109),Z1959,Z1959⟩,⟨(R u117 Z2847 117),Z6885,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4198,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1234 u96 96),Z5194,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2167 106),Z6068,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3011 57),(R Z7077 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4610,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1424 91),(R Z5355 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6406,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3319,(R Z7299 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4776 u78 78) u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1738 u42 42),Z5580,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2713 u114 114),Z6743,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3594,(R Z7477 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨Z1984,(R Z5828 u109 109),Z1984,Z1984⟩,⟨(R u128 Z2902 128),Z6923,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),Z5232,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2187 106),(R Z6196 u30 30),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3075 u64 64),(R Z7131 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z609,(R Z4648 u109 109),Z609,Z609⟩,⟨Z1495,(R (R Z5391 u109 109) u114 114),Z1495,Z1495⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6474,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3380,Z7373,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z976 4),(R Z4798 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z5677,Z1814,Z1814⟩,⟨(R u117 Z2739 117),(R Z6764 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3645,Z7635,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R Z7742 u30 30),(R u1 Z17 1)⟩,⟨(R u53 Z1027 53),(R Z4850 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R Z5719 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z6794,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4025 u78 78) u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,Z5137,Z1175,Z1175⟩,⟨(R Z2051 u48 48),Z5865,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2935 121),Z6978,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R (R Z5286 u109 109) u114 114),Z1340,Z1340⟩,⟨Z2250,(R Z6298 u16 16),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7190 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4706,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 Z1562 32),Z5521,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2634,Z6638,Z2634,Z2634⟩,⟨Z3491,(R Z7432 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z1082,(R (R Z4878 u78 78) u109 109),Z1082,Z1082⟩,⟨Z1926,Z5743,Z1926,Z1926⟩,⟨(R u53 Z2819 53),(R Z6842 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z251,(R Z4165 u114 114),Z251,Z251⟩,⟨Z1205,(R Z5178 u114 114),Z1205,Z1205⟩,⟨(R u112 Z2076 112),Z5982,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2953 57),Z7057,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4538,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1390 91),Z5308,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6336 u16 16),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u128 Z3246 128),(R Z7250 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z871,(R Z4759 u78 78),Z871,Z871⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6725,Z2669,Z2669⟩,⟨Z3540,(R Z7456 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z4900 u78 78),Z1116,Z1116⟩,⟨Z1966,(R Z5806 u114 114),Z1966,Z1966⟩,⟨Z2878,(R Z6891 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z323,Z4219,Z323,Z323⟩,⟨(R u121 Z1268 121),(R Z5202 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2174 106),Z6088,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7085 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4625 u109 109) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1446 u96 96),Z5361,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2413 47),Z6426,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3341,(R Z7305 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R Z938 u27 27),(R Z4781 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨Z2717,Z6750,Z2717,Z2717⟩,⟨Z3614,Z7501,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z5083,Z1135,Z1135⟩,⟨Z2000,(R Z5832 u109 109),Z2000,Z2000⟩,⟨Z2908,(R Z6934 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z367 68),Z4293,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,(R Z5250 u109 109),Z1316,Z1316⟩,⟨(R u47 Z2194 47),Z6214,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3086,Z7140,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4678 u114 114),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1499,(R Z5395 u109 109),Z1499,Z1499⟩,⟨(R u112 Z2498 112),Z6509,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3413,Z7388,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4818 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,(R Z5684 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z6771,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3671,(R Z7644 u30 30),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7759 u30 30),(R u65 Z22 65)⟩,⟨Z1044,(R Z4855 u78 78),Z1044,Z1044⟩,⟨(R u68 Z1864 68),Z5723,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),Z6812,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4034 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5145,Z1179,Z1179⟩,⟨(R Z2055 u48 48),Z5869,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2939 121),(R Z6997 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4482 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R Z5290 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6308 u16 16),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7194 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4721,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u15 Z1569 15),Z5533,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2645,Z6674,Z2645,Z2645⟩,⟨Z3498,(R Z7438 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z4882 u78 78) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1937,Z5747,Z1937,Z1937⟩,⟨(R u117 Z2833 117),Z6851,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z270,Z4170,Z270,Z270⟩,⟨Z1218,(R Z5182 u114 114),Z1218,Z1218⟩,⟨(R u57 Z2100 57),Z6022,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7064,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z523,Z4551,Z523,Z523⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7261,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨Z882,(R Z4765 u78 78),Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5563 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,(R Z6733 u16 16),Z2674,Z2674⟩,⟨Z3568,(R Z7463 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3866,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1120,Z5057,Z1120,Z1120⟩,⟨Z1971,Z5810,Z1971,Z1971⟩,⟨(R Z2884 u64 64),(R Z6902 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4230 u114 114),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5207,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2178 106),(R Z6112 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),Z7112,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4634 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u30 30),Z5369,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6450,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3355,Z7334,Z3355,Z3355⟩⟩,⟨⟨(R u91 Z948 91),(R Z4788 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1789,Z5658,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6754 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3619,(R Z7527 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3982 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,Z5104,Z1153,Z1153⟩,⟨Z2016,(R Z5836 u109 109),Z2016,Z2016⟩,⟨(R u57 Z2918 57),(R Z6940 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4302,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨Z2219,Z6250,Z2219,Z2219⟩,⟨Z3092,Z7154,Z3092,Z3092⟩⟩,⟨⟨Z657,(R Z4686 u114 114),Z657,Z657⟩,⟨Z1544,(R Z5405 u114 114),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7400 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z990 4),(R Z4823 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z5694 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z6775,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3689,(R Z7648 u30 30),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7663,(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5701,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R (R Z6783 u16 16) u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z3995 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,Z5111,Z1162,Z1162⟩,⟨(R Z2027 u111 111),(R Z5857 u114 114),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2928 57),(R Z6949 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4390 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z5277 u109 109),Z1331,Z1331⟩,⟨(R Z2236 u111 111),Z6270,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3098,Z7177,Z3098,Z3098⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4693,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1551 u78 78),Z5411,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2576,(R Z6556 u30 30),Z2576,Z2576⟩,⟨Z3451,(R (R Z7413 u16 16) u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7797,(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z4870 u78 78) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),(R Z5729 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2805 u114 114),Z6824,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z228,Z4122,Z228,Z228⟩,⟨Z1186,Z5163,Z1186,Z1186⟩,⟨Z2062,Z5961,Z2062,Z2062⟩,⟨(R u121 Z2944 121),Z7009,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z452,Z4502,Z452,Z452⟩,⟨(R u91 Z1378 91),(R Z5301 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2270 106),(R Z6318 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3199 128),Z7206,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 Z1597 91),Z5540,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2660,Z6715,Z2660,Z2660⟩,⟨Z3527,(R (R Z7445 u16 16) u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z4893 u78 78) u114 114),Z1105,Z1105⟩,⟨Z1949,(R (R Z5790 u109 109) u114 114),Z1949,Z1949⟩,⟨(R u117 Z2844 117),Z6870,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4182,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1231,Z5189,Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),(R (R Z7072 u16 16) u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4598 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),Z5337,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2368,Z6388,Z2368,Z2368⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z7296 u16 16),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨Z901,(R Z4772 u78 78),Z901,Z901⟩,⟨Z1724,Z5577,Z1724,Z1724⟩,⟨Z2697,Z6739,Z2697,Z2697⟩,⟨Z3589,(R Z7472 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,Z5069,Z1126,Z1126⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u128 Z2896 128),Z6920,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4249,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R Z5229 u114 114),Z1302,Z1302⟩,⟨(R u106 Z2184 106),Z6172,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨Z599,(R Z4645 u109 109),Z599,Z599⟩,⟨Z1479,Z5387,Z1479,Z1479⟩,⟨(R u112 Z2491 112),Z6469,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3375,(R Z7357 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z966,(R Z4795 u78 78),Z966,Z966⟩,⟨Z1805,(R Z5674 u114 114),Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z6759,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R Z7693 u30 30),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4846 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z5706,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z6788 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4017 u78 78) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,Z5129,Z1169,Z1169⟩,⟨Z2033,(R Z5861 u114 114),Z2033,Z2033⟩,⟨(R u121 Z2932 121),(R Z6972 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,Z5282,Z1337,Z1337⟩,⟨(R Z2240 u111 111),Z6280,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7183,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4701,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5415,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨Z3460,(R Z7427 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7823,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z4874 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R Z5739 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z6830,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z248,Z4142,Z248,Z248⟩,⟨(R u32 Z1197 32),(R Z5168 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2070 112),Z5966,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2948 57),Z7044,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4520,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1386 91),Z5305,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2275 112),(R Z6330 u16 16),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3233 u64 64),Z7239,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4754 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5554,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6721 u30 30),Z2666,Z2666⟩,⟨Z3534,(R (R Z7449 u16 16) u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z4897 u78 78),Z1113,Z1113⟩,⟨Z1961,(R Z5794 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2848 117),(R Z6886 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z304,Z4206,Z304,Z304⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R u106 Z2169 106),Z6077,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3013 57),(R Z7078 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4614,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R Z5357 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2388 112),Z6418,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7301 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z4778 u78 78) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u106 Z1743 106),Z5581,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2714 u114 114),Z6744,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3595,(R Z7479 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,Z5074,Z1130,Z1130⟩,⟨(R u47 Z1986 47),(R Z5829 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u128 Z2903 128),Z6926,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4278,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),Z5233,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2188 106),Z6200,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3078 u64 64),(R Z7132 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4673 u114 114),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1496,(R Z5392 u109 109),Z1496,Z1496⟩,⟨(R u112 Z2495 112),Z6486,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3382,Z7375,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z978 4),(R Z4814 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6767,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,Z7637,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7743 u30 30),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5720,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R Z6796 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4026 u78 78) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,Z5139,Z1176,Z1176⟩,⟨(R Z2052 u48 48),Z5866,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2936 121),Z6980,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1368 91),(R Z5287 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2252,(R Z6300 u16 16),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7191 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4714,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5523,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2635,Z6646,Z2635,Z2635⟩,⟨Z3493,(R (R Z7434 u16 16) u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z4879 u78 78) u109 109),Z1088,Z1088⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R Z6843 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z253,(R Z4166 u114 114),Z253,Z253⟩,⟨Z1209,(R Z5179 u114 114),Z1209,Z1209⟩,⟨Z2079,Z5986,Z2079,Z2079⟩,⟨(R u57 Z2955 57),(R Z7058 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4542,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),Z5309,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6342 u16 16),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3263 u111 111),(R Z7252 u30 30),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z873,(R (R Z4760 u78 78) u109 109),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6727,Z2670,Z2670⟩,⟨Z3550,(R Z7457 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1117,(R Z4901 u78 78),Z1117,Z1117⟩,⟨Z1968,Z5807,Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z6892,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4221 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2175 106),Z6094,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),Z7091,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4626 u109 109) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6430,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3351,Z7316,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4782 u78 78),Z940,Z940⟩,⟨Z1782,Z5654,Z1782,Z1782⟩,⟨(R Z2718 u114 114),Z6751,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3615,(R Z7502 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z5085,Z1137,Z1137⟩,⟨Z2007,(R Z5833 u109 109),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z6935 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z5257,Z1317,Z1317⟩,⟨(R u47 Z2196 47),Z6218,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3087,Z7141,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4681 u114 114),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1531,(R Z5396 u109 109),Z1531,Z1531⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6510,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3415,Z7390,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4820 u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R Z5685 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6772,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3675,(R Z7645 u30 30),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7764 u30 30),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R Z4856 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z6818,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4037 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5147,Z1180,Z1180⟩,⟨(R Z2056 u48 48),Z5870,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2940 121),Z7001,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4490 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R Z5291 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2266 u42 42),(R (R Z6310 u16 16) u30 30),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7196 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4722,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R u15 Z1573 15),(R Z5534 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2647,Z6682,Z2647,Z2647⟩,⟨Z3501,(R Z7439 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z4889 u78 78) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1938,Z5748,Z1938,Z1938⟩,⟨(R u117 Z2834 117),Z6852,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4174,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,Z5183,Z1221,Z1221⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6040,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2979 121),Z7066,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4552,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1405 32),Z5329,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2348,(R Z6362 u30 30),Z2348,Z2348⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7274,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨Z885,(R Z4766 u78 78),Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z5564 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6734,Z2675,Z2675⟩,⟨Z3581,(R Z7464 u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,Z5059,Z1122,Z1122⟩,⟨Z1972,Z5812,Z1972,Z1972⟩,⟨(R Z2885 u64 64),(R Z6907 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),Z4234,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5223,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2179 106),(R Z6130 u30 30),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7113,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4637 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u30 30),Z5370,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2418 47),(R Z6454 u30 30),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3357,Z7339,Z3357,Z3357⟩⟩,⟨⟨(R u91 Z952 91),(R Z4790 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1790,Z5660,Z1790,Z1790⟩,⟨(R u53 Z2726 53),Z6755,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,Z7540,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3984 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z5106,Z1157,Z1157⟩,⟨Z2022,(R Z5837 u109 109),Z2022,Z2022⟩,⟨(R u57 Z2920 57),(R Z6941 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,Z5264,Z1325,Z1325⟩,⟨Z2223,(R Z6254 u30 30),Z2223,Z2223⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨Z659,(R Z4689 u114 114),Z659,Z659⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5407 u114 114),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R (R Z7401 u16 16) u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5695 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z6777,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3690,(R Z7650 u30 30),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,Z7674,(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4843 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z5703,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6784 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4005 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,Z5112,Z1163,Z1163⟩,⟨(R Z2028 u111 111),(R Z5858 u114 114),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2929 57),Z6953,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4391 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1334,(R Z5279 u114 114),Z1334,Z1334⟩,⟨(R Z2237 u111 111),Z6272,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3102,(R Z7178 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R Z677 u30 30),Z4694,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5412,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2581,(R Z6562 u30 30),Z2581,Z2581⟩,⟨Z3452,(R Z7423 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7803,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z4871 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5730 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6825,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z237,Z4125,Z237,Z237⟩,⟨(R u32 Z1191 32),Z5164,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2064 112),Z5962,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2945 121),Z7010,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z461,Z4506,Z461,Z461⟩,⟨(R u91 Z1379 91),(R Z5302 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2271 106),(R Z6322 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 Z3200 128),Z7209,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u1 Z825 1),Z4731,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5541,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2661,(R Z6716 u16 16),Z2661,Z2661⟩,⟨Z3528,(R (R Z7446 u16 16) u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R Z4894 u78 78),Z1107,Z1107⟩,⟨Z1954,(R Z5791 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2845 117),Z6872,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,Z4186,Z281,Z281⟩,⟨(R Z1232 u96 96),Z5191,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2164 106),Z6058,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3002 57),(R Z7073 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4601,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1422 91),Z5339,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6394,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R (R Z7297 u16 16) u30 30),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨Z911,(R Z4773 u78 78),Z911,Z911⟩,⟨(R Z1734 u42 42),Z5578,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2709,Z6740,Z2709,Z2709⟩,⟨Z3591,(R Z7474 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1127,Z5070,Z1127,Z1127⟩,⟨Z1977,(R (R Z5824 u109 109) u114 114),Z1977,Z1977⟩,⟨(R u128 Z2899 128),Z6921,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1308,Z5230,Z1308,Z1308⟩,⟨(R u106 Z2185 106),(R Z6174 u16 16),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3073 u64 64),Z7122,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4646 u109 109),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1481,Z5388,Z1481,Z1481⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6470,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3376,(R Z7358 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z970,(R Z4796 u78 78),Z970,Z970⟩,⟨Z1808,Z5675,Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3642,Z7586,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,Z7701,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4847 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z5707,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z6789 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4018 u78 78) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,Z5135,Z1172,Z1172⟩,⟨Z2042,(R Z5862 u114 114),Z2042,Z2042⟩,⟨(R u121 Z2933 121),Z6973,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4409,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z5283,Z1338,Z1338⟩,⟨(R Z2241 u111 111),Z6286,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7184,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4702,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1557 32),Z5416,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,Z6630,Z2613,Z2613⟩,⟨Z3488,(R Z7428 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7835,(R u65 Z33 65)⟩,⟨Z1070,(R Z4875 u78 78),Z1070,Z1070⟩,⟨(R Z1919 u109 109),(R Z5740 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2817 53),Z6833,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z249,Z4154,Z249,Z249⟩,⟨(R u32 Z1200 32),(R Z5169 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2072,(R Z5970 u16 16),Z2072,Z2072⟩,⟨(R u57 Z2950 57),Z7049,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4522 u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1388 91),Z5306,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R Z6332 u16 16),Z2276,Z2276⟩,⟨(R u128 Z3242 128),Z7244,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z859,(R Z4756 u78 78),Z859,Z859⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5555,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2667,Z6722,Z2667,Z2667⟩,⟨Z3536,(R (R Z7451 u16 16) u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z4898 u78 78),Z1114,Z1114⟩,⟨Z1963,(R Z5795 u109 109),Z1963,Z1963⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨Z311,Z4210,Z311,Z311⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),Z6078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3027 121),(R Z7080 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4618,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1430 91),Z5358,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2391 106),Z6422,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3337,(R Z7302 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z916 u114 114),(R Z4779 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u106 Z1749 106),Z5583,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2715 u114 114),Z6748,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3596,(R Z7484 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1131,(R Z5080 u109 109),Z1131,Z1131⟩,⟨(R u47 Z1988 47),(R Z5830 u109 109),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2904,Z6928,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z365 68),(R Z4282 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1314 u30 30),Z5234,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R u128 Z3083 128),(R Z7133 u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4676 u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1497,(R Z5393 u109 109),Z1497,Z1497⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6494 u30 30),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3384,Z7379,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z980 4),(R Z4815 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z5679,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z6768,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3649,Z7641,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7749 u30 30),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z4853 u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5721,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z6800,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4029 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5140 u109 109),Z1177,Z1177⟩,⟨Z2053,Z5867,Z2053,Z2053⟩,⟨(R u121 Z2937 121),(R Z6982 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z5288 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6302 u16 16),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3158,(R (R Z7192 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4718,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u15 Z1567 15),(R Z5524 u109 109),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2636,Z6654,Z2636,Z2636⟩,⟨Z3495,(R Z7435 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1097 u30 30),(R (R Z4880 u78 78) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R Z6844 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z254,(R Z4167 u114 114),Z254,Z254⟩,⟨Z1212,(R Z5180 u114 114),Z1212,Z1212⟩,⟨Z2083,(R Z5990 u30 30),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7062,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨(R u91 Z1392 91),Z5310,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2297 47),Z6350,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨(R u128 Z3291 128),Z7259,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z877,(R Z4763 u78 78),Z877,Z877⟩,⟨(R u65 Z1692 65),(R Z5561 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6731,Z2671,Z2671⟩,⟨Z3564,(R Z7459 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3862,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1118,(R Z4902 u78 78),Z1118,Z1118⟩,⟨Z1969,Z5808,Z1969,Z1969⟩,⟨(R Z2881 u64 64),Z6897,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4222 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1271 121),Z5205,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),Z6106,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),Z7095,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4629 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u30 30),(R Z5365 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2415 47),Z6436,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩,⟨⟨(R Z941 u27 27),(R Z4783 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1787,(R Z5655 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6752,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3616,Z7503,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z5086,Z1146,Z1146⟩,⟨Z2010,(R Z5834 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R (R Z6936 u16 16) u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4298,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,Z5259,Z1319,Z1319⟩,⟨Z2198,(R Z6234 u16 16),Z2198,Z2198⟩,⟨(R u128 Z3089 128),Z7146,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4682 u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1533,(R Z5403 u114 114),Z1533,Z1533⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6514,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3417,Z7393,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z5686 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6773,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3679,(R Z7646 u30 30),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7776,(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R Z4857 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R (R Z5726 u109 109) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z6819 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4042 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R Z5157 u109 109),Z1181,Z1181⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2941 121),Z7002,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,Z4493,Z436,Z436⟩,⟨(R u91 Z1375 91),(R Z5298 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2267 u48 48),(R (R Z6312 u16 16) u30 30),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7197 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4725,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1590 91),Z5537,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,⟨Z3505,(R Z7440 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1102 u30 30),(R (R Z4890 u78 78) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1939,Z5750,Z1939,Z1939⟩,⟨(R u117 Z2835 117),Z6859,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4175,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,Z5184,Z1224,Z1224⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6042 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7069 u16 16),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4590 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1407 32),(R Z5332 u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2356,Z6377,Z2356,Z2356⟩,⟨(R u128 Z3301 128),Z7283,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z888,(R Z4767 u78 78),Z888,Z888⟩,⟨(R u65 Z1703 65),(R Z5565 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6736,Z2677,Z2677⟩,⟨Z3585,(R Z7466 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,Z5064,Z1123,Z1123⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨(R u128 Z2890 128),Z6908,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),Z6145,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7114,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4638 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,Z5371,Z1474,Z1474⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6456 u30 30),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3359,Z7341,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4791 u78 78) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1796,Z5661,Z1796,Z1796⟩,⟨(R u53 Z2729 53),Z6756,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,Z7546,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3986 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z5107 u109 109),Z1158,Z1158⟩,⟨(R Z2024 u111 111),(R Z5854 u114 114),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2921 57),(R Z6942 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1326,Z5265,Z1326,Z1326⟩,⟨Z2224,(R Z6256 u30 30),Z2224,Z2224⟩,⟨(R u128 Z3095 128),Z7163,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z661,(R Z4690 u114 114),Z661,Z661⟩,⟨(R Z1548 u96 96),Z5408,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7409 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4825 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z5696 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z6780 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3691,Z7656,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7676,(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R Z4844 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z5704,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z6785 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4006 u78 78),Z175,Z175⟩,⟨Z1164,Z5113,Z1164,Z1164⟩,⟨(R Z2029 u111 111),(R Z5859 u114 114),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6961 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4397 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨(R Z2238 u111 111),Z6274,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7179,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4697,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨Z2582,Z6577,Z2582,Z2582⟩,⟨Z3455,(R (R Z7424 u16 16) u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7806,(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z4872 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),(R Z5731 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6827,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z242,Z4127,Z242,Z242⟩,⟨(R u32 Z1193 32),(R (R Z5166 u109 109) u114 114),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u112 Z2065 112),Z5963,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7038 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z462 u42 42),Z4510,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1384 91),Z5303,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2272 106),(R Z6326 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3209,Z7220,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),(R Z5551 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,Z6719,Z2662,Z2662⟩,⟨Z3530,(R (R Z7447 u16 16) u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z4895 u78 78),Z1108,Z1108⟩,⟨Z1957,(R Z5792 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2846 117),Z6874,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4190,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1233 u96 96),Z5192,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2166 106),(R Z6062 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3010 57),(R Z7076 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4606,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1423 91),Z5354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6402,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3317,(R Z7298 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z913 u114 114),(R Z4775 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1736 u42 42),Z5579,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2710,Z6742,Z2710,Z2710⟩,⟨Z3593,(R Z7475 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,Z5071,Z1128,Z1128⟩,⟨(R u47 Z1982 47),(R (R Z5827 u109 109) u114 114),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 Z2900 128),(R Z6922 u30 30),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u30 30),Z5231,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2186 106),(R Z6194 u30 30),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3074 u64 64),Z7124,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4647 u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1485,Z5389,Z1485,Z1485⟩,⟨(R u112 Z2493 112),Z6471,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3378,Z7366,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z973 4),(R Z4797 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5676,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z6762,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3644,(R Z7633 u30 30),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7706,(R u1 Z15 1)⟩,⟨Z1023,(R Z4848 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z5717 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z6791 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4019 u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,Z5136,Z1174,Z1174⟩,⟨Z2046,Z5864,Z2046,Z2046⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4410,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,Z5284,Z1339,Z1339⟩,⟨Z2242,(R Z6294 u16 16),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7189 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4705,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5417,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2623,Z6634,Z2623,Z2623⟩,⟨Z3489,(R Z7430 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1076,Z1076⟩,⟨Z1924,(R Z5742 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6835,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z250,(R Z4158 u109 109),Z250,Z250⟩,⟨(R u32 Z1202 32),(R Z5171 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2073 112),(R Z5972 u16 16),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2951 57),(R Z7053 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4530 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1389 91),Z5307,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6334 u16 16),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u128 Z3244 128),(R Z7249 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z864,(R Z4757 u78 78),Z864,Z864⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5556,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2668,Z6724,Z2668,Z2668⟩,⟨Z3538,(R Z7455 u16 16),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z4899 u78 78),Z1115,Z1115⟩,⟨Z1965,(R Z5802 u114 114),Z1965,Z1965⟩,⟨Z2869,Z6890,Z2869,Z2869⟩⟩,⟨⟨Z317,Z4218,Z317,Z317⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5200 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2173 106),Z6082,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),Z7083,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4620,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1435,Z5359,Z1435,Z1435⟩,⟨(R u47 Z2412 47),Z6425,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3339,(R Z7303 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z917,(R Z4780 u78 78),Z917,Z917⟩,⟨(R Z1761 u114 114),Z5584,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2716 u114 114),(R Z6749 u16 16),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3613,Z7492,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R Z5082 u114 114),Z1132,Z1132⟩,⟨(R u47 Z1995 47),(R Z5831 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u128 Z2905 128),Z6930,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4290 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨(R u128 Z3085 128),Z7139,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4677 u114 114),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1498,(R Z5394 u109 109),Z1498,Z1498⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6502,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3412,Z7384,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z982 4),(R Z4817 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,(R Z5683 u109 109),Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R Z6769 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3651,(R Z7643 u30 30),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R Z7755 u30 30),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R Z4854 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z5722,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),Z6806,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4033 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R Z5142 u114 114),Z1178,Z1178⟩,⟨(R Z2054 u48 48),Z5868,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2938 121),Z6988,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R Z5289 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6306 u16 16),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3179 u64 64),(R Z7193 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4720,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨Z2637,Z6666,Z2637,Z2637⟩,⟨Z3496,(R Z7436 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z4881 u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1935,Z5746,Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z6850,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,Z4169,Z264,Z264⟩,⟨Z1215,(R Z5181 u114 114),Z1215,Z1215⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2976 121),Z7063,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4550,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1393 91),Z5311,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2299 47),Z6354,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7260,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z879,(R Z4764 u78 78),Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5562 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z6732,Z2673,Z2673⟩,⟨Z3566,(R Z7462 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3864,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1119,(R Z4903 u78 78),Z1119,Z1119⟩,⟨Z1970,Z5809,Z1970,Z1970⟩,⟨(R Z2883 u64 64),Z6901,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,(R Z4223 u109 109),Z330,Z330⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5206,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2177 106),(R Z6110 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7108 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4630 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u30 30),Z5368,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6442,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3353,(R Z7333 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z942 u27 27),(R Z4785 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1788,(R Z5657 u114 114),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6753,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3617,Z7506,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3971,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,Z5087,Z1151,Z1151⟩,⟨Z2013,(R Z5835 u109 109),Z2013,Z2013⟩,⟨(R u57 Z2917 57),(R Z6937 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4301,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1320,(R Z5260 u109 109),Z1320,Z1320⟩,⟨(R u47 Z2207 47),(R Z6236 u16 16),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u128 Z3091 128),Z7148,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4683 u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1535,(R Z5404 u114 114),Z1535,Z1535⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6526,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3418,(R Z7399 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5693 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z6774,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3684,(R Z7647 u30 30),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7783,(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z4858 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R Z5727 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z6821,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4046 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5159 u114 114),Z1182,Z1182⟩,⟨Z2059,Z5872,Z2059,Z2059⟩,⟨(R u121 Z2942 121),Z7003,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z5299 u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6314 u16 16),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3183 u30 30),(R Z7198 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z814 1),Z4726,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1592 91),Z5538,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,⟨Z3506,(R Z7442 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R (R Z4891 u78 78) u114 114),Z1103,Z1103⟩,⟨Z1942,Z5751,Z1942,Z1942⟩,⟨(R u117 Z2836 117),Z6863,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z277,Z4177,Z277,Z277⟩,⟨(R Z1229 u96 96),Z5186,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6044 u16 16),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2999,(R Z7070 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z541 u79 79),(R Z4592 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1412 32),Z5335,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2357,Z6378,Z2357,Z2357⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7294 u16 16),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨Z890,(R Z4768 u78 78),Z890,Z890⟩,⟨Z1712,(R Z5574 u114 114),Z1712,Z1712⟩,⟨Z2679,Z6737,Z2679,Z2679⟩,⟨Z3586,(R Z7468 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R Z5065 u109 109),Z1124,Z1124⟩,⟨Z1974,Z5814,Z1974,Z1974⟩,⟨(R u128 Z2893 128),Z6913,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z6162,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,Z7116,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z590 68),(R Z4641 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,Z5372,Z1475,Z1475⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6457,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3372,Z7349,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4793 u78 78) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6757,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3988 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z5109 u114 114),Z1160,Z1160⟩,⟨(R Z2025 u111 111),(R Z5855 u114 114),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2922 57),(R Z6944 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨Z1328,Z5266,Z1328,Z1328⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R u128 Z3096 128),(R Z7173 u16 16),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z670,(R Z4691 u114 114),Z670,Z670⟩,⟨(R (R Z1549 u78 78) u96 96),Z5409,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6550 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7411 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4838 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z5697 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6781 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3692,Z7658,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31878 ok31878)
